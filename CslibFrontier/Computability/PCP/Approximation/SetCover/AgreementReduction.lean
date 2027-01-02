/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import CslibFrontier.Computability.PCP.Approximation.SetCover.HypergraphPartition
public import CslibFrontier.Computability.PCP.Approximation.SetCover.AgreementGame
public import CslibFrontier.Computability.PCP.Approximation.SetCover.AgreementSamplers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BaseDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intermediate Set Cover reduction from agreement-soundness projection games

This module publicly re-exports `AgreementGame.lean` and `AgreementSamplers.lean` and provides
**intermediate Set Cover and Weighted Set Cover reduction infrastructure** composing a
projection game with a `Cslib.PCP.HypergraphPartitionSystem`, together with multi-tape
Turing-machine `ComputableInPolyTime` certificates for the tuple agreement boosters and fuel-capped
Set Cover reductions. End-to-end Set Cover inapproximability theorems and cited-result registry
entries live in the downstream Set Cover inapproximability modules that compose this reduction with
parallel repetition and Label Cover.

The intermediate completeness and soundness lemmas follow the arguments of [Moshkovitz2015]
(Section 4.2, Claim 4.10) and [DinurSteurer2014] (Section 6.2, proof of Corollary 1.5, using the
exact bi-regular edge-count identity `dL * |A| = D * |B|` from `AgreementGame.lean`). Notable
formal-setting parameter and model choices:

* Completeness (`agreementToSetCover_complete`, `agreementToWeightedSetCover_complete`) requires
  only right-regularity (`ProjGameInstance.IsRightRegular`), while soundness
  (`agreementToSetSystem_card_cover_ge` and its corollaries) requires bi-regularity
  (`ProjGameInstance.IsBiRegular dL D` with `0 < dL`, `0 < D`) and simplicity
  (`ProjGameInstance.IsSimple`, shown necessary by an inline parallel-edge counterexample).
* `agreementToSetCover` falls back to singleton subsets on `[0, G.numRight * P.size)` whenever
  `agreementToSetSystem G P` is uncoverable, guaranteeing `Coverable` unconditionally and
  introducing the `min (·) (G.numRight * P.size)` branch in `agreementToSetCover_optCoverSize_ge`.
* Executable polynomial-time reductions (`agreementToSetCoverCapped`,
  `agreementToWeightedSetCoverCapped`, and `affineLineTuplesCapped`) take a unary fuel cap `M : ℕ`
  and equal the uncapped constructions once `M` dominates the explicit partition-system size bounds
  (`agreementToSetCoverCapped_eq`, `agreementToWeightedSetCoverCapped_eq`); the unrestricted
  injective-tuple booster certificates (`computableInPolyTime_injTuples`,
  `computableInPolyTime_boostProjGameTuples`) hold for each fixed constant tuple size `D : ℕ`.

## Main definitions

* `Cslib.PCP.agreementSetOf`, `Cslib.PCP.agreementToSetSystem`, `Cslib.PCP.agreementToSetCover`,
  `Cslib.PCP.agreementToWeightedSetCover`: Set Cover and Weighted Set Cover reductions composing a
  projection game with a `Cslib.PCP.HypergraphPartitionSystem`.
* `Cslib.PCP.coverLabelsAt`: left labels selected at vertex `a` by a set cover `C`.
* `Cslib.PCP.agreementToSetSystemCapped`, `Cslib.PCP.agreementToSetCoverCapped`,
  `Cslib.PCP.agreementToWeightedSetCoverCapped`: fuel-bounded `ComputableInPolyTime` realizations
  using `explicitPartitionSystem`.
* `Cslib.PCP.encAgreementInput`: framed encoding of `((G, p), M)`.

## Main results

* `Cslib.PCP.agreementToSetCover_complete`, `Cslib.PCP.agreementToWeightedSetCover_complete`:
  completeness (`opt ≤ G.numLeft`) for unweighted and weighted Set Cover under right-regularity.
* `Cslib.PCP.agreementToSetSystem_right_vertex_lower`,
  `Cslib.PCP.agreementToSetSystem_card_cover_ge`, `Cslib.PCP.agreementToSetCover_optCoverSize_ge`,
  `Cslib.PCP.agreementToWeightedSetCover_optCoverWeight_ge`,
  `Cslib.PCP.agreementToSetCover_sound_log`, `Cslib.PCP.agreementToSetCover_mem_no_log`,
  `Cslib.PCP.agreementToWeightedSetCover_mem_no_log`: intermediate `(1 - α) ln N` soundness lemmas.
* `Cslib.PCP.agreementToSetCoverCapped_eq`, `Cslib.PCP.agreementToWeightedSetCoverCapped_eq`:
  exact equality between the fuel-capped and uncapped Set Cover reductions above the size bounds.
* `Cslib.PCP.computableInPolyTime_boostProjGameByTuples`,
  `Cslib.PCP.computableInPolyTime_injTuples`, `Cslib.PCP.computableInPolyTime_boostProjGameTuples`,
  `Cslib.PCP.computableInPolyTime_affineLinePoint`,
  `Cslib.PCP.computableInPolyTime_affineLineTuplesCapped`,
  `Cslib.PCP.computableInPolyTime_agreementToSetCoverCapped`,
  `Cslib.PCP.computableInPolyTime_agreementToWeightedSetCoverCapped`: multi-tape polynomial-time
  certificates.

## References

Reuses in-repo libraries by Christian Reitwiessner, Samuel Schlesinger, Erik Demaine,
Nick L. Leppelmeier, Phillipp Schoppmann, Karn Seth, Rasoul, and Uladzislau Artsemyeu
(`ApproxReduction.lean`, `SetCover.lean`, `SetCover.Gap`, `BaseDigits.lean`,
`BinaryDiv.lean`, `Encodings.Length`, `Polynomial.Automation`, `EncLen.lean`, `LinarithCast.lean`,
`PolyTime.lean`, `HypergraphPartition.lean`, `AgreementGame.lean`, `AgreementSamplers.lean`).

* [I. Dinur, D. Steurer, *Analytical approach to parallel repetition*][DinurSteurer2014]
  (arXiv:1305.1979v3, Section 6.2, proof of Corollary 1.5; bi-regular identity corrected from p. 29)
* [D. Moshkovitz, *The projection games conjecture and the NP-hardness of ln n-approximating
  set-cover*][Moshkovitz2015] (ToC 11(7):221–235, Section 4.2, Claim 4.10)
-/

public section

open scoped Finset BigOperators
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Cslib.PCP

/-! ### Intermediate Set Cover and Weighted Set Cover reductions -/

/-- The candidate Set Cover subset assigned to left vertex `a` and left label `σ` by composing
projection game `G` with hypergraph partition system `P`. -/
def agreementSetOf (G : ProjGameInstance) (P : HypergraphPartitionSystem) (a σ : ℕ) : List ℕ :=
  (List.range G.numRight).flatMap fun b =>
    ((G.incEdges b).zipIdx.filter fun ej => decide (ej.1.left = a)).flatMap fun ej =>
      ((List.range P.size).filter fun x =>
        decide (P.part x (ej.1.proj.getD σ 0) = ej.2)).map fun x => b * P.size + x

/-- Defining equation for `agreementSetOf`. -/
theorem agreementSetOf_eq (G : ProjGameInstance) (P : HypergraphPartitionSystem) (a σ : ℕ) :
    agreementSetOf G P a σ =
      (List.range G.numRight).flatMap fun b =>
        ((G.incEdges b).zipIdx.filter fun ej => decide (ej.1.left = a)).flatMap fun ej =>
          ((List.range P.size).filter fun x =>
            decide (P.part x (ej.1.proj.getD σ 0) = ej.2)).map fun x => b * P.size + x := by rfl

/-- Membership characterization for `agreementSetOf G P a σ` at ground point `b * P.size + x`. -/
theorem mem_agreementSetOf_iff {G : ProjGameInstance} {P : HypergraphPartitionSystem}
    {a σ b x : ℕ} (hb : b < G.numRight) (hx : x < P.size) :
    b * P.size + x ∈ agreementSetOf G P a σ ↔
      ∃ j : ℕ, ∃ hj : j < (G.incEdges b).length,
        ((G.incEdges b)[j]'hj).left = a ∧
        P.part x (((G.incEdges b)[j]'hj).proj.getD σ 0) = j := by
  have hu : 0 < P.size := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
  rw [agreementSetOf_eq]
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨b', _, ej, ⟨hej_mem, hej_a⟩, x', ⟨hx', hpart⟩, heq⟩
    have hd := congrArg (· / P.size) heq
    have hm := congrArg (· % P.size) heq
    rw [mul_comm b' _, mul_comm b _, Nat.mul_add_div hu, Nat.mul_add_div hu,
      Nat.div_eq_of_lt hx', Nat.div_eq_of_lt hx] at hd
    rw [mul_comm b' _, mul_comm b _, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hx] at hm
    have hbb : b' = b := by omega
    have hxx : x' = x := by omega
    subst hbb hxx
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 hej_mem
    have hj_lt : j < (G.incEdges b').length := by simpa using hj
    have h1 : ej.1 = (G.incEdges b')[j]'hj_lt := by simpa using congrArg Prod.fst hget.symm
    have h2 : ej.2 = j := by simpa using congrArg Prod.snd hget.symm
    exact ⟨j, hj_lt, h1 ▸ hej_a, h1 ▸ h2 ▸ hpart⟩
  · rintro ⟨j, hj, ha, hpart⟩
    exact ⟨b, hb, ((G.incEdges b)[j]'hj, j),
      ⟨List.mem_iff_getElem.2 ⟨j, by simpa using hj, by simp⟩, ha⟩, x, ⟨hx, hpart⟩, rfl⟩

/-- Set system produced by composing projection game `G` with hypergraph partition system `P`. -/
def agreementToSetSystem (G : ProjGameInstance) (P : HypergraphPartitionSystem) :
    Cslib.Complexity.SetSystem where
  ground := List.range (G.numRight * P.size)
  sets :=
    (List.range G.numLeft).flatMap fun a =>
      (List.range G.leftAlphabet).map fun σ => agreementSetOf G P a σ

/-- Defining equation for `agreementToSetSystem`. -/
theorem agreementToSetSystem_eq (G : ProjGameInstance) (P : HypergraphPartitionSystem) :
    agreementToSetSystem G P =
      ⟨List.range (G.numRight * P.size),
        (List.range G.numLeft).flatMap fun a =>
          (List.range G.leftAlphabet).map fun σ => agreementSetOf G P a σ⟩ := by rfl

/-- Ground universe of `agreementToSetSystem G P`. -/
@[simp, scoped grind =]
theorem agreementToSetSystem_ground (G : ProjGameInstance) (P : HypergraphPartitionSystem) :
    (agreementToSetSystem G P).ground = List.range (G.numRight * P.size) := by rfl

/-- Number of candidate subsets in `agreementToSetSystem G P`. -/
@[simp, scoped grind =]
theorem agreementToSetSystem_sets_length (G : ProjGameInstance) (P : HypergraphPartitionSystem) :
    (agreementToSetSystem G P).sets.length = G.numLeft * G.leftAlphabet := by
  rw [agreementToSetSystem_eq]
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

/-- Indexing into `(agreementToSetSystem G P).sets` at `a * G.leftAlphabet + σ`. -/
theorem agreementToSetSystem_sets_getElem (G : ProjGameInstance) (P : HypergraphPartitionSystem)
    {a σ : ℕ} (hσ : σ < G.leftAlphabet)
    (hi : a * G.leftAlphabet + σ < (agreementToSetSystem G P).sets.length) :
    (agreementToSetSystem G P).sets[a * G.leftAlphabet + σ]'hi = agreementSetOf G P a σ := by
  have hA : 0 < G.leftAlphabet := Nat.lt_of_le_of_lt (Nat.zero_le _) hσ
  have hflat : ∀ N k (hk : k < N * G.leftAlphabet),
      (((List.range N).flatMap fun a' =>
        (List.range G.leftAlphabet).map fun σ' => agreementSetOf G P a' σ')[k]'(by
          simpa [List.length_flatMap, List.map_const', List.sum_replicate] using hk)) =
        agreementSetOf G P (k / G.leftAlphabet) (k % G.leftAlphabet) := by
    intro N
    induction N with
    | zero => intro k hk; simp at hk
    | succ N ih =>
      intro k hk
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hlen : ((List.range N).flatMap fun a' =>
          (List.range G.leftAlphabet).map fun σ' => agreementSetOf G P a' σ').length =
          N * G.leftAlphabet := by simp [List.length_flatMap, List.map_const', List.sum_replicate]
      by_cases hlt : k < N * G.leftAlphabet
      · rw [List.getElem_append_left (by omega)]
        exact ih k hlt
      · rw [List.getElem_append_right (by omega)]
        have hr : k - N * G.leftAlphabet < G.leftAlphabet := by rw [Nat.succ_mul] at hk; omega
        have he : k = G.leftAlphabet * N + (k - N * G.leftAlphabet) := by rw [mul_comm]; omega
        have hd : k / G.leftAlphabet = N := by
          rw [he, Nat.mul_add_div hA, Nat.div_eq_of_lt hr, add_zero]
        have hm : k % G.leftAlphabet = k - N * G.leftAlphabet := by
          conv_lhs => rw [he]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        simp [hlen, hd, hm]
  have hlt : a * G.leftAlphabet + σ < G.numLeft * G.leftAlphabet := by
    rw [agreementToSetSystem_sets_length] at hi
    exact hi
  have hres := hflat G.numLeft (a * G.leftAlphabet + σ) hlt
  have hdiv : (a * G.leftAlphabet + σ) / G.leftAlphabet = a := by
    rw [mul_comm a, Nat.mul_add_div hA, Nat.div_eq_of_lt hσ, add_zero]
  have hmod : (a * G.leftAlphabet + σ) % G.leftAlphabet = σ := by
    rw [mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt hσ]
  rw [hdiv, hmod] at hres
  exact hres

/-- Unweighted Set Cover instance built from `(G, P)` with budget `G.numLeft`, falling back to
singleton sets on the same ground `[0, G.numRight * P.size)` if `agreementToSetSystem G P` is
uncoverable (guaranteeing `Coverable` on all instances). -/
def agreementToSetCover (G : ProjGameInstance) (P : HypergraphPartitionSystem) :
    Cslib.Complexity.SetCoverInstance :=
  let S := agreementToSetSystem G P
  if S.coverableBool then ⟨S, G.numLeft⟩ else ⟨⟨S.ground, S.ground.map ([·])⟩, G.numLeft⟩

/-- Defining equation for `agreementToSetCover`. -/
theorem agreementToSetCover_eq (G : ProjGameInstance) (P : HypergraphPartitionSystem) :
    agreementToSetCover G P =
      let S := agreementToSetSystem G P
      if S.coverableBool then ⟨S, G.numLeft⟩ else ⟨⟨S.ground, S.ground.map ([·])⟩, G.numLeft⟩ := by
  rfl

/-- Weighted Set Cover instance built from `(G, P)` with unit weights and budget `G.numLeft`. -/
def agreementToWeightedSetCover (G : ProjGameInstance) (P : HypergraphPartitionSystem) :
    Cslib.Complexity.WeightedSetCoverInstance :=
  ⟨(agreementToSetCover G P).system.toWeighted, G.numLeft⟩

/-- Defining equation for `agreementToWeightedSetCover`. -/
@[scoped grind =]
theorem agreementToWeightedSetCover_eq (G : ProjGameInstance) (P : HypergraphPartitionSystem) :
    agreementToWeightedSetCover G P = ⟨(agreementToSetCover G P).system.toWeighted, G.numLeft⟩ := by
  rfl

/-- Ground universe of `agreementToSetCover G P`. -/
@[simp, scoped grind =]
theorem agreementToSetCover_ground (G : ProjGameInstance) (P : HypergraphPartitionSystem) :
    (agreementToSetCover G P).system.ground = List.range (G.numRight * P.size) := by
  rw [agreementToSetCover_eq]
  dsimp only
  split_ifs <;> rfl

/-- Budget of `agreementToSetCover G P`. -/
@[simp, scoped grind =]
theorem agreementToSetCover_budget (G : ProjGameInstance) (P : HypergraphPartitionSystem) :
    (agreementToSetCover G P).budget = G.numLeft := by
  rw [agreementToSetCover_eq]
  dsimp only
  split_ifs <;> rfl

/-- Ground universe of `agreementToWeightedSetCover G P`. -/
@[simp, scoped grind =]
theorem agreementToWeightedSetCover_ground (G : ProjGameInstance) (P : HypergraphPartitionSystem) :
    (agreementToWeightedSetCover G P).system.ground = List.range (G.numRight * P.size) := by
  rw [agreementToWeightedSetCover_eq]
  exact agreementToSetCover_ground G P

/-- Budget of `agreementToWeightedSetCover G P`. -/
@[simp, scoped grind =]
theorem agreementToWeightedSetCover_budget (G : ProjGameInstance) (P : HypergraphPartitionSystem) :
    (agreementToWeightedSetCover G P).budget = G.numLeft := by rfl

/-- `agreementToSetCover G P` is unconditionally coverable. -/
theorem agreementToSetCover_coverable (G : ProjGameInstance) (P : HypergraphPartitionSystem) :
    (agreementToSetCover G P).system.Coverable := by
  rw [agreementToSetCover_eq]
  dsimp only
  split_ifs with h
  · exact (Cslib.Complexity.SetSystem.coverableBool_eq_true_iff _).1 h
  · refine ⟨Finset.univ, fun u hu => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    exact ⟨⟨i, by simpa using hi⟩, Finset.mem_univ _, by simp⟩

/-- `agreementToWeightedSetCover G P` is unconditionally coverable. -/
theorem agreementToWeightedSetCover_coverable (G : ProjGameInstance)
    (P : HypergraphPartitionSystem) : (agreementToWeightedSetCover G P).system.Coverable := by
  rw [agreementToWeightedSetCover_eq, Cslib.Complexity.coverable_toWeighted_iff]
  exact agreementToSetCover_coverable G P

/-- **Completeness of `agreementToSetCover`**: a well-formed satisfiable `D`-right-regular
projection game maps to a coverable Set Cover instance with `optCoverSize ≤ G.numLeft`. -/
theorem agreementToSetCover_complete {G : ProjGameInstance} {P : HypergraphPartitionSystem}
    {D : ℕ} (hWF : G.WellFormed) (hR : G.IsRightRegular D) (hD : P.numParts = D)
    (hL : P.numPartitions = G.rightAlphabet) (hSat : G.Satisfiable) :
    (agreementToSetCover G P).system.Coverable ∧
      (agreementToSetCover G P).system.optCoverSize ≤ G.numLeft := by
  obtain ⟨φA, φB, hA, hB, hE⟩ := hSat
  let S := agreementToSetSystem G P
  have hS_len : S.sets.length = G.numLeft * G.leftAlphabet := agreementToSetSystem_sets_length G P
  let idxOf : Fin G.numLeft → Fin S.sets.length := fun a =>
    ⟨a.val * G.leftAlphabet + φA a.val, by
      rw [hS_len]
      calc a.val * G.leftAlphabet + φA a.val
          < a.val * G.leftAlphabet + G.leftAlphabet := Nat.add_lt_add_left (hA a.val a.isLt) _
        _ = (a.val + 1) * G.leftAlphabet := by ring
        _ ≤ G.numLeft * G.leftAlphabet := Nat.mul_le_mul_right _ a.isLt⟩
  let C : Finset (Fin S.sets.length) := Finset.univ.image idxOf
  have hcov : S.IsCover C := by
    intro u hu
    rw [agreementToSetSystem_ground, List.mem_range] at hu
    have hP_pos : 0 < P.size := by
      rcases Nat.eq_zero_or_pos P.size with h0 | hpos
      · simp [h0] at hu
      · exact hpos
    let b := u / P.size
    let x := u % P.size
    have hb : b < G.numRight := (Nat.div_lt_iff_lt_mul hP_pos).2 hu
    have hx : x < P.size := Nat.mod_lt u hP_pos
    have hux : b * P.size + x = u := by rw [mul_comm]; exact Nat.div_add_mod u P.size
    let j := P.part x (φB b)
    have hj : j < (G.incEdges b).length := by
      have hj1 : j < P.numParts := P.part_lt x hx (φB b) (hL ▸ hB b hb)
      have hj2 : (G.incEdges b).length = D := by simpa [ProjGameInstance.degR_eq] using hR b hb
      omega
    let e := (G.incEdges b)[j]'hj
    have he_mem : e ∈ G.edges := (ProjGameInstance.mem_incEdges_iff.1 (List.getElem_mem hj)).1
    have he_r : e.right = b := (ProjGameInstance.mem_incEdges_iff.1 (List.getElem_mem hj)).2
    have ha : e.left < G.numLeft := (hWF.2.2 e he_mem).1
    refine ⟨idxOf ⟨e.left, ha⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hget := agreementToSetSystem_sets_getElem G P (hA e.left ha) (idxOf ⟨e.left, ha⟩).isLt
    change u ∈ S.sets[(idxOf ⟨e.left, ha⟩).val]'(idxOf ⟨e.left, ha⟩).isLt
    rw [show S.sets[(idxOf ⟨e.left, ha⟩).val]'(idxOf ⟨e.left, ha⟩).isLt =
      agreementSetOf G P e.left (φA e.left) from hget, ← hux, mem_agreementSetOf_iff hb hx]
    exact ⟨j, hj, rfl, by rw [hE e he_mem, he_r]⟩
  have hcb : S.coverableBool = true := (S.coverableBool_eq_true_iff).2 ⟨C, hcov⟩
  rw [agreementToSetCover_eq]
  dsimp only
  simp only [S, hcb, ↓reduceIte]
  exact ⟨⟨C, hcov⟩, (S.optCoverSize_le hcov).trans (Finset.card_image_le.trans_eq (by simp))⟩

/-- Completeness of `agreementToWeightedSetCover`: `optCoverWeight ≤ G.numLeft`. -/
theorem agreementToWeightedSetCover_complete {G : ProjGameInstance} {P : HypergraphPartitionSystem}
    {D : ℕ} (hWF : G.WellFormed) (hR : G.IsRightRegular D) (hD : P.numParts = D)
    (hL : P.numPartitions = G.rightAlphabet) (hSat : G.Satisfiable) :
    (agreementToWeightedSetCover G P).system.Coverable ∧
      (agreementToWeightedSetCover G P).system.optCoverWeight ≤ G.numLeft := by
  obtain ⟨hcov, hopt⟩ := agreementToSetCover_complete hWF hR hD hL hSat
  rw [agreementToWeightedSetCover_eq, Cslib.Complexity.coverable_toWeighted_iff,
    Cslib.Complexity.optCoverWeight_toWeighted]
  exact ⟨hcov, hopt⟩

private theorem singletonSystem_optCoverSize (N : ℕ) :
    (Cslib.Complexity.SetSystem.mk (List.range N) ((List.range N).map ([·]))).optCoverSize = N := by
  let S : Cslib.Complexity.SetSystem := ⟨List.range N, (List.range N).map ([·])⟩
  have hcov : S.IsCover Finset.univ := fun u hu =>
    ⟨⟨u, by simpa [S] using List.mem_range.1 hu⟩, Finset.mem_univ _, by simp [S]⟩
  refine le_antisymm ((S.optCoverSize_le hcov).trans_eq (by simp [S])) ?_
  rw [S.le_optCoverSize_iff ⟨Finset.univ, hcov⟩]
  intro C hC
  have huniv : Finset.univ ⊆ C := fun i _ => by
    have hi : i.val < N := by simpa [S] using i.isLt
    obtain ⟨j, hjC, huj⟩ := hC i.val (List.mem_range.2 hi)
    exact (Fin.ext (by simpa [S] using huj : i.val = j.val).symm) ▸ hjC
  exact (by simp [S] : N = (Finset.univ : Finset (Fin S.sets.length)).card).trans_le
    (Finset.card_le_card huniv)

/-- The set of left labels `σ < G.leftAlphabet` selected at left vertex `a` by a cover `C` of
`agreementToSetSystem G P`. -/
noncomputable def coverLabelsAt (G : ProjGameInstance) (P : HypergraphPartitionSystem)
    (C : Finset (Fin (agreementToSetSystem G P).sets.length)) (a : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.range G.leftAlphabet).filter fun σ =>
    ∃ h : a * G.leftAlphabet + σ < (agreementToSetSystem G P).sets.length,
      (⟨a * G.leftAlphabet + σ, h⟩ : Fin _) ∈ C

/-- Defining equation for `coverLabelsAt`. -/
theorem coverLabelsAt_eq (G : ProjGameInstance) (P : HypergraphPartitionSystem)
    (C : Finset (Fin (agreementToSetSystem G P).sets.length)) (a : ℕ) :
    coverLabelsAt G P C a =
      open Classical in
      (Finset.range G.leftAlphabet).filter fun σ =>
        ∃ h : a * G.leftAlphabet + σ < (agreementToSetSystem G P).sets.length,
          (⟨a * G.leftAlphabet + σ, h⟩ : Fin _) ∈ C := by rfl

private theorem agreementToSetSystem_blocks_cover {G : ProjGameInstance}
    {P : HypergraphPartitionSystem} (hWF : G.WellFormed)
    (C : Finset (Fin (agreementToSetSystem G P).sets.length))
    (hC : (agreementToSetSystem G P).IsCover C) {b : ℕ} (hb : b < G.numRight) :
    let B : Finset (ℕ × ℕ) := (Finset.univ : Finset (Fin (G.incEdges b).length)).biUnion fun j =>
      (coverLabelsAt G P C ((G.incEdges b)[j]).left).image fun σ =>
        (((G.incEdges b)[j]).proj.getD σ 0, j.val)
    ∀ x < P.size, ∃ p ∈ B, P.part x p.1 = p.2 := by
  classical
  dsimp only
  intro x hx
  have hu : b * P.size + x ∈ (agreementToSetSystem G P).ground := by
    rw [agreementToSetSystem_ground, List.mem_range]
    calc b * P.size + x < b * P.size + P.size := Nat.add_lt_add_left hx _
      _ = (b + 1) * P.size := by ring
      _ ≤ G.numRight * P.size := Nat.mul_le_mul_right _ hb
  obtain ⟨i, hiC, hui⟩ := hC _ hu
  have hσ : i.val % G.leftAlphabet < G.leftAlphabet := Nat.mod_lt i.val hWF.1
  have hi_eq : i.val / G.leftAlphabet * G.leftAlphabet + i.val % G.leftAlphabet = i.val := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  have hui' : b * P.size + x ∈
      agreementSetOf G P (i.val / G.leftAlphabet) (i.val % G.leftAlphabet) := by
    have hget := agreementToSetSystem_sets_getElem G P hσ (hi_eq.symm ▸ i.isLt)
    have hset : (agreementToSetSystem G P).sets[i] =
        (agreementToSetSystem G P).sets[i.val / G.leftAlphabet * G.leftAlphabet +
          i.val % G.leftAlphabet]'(hi_eq.symm ▸ i.isLt) := by
      change (agreementToSetSystem G P).sets[i.val]'i.isLt = _
      simp only [hi_eq]
    rwa [hset, hget] at hui
  obtain ⟨j, hj, hja, hpart⟩ := (mem_agreementSetOf_iff hb hx).1 hui'
  have hσ_mem : i.val % G.leftAlphabet ∈ coverLabelsAt G P C (i.val / G.leftAlphabet) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hσ, hi_eq.symm ▸ i.isLt, by
      convert hiC using 1
      exact Fin.ext hi_eq⟩
  exact ⟨(((G.incEdges b)[j]'hj).proj.getD (i.val % G.leftAlphabet) 0, j),
    Finset.mem_biUnion.2 ⟨⟨j, hj⟩, Finset.mem_univ _,
      Finset.mem_image.2 ⟨i.val % G.leftAlphabet, hja.symm ▸ hσ_mem, rfl⟩⟩, hpart⟩

/-- Right-vertex lower bound for `agreementToSetSystem`: on a well-formed simple game with an
`ℓ`-separating partition system, every cover `C` assigns at least `ℓ + 1` total labels across the
left neighbors of every right vertex `b` where the truncated label lists `L` totally disagree. -/
theorem agreementToSetSystem_right_vertex_lower {G : ProjGameInstance}
    {P : HypergraphPartitionSystem} {ℓ : ℕ} (hWF : G.WellFormed) (hSimp : G.IsSimple)
    (hP_num : P.numPartitions = G.rightAlphabet) (hSep : P.Separates ℓ)
    (C : Finset (Fin (agreementToSetSystem G P).sets.length))
    (hC : (agreementToSetSystem G P).IsCover C) :
    let L : ℕ → Finset ℕ := fun a =>
      if (coverLabelsAt G P C a).card ≤ ℓ then coverLabelsAt G P C a else ∅
    ∀ b < G.numRight, G.ListTotallyDisagrees L b →
      ℓ + 1 ≤ ((G.incEdges b).map fun e => (coverLabelsAt G P C e.left).card).sum := by
  classical
  dsimp only
  let L : ℕ → Finset ℕ := fun a =>
    if (coverLabelsAt G P C a).card ≤ ℓ then coverLabelsAt G P C a else ∅
  intro b hb hdis
  by_contra hlt
  have hsum_le : ((G.incEdges b).map fun e => (coverLabelsAt G P C e.left).card).sum ≤ ℓ := by omega
  have hall_le : ∀ e ∈ G.incEdges b, (coverLabelsAt G P C e.left).card ≤ ℓ := fun e he =>
    (List.le_sum_of_mem (List.mem_map_of_mem he)).trans hsum_le
  let B : Finset (ℕ × ℕ) := (Finset.univ : Finset (Fin (G.incEdges b).length)).biUnion fun j =>
    (coverLabelsAt G P C ((G.incEdges b)[j]).left).image fun σ =>
      (((G.incEdges b)[j]).proj.getD σ 0, j.val)
  have hB_card : B.card ≤ ℓ :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans <|
      (by rw [← List.sum_ofFn]; congr 1
          exact List.ext_getElem (by simp) fun j _ _ => by simp :
        ∑ j : Fin (G.incEdges b).length,
          (coverLabelsAt G P C ((G.incEdges b)[j]).left).card = _).trans_le hsum_le
  have hB_lt : ∀ p ∈ B, p.1 < P.numPartitions := fun p hp => by
    obtain ⟨j, _, hp'⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hp'
    have he : (G.incEdges b)[j] ∈ G.edges :=
      (ProjGameInstance.mem_incEdges_iff.1 (List.getElem_mem j.isLt)).1
    exact hP_num ▸ (hWF.2.2 _ he).2.2 σ (Finset.mem_range.1 (Finset.mem_filter.1 hσ).1)
  obtain ⟨_, hpB, _, hqB, hpq1, hpq2⟩ := P.exists_same_partition_of_covers hSep B hB_lt hB_card
    (agreementToSetSystem_blocks_cover hWF C hC hb)
  obtain ⟨j₁, _, hp'⟩ := Finset.mem_biUnion.1 hpB
  obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.1 hp'
  obtain ⟨j₂, _, hq'⟩ := Finset.mem_biUnion.1 hqB
  obtain ⟨σ₂, hσ₂, rfl⟩ := Finset.mem_image.1 hq'
  have hne_L : ((G.incEdges b)[j₁]).left ≠ ((G.incEdges b)[j₂]).left := fun h =>
    hpq2 <| congrArg Fin.val <| Fin.ext <| Fin.mk.inj <|
      (List.nodup_iff_injective_getElem.1 (hSimp.nodup_map_left_incEdges b))
        (a₁ := ⟨j₁.val, by simp⟩) (a₂ := ⟨j₂.val, by simp⟩) (by simpa using h)
  exact hdis _ (List.getElem_mem j₁.isLt) _ (List.getElem_mem j₂.isLt) hne_L
    σ₁ (by simp only [hall_le _ (List.getElem_mem j₁.isLt), ↓reduceIte]; exact hσ₁)
    σ₂ (by simp only [hall_le _ (List.getElem_mem j₂.isLt), ↓reduceIte]; exact hσ₂) hpq1

private theorem sum_card_coverLabelsAt {G : ProjGameInstance} {P : HypergraphPartitionSystem}
    (hWF : G.WellFormed) (C : Finset (Fin (agreementToSetSystem G P).sets.length)) :
    ∑ a ∈ Finset.range G.numLeft, (coverLabelsAt G P C a).card = C.card := by
  classical
  let fib : ℕ → Finset (Fin (agreementToSetSystem G P).sets.length) := fun a =>
    C.filter fun i => i.val / G.leftAlphabet = a
  have hpart : C = (Finset.range G.numLeft).biUnion fib := by
    ext i
    simp only [fib, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun hi => ⟨i.val / G.leftAlphabet,
      (Nat.div_lt_iff_lt_mul hWF.1).2 (by simpa [agreementToSetSystem_sets_length] using i.isLt),
      hi, rfl⟩, fun ⟨_, _, hi, _⟩ => hi⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range G.numLeft)) fib := fun _ _ _ _ hne =>
    Finset.disjoint_left.2 fun i h1 h2 => hne
      ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun a _ => Finset.card_bij
    (fun σ hσ => ⟨a * G.leftAlphabet + σ, (Finset.mem_filter.1 hσ).2.choose⟩)
    (fun σ hσ => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hσ).2.choose_spec, by
      dsimp only
      rw [mul_comm a G.leftAlphabet, Nat.mul_add_div hWF.1,
        Nat.div_eq_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hσ).1), add_zero]⟩)
    (fun σ₁ _ σ₂ _ h => by have := congrArg Fin.val h; dsimp at this; omega)
    (fun i hi => by
      obtain ⟨hiC, hdiv⟩ := Finset.mem_filter.1 hi
      have hσ : i.val % G.leftAlphabet < G.leftAlphabet := Nat.mod_lt _ hWF.1
      have heq : a * G.leftAlphabet + i.val % G.leftAlphabet = i.val := by
        rw [← hdiv, mul_comm]
        exact Nat.div_add_mod _ _
      have hlt' : a * G.leftAlphabet + i.val % G.leftAlphabet <
          (agreementToSetSystem G P).sets.length := heq.symm ▸ i.isLt
      have hfi : (⟨a * G.leftAlphabet + i.val % G.leftAlphabet, hlt'⟩ : Fin _) = i := Fin.ext heq
      exact ⟨i.val % G.leftAlphabet,
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hσ, hlt', hfi.symm ▸ hiC⟩, hfi⟩)

/-- Intermediate soundness lower bound (following the argument of [Moshkovitz2015], Section 4.2,
Claim 4.10, and [DinurSteurer2014], Section 6.2, proof of Corollary 1.5): any cover `C` of
`agreementToSetSystem G P` on a well-formed simple `(dL, D)`-bi-regular game with agreement
soundness `δ` has size at least `(1 - ℓ² δ) * ((ℓ + 1) / D) * G.numLeft`. -/
theorem agreementToSetSystem_card_cover_ge {G : ProjGameInstance} {P : HypergraphPartitionSystem}
    {dL D ℓ : ℕ} {δ : ℝ} (hWF : G.WellFormed) (hBi : G.IsBiRegular dL D) (hSimp : G.IsSimple)
    (hD_pos : 0 < D) (hdL_pos : 0 < dL) (hP_num : P.numPartitions = G.rightAlphabet)
    (hSep : P.Separates ℓ) (hAgr : G.AgreementSoundness δ)
    {C : Finset (Fin (agreementToSetSystem G P).sets.length)}
    (hC : (agreementToSetSystem G P).IsCover C) :
    (1 - (ℓ : ℝ) ^ 2 * δ) * (((ℓ + 1 : ℕ) : ℝ) / (D : ℝ)) * (G.numLeft : ℝ) ≤ (C.card : ℝ) := by
  classical
  let L : ℕ → Finset ℕ := fun a =>
    if (coverLabelsAt G P C a).card ≤ ℓ then coverLabelsAt G P C a else ∅
  have hL_valid : ∀ a < G.numLeft, (L a).card ≤ ℓ ∧ ∀ σ ∈ L a, σ < G.leftAlphabet := fun a _ => by
    dsimp only [L]
    split_ifs with h
    · exact ⟨h, fun σ hσ => Finset.mem_range.1 (Finset.mem_filter.1 hσ).1⟩
    · simp
  have hBad := listAgreementSoundness_of_agreementSoundness hWF hAgr L hL_valid
  let Bad := Finset.univ.filter fun b : Fin G.numRight => ¬ G.ListTotallyDisagrees L b.val
  let Good := Finset.univ.filter fun b : Fin G.numRight => G.ListTotallyDisagrees L b.val
  have hGood_card : Good.card + Bad.card = G.numRight := by
    have hdisj : Disjoint Good Bad := Finset.disjoint_left.2 fun b h1 h2 =>
      (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    have hunion : Good ∪ Bad = Finset.univ := by ext b; simp [Good, Bad, em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hdL_C : Good.card * (ℓ + 1) ≤ dL * C.card := by
    have hdc := G.sum_incEdges_eq_sum_leftEdges hWF (fun a => (coverLabelsAt G P C a).card)
    have hL_eq : ∑ a ∈ Finset.range G.numLeft, G.degL a * (coverLabelsAt G P C a).card =
        dL * C.card := by
      rw [Finset.sum_congr rfl fun a ha => by rw [hBi.1 a (Finset.mem_range.1 ha)],
        ← Finset.mul_sum, sum_card_coverLabelsAt hWF C]
    rw [← hL_eq, ← hdc, ← Fin.sum_univ_eq_sum_range]
    calc Good.card * (ℓ + 1) = ∑ _b ∈ Good, (ℓ + 1) := by simp
      _ ≤ ∑ b ∈ Good, ((G.incEdges b.val).map fun e => (coverLabelsAt G P C e.left).card).sum :=
          Finset.sum_le_sum fun b hb => agreementToSetSystem_right_vertex_lower hWF hSimp hP_num
            hSep C hC b.val b.isLt (Finset.mem_filter.1 hb).2
      _ ≤ ∑ b : Fin G.numRight,
            ((G.incEdges b.val).map fun e => (coverLabelsAt G P C e.left).card).sum :=
          Finset.sum_le_sum_of_subset fun _ _ => Finset.mem_univ _
  have hbi_eq : (dL : ℝ) * (G.numLeft : ℝ) = (D : ℝ) * (G.numRight : ℝ) := by
    have h := G.biRegular_card_edges hWF hBi
    exact_mod_cast h.1.trans h.2
  have hGood_R : (1 - (ℓ : ℝ) ^ 2 * δ) * (G.numRight : ℝ) ≤ (Good.card : ℝ) := by
    cast_linarith only [hBad, hGood_card]
  have hdL_C_R : (Good.card : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ≤ (dL : ℝ) * (C.card : ℝ) := by
    exact_mod_cast hdL_C
  have hD_pos_R : (0 : ℝ) < D := by exact_mod_cast hD_pos
  have hdL_pos_R : (0 : ℝ) < dL := by exact_mod_cast hdL_pos
  have hmul : (1 - (ℓ : ℝ) ^ 2 * δ) * (((ℓ + 1 : ℕ) : ℝ) / (D : ℝ)) *
      ((D : ℝ) * (G.numRight : ℝ)) ≤ (dL : ℝ) * (C.card : ℝ) := by
    have hsimp : (1 - (ℓ : ℝ) ^ 2 * δ) * (((ℓ + 1 : ℕ) : ℝ) / (D : ℝ)) *
        ((D : ℝ) * (G.numRight : ℝ)) =
        ((1 - (ℓ : ℝ) ^ 2 * δ) * (G.numRight : ℝ)) * ((ℓ + 1 : ℕ) : ℝ) := by field_simp
    rw [hsimp]
    exact (mul_le_mul_of_nonneg_right hGood_R (by positivity)).trans hdL_C_R
  rw [← hbi_eq] at hmul
  nlinarith

/-- Soundness lower bound on `(agreementToSetCover G P).system.optCoverSize` handling both the
main branch and the singleton fallback branch. -/
theorem agreementToSetCover_optCoverSize_ge {G : ProjGameInstance}
    {P : HypergraphPartitionSystem} {dL D ℓ : ℕ} {δ : ℝ} (hWF : G.WellFormed)
    (hBi : G.IsBiRegular dL D) (hSimp : G.IsSimple) (hD_pos : 0 < D) (hdL_pos : 0 < dL)
    (hP_num : P.numPartitions = G.rightAlphabet) (hSep : P.Separates ℓ)
    (hAgr : G.AgreementSoundness δ) :
    min ((1 - (ℓ : ℝ) ^ 2 * δ) * (((ℓ + 1 : ℕ) : ℝ) / (D : ℝ)) * (G.numLeft : ℝ))
      ((G.numRight * P.size : ℕ) : ℝ) ≤
      ((agreementToSetCover G P).system.optCoverSize : ℝ) := by
  rw [agreementToSetCover_eq]
  dsimp only
  split_ifs with h
  · obtain ⟨C, hC, hcard⟩ := Cslib.Complexity.SetSystem.exists_isCover_optCoverSize
      ((Cslib.Complexity.SetSystem.coverableBool_eq_true_iff _).1 h)
    rw [← hcard]
    exact (min_le_left _ _).trans
      (agreementToSetSystem_card_cover_ge hWF hBi hSimp hD_pos hdL_pos hP_num hSep hAgr hC)
  · rw [agreementToSetSystem_ground, singletonSystem_optCoverSize]
    exact min_le_right _ _

/-- Weighted Set Cover soundness lower bound for `agreementToWeightedSetCover G P`. -/
theorem agreementToWeightedSetCover_optCoverWeight_ge {G : ProjGameInstance}
    {P : HypergraphPartitionSystem} {dL D ℓ : ℕ} {δ : ℝ} (hWF : G.WellFormed)
    (hBi : G.IsBiRegular dL D) (hSimp : G.IsSimple) (hD_pos : 0 < D) (hdL_pos : 0 < dL)
    (hP_num : P.numPartitions = G.rightAlphabet) (hSep : P.Separates ℓ)
    (hAgr : G.AgreementSoundness δ) :
    min ((1 - (ℓ : ℝ) ^ 2 * δ) * (((ℓ + 1 : ℕ) : ℝ) / (D : ℝ)) * (G.numLeft : ℝ))
      ((G.numRight * P.size : ℕ) : ℝ) ≤
      ((agreementToWeightedSetCover G P).system.optCoverWeight : ℝ) := by
  rw [agreementToWeightedSetCover_eq, Cslib.Complexity.optCoverWeight_toWeighted]
  exact agreementToSetCover_optCoverSize_ge hWF hBi hSimp hD_pos hdL_pos hP_num hSep hAgr

/-- Intermediate logarithmic soundness bound for `agreementToSetCover`: when
`(1 - ℓ² δ) (ℓ + 1) / D` dominates `(1 - α) ln N` and `(1 - α) ln N * |A| ≤ N`,
`optCoverSize ≥ (1 - α) ln N * budget`. -/
theorem agreementToSetCover_sound_log {G : ProjGameInstance} {P : HypergraphPartitionSystem}
    {dL D ℓ : ℕ} {δ α : ℝ} (hWF : G.WellFormed) (hBi : G.IsBiRegular dL D) (hSimp : G.IsSimple)
    (hD_pos : 0 < D) (hdL_pos : 0 < dL) (hP_num : P.numPartitions = G.rightAlphabet)
    (hSep : P.Separates ℓ) (hAgr : G.AgreementSoundness δ)
    (hratio : (1 - α) * Real.log ((G.numRight * P.size : ℕ) : ℝ) ≤
      (1 - (ℓ : ℝ) ^ 2 * δ) * (((ℓ + 1 : ℕ) : ℝ) / (D : ℝ)))
    (hdom : (1 - α) * Real.log ((G.numRight * P.size : ℕ) : ℝ) * (G.numLeft : ℝ) ≤
      ((G.numRight * P.size : ℕ) : ℝ)) :
    (1 - α) * Real.log ((agreementToSetCover G P).system.ground.length : ℝ) *
      ((agreementToSetCover G P).budget : ℝ) ≤
      ((agreementToSetCover G P).system.optCoverSize : ℝ) := by
  rw [agreementToSetCover_ground, List.length_range, agreementToSetCover_budget]
  exact (le_min (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)) hdom).trans
    (agreementToSetCover_optCoverSize_ge hWF hBi hSimp hD_pos hdL_pos hP_num hSep hAgr)

/-- `GapSetCoverFn` no-instance membership under `(1 - α) ln N` soundness. -/
theorem agreementToSetCover_mem_no_log {G : ProjGameInstance} {P : HypergraphPartitionSystem}
    {dL D ℓ : ℕ} {δ α : ℝ} (hWF : G.WellFormed) (hBi : G.IsBiRegular dL D) (hSimp : G.IsSimple)
    (hD_pos : 0 < D) (hdL_pos : 0 < dL) (hP_num : P.numPartitions = G.rightAlphabet)
    (hSep : P.Separates ℓ) (hAgr : G.AgreementSoundness δ)
    (hratio : (1 - α) * Real.log ((G.numRight * P.size : ℕ) : ℝ) ≤
      (1 - (ℓ : ℝ) ^ 2 * δ) * (((ℓ + 1 : ℕ) : ℝ) / (D : ℝ)))
    (hdom : (1 - α) * Real.log ((G.numRight * P.size : ℕ) : ℝ) * (G.numLeft : ℝ) ≤
      ((G.numRight * P.size : ℕ) : ℝ))
    (hA_pos : 0 < G.numLeft) (hgt1 : 1 < (1 - α) * Real.log ((G.numRight * P.size : ℕ) : ℝ)) :
    agreementToSetCover G P ∈
      (Cslib.Complexity.GapSetCoverFn fun S => (1 - α) * Real.log (S.ground.length : ℝ)).no := by
  rw [Cslib.Complexity.mem_no_GapSetCoverFn]
  refine ⟨agreementToSetCover_coverable G P,
    agreementToSetCover_sound_log hWF hBi hSimp hD_pos hdL_pos hP_num hSep hAgr hratio hdom, ?_⟩
  rw [agreementToSetCover_ground, List.length_range, agreementToSetCover_budget]
  have hA_R : (0 : ℝ) < G.numLeft := Nat.cast_pos.2 hA_pos
  nlinarith

/-- `GapWeightedSetCoverFn` no-instance membership under `(1 - α) ln N` soundness. -/
theorem agreementToWeightedSetCover_mem_no_log {G : ProjGameInstance}
    {P : HypergraphPartitionSystem} {dL D ℓ : ℕ} {δ α : ℝ} (hWF : G.WellFormed)
    (hBi : G.IsBiRegular dL D) (hSimp : G.IsSimple) (hD_pos : 0 < D) (hdL_pos : 0 < dL)
    (hP_num : P.numPartitions = G.rightAlphabet) (hSep : P.Separates ℓ)
    (hAgr : G.AgreementSoundness δ)
    (hratio : (1 - α) * Real.log ((G.numRight * P.size : ℕ) : ℝ) ≤
      (1 - (ℓ : ℝ) ^ 2 * δ) * (((ℓ + 1 : ℕ) : ℝ) / (D : ℝ)))
    (hdom : (1 - α) * Real.log ((G.numRight * P.size : ℕ) : ℝ) * (G.numLeft : ℝ) ≤
      ((G.numRight * P.size : ℕ) : ℝ))
    (hA_pos : 0 < G.numLeft) (hgt1 : 1 < (1 - α) * Real.log ((G.numRight * P.size : ℕ) : ℝ)) :
    agreementToWeightedSetCover G P ∈
      (Cslib.Complexity.GapWeightedSetCoverFn fun W =>
        (1 - α) * Real.log (W.ground.length : ℝ)).no := by
  rw [Cslib.Complexity.mem_no_GapWeightedSetCoverFn, agreementToWeightedSetCover_eq,
    Cslib.Complexity.coverable_toWeighted_iff, Cslib.Complexity.optCoverWeight_toWeighted]
  have hno := (Cslib.Complexity.mem_no_GapSetCoverFn).1
    (agreementToSetCover_mem_no_log hWF hBi hSimp hD_pos hdL_pos hP_num hSep hAgr hratio hdom
      hA_pos hgt1)
  simpa [Cslib.Complexity.SetSystem.toWeighted] using hno

/-! ### Polynomial-time certificates (`ComputableInPolyTime`) -/

/-- Polynomial-time computability of `ProjGameInstance.incEdges`. -/
@[fun_prop]
theorem computableInPolyTime_incEdges :
    ComputableInPolyTime (fun q : ProjGameInstance × ℕ => q.1.incEdges q.2)
      (encProd encProjGame encUnary) (encList encProjEdge) := by
  rw [show (fun q : ProjGameInstance × ℕ => q.1.incEdges q.2) =
      fun q => q.1.edges.filter fun e => decide (e.right = q.2) from
    funext fun q => ProjGameInstance.incEdges_eq q.1 q.2]
  polytime

/-- Polynomial-time computability of `ProjGameInstance.degR`. -/
@[fun_prop]
theorem computableInPolyTime_degR :
    ComputableInPolyTime (fun q : ProjGameInstance × ℕ => q.1.degR q.2)
      (encProd encProjGame encUnary) encUnary := by
  rw [show (fun q : ProjGameInstance × ℕ => q.1.degR q.2) =
      fun q => (q.1.incEdges q.2).length from
    funext fun q => ProjGameInstance.degR_eq q.1 q.2]
  exact length_list' computableInPolyTime_incEdges

/-- Polynomial-time computability of `boostProjGameByTuples`. -/
@[fun_prop]
theorem computableInPolyTime_boostProjGameByTuples :
    ComputableInPolyTime (fun q : ProjGameInstance × List (List ℕ) =>
      boostProjGameByTuples q.1 q.2)
      (encProd encProjGame encUnaryTable) encProjGame := by
  rw [show (fun q : ProjGameInstance × List (List ℕ) => boostProjGameByTuples q.1 q.2) =
      fun q =>
        ⟨q.1.numLeft, q.1.numRight * q.2.length, q.1.leftAlphabet, q.1.rightAlphabet,
          (List.range q.1.numRight).flatMap fun b =>
            q.2.zipIdx.flatMap fun Tidx =>
              Tidx.1.map fun t =>
                let e := (q.1.incEdges b).getD t defaultProjEdge
                ⟨e.left, b * q.2.length + Tidx.2, e.proj⟩⟩ from
    funext fun q => boostProjGameByTuples_eq q.1 q.2]
  polytime

/-- Polynomial-time computability of `injTuples n D` for every fixed constant `D : ℕ`. -/
theorem computableInPolyTime_injTuples (D : ℕ) :
    ComputableInPolyTime (fun n => injTuples n D) encUnary encUnaryTable := by
  induction D with
  | zero =>
    rw [show (fun n => injTuples n 0) = fun _ => [[]] from funext injTuples_zero]
    exact const [[]]
  | succ D ih =>
    rw [show (fun n => injTuples n (D + 1)) = fun n =>
        (injTuples n D).flatMap fun ts =>
          ((List.range n).filter fun x => decide (x ∉ ts)).map fun x => x :: ts from
      funext fun n => injTuples_succ n D]
    have _ := ih
    polytime

/-- Polynomial-time computability of the unrestricted injective-`D`-tuple booster for every fixed
constant `D : ℕ`. -/
theorem computableInPolyTime_boostProjGameTuples (D : ℕ) :
    ComputableInPolyTime
      (fun G : ProjGameInstance => boostProjGameByTuples G (injTuples (G.degR 0) D))
      encProjGame encProjGame := by
  have _ := computableInPolyTime_injTuples D
  polytime

private theorem computableInPolyTime_ofDigits_unary :
    ComputableInPolyTime (fun q : ℕ × List ℕ => Nat.ofDigits q.1 q.2)
      (encProd encUnary (encList encUnary)) encNat := by
  let encIn := encProd encUnary (encList encUnary)
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 + p.1.1 * p.1.2)
      (encProd (encProd encUnary encNat) encUnary) encNat :=
    binary_add' (unary_to_binary.comp (by fun_prop))
      (binary_mul' (unary_to_binary.comp (by fun_prop)) (by fun_prop))
  have hfold := foldlWith_of_bounded_growth (encIn := encIn) (encA := encUnary) (encB := encNat)
    (encL := encList encUnary) (encP := encUnary)
    (par := Prod.fst) (list := fun q => q.2.reverse) (init := fun _ => 0)
    (step := fun B acc d => d + B * acc)
    (by fun_prop) (by polytime) (const 0) hstep
    (growth := fun q => 2 * (encIn q).length + 2)
    (by growth_poly)
    (fun q acc d hd => by
      have hB : q.1.size ≤ (encIn q).length := by
        have h1 : q.1 ≤ (encIn q).length := by
          have : (encUnary q.1).length ≤ (encIn q).length := by enc_len [encIn]
          simpa only [encUnary_apply, List.length_replicate] using this
        exact (Nat.size_le_self q.1).trans h1
      have hd_sz : d.size ≤ (encIn q).length := by
        have h1 : d ≤ (encList encUnary q.2).length :=
          (by simp only [encUnary_apply, List.length_replicate] : d = (encUnary d).length).trans_le
            ((List.le_sum_of_mem (List.mem_map_of_mem (List.mem_reverse.1 hd))).trans
              (sum_length_le_length_encList (enc := encUnary) q.2))
        have h2 : (encList encUnary q.2).length ≤ (encIn q).length := by enc_len [encIn]
        exact (Nat.size_le_self d).trans (h1.trans h2)
      rw [length_encNat_eq_size, length_encNat_eq_size]
      have h1 := Nat.size_add_le_max d (q.1 * acc)
      have h2 := Nat.size_mul_le q.1 acc
      omega)
  simpa only [List.foldl_reverse, Nat.ofDigits_eq_foldr, Nat.cast_id] using hfold

/-- Polynomial-time computability of `affineLinePoint`. -/
@[fun_prop]
theorem computableInPolyTime_affineLinePoint :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => affineLinePoint q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary)
      encNat := by
  let encIn := encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary
  have hp_u : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) encIn encUnary := by fun_prop
  have hm_u : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) encIn encUnary := by fun_prop
  have hdx_nat : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => Cslib.Radix.baseDigits q.1.1.1.1 q.1.1.1.2 q.1.1.2)
      encIn (encList encNat) :=
    baseDigits' (unary_to_binary.comp hp_u) hm_u (unary_to_binary.comp (by fun_prop))
  have hdv_nat : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => Cslib.Radix.baseDigits q.1.1.1.1 q.1.1.1.2 q.1.2)
      encIn (encList encNat) :=
    baseDigits' (unary_to_binary.comp hp_u) hm_u (unary_to_binary.comp (by fun_prop))
  have hbd_u : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.1 + p.1.1.1.2 + p.1.1.2)
      (encProd encIn encNat) encUnary := by polytime
  have hdx := mapWith (binary_min_unary' hbd_u (snd encIn encNat)) id' hdx_nat
  have hdv := mapWith (binary_min_unary' hbd_u (snd encIn encNat)) id' hdv_nat
  have hzip := (zip (encA := encUnary) (encB := encUnary)).comp (hdx.prod hdv)
  have hdigits : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (((Cslib.Radix.baseDigits q.1.1.1.1 q.1.1.1.2 q.1.1.2).map fun d =>
          min (q.1.1.1.1 + q.1.1.2 + q.1.2) d).zip
        ((Cslib.Radix.baseDigits q.1.1.1.1 q.1.1.1.2 q.1.2).map fun d =>
          min (q.1.1.1.1 + q.1.1.2 + q.1.2) d)).map fun r =>
            (r.1 + q.2 * r.2) % q.1.1.1.1) encIn (encList encUnary) := by
    have _ := hzip
    polytime
  have hres := computableInPolyTime_ofDigits_unary.comp (hp_u.prod hdigits)
  rw [show (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        affineLinePoint q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) = fun q =>
      Nat.ofDigits q.1.1.1.1
        ((((Cslib.Radix.baseDigits q.1.1.1.1 q.1.1.1.2 q.1.1.2).map fun d =>
          min (q.1.1.1.1 + q.1.1.2 + q.1.2) d).zip
        ((Cslib.Radix.baseDigits q.1.1.1.1 q.1.1.1.2 q.1.2).map fun d =>
          min (q.1.1.1.1 + q.1.1.2 + q.1.2) d)).map fun r =>
            (r.1 + q.2 * r.2) % q.1.1.1.1) from funext fun q => by
    rw [affineLinePoint_eq]
    have hbd (a : ℕ) (ha : a ≤ q.1.1.1.1 + q.1.1.2 + q.1.2) :
        (Cslib.Radix.baseDigits q.1.1.1.1 q.1.1.1.2 a).map
          (fun d => min (q.1.1.1.1 + q.1.1.2 + q.1.2) d) =
          Cslib.Radix.baseDigits q.1.1.1.1 q.1.1.1.2 a := by
      refine (List.map_congr_left fun d hd => Nat.min_eq_right ?_).trans (List.map_id _)
      rcases Nat.eq_zero_or_pos q.1.1.1.1 with h0 | hpos
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hd
        have hk' : k < q.1.1.1.2 := by simpa using hk
        rw [← List.getD_eq_getElem _ 0 hk, Cslib.Radix.getD_baseDigits hk', h0, Nat.mod_zero]
        have ha' : a ≤ 0 + q.1.1.2 + q.1.2 := by omega
        exact (Nat.div_le_self _ _).trans ha'
      · exact (Cslib.Radix.mem_baseDigits_lt hpos _ _ d hd).le.trans (by omega)
    rw [hbd q.1.1.2 (by omega), hbd q.1.2 (by omega)]]
  exact hres

/-- Polynomial-time computability of `affineLineTuplesCapped`. -/
@[fun_prop]
theorem computableInPolyTime_affineLineTuplesCapped :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => affineLineTuplesCapped q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encUnary) encUnaryTable := by
  let encIn := encProd (encProd encUnary encUnary) encUnary
  let encR := encProd (encProd (encProd encIn encUnary) encUnary) encUnary
  have hn : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => min q.2 (q.1.1 ^ q.1.2)) encIn encUnary :=
    binary_min_unary' (by fun_prop) (binary_pow' (unary_to_binary.comp (by fun_prop)) (by fun_prop))
  have hpt_arg : ComputableInPolyTime
      (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        ((((r.1.1.1.1.1, r.1.1.1.1.2), r.1.1.2), r.1.2 + 1), r.2))
      encR
      (encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary) := by
    polytime
  have hpt : ComputableInPolyTime
      (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        min r.1.1.1.2 (affineLinePoint r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.2 (r.1.2 + 1) r.2))
      encR encUnary :=
    binary_min_unary' (by fun_prop) (by
      simpa only [Function.comp_def] using computableInPolyTime_affineLinePoint.comp hpt_arg)
  have hline := mapWith hpt id' (range.comp (by fun_prop :
    ComputableInPolyTime (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1)
      (encProd (encProd encIn encUnary) encUnary) encUnary))
  have hv := mapWith hline id' (range.comp (by
    have _ := hn.comp (fst encIn encUnary); polytime :
    ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ => min r.1.2 (r.1.1.1 ^ r.1.1.2) - 1)
      (encProd encIn encUnary) encUnary))
  have hall := flatMapWith hv id' (range.comp hn)
  rw [show (fun q : (ℕ × ℕ) × ℕ => affineLineTuplesCapped q.1.1 q.1.2 q.2) = fun q =>
      (List.range (min q.2 (q.1.1 ^ q.1.2))).flatMap fun x =>
        (List.range (min q.2 (q.1.1 ^ q.1.2) - 1)).map fun v =>
          (List.range q.1.1).map fun t => min q.2 (affineLinePoint q.1.1 q.1.2 x (v + 1) t) from
    funext fun q => affineLineTuplesCapped_eq q.1.1 q.1.2 q.2]
  exact hall

/-- Fuel-capped Set System composing `G` with `explicitPartitionSystem p`. -/
def agreementToSetSystemCapped (G : ProjGameInstance) (p : PartitionParams) (M : ℕ) :
    Cslib.Complexity.SetSystem :=
  let r := stage1Bound p.numPartitions p.target
  let primes := stage1Primes p.numPartitions p.target
  let A₁ := antiUniversalTableCapped r p.numParts p.bucketCap M
  let u := min M (explicitSize p)
  ⟨List.range (G.numRight * u),
    (List.range G.numLeft).flatMap fun a =>
      (List.range G.leftAlphabet).map fun σ =>
        (List.range G.numRight).flatMap fun b =>
          ((G.incEdges b).zipIdx.filter fun ej => decide (ej.1.left = a)).flatMap fun ej =>
            ((List.range u).filter fun x =>
              decide (explicitPartEval p primes A₁ x (ej.1.proj.getD σ 0) = ej.2)).map fun x =>
                b * u + x⟩

/-- Defining equation for `agreementToSetSystemCapped`. -/
theorem agreementToSetSystemCapped_eq_def (G : ProjGameInstance) (p : PartitionParams) (M : ℕ) :
    agreementToSetSystemCapped G p M =
      let r := stage1Bound p.numPartitions p.target
      let primes := stage1Primes p.numPartitions p.target
      let A₁ := antiUniversalTableCapped r p.numParts p.bucketCap M
      let u := min M (explicitSize p)
      ⟨List.range (G.numRight * u),
        (List.range G.numLeft).flatMap fun a =>
          (List.range G.leftAlphabet).map fun σ =>
            (List.range G.numRight).flatMap fun b =>
              ((G.incEdges b).zipIdx.filter fun ej => decide (ej.1.left = a)).flatMap fun ej =>
                ((List.range u).filter fun x =>
                  decide (explicitPartEval p primes A₁ x (ej.1.proj.getD σ 0) = ej.2)).map fun x =>
                    b * u + x⟩ := by
  rfl

/-- Fuel-capped unweighted Set Cover reduction from `(G, p, M)`. -/
def agreementToSetCoverCapped (G : ProjGameInstance) (p : PartitionParams) (M : ℕ) :
    Cslib.Complexity.SetCoverInstance :=
  let S := agreementToSetSystemCapped G p M
  if S.coverableBool then ⟨S, G.numLeft⟩ else ⟨⟨S.ground, S.ground.map ([·])⟩, G.numLeft⟩

/-- Defining equation for `agreementToSetCoverCapped`. -/
theorem agreementToSetCoverCapped_eq_def (G : ProjGameInstance) (p : PartitionParams) (M : ℕ) :
    agreementToSetCoverCapped G p M =
      let S := agreementToSetSystemCapped G p M
      if S.coverableBool then ⟨S, G.numLeft⟩ else ⟨⟨S.ground, S.ground.map ([·])⟩, G.numLeft⟩ := by
  rfl

/-- Fuel-capped weighted Set Cover reduction from `(G, p, M)`. -/
def agreementToWeightedSetCoverCapped (G : ProjGameInstance) (p : PartitionParams) (M : ℕ) :
    Cslib.Complexity.WeightedSetCoverInstance :=
  ⟨(agreementToSetCoverCapped G p M).system.toWeighted, G.numLeft⟩

/-- Defining equation for `agreementToWeightedSetCoverCapped`. -/
@[scoped grind =]
theorem agreementToWeightedSetCoverCapped_eq_def (G : ProjGameInstance) (p : PartitionParams)
    (M : ℕ) :
    agreementToWeightedSetCoverCapped G p M =
      ⟨(agreementToSetCoverCapped G p M).system.toWeighted, G.numLeft⟩ := by rfl

/-- When `M` dominates the Stage 3 tuple count, table size, and `explicitSize p`,
`agreementToSetCoverCapped G p M` equals `agreementToSetCover G (explicitPartitionSystem p hD)`. -/
theorem agreementToSetCoverCapped_eq (G : ProjGameInstance) {p : PartitionParams}
    (hD : 2 ≤ p.numParts) {M : ℕ}
    (hW : (stage1Bound p.numPartitions p.target * p.numParts) ^
      min (stage1Bound p.numPartitions p.target) p.bucketCap ≤ M)
    (hu₁ : stage3Size (stage1Bound p.numPartitions p.target) p.numParts p.bucketCap ≤ M)
    (hu : explicitSize p ≤ M) :
    agreementToSetCoverCapped G p M = agreementToSetCover G (explicitPartitionSystem p hD) := by
  have hS : agreementToSetSystemCapped G p M =
      agreementToSetSystem G (explicitPartitionSystem p hD) := by
    rw [agreementToSetSystemCapped_eq_def, agreementToSetSystem_eq]
    dsimp only
    rw [antiUniversalTableCapped_eq hW hu₁, Nat.min_eq_right hu, explicitPartitionSystem_size]
    congr 1
    refine List.flatMap_congr fun a _ => List.map_congr_left fun σ _ => ?_
    rw [agreementSetOf_eq, explicitPartitionSystem_size]
    refine List.flatMap_congr fun b _ => List.flatMap_congr fun ej _ => ?_
    congr 1
    refine List.filter_congr fun x _ => by rw [explicitPartitionSystem_part]
  rw [agreementToSetCoverCapped_eq_def, agreementToSetCover_eq]
  dsimp only
  rw [hS]

/-- Matching equality theorem for `agreementToWeightedSetCoverCapped`. -/
theorem agreementToWeightedSetCoverCapped_eq (G : ProjGameInstance) {p : PartitionParams}
    (hD : 2 ≤ p.numParts) {M : ℕ}
    (hW : (stage1Bound p.numPartitions p.target * p.numParts) ^
      min (stage1Bound p.numPartitions p.target) p.bucketCap ≤ M)
    (hu₁ : stage3Size (stage1Bound p.numPartitions p.target) p.numParts p.bucketCap ≤ M)
    (hu : explicitSize p ≤ M) :
    agreementToWeightedSetCoverCapped G p M =
      agreementToWeightedSetCover G (explicitPartitionSystem p hD) := by
  rw [agreementToWeightedSetCoverCapped_eq_def, agreementToWeightedSetCover_eq,
    agreementToSetCoverCapped_eq G hD hW hu₁ hu]

/-- Framed encoding of the agreement-reduction input triple `((G, p), M)`: left-nested `encProd`
storing the framed projection game `G` (`encProjGame`), the framed hypergraph-partition parameters
`p` (`encPartitionParams`), and the unary fuel cap `M` (`encUnary`). -/
abbrev encAgreementInput : ((ProjGameInstance × PartitionParams) × ℕ) ↪ List Bool :=
  encProd (encProd encProjGame encPartitionParams) encUnary

private theorem computableInPolyTime_agreementSetOfCapped :
    let encPre := encProd (encProd (encProd encPartitionParams (encList encUnary))
      encUnaryTable) encUnary
    ComputableInPolyTime
      (fun q : ((ProjGameInstance × (((PartitionParams × List ℕ) × List (List ℕ)) × ℕ)) × ℕ) × ℕ =>
        (List.range q.1.1.1.numRight).flatMap fun b =>
          ((q.1.1.1.incEdges b).zipIdx.filter fun ej => decide (ej.1.left = q.1.2)).flatMap
            fun ej =>
              ((List.range q.1.1.2.2).filter fun x =>
                decide (explicitPartEval q.1.1.2.1.1.1 q.1.1.2.1.1.2 q.1.1.2.1.2
                  x (ej.1.proj.getD q.2 0) = ej.2)).map fun x => b * q.1.1.2.2 + x)
      (encProd (encProd (encProd encProjGame encPre) encUnary) encUnary) (encList encNat) := by
  let encPre := encProd (encProd (encProd encPartitionParams (encList encUnary))
    encUnaryTable) encUnary
  let encQ := encProd (encProd (encProd encProjGame encPre) encUnary) encUnary
  let encB := encProd encQ encUnary
  let encEJ := encProd encB (encProd encProjEdge encUnary)
  have heval_arg : ComputableInPolyTime
      (fun t => (t.1.1.1.1.1.2.1, (t.2, t.1.2.1.proj.getD t.1.1.1.2 0)))
      (encProd encEJ encUnary)
      (encProd (encProd (encProd encPartitionParams (encList encUnary))
        (encList (encList encUnary))) (encProd encNat encNat)) := by
    have hpre : ComputableInPolyTime (fun t => t.1.1.1.1.1.2.1) (encProd encEJ encUnary)
        (encProd (encProd encPartitionParams (encList encUnary)) (encList (encList encUnary))) := by
      fun_prop
    have hproj : ComputableInPolyTime (fun t => t.1.2.1.proj.getD t.1.1.1.2 0)
        (encProd encEJ encUnary) encNat :=
      listGetDWithInput (by fun_prop) (by fun_prop) 0
    exact hpre.prod ((unary_to_binary.comp (snd encEJ encUnary)).prod hproj)
  have htest : ComputableInPolyTime
      (fun t => decide (explicitPartEval t.1.1.1.1.1.2.1.1.1 t.1.1.1.1.1.2.1.1.2
        t.1.1.1.1.1.2.1.2 t.2 (t.1.2.1.proj.getD t.1.1.1.2 0) = t.1.2.2))
      (encProd encEJ encUnary) encBool := by
    have _ := computableInPolyTime_explicitPartEval.comp heval_arg
    polytime
  have hfilt := filterWith htest id' (range.comp (by fun_prop :
    ComputableInPolyTime (fun s => s.1.1.1.1.2.2) encEJ encUnary))
  have hmap := mapWith (by polytime : ComputableInPolyTime
      (fun t => t.1.1.2 * t.1.1.1.1.1.2.2 + t.2) (encProd encEJ encUnary) encNat) id' hfilt
  have hinc_filt : ComputableInPolyTime
      (fun s => (s.1.1.1.1.incEdges s.2).zipIdx.filter fun ej => decide (ej.1.left = s.1.1.2))
      encB (encList (encProd encProjEdge encUnary)) := by polytime
  exact flatMapWith (flatMapWith hmap id' hinc_filt) id' (range.comp (by fun_prop :
    ComputableInPolyTime (fun q => q.1.1.1.numRight) encQ encUnary))

/-- Polynomial-time computability of `agreementToSetSystemCapped`. -/
@[fun_prop]
theorem computableInPolyTime_agreementToSetSystemCapped :
    ComputableInPolyTime
      (fun q : (ProjGameInstance × PartitionParams) × ℕ =>
        agreementToSetSystemCapped q.1.1 q.1.2 q.2)
      encAgreementInput
      Cslib.Complexity.encSetSystem := by
  let encIn := encAgreementInput
  let encPre := encProd (encProd (encProd encPartitionParams (encList encUnary))
    encUnaryTable) encUnary
  have hp_proj : ComputableInPolyTime (fun q : (ProjGameInstance × PartitionParams) × ℕ => q.1.2)
      encIn encPartitionParams := (snd encProjGame encPartitionParams).comp (fst _ _)
  have hu := binary_min_unary' (snd _ _) (computableInPolyTime_explicitSize.comp hp_proj)
  have hA1 : ComputableInPolyTime (fun q : (ProjGameInstance × PartitionParams) × ℕ =>
      antiUniversalTableCapped (stage1Bound q.1.2.numPartitions q.1.2.target)
        q.1.2.numParts q.1.2.bucketCap q.2) encIn (encList (encList encUnary)) := by
    simpa only [Function.comp_def] using computableInPolyTime_antiUniversalTableCapped.comp
      ((((computableInPolyTime_stage1Bound.comp hp_proj).prod
        (encPartitionParams_numParts_polyTime hp_proj)).prod
        (encPartitionParams_bucketCap_polyTime hp_proj)).prod (snd _ _))
  have hpre : ComputableInPolyTime (fun q : (ProjGameInstance × PartitionParams) × ℕ =>
      (q.1.1, (((q.1.2, stage1Primes q.1.2.numPartitions q.1.2.target),
        antiUniversalTableCapped (stage1Bound q.1.2.numPartitions q.1.2.target)
          q.1.2.numParts q.1.2.bucketCap q.2), min q.2 (explicitSize q.1.2))))
      encIn (encProd encProjGame encPre) :=
    ((fst encProjGame encPartitionParams).comp (fst _ _)).prod
      ((((hp_proj.prod (computableInPolyTime_stage1Primes.comp hp_proj)).prod hA1).prod hu))
  have hground : ComputableInPolyTime (fun q : (ProjGameInstance × PartitionParams) × ℕ =>
      List.range (q.1.1.numRight * min q.2 (explicitSize q.1.2))) encIn (encList encNat) := by
    have hmul : ComputableInPolyTime (fun q : (ProjGameInstance × PartitionParams) × ℕ =>
        q.1.1.numRight * min q.2 (explicitSize q.1.2)) encIn encUnary := by
      have _ := hu
      polytime
    simpa only [Function.comp_def, List.map_id'] using
      mapWith (unary_to_binary.comp (snd encIn encUnary)) id' (range.comp hmul)
  have hsets := flatMapWith (mapWith computableInPolyTime_agreementSetOfCapped id'
    (range.comp (encProjGame_leftAlphabet_polyTime
      ((fst encProjGame encPre).comp (fst (encProd encProjGame encPre) encUnary)))))
    hpre (range.comp (encProjGame_numLeft_polyTime
      ((fst encProjGame encPartitionParams).comp (fst _ _))))
  rw [show (fun q : (ProjGameInstance × PartitionParams) × ℕ =>
        agreementToSetSystemCapped q.1.1 q.1.2 q.2) = _ from
    funext fun q => agreementToSetSystemCapped_eq_def q.1.1 q.1.2 q.2]
  exact Cslib.Complexity.encSetSystem_mk_polyTime hground hsets

/-- Polynomial-time computability of `agreementToSetCoverCapped`. -/
@[fun_prop]
theorem computableInPolyTime_agreementToSetCoverCapped :
    ComputableInPolyTime
      (fun q : (ProjGameInstance × PartitionParams) × ℕ =>
        agreementToSetCoverCapped q.1.1 q.1.2 q.2)
      encAgreementInput Cslib.Complexity.encSetCover := by
  let encIn := encAgreementInput
  have hS := computableInPolyTime_agreementToSetSystemCapped
  have hbud : ComputableInPolyTime (fun q : (ProjGameInstance × PartitionParams) × ℕ =>
      q.1.1.numLeft) encIn encNat :=
    unary_to_binary.comp (encProjGame_numLeft_polyTime
      ((fst encProjGame encPartitionParams).comp (fst _ _)))
  have hfb : ComputableInPolyTime (fun q : (ProjGameInstance × PartitionParams) × ℕ =>
      Cslib.Complexity.SetSystem.mk (agreementToSetSystemCapped q.1.1 q.1.2 q.2).ground
        ((agreementToSetSystemCapped q.1.1 q.1.2 q.2).ground.map ([·])))
      encIn Cslib.Complexity.encSetSystem := by
    have _ := hS
    polytime
  rw [show (fun q : (ProjGameInstance × PartitionParams) × ℕ =>
        agreementToSetCoverCapped q.1.1 q.1.2 q.2) = fun q =>
      if (agreementToSetSystemCapped q.1.1 q.1.2 q.2).coverableBool then
        ⟨agreementToSetSystemCapped q.1.1 q.1.2 q.2, q.1.1.numLeft⟩
      else ⟨⟨(agreementToSetSystemCapped q.1.1 q.1.2 q.2).ground,
        (agreementToSetSystemCapped q.1.1 q.1.2 q.2).ground.map ([·])⟩, q.1.1.numLeft⟩ from
    funext fun q => agreementToSetCoverCapped_eq_def q.1.1 q.1.2 q.2]
  exact ite' (Cslib.Complexity.SetSystem.computableInPolyTime_coverableBool.comp hS)
    (Cslib.Complexity.encSetCover_mk_polyTime hS hbud)
    (Cslib.Complexity.encSetCover_mk_polyTime hfb hbud)

/-- Polynomial-time computability of `agreementToWeightedSetCoverCapped`. -/
@[fun_prop]
theorem computableInPolyTime_agreementToWeightedSetCoverCapped :
    ComputableInPolyTime
      (fun q : (ProjGameInstance × PartitionParams) × ℕ =>
        agreementToWeightedSetCoverCapped q.1.1 q.1.2 q.2)
      encAgreementInput
      Cslib.Complexity.encWeightedSetCover := by
  rw [show (fun q : (ProjGameInstance × PartitionParams) × ℕ =>
        agreementToWeightedSetCoverCapped q.1.1 q.1.2 q.2) = fun q =>
      ⟨(agreementToSetCoverCapped q.1.1 q.1.2 q.2).system.toWeighted, q.1.1.numLeft⟩ from
    funext fun q => agreementToWeightedSetCoverCapped_eq_def q.1.1 q.1.2 q.2]
  polytime

end Cslib.PCP

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib.PCP

-- Boundary check showing `G.IsSimple` is necessary for `agreementToSetSystem_card_cover_ge`:
-- two parallel edges between left `0` and right `0` both projecting `0 ↦ 0` form a well-formed
-- `(2, 2)`-bi-regular game with vacuous `AgreementSoundness 0`, yet 1 set covers a 2-separating
-- partition system, violating the simple-game lower bound `(1 - 2²·0) * ((2 + 1) / 2) * 1 = 3/2`.
private example :
    let G : ProjGameInstance := ⟨1, 1, 1, 2, [⟨0, 0, [0]⟩, ⟨0, 0, [0]⟩]⟩
    let P : HypergraphPartitionSystem :=
      ⟨4, 2, 2, fun x i => if i = 0 then x / 2 else x % 2, fun x hx i _ => by split_ifs <;> omega⟩
    let C : Finset (Fin (agreementToSetSystem G P).sets.length) := {⟨0, by decide⟩}
    G.WellFormed ∧ G.IsBiRegular 2 2 ∧ ¬ G.IsSimple ∧ G.AgreementSoundness 0 ∧
      P.Separates 2 ∧ (agreementToSetSystem G P).IsCover C ∧
      ¬ ((1 - (2 : ℝ) ^ 2 * 0) * (((2 + 1 : ℕ) : ℝ) / (2 : ℝ)) * (G.numLeft : ℝ) ≤
        (C.card : ℝ)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> refine ⟨by decide, by decide, fun σ hσ => ?_⟩ <;>
      obtain rfl : σ = 0 := by simpa using hσ
    · decide
    · decide
  · refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain rfl : a = 0 := by simpa using ha
      rw [ProjGameInstance.degL_eq, ProjGameInstance.leftEdges_eq]
      decide
    · obtain rfl : b = 0 := by simpa using hb
      rw [ProjGameInstance.degR_eq, ProjGameInstance.incEdges_eq]
      decide
  · intro hS
    have hnd := hS.nodup_map_left_incEdges 0
    rw [ProjGameInstance.incEdges_eq] at hnd
    exact absurd hnd (by decide)
  · intro φA _
    simp [ProjGameInstance.TotallyDisagrees, ProjGameInstance.incEdges_eq]
  · intro I f hI _
    let b0 := if f 0 = 0 then 1 else 0
    let b1 := if f 1 = 0 then 1 else 0
    refine ⟨2 * b0 + b1, by dsimp only [b0, b1]; split_ifs <;> omega, fun i hiI => ?_⟩
    have hi : i = 0 ∨ i = 1 := by
      have := hI i hiI
      dsimp only at this
      omega
    rcases hi with rfl | rfl <;>
      (dsimp only [b0, b1]; simp only [↓reduceIte, Nat.one_ne_zero]; split_ifs <;> omega)
  · intro u hu
    let G' : ProjGameInstance := ⟨1, 1, 1, 2, [⟨0, 0, [0]⟩, ⟨0, 0, [0]⟩]⟩
    let P' : HypergraphPartitionSystem :=
      ⟨4, 2, 2, fun x i => if i = 0 then x / 2 else x % 2, fun x hx i _ => by split_ifs <;> omega⟩
    refine ⟨⟨0, by decide⟩, Finset.mem_singleton_self _, ?_⟩
    have h0 := agreementToSetSystem_sets_getElem G' P' (a := 0) (σ := 0) (by decide) (by decide)
    change u ∈ (agreementToSetSystem G' P').sets[0 * 1 + 0]'_
    rw [h0]
    have hu4 : u < 4 := by simpa [agreementToSetSystem_ground] using hu
    rw [show u = 0 * 4 + u by omega, mem_agreementSetOf_iff (by decide) hu4]
    have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
    refine ⟨u / 2, ?_, ?_, ?_⟩ <;>
      (rcases this with rfl | rfl | rfl | rfl <;> simp [G', P', ProjGameInstance.incEdges_eq])
  · simp
    norm_num

-- Positive non-vacuity check (soundness): on a concrete simple `(1, 2)`-bi-regular game with
-- `AgreementSoundness 0` and a `2`-separating partition system,
-- `agreementToSetCover_optCoverSize_ge` yields `3 ≤ optCoverSize` strictly above `budget = 2`.
private example :
    let P : HypergraphPartitionSystem :=
      ⟨4, 2, 2, fun x i => if i = 0 then x / 2 else x % 2, fun x hx i _ => by split_ifs <;> omega⟩
    let G : ProjGameInstance := ⟨2, 1, 1, 2, [⟨0, 0, [0]⟩, ⟨1, 0, [1]⟩]⟩
    (3 : ℝ) ≤ ((agreementToSetCover G P).system.optCoverSize : ℝ) ∧
      (agreementToSetCover G P).budget = 2 := by
  dsimp only
  refine ⟨?_, agreementToSetCover_budget _ _⟩
  have hWF : (ProjGameInstance.mk 2 1 1 2 [⟨0, 0, [0]⟩, ⟨1, 0, [1]⟩]).WellFormed :=
    ⟨by decide, by decide, fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        exact ⟨by decide, by decide, fun σ hσ => by
          obtain rfl : σ = 0 := by simpa using hσ
          decide⟩⟩
  have hBi : (ProjGameInstance.mk 2 1 1 2 [⟨0, 0, [0]⟩, ⟨1, 0, [1]⟩]).IsBiRegular 1 2 :=
    ⟨fun a ha => by
        have ha' : a < 2 := ha
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
          (rw [ProjGameInstance.degL_eq, ProjGameInstance.leftEdges_eq]; decide),
      fun b hb => by
        obtain rfl : b = 0 := by simpa using hb
        rw [ProjGameInstance.degR_eq, ProjGameInstance.incEdges_eq]
        decide⟩
  have hSep : (HypergraphPartitionSystem.mk 4 2 2 (fun x i => if i = 0 then x / 2 else x % 2)
      (fun x hx i _ => by split_ifs <;> omega)).Separates 2 := fun I f hI _ => by
    refine ⟨2 * (if f 0 = 0 then 1 else 0) + (if f 1 = 0 then 1 else 0),
      by dsimp only; split_ifs <;> omega, fun i hiI => ?_⟩
    rcases (by have := hI i hiI; dsimp only at this; omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      (dsimp only; simp only [↓reduceIte, Nat.one_ne_zero]; split_ifs <;> omega)
  have hAgr : (ProjGameInstance.mk 2 1 1 2 [⟨0, 0, [0]⟩, ⟨1, 0, [1]⟩]).AgreementSoundness 0 :=
    fun φA hφ => by
      have hdis : (ProjGameInstance.mk 2 1 1 2
          [⟨0, 0, [0]⟩, ⟨1, 0, [1]⟩]).TotallyDisagrees φA 0 := by
        intro e₁ he₁ e₂ he₂ hne
        have h0 : φA 0 = 0 := Nat.lt_one_iff.1 (hφ 0 (by decide))
        have h1 : φA 1 = 0 := Nat.lt_one_iff.1 (hφ 1 (by decide))
        rw [ProjGameInstance.incEdges_eq] at he₁ he₂
        have heq : (ProjGameInstance.mk 2 1 1 2 [⟨0, 0, [0]⟩, ⟨1, 0, [1]⟩]).edges.filter
            (fun e => decide (e.right = 0)) = [⟨0, 0, [0]⟩, ⟨1, 0, [1]⟩] := rfl
        rw [heq] at he₁ he₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> simp [h0, h1] at hne ⊢
      simp [hdis]
  have hge := agreementToSetCover_optCoverSize_ge hWF hBi (by simp [ProjGameInstance.IsSimple])
    (by decide) (by decide) rfl hSep hAgr
  exact (by norm_num : (3 : ℝ) ≤ min ((1 - (2 : ℝ) ^ 2 * 0) * (((2 + 1 : ℕ) : ℝ) / (2 : ℝ)) *
    (2 : ℝ)) (((1 * 4 : ℕ) : ℝ))).trans hge

-- Positive non-vacuity check (completeness and capped equality): a satisfiable `2`-right-regular
-- game achieves `optCoverSize ≤ 2`, and `agreementToSetCoverCapped` matches `agreementToSetCover`
-- once `M` dominates the explicit partition-system size bounds.
private example :
    let P : HypergraphPartitionSystem :=
      ⟨4, 2, 2, fun x i => if i = 0 then x / 2 else x % 2, fun x hx i _ => by split_ifs <;> omega⟩
    let G : ProjGameInstance := ⟨2, 1, 1, 2, [⟨0, 0, [0]⟩, ⟨1, 0, [0]⟩]⟩
    let p : PartitionParams := ⟨2, 2, 1, 1, 1, 1⟩
    let r := stage1Bound p.numPartitions p.target
    let M := max (max ((r * p.numParts) ^ min r p.bucketCap) (stage3Size r p.numParts p.bucketCap))
      (explicitSize p)
    (agreementToSetCover G P).system.optCoverSize ≤ 2 ∧
      agreementToSetCoverCapped G p M =
        agreementToSetCover G (explicitPartitionSystem p (by decide)) := by
  refine ⟨(agreementToSetCover_complete
      ⟨by decide, by decide, fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;>
          exact ⟨by decide, by decide, fun σ hσ => by
            obtain rfl : σ = 0 := by simpa using hσ
            decide⟩⟩
      (fun b hb => by
        obtain rfl : b = 0 := by simpa using hb
        rw [ProjGameInstance.degR_eq, ProjGameInstance.incEdges_eq]
        decide)
      rfl rfl ⟨fun _ => 0, fun _ => 0, fun _ _ => by simp, fun _ _ => by simp,
        fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> rfl⟩).2,
    agreementToSetCoverCapped_eq _ (by decide)
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _))
      (le_max_right _ _)⟩

end Cslib.PCP
