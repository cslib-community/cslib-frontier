/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.PCP.TwoProverGame

import CslibFrontier.Computability.PCP.ParallelRepetition.CoordinateModel
import CslibFrontier.Computability.PCP.ParallelRepetition.Embedding
import CslibFrontier.Computability.PCP.ParallelRepetition.Factorization
import CslibFrontier.Probability.CorrelatedSampling.Embeddability
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.ProductConditioning
import CslibFrontier.Probability.ProductConditioning.SideInformation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Repetition for Projection Games (Answer-Size Independent)

This module proves an answer-size-independent exponential parallel repetition bound for finite
two-prover one-round projection games, extending `Cslib.PCP.ParallelRepetition`.

## Scope and model restrictions

* **Projection property (`IsProjectionGame G`)**: for every question pair `(x, y)` and every
  answer `a` of the first prover, at most one answer `b` of the second prover is accepted
  (`∀ x y a b₁ b₂, G.accepts x y a b₁ → G.accepts x y a b₂ → b₁ = b₂`). This fixes the projection
  direction from the first prover's answer to the second prover's answer, admits partial
  projections where some `(x, y, a)` have no accepted `b`, and does not require a bijection.
* **Finiteness and nonempty answer types**: all question and answer types `X, Y, A, B` are finite
  and both answer types are nonempty (`[Nonempty A] [Nonempty B]`), ensuring that deterministic
  strategies exist and `G.value ∈ [0, 1]`. Unlike the general bound in
  `CslibFrontier/Computability/PCP/ParallelRepetition.lean`, no `2 ≤ |A| |B|` restriction is
  required (singleton answer alphabets are admitted).
* **Step bound (`proj_exists_winProbOn_insert_le`)**: for any proper subset `C ≠ Finset.univ`,
  some free coordinate `j ∉ C` satisfies
  `Pr[W_{C ∪ {j}}] ≤ Pr[W_C] (v(G) + (27 / √2) √(ln (1 / Pr[W_C]) / (n - #C)))`,
  with no dependence on `|A|` or `|B|`.
* **Exponential bound (`proj_value_pow_le_of_value_le`)**: for every finite projection game `G`
  with nonempty answer types, every `0 ≤ ε` with `G.value ≤ 1 - ε`, and every `n : ℕ`,
  `(G.pow n).value ≤ Real.exp (-(ε ^ 2 * n / 3200))`.

## Derivation and constants

This proof and its explicit constants (`27 / √2` in the coordinate-step bound and `3200` in the
exponential bound) are an original self-contained derivation built on the library's formalization
of Holenstein's coordinate-model and correlated-sampling framework
(`CslibFrontier/Computability/PCP/ParallelRepetition/CoordinateModel.lean`, `Embedding.lean`,
`Factorization.lean`), which follows [Holenstein, Corollary 4.3, Corollary 5.3, Lemma 5.4,
Claim 6.1, Lemma 6.4, and Lemma 6.5][Holenstein2009]:

* In the general proof, the shared variable `S` carries both provers' answers on `C`, costing
  `#C ln (|A| |B|)` in Holenstein's Corollary 4.3 (`sum_dist_filter_sideJoint_le`).
* Here `ProjShared` carries only the second prover's answers `B_C` on `C`. Applying Corollary 4.3
  with trivial side information (`V = Unit`) separately to two one-sided partial reveals—`revealA`
  (revealing all of `Xⁿ`, from which `IsProjectionGame G` uniquely recovers `B_C` on `W_C`) and
  `revealB` (revealing all of `Yⁿ`, from which `hb` directly determines `B_C`)—removes the
  `#C ln (|A| |B|)` term completely.
* Holenstein's Corollary 5.3 (`isEmbeddable_diag_of_dist_le`, with error `7 ε₁ + 2 ε₂`) and
  Pinsker's factor `1 / 2` in natural logarithms give the step constant `27 / √2 ≤ 20`.
* Exact product factorization given `ProjShared` (reusing `Factorization.lean`) feeds Holenstein's
  Lemma 5.4 (`isEmbeddable_map_fst_of_apply_eq_mul`) and strategy extraction
  (`winProbOn_insert_le`).
* Iterating the step bound along a greedy chain of length `M = ⌊n / 2⌋` gives
  `exp(-(ε² n / 3200))`, using `8 · (27 / √2)² = 2916 ≤ 3200` and `M ≥ n / 3` for `n ≥ 2`.

## Main definitions

* `Cslib.PCP.ParallelRepetition.IsProjectionGame`: a two-prover game in which every `(x, y, a)`
  has at most one accepted second-prover answer `b`.

## Main results

* `Cslib.PCP.ParallelRepetition.proj_exists_winProbOn_insert_le`: answer-size-independent
  single-step conditional winning probability bound.
* `Cslib.PCP.ParallelRepetition.proj_value_pow_le_of_value_le`: answer-size-independent
  exponential parallel repetition bound `(G.pow n).value ≤ Real.exp (-(ε ^ 2 * n / 3200))`.

## References

* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*][Holenstein2009]
-/

public section

namespace Cslib.PCP.ParallelRepetition

open Finset
open Cslib.PCP Cslib.PCP.ParallelRepetition
open Cslib.Probability.PMF (pi conditionalSnd sideJoint uniformOfFintype dist_map_le)
open Cslib.Probability.CorrelatedSampling
open scoped ENNReal Cslib.Probability.PMF

/-- A two-prover one-round game `G` is a **projection game** if for every question pair `(x, y)`
and every answer `a` of the first prover, at most one answer `b` of the second prover is
accepted. -/
@[expose] def IsProjectionGame {X Y A B : Type*} (G : TwoProverGame X Y A B) : Prop :=
  ∀ x y a b₁ b₂, G.accepts x y a b₁ → G.accepts x y a b₂ → b₁ = b₂

/-- The `m`-fold parallel repetition of a projection game is a projection game. -/
theorem IsProjectionGame.pow {X Y A B : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y A B} (hG : IsProjectionGame G) (m : ℕ) :
    IsProjectionGame (G.pow m) := by
  intro x y a b₁ b₂ h₁ h₂
  funext i
  exact hG (x i) (y i) (a i) (b₁ i) (b₂ i) (h₁ i) (h₂ i)

section ProjectionEmbedding

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Shared variable `S_j = (X_C, Y_C, halves_{-j}, B_C)` carrying only Bob's answers on `C`. -/
@[ext]
private structure ProjShared (X Y B : Type*) {n : ℕ} (C : Finset (Fin n)) (j : {i // i ∉ C}) where
  questions : C → X × Y
  halves : {i : {i // i ∉ C} // i ≠ j} → X ⊕ Y
  bobAnswers : C → B
  deriving Fintype

/-- Extract `ProjShared` from a sample `ω` using Bob's strategy `hb`. -/
private def projShared {n : ℕ} {C : Finset (Fin n)} (hb : (Fin n → Y) → Fin n → B)
    (j : {i // i ∉ C}) (ω : Sample X Y C) : ProjShared X Y B C j :=
  ⟨fun i => ω.2 i, fun i => reveal (ω.1 i.val) (ω.2 i.val), fun i => hb (Prod.snd ∘ ω.2) i⟩

omit [Fintype X] [Fintype Y] [Fintype B] in
private theorem projShared_update {n : ℕ} {C : Finset (Fin n)} (hb : (Fin n → Y) → Fin n → B)
    (j : {i // i ∉ C}) (d : {i // i ∉ C} → Bool) (b : Bool) (q : Fin n → X × Y) :
    projShared hb j (Function.update d j b, q) = projShared hb j (d, q) := by
  simp only [projShared, ProjShared.mk.injEq, true_and, and_true]
  funext i
  rw [Function.update_of_ne i.property]

/-! ### Generic one-sided partial reveal and zero-side-information conditioning -/

/-- Partial reveal of all questions on `C` together with a per-coordinate observable `R` on free
coordinates. -/
private structure PartialRevealed (X Y R : Type*) {n : ℕ} (C : Finset (Fin n)) where
  questions : C → X × Y
  free : {i // i ∉ C} → R
  deriving Fintype

private def partialRevealed {R : Type*} (rev : Bool → X × Y → R) {n : ℕ} (C : Finset (Fin n))
    (ω : Sample X Y C) : PartialRevealed X Y R C :=
  ⟨fun i => ω.2 i, fun i => rev (ω.1 i) (ω.2 i)⟩

omit [Fintype A] [Fintype B] in
/-- Answer-size-independent `sideJoint` conditioning bound (with `V = Unit`) for any coordinatewise
partial reveal. -/
private theorem sum_dist_condLaw_partialRevealed_le {R : Type*} [Fintype R]
    {G : TwoProverGame X Y A B} {n : ℕ} {C : Finset (Fin n)}
    {ha : (Fin n → X) → Fin n → A} {hb : (Fin n → Y) → Fin n → B}
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support)
    (rev : Bool → X × Y → R) (kern : R → PMF (X × Y))
    (hrev : ((uniformOfFintype Bool).bind fun d => G.questions.map fun q => (rev d q, q)) =
      ((uniformOfFintype Bool).bind fun d => G.questions.map (rev d)).bind fun r =>
        (kern r).map (r, ·)) :
    ∑ j : {i // i ∉ C},
      dist ((condLaw G C ha hb hC).map fun ω => (partialRevealed rev C ω, ω.2 j))
        (((condLaw G C ha hb hC).map (partialRevealed rev C)).bind fun t =>
          (kern (t.free j)).map (t, ·)) ≤
      Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by
  classical
  let μ := (sampleLaw G C).map (partialRevealed rev C)
  let K : ∀ i : {i // i ∉ C}, PartialRevealed X Y R C → PMF (X × Y) := fun i t => kern (t.free i)
  let J : PartialRevealed X Y R C → PMF (({i // i ∉ C} → X × Y) × Unit) :=
    fun t => (pi fun i => K i t).map (·, ())
  let toSide : Sample X Y C → (PartialRevealed X Y R C × Unit) × ({i // i ∉ C} → X × Y) :=
    fun ω => ((partialRevealed rev C ω, ()), fun i => ω.2 i)
  have hside : (sampleLaw G C).map toSide = sideJoint μ J := by
    have hcomp : toSide =
        (fun p : PartialRevealed X Y R C × ({i // i ∉ C} → X × Y) => ((p.1, ()), p.2)) ∘
          fun ω => (partialRevealed rev C ω, fun i : {i // i ∉ C} => ω.2 i) := rfl
    have hpairs :
        (sampleLaw G C).map (fun ω => (partialRevealed rev C ω, fun i : {i // i ∉ C} => ω.2 i)) =
          ((sampleLaw G C).map (partialRevealed rev C)).bind fun t =>
            (pi fun i => kern (t.free i)).map (t, ·) :=
      map_sampleLaw_coordReveal_pairs G C rev kern PartialRevealed.mk
        PartialRevealed.free (fun _ _ => rfl) hrev
    rw [hcomp, ← PMF.map_comp, hpairs, PMF.map_bind, sideJoint]
    simp only [J, K, μ, PMF.map_comp, Function.comp_def]
  let combine : PartialRevealed X Y R C → ({i // i ∉ C} → X × Y) → Fin n → X × Y :=
    fun t u => (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => X × Y).symm (t.questions, u)
  let W : Set ((PartialRevealed X Y R C × Unit) × ({i // i ∉ C} → X × Y)) :=
    {z | combine z.1.1 z.2 ∈ winsOnPairs G C ha hb}
  have hpre : toSide ⁻¹' W = winsOnSample G C ha hb := by
    ext ω
    simp only [Set.mem_preimage, W, toSide, combine, winsOnSample, Set.mem_ofPred_eq]
    have hcomb : (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => X × Y).symm
        (fun i : C => ω.2 i, fun i : {i // i ∉ C} => ω.2 i) = ω.2 :=
      (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => X × Y).symm_apply_apply ω.2
    simp only [partialRevealed, hcomb]
  have hS : ∃ ω ∈ winsOnSample G C ha hb, ω ∈ (sampleLaw G C).support :=
    exists_mem_winsOnSample_support hC
  have hW : ∃ x ∈ W, x ∈ (sideJoint μ J).support := by
    obtain ⟨ω, hωW, hωS⟩ := hS
    exact ⟨toSide ω, (Set.ext_iff.mp hpre ω).mpr hωW,
      hside ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hωS, rfl⟩⟩
  have hprob : ((sideJoint μ J).toOuterMeasure W).toReal = G.winProbOn ha hb C := by
    rw [← hside, PMF.toOuterMeasure_map_apply, hpre, toOuterMeasure_sampleLaw_winsOnSample]
  have hbound := Cslib.Probability.PMF.sum_dist_filter_sideJoint_le μ K J
    (fun t => by simp only [J, PMF.map_comp]; exact PMF.map_id _) W hW
  rw [hprob, Fintype.card_unit, Nat.cast_one,
    show Fintype.card {i // i ∉ C} = #Cᶜ from by simp [← Finset.mem_compl]] at hbound
  have hfilter : (sideJoint μ J).filter W hW = (condLaw G C ha hb hC).map toSide := by
    have hgen : ∀ (P : PMF _) (hP : (sampleLaw G C).map toSide = P)
        (hPW : ∃ x ∈ W, x ∈ P.support), P.filter W hPW = (condLaw G C ha hb hC).map toSide := by
      rintro _ rfl hPW
      rw [Cslib.Probability.PMF.filter_map _ _ _ _ (hpre ▸ hS)]
      simp only [hpre, condLaw]
    exact hgen (sideJoint μ J) hside hW
  refine (Finset.sum_le_sum fun j _ => ?_).trans hbound
  have hL : (condLaw G C ha hb hC).map (fun ω => (partialRevealed rev C ω, ω.2 j)) =
      (((sideJoint μ J).filter W hW).map fun z => (z.1, z.2 j)).map fun ((t, _), u) => (t, u) := by
    rw [hfilter, PMF.map_comp, PMF.map_comp]; rfl
  have hR : (((condLaw G C ha hb hC).map (partialRevealed rev C)).bind fun t =>
        (kern (t.free j)).map (t, ·)) =
      ((((sideJoint μ J).filter W hW).map Prod.fst).bind fun s => (K j s.1).map (s, ·)).map
        fun ((t, _), u) => (t, u) := by
    rw [hfilter, PMF.map_bind, PMF.map_comp, PMF.bind_map, PMF.bind_map]
    simp only [PMF.map_comp, Function.comp_def, toSide, K]
  rw [hL, hR]
  exact dist_map_le _ _ _

omit [Fintype A] in
/-- Conditioning a partial reveal on bit `D_j = b` (probability `1/2`) and projecting onto
`ProjShared` yields a `2 √(#Cᶜ ln(1 / Pr[W_C]) / 2)` bound on `ProjShared` without any
answer-size factor. -/
private theorem sum_dist_projShared_of_partialRevealed {R : Type*} [Finite R]
    {G : TwoProverGame X Y A B} {n : ℕ} {C : Finset (Fin n)}
    {ha : (Fin n → X) → Fin n → A} {hb : (Fin n → Y) → Fin n → B}
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support)
    (rev : Bool → X × Y → R) (kern : R → PMF (X × Y)) (getBit : R → Bool) (b : Bool)
    (hbit : ∀ d q, getBit (rev d q) = d)
    (hrev : ((uniformOfFintype Bool).bind fun d => G.questions.map fun q => (rev d q, q)) =
      ((uniformOfFintype Bool).bind fun d => G.questions.map (rev d)).bind fun r =>
        (kern r).map (r, ·))
    (hkern : ∀ q, kern (rev b q) = pairGiven G (reveal b q))
    (toShared : (j : {i // i ∉ C}) → PartialRevealed X Y R C → ProjShared X Y B C j)
    (hagree : ∀ j ω, ω ∈ winsOnSample G C ha hb →
      toShared j (partialRevealed rev C ω) = projShared hb j ω) :
    ∑ j : {i // i ∉ C},
      dist ((condLaw G C ha hb hC).map fun ω => (ω.2 j, projShared hb j ω))
        (((condLaw G C ha hb hC).map fun ω => (reveal b (ω.2 j), projShared hb j ω)).bind
          fun (r, s) => (pairGiven G r).map (·, s)) ≤
      2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by
  classical
  let _ := Fintype.ofFinite R
  calc ∑ j : {i // i ∉ C},
        dist ((condLaw G C ha hb hC).map fun ω => (ω.2 j, projShared hb j ω))
          (((condLaw G C ha hb hC).map fun ω => (reveal b (ω.2 j), projShared hb j ω)).bind
            fun (r, s) => (pairGiven G r).map (·, s))
      ≤ ∑ j : {i // i ∉ C},
          2 * dist ((condLaw G C ha hb hC).map fun ω => (partialRevealed rev C ω, ω.2 j))
            (((condLaw G C ha hb hC).map (partialRevealed rev C)).bind fun t =>
              (kern (t.free j)).map (t, ·)) := Finset.sum_le_sum fun j _ => ?_
    _ = 2 * ∑ j : {i // i ∉ C},
          dist ((condLaw G C ha hb hC).map fun ω => (partialRevealed rev C ω, ω.2 j))
            (((condLaw G C ha hb hC).map (partialRevealed rev C)).bind fun t =>
              (kern (t.free j)).map (t, ·)) := (Finset.mul_sum ..).symm
    _ ≤ 2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) :=
        mul_le_mul_of_nonneg_left (sum_dist_condLaw_partialRevealed_le hC rev kern hrev) zero_le_two
  set P := condLaw G C ha hb hC
  set κ : PartialRevealed X Y R C → PMF (PartialRevealed X Y R C × (X × Y)) :=
    fun t => (kern (t.free j)).map (t, ·)
  set Eμ : Set (PartialRevealed X Y R C) := {t | getBit (t.free j) = b}
  set ES : Set (Sample X Y C) := {ω | ω.1 j = b}
  have hpre : partialRevealed rev C ⁻¹' Eμ = ES := Set.ext fun ω => by
    simp only [Set.mem_preimage, Eμ, ES, Set.mem_ofPred_eq, partialRevealed, hbit]
  have hhalf : (P.toOuterMeasure ES).toReal = 1 / 2 := toOuterMeasure_condLaw_bit hC j b
  have hES : ∃ ω ∈ ES, ω ∈ P.support :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp (by rw [hhalf]; norm_num)
  have hpre' : (fun ω => (partialRevealed rev C ω, ω.2 j)) ⁻¹' Prod.fst ⁻¹' Eμ = ES := hpre
  have hp : ((P.map fun ω => (partialRevealed rev C ω, ω.2 j)).toOuterMeasure
      (Prod.fst ⁻¹' Eμ)).toReal = 1 / 2 := by
    rw [PMF.toOuterMeasure_map_apply, hpre']; exact hhalf
  have hq : (((P.map (partialRevealed rev C)).bind κ).toOuterMeasure (Prod.fst ⁻¹' Eμ)).toReal =
      1 / 2 := by
    rw [← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.map_fst_bind_pair,
      PMF.toOuterMeasure_map_apply, hpre, hhalf]
  have hpE := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp (by rw [hp]; norm_num)
  have hqE := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp (by rw [hq]; norm_num)
  have hμE : ∃ t ∈ Eμ, t ∈ (P.map (partialRevealed rev C)).support := by
    obtain ⟨ω, hω, hsupp⟩ := hES
    exact ⟨partialRevealed rev C ω, (Set.ext_iff.mp hpre ω).mpr hω,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hsupp, rfl⟩⟩
  have h61 := dist_filter_le_two_mul _ _ _ hp hq hpE hqE
  have hleft : (P.map fun ω => (partialRevealed rev C ω, ω.2 j)).filter (Prod.fst ⁻¹' Eμ) hpE =
      (P.filter ES hES).map fun ω => (partialRevealed rev C ω, ω.2 j) := by
    rw [Cslib.Probability.PMF.filter_map _ _ _ _ (hpre' ▸ hES)]
    simp only [hpre']
  have hright : ((P.map (partialRevealed rev C)).bind κ).filter (Prod.fst ⁻¹' Eμ) hqE =
      ((P.filter ES hES).map (partialRevealed rev C)).bind κ := by
    rw [Cslib.Probability.PMF.filter_bind_pair _ _ _ _ hμE,
      Cslib.Probability.PMF.filter_map _ _ _ _ (hpre ▸ hES)]
    simp only [hpre]; rfl
  let Φ : PartialRevealed X Y R C × (X × Y) → (X × Y) × ProjShared X Y B C j :=
    fun (t, u) => (u, toShared j t)
  have h1 := (dist_map_le _ _ Φ).trans h61
  rw [hleft, hright] at h1
  have hL : ((P.filter ES hES).map fun ω => (partialRevealed rev C ω, ω.2 j)).map Φ =
      P.map fun ω => (ω.2 j, projShared hb j ω) := by
    have hL_supp : ((P.filter ES hES).map fun ω => (partialRevealed rev C ω, ω.2 j)).map Φ =
        (P.filter ES hES).map fun ω => (ω.2 j, projShared hb j ω) := by
      rw [PMF.map_comp]
      refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun ω hω => ?_
      rw [PMF.support_filter] at hω
      have hWω : ω ∈ winsOnSample G C ha hb := (PMF.support_filter _ ▸ hω.2).1
      simp only [Function.comp_apply, Φ, hagree j ω hWω]
    rw [hL_supp]
    exact map_filter_condLaw_bit hC j b (fun ω => (ω.2 j, projShared hb j ω))
      (fun _ _ _ => by simp only [projShared_update]) hES
  have hR : (((P.filter ES hES).map (partialRevealed rev C)).bind κ).map Φ =
      (P.map fun ω => (reveal b (ω.2 j), projShared hb j ω)).bind
        fun (r, s) => (pairGiven G r).map (·, s) := by
    rw [PMF.map_bind, PMF.bind_map]
    simp only [Function.comp_def]
    have hcongr : (P.filter ES hES).bind (fun ω => (κ (partialRevealed rev C ω)).map Φ) =
        (P.filter ES hES).bind fun ω =>
          (pairGiven G (reveal b (ω.2 j))).map (·, projShared hb j ω) := by
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ω hω => ?_
      rw [PMF.support_filter] at hω
      have hWω : ω ∈ winsOnSample G C ha hb := (PMF.support_filter _ ▸ hω.2).1
      simp only [κ, PMF.map_comp, Function.comp_def, Φ, hagree j ω hWω]
      simp only [partialRevealed, show ω.1 j = b from hω.1, hkern]
    rw [hcongr]
    have hmap : (P.filter ES hES).bind (fun ω =>
          (pairGiven G (reveal b (ω.2 j))).map (·, projShared hb j ω)) =
        ((P.filter ES hES).map fun ω => (reveal b (ω.2 j), projShared hb j ω)).bind
          fun (r, s) => (pairGiven G r).map (·, s) := by
      rw [PMF.bind_map]; rfl
    rw [hmap, map_filter_condLaw_bit hC j b _
      (fun _ _ _ => by simp only [projShared_update]) hES]
  rwa [hL, hR] at h1

/-! ### Alice-side and Bob-side one-sided partial reveals -/

/-- One-coordinate Alice-side partial reveal: always reveals `x`, and reveals `y` when
`d = false`. -/
private def revealA (d : Bool) (q : X × Y) : X × Option Y :=
  (q.1, if d then none else some q.2)

/-- One-coordinate Bob-side partial reveal: always reveals `y`, and reveals `x` when `d = true`. -/
private def revealB (d : Bool) (q : X × Y) : Y × Option X :=
  (q.2, if d then some q.1 else none)

private noncomputable def pairGivenA (G : TwoProverGame X Y A B) : X × Option Y → PMF (X × Y)
  | (x, none) => pairGiven G (.inl x)
  | (x, some y) => PMF.pure (x, y)

private noncomputable def pairGivenB (G : TwoProverGame X Y A B) : Y × Option X → PMF (X × Y)
  | (y, none) => pairGiven G (.inr y)
  | (y, some x) => PMF.pure (x, y)

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
private theorem bind_revealA_pair (G : TwoProverGame X Y A B) :
    ((uniformOfFintype Bool).bind fun d => G.questions.map fun q => (revealA d q, q)) =
      ((uniformOfFintype Bool).bind fun d => G.questions.map (revealA d)).bind fun r =>
        (pairGivenA G r).map (r, ·) := by
  rw [PMF.bind_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
  cases d
  · rw [PMF.bind_map]
    simp only [revealA, Bool.false_eq_true, ite_false, pairGivenA, PMF.map, PMF.pure_bind,
      Function.comp_def]
  · have hR : (G.questions.map (revealA true)).bind (fun r => (pairGivenA G r).map (r, ·)) =
        (G.questions.map Prod.fst).bind fun x => (pairGivenA G (x, none)).map ((x, none), ·) := by
      rw [PMF.bind_map, PMF.bind_map]
      rfl
    rw [hR]
    conv_lhs => rw [← Cslib.Probability.PMF.bind_conditionalSnd G.questions]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, revealA, ite_true, pairGivenA,
      pairGiven]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
private theorem bind_revealB_pair (G : TwoProverGame X Y A B) :
    ((uniformOfFintype Bool).bind fun d => G.questions.map fun q => (revealB d q, q)) =
      ((uniformOfFintype Bool).bind fun d => G.questions.map (revealB d)).bind fun r =>
        (pairGivenB G r).map (r, ·) := by
  let Gswap : TwoProverGame Y X B A := ⟨G.questions.map Prod.swap, fun _ _ _ _ => True⟩
  have hnot : (uniformOfFintype Bool).map (!·) = uniformOfFintype Bool := by
    ext b
    cases b <;> simp [Cslib.Probability.PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype]
  have hpair (r : Y × Option X) :
      (pairGivenA Gswap r).map (fun x => (r, Prod.swap x)) = (pairGivenB G r).map (r, ·) := by
    rcases r with ⟨y, _ | x⟩
    · simp only [pairGivenA, pairGivenB, pairGiven, Gswap, PMF.map_comp, Function.comp_def,
        Prod.swap_prod_mk]
    · simp [pairGivenA, pairGivenB]
  have hrev (d : Bool) (q : X × Y) : revealA (!d) q.swap = revealB d q := by
    cases d <;> rfl
  have h := congrArg (PMF.map (Prod.map id Prod.swap)) (bind_revealA_pair Gswap)
  rw [← hnot] at h
  simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq,
    hpair] at h
  simpa only [Gswap, PMF.map_comp, Function.comp_def, hrev, Prod.swap_swap] using h

omit [Fintype A] in
/-- Alice-side projection bound on `ProjShared` (zero dependence on `|A|` or `|B|`): uses
`IsProjectionGame G` to recover `bobAnswers` deterministically from `revealA` on `W_C`. -/
private theorem sum_dist_projShared_alice_le [Nonempty B] {G : TwoProverGame X Y A B}
    (hproj : IsProjectionGame G) {n : ℕ} {C : Finset (Fin n)}
    {ha : (Fin n → X) → Fin n → A} {hb : (Fin n → Y) → Fin n → B}
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    ∑ j : {i // i ∉ C},
      dist ((condLaw G C ha hb hC).map fun ω => (ω.2 j, projShared hb j ω))
        (((condLaw G C ha hb hC).map fun ω => (reveal true (ω.2 j), projShared hb j ω)).bind
          fun (r, s) => (pairGiven G r).map (·, s)) ≤
      2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by
  classical
  let projFn (x : X) (y : Y) (a : A) : B :=
    if h : ∃ b, G.accepts x y a b then h.choose else Classical.arbitrary B
  have hprojFn : ∀ x y a b, G.accepts x y a b → projFn x y a = b := by
    intro x y a b hab
    have hex : ∃ b', G.accepts x y a b' := ⟨b, hab⟩
    simp only [projFn, hex, ↓reduceDIte]
    exact hproj x y a hex.choose b hex.choose_spec hab
  let fullX (t : PartialRevealed X Y (X × Option Y) C) : Fin n → X :=
    fun i => if h : i ∈ C then (t.questions ⟨i, h⟩).1 else (t.free ⟨i, h⟩).1
  let toShared (j : {i // i ∉ C}) (t : PartialRevealed X Y (X × Option Y) C) :
      ProjShared X Y B C j :=
    ⟨t.questions,
     fun i => match (t.free i.val).2 with | none => .inl (t.free i.val).1 | some y => .inr y,
     fun i => projFn (t.questions i).1 (t.questions i).2 (ha (fullX t) i)⟩
  refine sum_dist_projShared_of_partialRevealed hC revealA (pairGivenA G) (fun r => r.2.isNone)
    true (fun d _ => by cases d <;> rfl) (bind_revealA_pair G) (fun _ => rfl) toShared ?_
  intro j ω hω
  have hfullX : fullX (partialRevealed revealA C ω) = Prod.fst ∘ ω.2 := by
    funext i; by_cases h : i ∈ C <;> simp [fullX, partialRevealed, revealA, h]
  refine ProjShared.ext rfl (funext fun i => ?_) (funext fun i => ?_)
  · cases h : ω.1 i.val <;> simp [toShared, partialRevealed, revealA, projShared, reveal, h]
  · simp only [toShared, projShared, hfullX]
    exact hprojFn _ _ _ _ (hω i i.property)

omit [Fintype A] in
/-- Bob-side projection bound on `ProjShared` (zero dependence on `|A|` or `|B|`): `bobAnswers` is
directly determined by `revealB` via `hb`. -/
private theorem sum_dist_projShared_bob_le {G : TwoProverGame X Y A B} {n : ℕ}
    {C : Finset (Fin n)} {ha : (Fin n → X) → Fin n → A} {hb : (Fin n → Y) → Fin n → B}
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    ∑ j : {i // i ∉ C},
      dist ((condLaw G C ha hb hC).map fun ω => (ω.2 j, projShared hb j ω))
        (((condLaw G C ha hb hC).map fun ω => (reveal false (ω.2 j), projShared hb j ω)).bind
          fun (r, s) => (pairGiven G r).map (·, s)) ≤
      2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by
  let fullY (t : PartialRevealed X Y (Y × Option X) C) : Fin n → Y :=
    fun i => if h : i ∈ C then (t.questions ⟨i, h⟩).2 else (t.free ⟨i, h⟩).1
  let toShared (j : {i // i ∉ C}) (t : PartialRevealed X Y (Y × Option X) C) :
      ProjShared X Y B C j :=
    ⟨t.questions,
     fun i => match (t.free i.val).2 with | none => .inr (t.free i.val).1 | some x => .inl x,
     fun i => hb (fullY t) i⟩
  refine sum_dist_projShared_of_partialRevealed hC revealB (pairGivenB G) (fun r => r.2.isSome)
    false (fun d _ => by cases d <;> rfl) (bind_revealB_pair G) (fun _ => rfl) toShared ?_
  intro j ω _
  have hfullY : fullY (partialRevealed revealB C ω) = Prod.snd ∘ ω.2 := by
    funext i; by_cases h : i ∈ C <;> simp [fullY, partialRevealed, revealB, h]
  refine ProjShared.ext rfl (funext fun i => ?_) (funext fun i => ?_)
  · cases h : ω.1 i.val <;> simp [toShared, partialRevealed, revealB, projShared, reveal, h]
  · simp only [toShared, projShared, hfullY]

/-! ### Stage 2: Exact Product Factorization Given `ProjShared` (Bob's answers only) -/

open Classical in
private noncomputable def pAliceFactor (G : TwoProverGame X Y A B) {n : ℕ} {C : Finset (Fin n)}
    (ha : (Fin n → X) → Fin n → A) (j : {i // i ∉ C}) :
    X × ProjShared X Y B C j → (Fin n → X) → ℝ≥0∞ :=
  fun (x, s) xs =>
    if xs j = x ∧ ∀ i : C, (s.questions i).1 = xs i ∧
        G.accepts (s.questions i).1 (s.questions i).2 (ha xs i) (s.bobAnswers i) then
      ∏ i : {i : {i // i ∉ C} // i ≠ j}, aliceWeight G (s.halves i) (xs i)
    else 0

open Classical in
private noncomputable def pBobFactor (G : TwoProverGame X Y A B) {n : ℕ} {C : Finset (Fin n)}
    (hb : (Fin n → Y) → Fin n → B) (j : {i // i ∉ C}) :
    Y × ProjShared X Y B C j → (Fin n → Y) → ℝ≥0∞ :=
  fun (y, t) ys =>
    if ys j = y ∧ ∀ i : C, (t.questions i).2 = ys i ∧ t.bobAnswers i = hb ys i then
      ∏ i : {i : {i // i ∉ C} // i ≠ j}, bobWeight G (t.halves i) (ys i)
    else 0

open Classical in
private noncomputable def pPairFactor (G : TwoProverGame X Y A B) {n : ℕ} {C : Finset (Fin n)}
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B) (j : {i // i ∉ C}) :
    X × ProjShared X Y B C j → Y × ProjShared X Y B C j → ℝ≥0∞ :=
  fun (x, s) (y, t) =>
    if s = t then
      2 * (2 ^ #Cᶜ)⁻¹ * (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
        G.questions (x, y) * ∏ i : C, G.questions (s.questions i)
    else 0

omit [Fintype A] [Fintype B] in
private theorem map_condLaw_projShared_apply {G : TwoProverGame X Y A B} {n : ℕ}
    {C : Finset (Fin n)} {ha : (Fin n → X) → Fin n → A} {hb : (Fin n → Y) → Fin n → B}
    (j : {i // i ∉ C}) (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support)
    (x : X) (s : ProjShared X Y B C j) (y : Y) (t : ProjShared X Y B C j)
    (xs : Fin n → X) (ys : Fin n → Y) :
    ((condLaw G C ha hb hC).map fun ω =>
      ((((ω.2 j).1, projShared hb j ω), ((ω.2 j).2, projShared hb j ω)),
        (Prod.fst ∘ ω.2, Prod.snd ∘ ω.2))) (((x, s), (y, t)), (xs, ys)) =
      pPairFactor G ha hb j (x, s) (y, t) * pAliceFactor G ha j (x, s) xs *
        pBobFactor G hb j (y, t) ys := by
  classical
  obtain ⟨q, rfl, rfl⟩ : ∃ q : Fin n → X × Y, Prod.fst ∘ q = xs ∧ Prod.snd ∘ q = ys :=
    ⟨fun i => (xs i, ys i), rfl, rfl⟩
  obtain ⟨sq, sh, sb⟩ := s
  rw [map_condLaw_with_tuples_apply hC]
  simp only [Prod.mk.injEq, pPairFactor, pAliceFactor, pBobFactor, Function.comp_apply]
  by_cases hst : (⟨sq, sh, sb⟩ : ProjShared X Y B C j) = t
  swap
  · rw [ite_eq_right hst, zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun d _ => ite_eq_right ?_
    rintro ⟨⟨-, hs⟩, -, ht⟩
    exact hst (hs.trans ht.symm)
  subst hst
  by_cases hB : (q j).2 = y ∧ ∀ i : C, (sq i).2 = (q i).2 ∧ sb i = hb (Prod.snd ∘ q) i
  swap
  · rw [ite_eq_right hB, mul_zero]
    refine Finset.sum_eq_zero fun d _ => ite_eq_right ?_
    rintro ⟨-, rfl, hs⟩
    simp only [projShared, ProjShared.mk.injEq] at hs
    exact hB ⟨rfl, fun i => ⟨congrArg (fun f => (f i).2) hs.1, congrFun hs.2.2 i⟩⟩
  by_cases hA : (q j).1 = x ∧ ∀ i : C, (sq i).1 = (q i).1 ∧
      G.accepts (sq i).1 (sq i).2 (ha (Prod.fst ∘ q) i) (sb i)
  swap
  · rw [ite_eq_right hA, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with hcond hW
    · obtain ⟨⟨rfl, hs⟩, -, -⟩ := hcond
      simp only [projShared, ProjShared.mk.injEq] at hs
      exact False.elim <| hA ⟨rfl, fun i => ⟨congrArg (fun f => (f i).1) hs.1, by
        rw [congrFun hs.1 i, congrFun hs.2.2 i]; exact hW i i.property⟩⟩
    · exact zero_mul _
    · rfl
  obtain ⟨rfl, hAC⟩ := hA
  obtain ⟨rfl, hBC⟩ := hB
  have hsq : sq = fun i : C => q i := funext fun i => Prod.ext (hAC i).1 (hBC i).1
  have hsb : sb = fun i : C => hb (Prod.snd ∘ q) i := funext fun i => (hBC i).2
  subst hsq hsb
  have hW : q ∈ winsOnPairs G C ha hb := fun i hi => (hAC ⟨i, hi⟩).2
  have hAC' : ∀ i : C, G.accepts (q i).1 (q i).2 (ha (Prod.fst ∘ q) i) (hb (Prod.snd ∘ q) i) :=
    fun i => (hAC i).2
  simp only [ite_true, hW, hAC', true_and, and_self, implies_true]
  exact sum_ite_reveal_mul_prod G j sh q _ fun d => by
    simp only [projShared, ProjShared.mk.injEq, true_and, and_true, funext_iff]

private theorem sum_le_three_mul_of_le_add {ι : Type*} [Fintype ι] {f g h : ι → ℝ} {E : ℝ}
    (hpt : ∀ j, f j ≤ g j + h j) (hg : ∑ j, g j ≤ 2 * E) (hh : ∑ j, h j ≤ E) :
    ∑ j, f j ≤ 3 * E :=
  calc ∑ j, f j ≤ ∑ j, (g j + h j) := Finset.sum_le_sum fun j _ => hpt j
    _ = ∑ j, g j + ∑ j, h j := Finset.sum_add_distrib
    _ ≤ 2 * E + E := add_le_add hg hh
    _ = 3 * E := by ring

omit [Fintype A] [Fintype B] in
/-- Stage 1 + Stage 2 combined for projection games: answer-size-independent embedding of `G` into
`G.pow n` conditioned on `W_C`. -/
private theorem proj_exists_isEmbeddable_filter_questions [Finite B] [Nonempty B]
    {G : TwoProverGame X Y A B} (hproj : IsProjectionGame G) {n : ℕ} {C : Finset (Fin n)}
    {ha : (Fin n → X) → Fin n → A} {hb : (Fin n → Y) → Fin n → B}
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    ∃ ε : {i // i ∉ C} → ℝ,
      (∀ j, IsEmbeddable G.questions
        (((G.pow n).questions.filter (G.winsOn ha hb C) hC).map
          fun (x, y) => ((x j, y j), (x, y))) (ε j)) ∧
      ∑ j, ε j ≤ 27 / Real.sqrt 2 *
        Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C)) := by
  classical
  let _ := Fintype.ofFinite B
  let J (j : {i // i ∉ C}) : PMF ((X × Y) × ProjShared X Y B C j) :=
    (condLaw G C ha hb hC).map fun ω => (ω.2 j, projShared hb j ω)
  let ε₁ (j : {i // i ∉ C}) : ℝ :=
    dist (J j) (withKernel G.questions fun xy => condX (J j) xy.1)
  let ε₂ (j : {i // i ∉ C}) : ℝ :=
    dist (J j) (withKernel G.questions fun xy => condY (J j) xy.2)
  let ε (j : {i // i ∉ C}) : ℝ := 7 * ε₁ j + 2 * ε₂ j
  have hJ (j : {i // i ∉ C}) : (J j).map Prod.fst = (condLaw G C ha hb hC).map fun ω => ω.2 j :=
    PMF.map_comp _ _ _
  have hE₁ : ∑ j, ε₁ j ≤ 3 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by
    refine sum_le_three_mul_of_le_add (fun j => ?_) (sum_dist_projShared_alice_le hproj hC)
      (sum_dist_map_condLaw_pair_le hC)
    have h := (dist_withKernel_condX_le (J j) G.questions
      (fun x => conditionalSnd G.questions x) (bind_pairGiven_inl G)).trans
      (add_le_add_right (dist_map_le _ _ _) _)
    rw [hJ j] at h
    simpa only [ε₁, J, PMF.map_comp, PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq,
      reveal_true, pairGiven] using h
  have hE₂ : ∑ j, ε₂ j ≤ 3 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by
    refine sum_le_three_mul_of_le_add (fun j => ?_) (sum_dist_projShared_bob_le hC)
      (sum_dist_map_condLaw_pair_le hC)
    have h := (dist_withKernel_condY_le (J j) G.questions
      (fun y => conditionalSnd (G.questions.map Prod.swap) y) (bind_pairGiven_inr G)).trans
      (add_le_add_right (dist_map_le _ _ _) _)
    rw [hJ j] at h
    simpa only [ε₂, J, PMF.map_comp, PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq,
      reveal_false, pairGiven] using h
  refine ⟨ε, fun j => ?_, ?_⟩
  · have hstage1 : IsEmbeddable G.questions ((J j).map fun z => (z.1, (z.2, z.2))) (ε j) :=
      isEmbeddable_diag_of_dist_le (J j) G.questions le_rfl le_rfl
    have hstage2 :
        IsEmbeddable
          (((condLaw G C ha hb hC).map fun ω =>
            ((((ω.2 j).1, projShared hb j ω), ((ω.2 j).2, projShared hb j ω)),
              (Prod.fst ∘ ω.2, Prod.snd ∘ ω.2))).map Prod.fst)
          ((condLaw G C ha hb hC).map fun ω =>
            ((((ω.2 j).1, projShared hb j ω), ((ω.2 j).2, projShared hb j ω)),
              (Prod.fst ∘ ω.2, Prod.snd ∘ ω.2))) 0 :=
      isEmbeddable_map_fst_of_apply_eq_mul _ (pPairFactor G ha hb j) (pAliceFactor G ha j)
        (pBobFactor G hb j)
        (fun (x, s) xs => by
          simp only [pAliceFactor]; split_ifs
          · exact ENNReal.prod_ne_top fun _ _ => aliceWeight_ne_top G _ _
          · exact ENNReal.zero_ne_top)
        (fun (y, t) ys => by
          simp only [pBobFactor]; split_ifs
          · exact ENNReal.prod_ne_top fun _ _ => bobWeight_ne_top G _ _
          · exact ENNReal.zero_ne_top)
        fun (x, s) (y, t) xs ys => map_condLaw_projShared_apply j hC x s y t xs ys
    have hcomp := hstage1.trans (by
      convert hstage2 using 1
      simp only [J, PMF.map_comp, Function.comp_def])
    rw [add_zero] at hcomp
    have hforget := hcomp.map (fun _ (_, xs) => xs) (fun _ (_, ys) => ys)
    convert hforget using 1
    rw [← map_condLaw_questions hC]
    simp only [PMF.map_comp, Function.comp_def]
  · calc ∑ j, ε j = 7 * ∑ j, ε₁ j + 2 * ∑ j, ε₂ j := by
          simp only [ε, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 7 * (3 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2)) +
            2 * (3 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2)) := by
          linarith only [hE₁, hE₂]
      _ = 27 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C) / 2) := by ring
      _ = 27 / Real.sqrt 2 * Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C)) := by
          rw [Real.sqrt_div (by
            have hle : G.winProbOn ha hb C ≤ 1 := by
              simpa [TwoProverGame.winProbOn_empty] using
                G.winProbOn_anti ha hb (Finset.empty_subset C)
            have hpos : 0 < G.winProbOn ha hb C := by
              rw [← toOuterMeasure_sampleLaw_winsOnSample]
              exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr
                (exists_mem_winsOnSample_support hC)
            have hlog : 0 ≤ Real.log (1 / G.winProbOn ha hb C) :=
              Real.log_nonneg ((one_le_div hpos).mpr hle)
            positivity)]
          ring

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
/-- Answer-size-independent step inequality for finite projection games with nonempty answer types:
for any proper subset `C ≠ Finset.univ`, some free coordinate `j ∉ C` satisfies
`Pr[W_{C ∪ {j}}] ≤ Pr[W_C] (v(G) + (27 / √2) √(ln (1 / Pr[W_C]) / (n - #C)))`.

This is the projection-game analog of Holenstein's Lemma 6.5
[Holenstein, Lemma 6.5][Holenstein2009], derived in this module without the `#C ln (|A| |B|)`
term. -/
theorem proj_exists_winProbOn_insert_le [Finite X] [Finite Y] [Finite A] [Finite B]
    [Nonempty A] [Nonempty B]
    {G : TwoProverGame X Y A B} (hproj : IsProjectionGame G) {n : ℕ}
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B) {C : Finset (Fin n)}
    (hCu : C ≠ Finset.univ) :
    ∃ j ∉ C, G.winProbOn ha hb (insert j C) ≤ G.winProbOn ha hb C *
      (G.value + 27 / Real.sqrt 2 *
        Real.sqrt (Real.log (1 / G.winProbOn ha hb C) / (n - #C))) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have hne : Cᶜ.Nonempty := (Finset.compl_ne_univ_iff_nonempty Cᶜ).mp (by rwa [compl_compl])
  rcases (G.winProbOn_nonneg ha hb C).eq_or_lt with hp | hp
  · obtain ⟨j, hj⟩ := hne
    refine ⟨j, Finset.mem_compl.mp hj, ?_⟩
    rw [← hp, zero_mul]
    exact hp ▸ G.winProbOn_anti ha hb (Finset.subset_insert j C)
  have hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hp
  obtain ⟨ε, hemb, hsum⟩ := proj_exists_isEmbeddable_filter_questions hproj hC
  have hcompl : (#Cᶜ : ℝ) = n - #C := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using Finset.card_le_univ C)]
  have hk : (0 : ℝ) < #Cᶜ := by exact_mod_cast hne.card_pos
  have hcard : Fintype.card {i // i ∉ C} = #Cᶜ := by
    simp only [← Finset.mem_compl, Fintype.card_coe]
  have hfree : (Finset.univ : Finset {i // i ∉ C}).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (hcard ▸ hne.card_pos))
  have hsqrt : (#Cᶜ : ℝ) * Real.sqrt (Real.log (1 / G.winProbOn ha hb C) / #Cᶜ) =
      Real.sqrt (#Cᶜ * Real.log (1 / G.winProbOn ha hb C)) := by
    rw [← Real.sqrt_sq hk.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le]
    congr 1
    field_simp
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le hfree (f := ε)
    (g := fun _ => 27 / Real.sqrt 2 * Real.sqrt (Real.log (1 / G.winProbOn ha hb C) / #Cᶜ)) (by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      calc _ ≤ _ := hsum
        _ = _ := by rw [← hsqrt]; ring)
  refine ⟨j, j.property, ?_⟩
  rw [← hcompl]
  exact G.winProbOn_insert_le ha hb C j hC ((hemb j).mono hj)

end ProjectionEmbedding

/-- Answer-size-independent parallel repetition bound for finite projection games with nonempty
answer types: if `IsProjectionGame G` (at most one accepted second-prover answer per `(x, y, a)`),
`0 ≤ ε`, and `G.value ≤ 1 - ε`, then for every `n : ℕ`,
`(G.pow n).value ≤ Real.exp (-(ε ^ 2 * n / 3200))`.

The explicit constant `3200` is derived in this module from `proj_exists_winProbOn_insert_le`
along a greedy coordinate chain of length `⌊n / 2⌋`. -/
theorem proj_value_pow_le_of_value_le {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] {G : TwoProverGame X Y A B} (hproj : IsProjectionGame G)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hv : G.value ≤ 1 - ε) (n : ℕ) :
    (G.pow n).value ≤ Real.exp (-(ε ^ 2 * (n : ℝ) / 3200)) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have hε1 : ε ≤ 1 := by linarith only [hv, G.value_nonneg]
  obtain ⟨ha, hb, hval⟩ := (G.pow n).exists_winProb_eq_value
  rw [← hval]
  rcases eq_or_lt_of_le hε0 with rfl | hεpos
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_div, neg_zero, Real.exp_zero]
    exact (G.pow n).winProb_le_one ha hb
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero]
      exact (G.pow 0).winProb_le_one ha hb
    · have h1 : (G.pow 1).winProb ha hb ≤ G.value := by
        obtain ⟨j, _, hj⟩ := proj_exists_winProbOn_insert_le hproj ha hb (C := ∅)
          (by intro h; have := congrArg Finset.card h; simp at this)
        have huniv : insert j (∅ : Finset (Fin 1)) = Finset.univ := by
          ext i; simp [Fin.eq_zero i, Fin.eq_zero j]
        rw [huniv, TwoProverGame.winProbOn_univ, TwoProverGame.winProbOn_empty] at hj
        simpa using hj
      have hexp1 : 1 - ε ≤ Real.exp (-ε) := by linarith only [Real.add_one_le_exp (-ε)]
      have hε2 : ε ^ 2 ≤ ε := by
        simpa only [sq] using mul_le_of_le_one_right hε0 hε1
      have hexp2 : Real.exp (-ε) ≤ Real.exp (-(ε ^ 2 * ((1 : ℕ) : ℝ) / 3200)) :=
        Real.exp_le_exp.mpr (by push_cast; linarith only [hε0, hε2])
      exact h1.trans (hv.trans (hexp1.trans hexp2))
  · set M : ℕ := n / 2
    have hM_ge : (n : ℝ) / 3 ≤ (M : ℝ) := by
      have : (n : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * M)
      linarith only [this]
    let next : Finset (Fin n) → Finset (Fin n) := fun S =>
      if h : S ≠ Finset.univ then insert (proj_exists_winProbOn_insert_le hproj ha hb h).choose S
      else S
    have hnext (S : Finset (Fin n)) (hS : S ≠ Finset.univ) :
        ∃ j ∉ S, next S = insert j S ∧ G.winProbOn ha hb (insert j S) ≤ G.winProbOn ha hb S *
          (G.value + 27 / Real.sqrt 2 *
            Real.sqrt (Real.log (1 / G.winProbOn ha hb S) / (n - #S))) := by
      obtain ⟨hj, hle⟩ := (proj_exists_winProbOn_insert_le hproj ha hb hS).choose_spec
      exact ⟨_, hj, dite_eq_left hS, hle⟩
    set C : ℕ → Finset (Fin n) := fun m => next^[m] ∅
    have hCsucc (m : ℕ) : C (m + 1) = next (C m) := Function.iterate_succ_apply' next m ∅
    have hCcard : ∀ m ≤ M, (C m).card = m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        have hcm : (C m).card = m := ih (by omega)
        have hne : C m ≠ Finset.univ := by
          intro h; have := congrArg Finset.card h; simp [hcm] at this; omega
        obtain ⟨j, hj, he, -⟩ := hnext (C m) hne
        rw [hCsucc, he, Finset.card_insert_of_notMem hj, hcm]
    have hCsub (m : ℕ) : C m ⊆ C (m + 1) := by
      rw [hCsucc]
      by_cases hne : C m ≠ Finset.univ
      · obtain ⟨j, -, he, -⟩ := hnext (C m) hne
        exact he ▸ Finset.subset_insert j (C m)
      · rw [show next (C m) = C m from dite_eq_right hne]
    let p : ℕ → ℝ := fun m => G.winProbOn ha hb (C m)
    have hp0 : p 0 = 1 := by simp [p, C, TwoProverGame.winProbOn_empty]
    have hp_anti : Antitone p := antitone_nat_of_succ_le fun m => G.winProbOn_anti ha hb (hCsub m)
    have hwin_le_pM : (G.pow n).winProb ha hb ≤ p M := by
      rw [← TwoProverGame.winProbOn_univ]
      exact G.winProbOn_anti ha hb (Finset.subset_univ _)
    by_cases hdone : p M ≤ Real.exp (-(ε ^ 2 * (n : ℝ) / 3200))
    · exact hwin_le_pM.trans hdone
    · push Not at hdone
      have hstep_half : ∀ m < M, p (m + 1) ≤ p m * (1 - ε / 2) := by
        intro m hm
        have hcm := hCcard m hm.le
        have hne : C m ≠ Finset.univ := by
          intro h; have := congrArg Finset.card h; simp [hcm] at this; omega
        obtain ⟨j, -, he, hst⟩ := hnext (C m) hne
        have hpm_gt : Real.exp (-(ε ^ 2 * (n : ℝ) / 3200)) < p m :=
          hdone.trans_le (hp_anti hm.le)
        have hpm_pos : 0 < p m := lt_trans (Real.exp_pos _) hpm_gt
        have hlog_lt : Real.log (1 / p m) ≤ ε ^ 2 * (n : ℝ) / 3200 := by
          rw [one_div, Real.log_inv]
          have h1 : -(ε ^ 2 * (n : ℝ) / 3200) < Real.log (p m) := by
            rw [← Real.log_exp (-(ε ^ 2 * (n : ℝ) / 3200))]
            exact Real.log_lt_log (Real.exp_pos _) hpm_gt
          linarith only [h1]
        have hden : (n : ℝ) / 2 ≤ (n : ℝ) - (m : ℝ) := by
          have : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
          linarith only [this]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hfrac : Real.log (1 / p m) / ((n : ℝ) - (m : ℝ)) ≤ ε ^ 2 / 1600 := by
          have h1 : Real.log (1 / p m) / ((n : ℝ) - (m : ℝ)) ≤
              (ε ^ 2 * (n : ℝ) / 3200) / ((n : ℝ) / 2) :=
            div_le_div₀ (by positivity) hlog_lt (by positivity) hden
          have h2 : (ε ^ 2 * (n : ℝ) / 3200) / ((n : ℝ) / 2) = ε ^ 2 / 1600 := by
            field_simp [hn_pos.ne']; ring
          linarith only [h1, h2]
        have hsqrt : Real.sqrt (Real.log (1 / p m) / ((n : ℝ) - (m : ℝ))) ≤ ε / 40 := by
          have hsq : Real.sqrt (ε ^ 2 / 1600) = ε / 40 := by
            rw [show ε ^ 2 / 1600 = (ε / 40) ^ 2 by ring, Real.sqrt_sq (by positivity)]
          exact hsq ▸ Real.sqrt_le_sqrt hfrac
        have h27 : 27 / Real.sqrt 2 ≤ 20 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          have hsq2 : (27 : ℝ) ^ 2 ≤ (20 * Real.sqrt 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        have herr : 27 / Real.sqrt 2 *
            Real.sqrt (Real.log (1 / p m) / ((n : ℝ) - (m : ℝ))) ≤ ε / 2 :=
          calc 27 / Real.sqrt 2 * Real.sqrt (Real.log (1 / p m) / ((n : ℝ) - (m : ℝ)))
              ≤ 20 * (ε / 40) := mul_le_mul h27 hsqrt (Real.sqrt_nonneg _) (by norm_num)
            _ = ε / 2 := by ring
        have hstep_m : p (m + 1) ≤ p m *
            (G.value + 27 / Real.sqrt 2 *
              Real.sqrt (Real.log (1 / p m) / ((n : ℝ) - (m : ℝ)))) := by
          change G.winProbOn ha hb (C (m + 1)) ≤ _
          rw [hCsucc, he]
          simpa only [p, hcm] using hst
        exact hstep_m.trans (mul_le_mul_of_nonneg_left (by linarith only [hv, herr]) hpm_pos.le)
      have hpM_le : p M ≤ (1 - ε / 2) ^ M := by
        have hind : ∀ m ≤ M, p m ≤ (1 - ε / 2) ^ m := by
          intro m hm
          induction m with
          | zero => simp [hp0]
          | succ m ih =>
            have hnn : 0 ≤ 1 - ε / 2 := by linarith only [hε1]
            calc p (m + 1) ≤ p m * (1 - ε / 2) := hstep_half m hm
              _ ≤ (1 - ε / 2) ^ m * (1 - ε / 2) :=
                  mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hm)) hnn
              _ = (1 - ε / 2) ^ (m + 1) := (pow_succ _ _).symm
        exact hind M le_rfl
      have hpow_exp : (1 - ε / 2) ^ M ≤ Real.exp (-(ε ^ 2 * (n : ℝ) / 3200)) := by
        have h1 : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
          linarith only [Real.add_one_le_exp (-(ε / 2))]
        have h2 : (1 - ε / 2) ^ M ≤ Real.exp (-(ε / 2) * (M : ℝ)) :=
          calc (1 - ε / 2) ^ M ≤ (Real.exp (-(ε / 2))) ^ M :=
                pow_le_pow_left₀ (by linarith only [hε1]) h1 M
            _ = Real.exp ((M : ℝ) * (-(ε / 2))) := (Real.exp_natCast_mul _ _).symm
            _ = Real.exp (-(ε / 2) * (M : ℝ)) := by ring_nf
        refine h2.trans (Real.exp_le_exp.mpr ?_)
        have hε2 : ε ^ 2 ≤ ε := by simpa only [sq] using mul_le_of_le_one_right hε0 hε1
        have hM_mul : ε / 2 * ((n : ℝ) / 3) ≤ ε / 2 * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hM_ge (by positivity)
        have hε2n : ε ^ 2 * (n : ℝ) ≤ ε * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hε2 (Nat.cast_nonneg n)
        linarith only [hM_mul, hε2n, hε0, show (0 : ℝ) ≤ ε * (n : ℝ) by positivity]
      exact hwin_le_pM.trans (hpM_le.trans hpow_exp)

end Cslib.PCP.ParallelRepetition
