/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.PCP.TwoProverGame

import CslibFrontier.Computability.PCP.ParallelRepetition.Embedding
import CslibFrontier.Computability.PCP.ParallelRepetition.Factorization
import CslibFrontier.Computability.PCP.ParallelRepetition.Recursion
import CslibFrontier.Probability.PMF.Bind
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
  Parallel repetition preserves this property (`IsProjectionGame.pow`).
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
`Factorization.lean`, `Recursion.lean`), which follows [Holenstein, Corollary 4.3, Corollary 5.3,
Lemma 5.4, Claim 6.1, Lemma 6.4, and Lemma 6.5][Holenstein2009]:

* In the general proof, the shared variable `S` carries both provers' answers on `C`, costing
  `#C ln (|A| |B|)` in Holenstein's Corollary 4.3 (`sum_dist_condLaw_coordReveal_le`).
* Here `ProjShared` carries only the second prover's answers `B_C` on `C`. Applying
  `sum_dist_condLaw_coordReveal_le` with trivial side information (`V = Unit`) and Claim 6.1 bit
  conditioning (`dist_map_condLaw_of_bit_eq`) separately to two one-sided partial reveals—`revealA`
  (revealing all of `Xⁿ`, from which `IsProjectionGame G` uniquely recovers `B_C` on `W_C`) and
  `revealB` (revealing all of `Yⁿ`, from which `hb` directly determines `B_C`)—removes the
  `#C ln (|A| |B|)` term completely.
* Stage 1 (`exists_isEmbeddable_condLaw_of_sum_dist`) and exact Stage-2 product factorization
  (`isEmbeddable_filter_questions_of_apply_eq_mul`) combine with averaging and strategy extraction
  (`exists_winProbOn_insert_le_of_sum_embeddable`) to give `proj_exists_winProbOn_insert_le` with
  constant `27 / √2 ≤ 20`.
* Building a greedy coordinate chain (`exists_winProbOn_chain`) and applying the `L = 0` recursion
  (`le_exp_of_step`) gives `exp(-(ε² n / 3200))`.

## Main definitions

* `Cslib.PCP.ParallelRepetition.IsProjectionGame`: a two-prover game in which every `(x, y, a)`
  has at most one accepted second-prover answer `b` (preserved under parallel repetition by
  `Cslib.PCP.ParallelRepetition.IsProjectionGame.pow`).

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
open Cslib.Probability.PMF (uniformOfFintype dist_map_le)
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
  have hbound := sum_dist_condLaw_coordReveal_le hC rev kern PartialRevealed.mk
    PartialRevealed.questions PartialRevealed.free (fun _ _ => rfl) (fun _ _ => rfl) hrev
    (fun _ => ())
  rw [Fintype.card_unit, Nat.cast_one] at hbound
  refine (Finset.sum_le_sum fun j _ => ?_).trans hbound
  have hL : (condLaw G C ha hb hC).map (fun ω => (partialRevealed rev C ω, ω.2 j)) =
      ((condLaw G C ha hb hC).map fun ω => ((partialRevealed rev C ω, ()), ω.2 j)).map
        fun ((t, _), u) => (t, u) := by
    rw [PMF.map_comp]
    rfl
  have hR : (((condLaw G C ha hb hC).map (partialRevealed rev C)).bind fun t =>
        (kern (t.free j)).map (t, ·)) =
      (((condLaw G C ha hb hC).map fun ω => (partialRevealed rev C ω, ())).bind
        fun s => (kern (s.1.free j)).map (s, ·)).map fun ((t, _), u) => (t, u) := by
    rw [PMF.map_bind, PMF.bind_map, PMF.bind_map]
    simp only [PMF.map_comp, Function.comp_def]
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
  refine (Finset.sum_le_sum fun j _ =>
    dist_map_condLaw_of_bit_eq hC j b (partialRevealed rev C) (fun t => kern (t.free j))
      (projShared hb j) (toShared j) {t | getBit (t.free j) = b}
      (Set.ext fun _ => by simp only [Set.mem_preimage, Set.mem_ofPred_eq, partialRevealed, hbit])
      (projShared_update hb j) (hagree j)
      (fun ω hω => by simp only [partialRevealed, hω, hkern])).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_dist_condLaw_partialRevealed_le hC rev kern hrev) zero_le_two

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
      pairGiven_inl]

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
    · simp only [pairGivenA, pairGivenB, pairGiven_inl, pairGiven_inr, Gswap, PMF.map_comp,
        Function.comp_def, Prod.swap_prod_mk]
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
    exact hprojFn _ _ _ _
      (((mem_winsOnPairs G C ha hb ω.2).mp ((mem_winsOnSample G C ha hb ω).mp hω)) i i.property)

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
  obtain ⟨ε, hstage1, hsum⟩ := exists_isEmbeddable_condLaw_of_sum_dist hC (projShared hb)
    (sum_dist_projShared_alice_le hproj hC) (sum_dist_projShared_bob_le hC) le_rfl
  refine ⟨ε, fun j => ?_, hsum.trans_eq (by rw [Real.sqrt_div' _ zero_le_two]; ring)⟩
  let pA (x : X) (s : ProjShared X Y B C j) (xs : Fin n → X) : Prop :=
    xs j = x ∧ ∀ i : C, (s.questions i).1 = xs i ∧
      G.accepts (s.questions i).1 (s.questions i).2 (ha xs i) (s.bobAnswers i)
  let pB (y : Y) (t : ProjShared X Y B C j) (ys : Fin n → Y) : Prop :=
    ys j = y ∧ ∀ i : C, (t.questions i).2 = ys i ∧ t.bobAnswers i = hb ys i
  refine isEmbeddable_filter_questions_of_apply_eq_mul j hC (projShared hb j)
    (fun (x, s) (y, t) =>
      if s = t ∧ True then
        2 * (2 ^ #Cᶜ)⁻¹ * (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
          G.questions (x, y) * ∏ i : C, G.questions (s.questions i) else 0)
    (fun (x, s) xs => if pA x s xs then ∏ i, aliceWeight G (s.halves i) (xs i) else 0)
    (fun (y, t) ys => if pB y t ys then ∏ i, bobWeight G (t.halves i) (ys i) else 0)
    (fun (_, s) xs => ite_prod_aliceWeight_ne_top G s.halves xs)
    (fun (_, t) ys => ite_prod_bobWeight_ne_top G t.halves ys)
    (fun (x, s) (y, t) xs ys =>
      map_condLaw_halves_apply j hC (projShared hb j) ProjShared.questions ProjShared.halves
        (fun _ => True) pA pB
        (fun d q x' s' y' => by
          rcases s' with ⟨sq, sh, sb⟩
          constructor
          · rintro ⟨rfl, rfl, hs, hW⟩
            simp only [projShared, ProjShared.mk.injEq] at hs
            obtain ⟨rfl, rfl, rfl⟩ := hs
            exact ⟨trivial, ⟨rfl, fun i => ⟨rfl, (mem_winsOnPairs G C ha hb q).mp hW i i.property⟩⟩,
              ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩
          · rintro ⟨-, ⟨hx, hAC⟩, ⟨hy, hBC⟩, hsh⟩
            have hsq : sq = fun i : C => q i := funext fun i => Prod.ext (hAC i).1 (hBC i).1
            have hsb : sb = fun i : C => hb (Prod.snd ∘ q) i := funext fun i => (hBC i).2
            subst hsq hsb
            refine ⟨hx.symm, hy.symm, ?_, (mem_winsOnPairs G C ha hb q).mpr fun i hi =>
              (hAC ⟨i, hi⟩).2⟩
            simp only [projShared, ProjShared.mk.injEq, true_and, and_true]
            exact funext hsh)
        (fun q x' s' y' _ hA' hB' =>
          ⟨hA'.1.symm, hB'.1.symm, funext fun i => Prod.ext (hA'.2 i).1 (hB'.2 i).1⟩)
        x s y t xs ys)
    (hstage1 j)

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
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  exact exists_winProbOn_insert_le_of_sum_embeddable hCu (27 / Real.sqrt 2) _
    (proj_exists_isEmbeddable_filter_questions hproj)

end ProjectionEmbedding

/-- Answer-size-independent parallel repetition bound for finite projection games with nonempty
answer types: if `IsProjectionGame G` (at most one accepted second-prover answer per `(x, y, a)`),
`0 ≤ ε`, and `G.value ≤ 1 - ε`, then for every `n : ℕ`,
`(G.pow n).value ≤ Real.exp (-(ε ^ 2 * n / 3200))`.

The explicit constant `3200` is derived from `proj_exists_winProbOn_insert_le` via
`exists_winProbOn_chain` and `le_exp_of_step`. -/
theorem proj_value_pow_le_of_value_le {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] {G : TwoProverGame X Y A B} (hproj : IsProjectionGame G)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hv : G.value ≤ 1 - ε) (n : ℕ) :
    (G.pow n).value ≤ Real.exp (-(ε ^ 2 * (n : ℝ) / 3200)) := by
  refine ciSup_le fun ha => ciSup_le fun hb => ?_
  obtain ⟨p, hp0, hpn, hnn, hmono, hstep⟩ := exists_winProbOn_chain ha hb
    (fun m x => G.value + 27 / Real.sqrt 2 * Real.sqrt (Real.log (1 / x) / (n - m)))
    (fun C hCu => proj_exists_winProbOn_insert_le hproj ha hb hCu)
  have hK : 27 / Real.sqrt 2 ≤ 20 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hrec := le_exp_of_step G.value_nonneg G.value_le_one hK hp0 hnn hmono hstep
  rw [hpn] at hrec
  refine hrec.trans (Real.exp_le_exp.mpr ?_)
  have hsq : ε ^ 2 ≤ (1 - G.value) ^ 2 := pow_le_pow_left₀ hε0 (by linarith only [hv]) 2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith only [hsq, hn]

end Cslib.PCP.ParallelRepetition
