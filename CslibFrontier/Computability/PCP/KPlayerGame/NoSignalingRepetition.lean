/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerGame.NoSignaling
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import CslibFrontier.Computability.PCP.ParallelRepetition.Recursion
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.ProductConditioning.SideInformation
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Algebra.Order.Chebyshev

/-!
# Two-player no-signaling parallel repetition (Holenstein 2009)

Proves **Holenstein's two-player no-signaling parallel repetition theorem**
([Holenstein, Section 9, Theorem 9.3, p. 164][Holenstein2009]): for every finite two-player
one-round game `G : KPlayerGame (Fin 2) Q A` and `n : ℕ`,
`(G.pow n).noSignalingValue ≤ (1 - (1 - G.noSignalingValue) ^ 2 / 1000) ^ n`.
The proof combines optimal TV coupling (Lemma 2.1 eq. (2.4)), marginal adjustment preserving the
complementary marginal (Lemma 9.4), bipartite almost-no-signaling rounding with exact error
`3 * ε₁ + 2 * ε₂` (Lemma 9.5), single-step conditioning via `sum_dist_filter_sideJoint_le` and
`sum_sq_dist_map_filter_le` (Lemma 9.6), and the `L = 0` recursion via
`ParallelRepetition.le_pow_of_step` (Lemma 8.6), plus a `TwoProverGame` corollary.

## Main definitions

* `Cslib.PCP.KPlayerNoSignalingStrategy.relabel`: player-relabeling action on no-signaling
  strategies.
* `Cslib.PCP.KPlayerGame.powTranscript`, `Cslib.PCP.KPlayerGame.powWinsOn`,
  `Cslib.PCP.KPlayerGame.powWinProbOn`: `n`-fold transcript and coordinate-subset winning events.

## Main results

* `Cslib.PCP.KPlayerGame.noSignalingValue_relabel`: player relabeling preserves `noSignalingValue`.
* `Cslib.PCP.KPlayerGame.exists_marginal_adjust_fst`,
  `Cslib.PCP.KPlayerGame.exists_marginal_adjust_snd`: Holenstein Lemma 9.4 marginal adjustment.
* `Cslib.PCP.KPlayerGame.exists_noSignaling_round`: Holenstein Lemma 9.5 (`3 * ε₁ + 2 * ε₂`).
* `Cslib.PCP.KPlayerGame.exists_powWinProbOn_insert_le_noSignaling`: Holenstein Lemma 9.6.
* `Cslib.PCP.KPlayerGame.noSignaling_le_pow_of_step`: Holenstein Lemma 8.6 (`L = 0` recursion).
* `Cslib.PCP.KPlayerGame.noSignalingWinProb_pow_le`,
  `Cslib.PCP.KPlayerGame.noSignalingValue_pow_le`,
  `Cslib.PCP.KPlayerGame.noSignalingValue_pow_le_of_le`,
  `Cslib.PCP.KPlayerGame.noSignalingValue_pow_ofTwoProverGame_le`: Holenstein Theorem 9.3.

## References

* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*, Theory of
  Computing 5(8):141-172, 2009][Holenstein2009] (Section 2.1 Lemma 2.1 eq. (2.4) p. 145, Section 8
  Lemma 8.6 p. 161, Section 9 Theorem 9.3 and Lemmas 9.4-9.6 pp. 164-166).
* Builds on `CslibFrontier.Probability.StatisticalDistance.OptimalCoupling` and
  `CslibFrontier.Probability.PMF.EventCalculus` authored by Samuel Schlesinger and Renfei Zhou, and
  `CslibFrontier.Probability.PMF.Event` authored by Josha Dekker, Devon Tuma, Kexing Ying,
  Samuel Schlesinger, and Renfei Zhou.
-/

public section

namespace Cslib.PCP

open Finset
open Cslib.Probability.PMF (pi conditionalSnd dist_map_le dist_bind_le dist_bind_pair
  exists_coupling_toReal_eq_dist)
open scoped BigOperators ENNReal Cslib.Probability.PMF

universe u v w

/-! ### Player relabeling for no-signaling strategies -/

namespace KPlayerNoSignalingStrategy

variable {P : Type u} {Q : P → Type v} {A : P → Type w}

/-- Relabel the player set of a no-signaling strategy along an equivalence `e : P' ≃ P`. -/
noncomputable def relabel {P' : Type*} (e : P' ≃ P) (S : KPlayerNoSignalingStrategy P Q A) :
    KPlayerNoSignalingStrategy P' (fun i => Q (e i)) (fun i => A (e i)) where
  answers q := (S.answers (Equiv.piCongrLeft Q e q)).map fun a i => a (e i)
  noSignaling := (KPlayerGame.isNoSignaling_iff _).mpr fun T q₁ q₂ hq => by
    let g : (∀ j : (e '' T), A j.val) → ∀ i : T, A (e i.val) :=
      fun b i => b ⟨e i.val, Set.mem_image_of_mem e i.property⟩
    have hfac (q : ∀ i : P', Q (e i)) :
        ((S.answers (Equiv.piCongrLeft Q e q)).map fun a i => a (e i)).map
          (fun a (i : T) => a i.val) =
        ((S.answers (Equiv.piCongrLeft Q e q)).map fun a (j : (e '' T)) => a j.val).map g := by
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    rw [hfac q₁, hfac q₂]
    refine congrArg (PMF.map g) ((KPlayerGame.isNoSignaling_iff S.answers).mp S.noSignaling
      (e '' T) _ _ ?_)
    rintro _ ⟨i, hi, rfl⟩
    simpa only [Equiv.piCongrLeft_apply_apply] using hq i hi

/-- Pointwise evaluation of `KPlayerNoSignalingStrategy.relabel`. -/
@[simp, scoped grind =]
theorem relabel_answers {P' : Type*} (e : P' ≃ P) (S : KPlayerNoSignalingStrategy P Q A)
    (q : ∀ i : P', Q (e i)) :
    (S.relabel e).answers q = (S.answers (Equiv.piCongrLeft Q e q)).map fun a i => a (e i) := by
  rw [relabel]

/-- Single-player marginal of a no-signaling strategy depends only on that player's question. -/
theorem answers_map_eval_eq (S : KPlayerNoSignalingStrategy P Q A) (i : P)
    {q₁ q₂ : ∀ j : P, Q j} (hi : q₁ i = q₂ i) :
    (S.answers q₁).map (fun a => a i) = (S.answers q₂).map (fun a => a i) := by
  have hS := (KPlayerGame.isNoSignaling_iff S.answers).mp S.noSignaling {i} q₁ q₂ fun j hj => by
    rw [Set.mem_singleton_iff.mp hj]
    exact hi
  simpa only [PMF.map_comp, Function.comp_def] using
    congrArg (PMF.map fun f : ∀ j : ({i} : Set P), A j.val => f ⟨i, rfl⟩) hS

end KPlayerNoSignalingStrategy

namespace KPlayerGame

variable {P : Type u} {Q : P → Type v} {A : P → Type w} (G : KPlayerGame P Q A)

/-- Player relabeling preserves no-signaling winning probabilities. -/
@[simp, scoped grind =]
theorem noSignalingWinProb_relabel {P' : Type*} (e : P' ≃ P)
    (S : KPlayerNoSignalingStrategy P Q A) :
    (G.relabel e).noSignalingWinProb (S.relabel e) = G.noSignalingWinProb S := by
  rw [noSignalingWinProb_eq, noSignalingWinProb_eq, answersWinProb_eq, answersWinProb_eq,
    relabel_questions, PMF.bind_map]
  simp only [Function.comp_def]
  have hlaw :
      (G.questions.bind fun q => ((S.relabel e).answers fun i => q (e i)).map
        (fun i => q (e i), ·)) =
      (G.questions.bind fun q => (S.answers q).map (q, ·)).map
        fun qa => (fun i => qa.1 (e i), fun i => qa.2 (e i)) := by
    simp only [KPlayerNoSignalingStrategy.relabel_answers, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    refine congrArg (PMF.bind G.questions) (funext fun q => ?_)
    have hq : Equiv.piCongrLeft Q e (fun i => q (e i)) = q :=
      (Equiv.piCongrLeft Q e).apply_symm_apply q
    rw [hq]
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  congr 2
  ext ⟨q, a⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, relabel_accepts]
  have hq : Equiv.piCongrLeft Q e (fun i => q (e i)) = q :=
    (Equiv.piCongrLeft Q e).apply_symm_apply q
  have ha : Equiv.piCongrLeft A e (fun i => a (e i)) = a :=
    (Equiv.piCongrLeft A e).apply_symm_apply a
  rw [hq, ha]

/-- Player relabeling preserves the no-signaling value. -/
@[simp, scoped grind =]
theorem noSignalingValue_relabel {P' : Type*} (e : P' ≃ P) :
    (G.relabel e).noSignalingValue = G.noSignalingValue := by
  refine le_antisymm ((G.relabel e).noSignalingValue_le G.noSignalingValue_nonneg fun S' => ?_)
    (G.noSignalingValue_le (G.relabel e).noSignalingValue_nonneg fun S =>
      G.noSignalingWinProb_relabel e S ▸ (G.relabel e).noSignalingWinProb_le_noSignalingValue _)
  let S : KPlayerNoSignalingStrategy P Q A :=
    { answers := fun q => (S'.answers fun i => q (e i)).map (Equiv.piCongrLeft A e)
      noSignaling := (isNoSignaling_iff _).mpr fun T q₁ q₂ hq => by
        let g : (∀ i : (e ⁻¹' T), A (e i.val)) → ∀ j : T, A j.val := fun b j =>
          (e.apply_symm_apply j.val) ▸
            b ⟨e.symm j.val, by simpa only [Set.mem_preimage, e.apply_symm_apply] using j.property⟩
        have hfac (q : ∀ j : P, Q j) :
            ((S'.answers fun i => q (e i)).map (Equiv.piCongrLeft A e)).map
              (fun a (j : T) => a j.val) =
            ((S'.answers fun i => q (e i)).map fun a (i : (e ⁻¹' T)) => a i.val).map g := by
          rw [PMF.map_comp, PMF.map_comp]
          refine congrArg (PMF.map · _) (funext fun a => funext fun ⟨j, hj⟩ => ?_)
          simp only [Function.comp_apply, g, Equiv.piCongrLeft_apply]
        rw [hfac q₁, hfac q₂]
        exact congrArg (PMF.map g) ((isNoSignaling_iff S'.answers).mp S'.noSignaling
          (e ⁻¹' T) _ _ fun i hi => hq (e i) hi) }
  have hS : S.relabel e = S' := by
    ext q
    simp only [KPlayerNoSignalingStrategy.relabel_answers, S, PMF.map_comp]
    have hq : (fun i => Equiv.piCongrLeft Q e q (e i)) = q :=
      funext fun i => Equiv.piCongrLeft_apply_apply Q e q i
    have ha : ((fun a i => a (e i)) ∘ Equiv.piCongrLeft A e) = id :=
      funext fun a => (Equiv.piCongrLeft A e).symm_apply_apply a
    rw [hq, ha, PMF.map_id]
  have hwin : (G.relabel e).noSignalingWinProb S' = G.noSignalingWinProb S := by
    rw [← hS, G.noSignalingWinProb_relabel e S]
  exact hwin ▸ G.noSignalingWinProb_le_noSignalingValue S

/-! ### Marginal adjustment preserving the complementary marginal (Holenstein Lemma 9.4) -/

section MarginalAdjustment

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Holenstein Lemma 9.4** ([Holenstein, Section 2.1 Lemma 2.1 eq. (2.4) and Section 9 Lemma 9.4,
pp. 145 and 165][Holenstein2009]): any finite joint distribution `P : PMF (α × β)` can have its
first marginal replaced by `μ : PMF α` while keeping its second marginal `P.map Prod.snd` unchanged,
at statistical distance at most `dist (P.map Prod.fst) μ`. -/
theorem exists_marginal_adjust_fst (P : PMF (α × β)) (μ : PMF α) :
    ∃ Q : PMF (α × β), Q.map Prod.fst = μ ∧ Q.map Prod.snd = P.map Prod.snd ∧
      dist P Q ≤ dist (P.map Prod.fst) μ := by
  obtain ⟨ω, hfst, hsnd, hdis⟩ := exists_coupling_toReal_eq_dist (P.map Prod.fst) μ
  let K : α → PMF α := conditionalSnd ω
  let T : PMF ((α × β) × (α × β)) := P.bind fun ab => (K ab.1).map fun a' => (ab, (a', ab.2))
  let Q : PMF (α × β) := T.map Prod.snd
  have hTfst : T.map Prod.fst = P := by
    rw [show T.map Prod.fst = P.bind fun ab => (K ab.1).map fun _ => id ab by
      simp only [T, PMF.map_bind, PMF.map_comp, Function.comp_def, id_eq]]
    exact (Cslib.Probability.PMF.bind_map_const P (fun ab => K ab.1) id).trans (PMF.map_id P)
  have hQeq : Q = P.bind fun ab => (K ab.1).map fun a' => (a', ab.2) := by
    simp only [Q, T, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hQfst : Q.map Prod.fst = μ := by
    have h1 : Q.map Prod.fst = (P.map Prod.fst).bind K := by
      simp only [hQeq, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_map]
      exact congrArg (PMF.bind P) (funext fun ab => PMF.map_id (K ab.1))
    rw [h1, ← hfst, ← Cslib.Probability.PMF.map_snd_bind_pair (ω.map Prod.fst) K,
      Cslib.Probability.PMF.bind_conditionalSnd ω, hsnd]
  have hQsnd : Q.map Prod.snd = P.map Prod.snd := by
    simpa only [hQeq, PMF.map_bind, PMF.map_comp, Function.comp_def] using
      Cslib.Probability.PMF.bind_map_const P (fun ab => K ab.1) Prod.snd
  have hTpair : T.map (fun p => (p.1.1, p.2.1)) = ω := by
    have h1 : T.map (fun p => (p.1.1, p.2.1)) =
        (P.map Prod.fst).bind fun a => (K a).map (a, ·) := by
      simp only [T, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_map]
    rw [h1, ← hfst]
    exact Cslib.Probability.PMF.bind_conditionalSnd ω
  have hTsub : (T.toOuterMeasure {p | p.1 ≠ p.2}).toReal ≤
      (ω.toOuterMeasure {q | q.1 ≠ q.2}).toReal := by
    rw [← hTpair, PMF.toOuterMeasure_map_apply]
    refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono_on_support T fun p hp hne => ?_
    simp only [T, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨ab, -, a', -, rfl⟩ := hp
    exact fun hEq => hne (Prod.ext hEq rfl)
  refine ⟨Q, hQfst, hQsnd, ?_⟩
  calc dist P Q = dist (T.map Prod.fst) (T.map Prod.snd) := by rw [hTfst]
    _ ≤ (T.toOuterMeasure {p | p.1 ≠ p.2}).toReal :=
        Cslib.Probability.PMF.dist_map_map_le T Prod.fst Prod.snd
    _ ≤ (ω.toOuterMeasure {q | q.1 ≠ q.2}).toReal := hTsub
    _ = dist (P.map Prod.fst) μ := hdis

/-- Symmetric form of Holenstein Lemma 9.4: adjust the second marginal of `P : PMF (α × β)` to `ν`
while keeping its first marginal `P.map Prod.fst` unchanged, at statistical distance at most
`dist (P.map Prod.snd) ν`. -/
theorem exists_marginal_adjust_snd (P : PMF (α × β)) (ν : PMF β) :
    ∃ Q : PMF (α × β), Q.map Prod.fst = P.map Prod.fst ∧ Q.map Prod.snd = ν ∧
      dist P Q ≤ dist (P.map Prod.snd) ν := by
  obtain ⟨Q', hfst, hsnd, hdist⟩ := exists_marginal_adjust_fst (P.map Prod.swap) ν
  refine ⟨Q'.map Prod.swap, ?_, ?_, ?_⟩
  · simpa only [PMF.map_comp, Function.comp_def, Prod.fst_swap, Prod.snd_swap] using hsnd
  · simpa only [PMF.map_comp, Function.comp_def, Prod.snd_swap] using hfst
  · have hP : (P.map Prod.swap).map Prod.swap = P := by
      rw [PMF.map_comp]
      change P.map id = P
      exact PMF.map_id P
    have hm : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := by
      rw [PMF.map_comp]
      rfl
    have hswap : dist ((P.map Prod.swap).map Prod.swap) (Q'.map Prod.swap) =
        dist (P.map Prod.swap) Q' :=
      Cslib.Probability.PMF.dist_map_of_injective _ _ Prod.swap_injective
    rw [← hm]
    conv_lhs => rw [← hP, hswap]
    exact hdist

end MarginalAdjustment

/-! ### Bipartite almost-no-signaling rounding (Holenstein Lemma 9.5) -/

section AlmostNoSignalingRounding

variable {Q : Fin 2 → Type u} {A : Fin 2 → Type v}

/-- Construct a two-player no-signaling strategy from a kernel whose player-`0` and player-`1`
answer marginals depend only on `q 0` and `q 1`, respectively. -/
private def mkTwoPlayerNoSignaling
    (ans : (∀ i : Fin 2, Q i) → PMF (∀ i : Fin 2, A i))
    (k₀ : Q 0 → PMF (A 0)) (k₁ : Q 1 → PMF (A 1))
    (h₀ : ∀ q, (ans q).map (fun a => a 0) = k₀ (q 0))
    (h₁ : ∀ q, (ans q).map (fun a => a 1) = k₁ (q 1)) :
    KPlayerNoSignalingStrategy (Fin 2) Q A :=
  KPlayerNoSignalingStrategy.ofSingleUpdate ans <| (isSingleUpdateNoSignaling_iff ans).mpr <| by
    intro i q x'
    fin_cases i
    · dsimp only [Fin.zero_eta]
      let e : A 1 → ∀ j : {j : Fin 2 // j ≠ 0}, A j.val :=
        fun b j => match j with | ⟨0, hne⟩ => absurd rfl hne | ⟨1, _⟩ => b
      have hfac (r : ∀ j : Fin 2, Q j) :
          (ans r).map (fun a (j : {j : Fin 2 // j ≠ 0}) => a j.val) =
            ((ans r).map fun a => a 1).map e := by
        rw [PMF.map_comp]
        exact congrArg (PMF.map · (ans r)) (funext fun a => funext fun ⟨j, hj⟩ => by
          fin_cases j
          · exact absurd rfl hj
          · rfl)
      rw [hfac q, hfac (Function.update q 0 x'), h₁ q, h₁ (Function.update q 0 x')]
      simp [Function.update]
    · dsimp only [Fin.mk_one]
      let e : A 0 → ∀ j : {j : Fin 2 // j ≠ 1}, A j.val :=
        fun a j => match j with | ⟨0, _⟩ => a | ⟨1, hne⟩ => absurd rfl hne
      have hfac (r : ∀ j : Fin 2, Q j) :
          (ans r).map (fun a (j : {j : Fin 2 // j ≠ 1}) => a j.val) =
            ((ans r).map fun a => a 0).map e := by
        rw [PMF.map_comp]
        exact congrArg (PMF.map · (ans r)) (funext fun a => funext fun ⟨j, hj⟩ => by
          fin_cases j
          · rfl
          · exact absurd rfl hj)
      rw [hfac q, hfac (Function.update q 1 x'), h₀ q, h₀ (Function.update q 1 x')]
      simp [Function.update]

/-- Pointwise bipartite rounding via two applications of Lemma 9.4: given any answer distribution
`p` on `∀ i : Fin 2, A i` and target player marginals `μ₀, μ₁`, there is a distribution with exact
marginals `μ₀, μ₁` within distance `dist (p.map (· 0)) μ₀ + dist (p.map (· 1)) μ₁`. -/
private theorem exists_bipartite_marginal_adjust [∀ i, Fintype (A i)]
    (p : PMF (∀ i : Fin 2, A i)) (μ₀ : PMF (A 0)) (μ₁ : PMF (A 1)) :
    ∃ r : PMF (∀ i : Fin 2, A i),
      r.map (fun a => a 0) = μ₀ ∧ r.map (fun a => a 1) = μ₁ ∧
      dist p r ≤ dist (p.map fun a => a 0) μ₀ + dist (p.map fun a => a 1) μ₁ := by
  let e := piFinTwoEquiv A
  obtain ⟨r₁, hr₁_fst, hr₁_snd, hd₁⟩ := exists_marginal_adjust_fst (p.map e) μ₀
  obtain ⟨r₂, hr₂_fst, hr₂_snd, hd₂⟩ := exists_marginal_adjust_snd r₁ μ₁
  refine ⟨r₂.map e.symm, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact hr₂_fst.trans hr₁_fst
  · rw [PMF.map_comp]
    exact hr₂_snd
  · have hp : p = (p.map e).map e.symm := by
      simp only [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]
    have hdist : dist p (r₂.map e.symm) = dist (p.map e) r₂ := by
      conv_lhs => rw [hp]
      exact Cslib.Probability.PMF.dist_map_of_injective _ _ e.symm.injective
    have hm₀ : (p.map e).map Prod.fst = p.map fun a => a 0 := by
      rw [PMF.map_comp]
      rfl
    have hm₁ : r₁.map Prod.snd = p.map fun a => a 1 := by
      rw [hr₁_snd, PMF.map_comp]
      rfl
    rw [hdist]
    calc dist (p.map e) r₂ ≤ dist (p.map e) r₁ + dist r₁ r₂ := dist_triangle _ _ _
      _ ≤ dist ((p.map e).map Prod.fst) μ₀ + dist (r₁.map Prod.snd) μ₁ := add_le_add hd₁ hd₂
      _ = dist (p.map fun a => a 0) μ₀ + dist (p.map fun a => a 1) μ₁ := by rw [hm₀, hm₁]

/-- Re-centering a pair-marginal bound from a reference first marginal `μ` onto `P.map Prod.fst`. -/
private theorem dist_map_pair_bind_marginal_le {α β γ : Type*} [Fintype α] [Fintype γ]
    (P : PMF (α × β)) (μ : PMF α) (f : β → γ) (k : α → PMF γ) {ε : ℝ}
    (h : dist (P.map fun ab => (ab.1, f ab.2)) (μ.bind fun x => (k x).map (x, ·)) ≤ ε) :
    dist (P.map Prod.fst) μ ≤ ε ∧
    dist (P.map fun ab => (ab.1, f ab.2))
      ((P.map Prod.fst).bind fun x => (k x).map (x, ·)) ≤ 2 * ε := by
  have hL : (P.map fun ab => (ab.1, f ab.2)).map Prod.fst = P.map Prod.fst := by
    rw [PMF.map_comp]
    rfl
  have hR : (μ.bind fun x => (k x).map (x, ·)).map Prod.fst = μ :=
    Cslib.Probability.PMF.map_fst_bind_pair μ k
  have hμ : dist (P.map Prod.fst) μ ≤ ε := by
    have hm := dist_map_le (P.map fun ab => (ab.1, f ab.2))
      (μ.bind fun x => (k x).map (x, ·)) Prod.fst
    rw [hL, hR] at hm
    exact hm.trans h
  refine ⟨hμ, ?_⟩
  have hkern : dist (μ.bind fun x => (k x).map (x, ·))
      ((P.map Prod.fst).bind fun x => (k x).map (x, ·)) ≤ dist μ (P.map Prod.fst) :=
    dist_bind_le μ (P.map Prod.fst) _
  linarith [dist_triangle (P.map fun ab => (ab.1, f ab.2)) (μ.bind fun x => (k x).map (x, ·))
    ((P.map Prod.fst).bind fun x => (k x).map (x, ·)), dist_comm μ (P.map Prod.fst)]

/-- **Holenstein Lemma 9.5** ([Holenstein, Section 9, Lemma 9.5, p. 165][Holenstein2009]): any
bipartite joint distribution `P` over question-answer pairs whose Alice and Bob marginals are within
statistical distances `ε₁` and `ε₂` of `μ · k₀` and `μ · k₁` can be rounded to an exact two-player
no-signaling strategy `S` with exact marginals `k₀, k₁` at statistical distance at most
`3 * ε₁ + 2 * ε₂`. -/
theorem exists_noSignaling_round [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (P : PMF ((∀ i : Fin 2, Q i) × (∀ i : Fin 2, A i))) (μ : PMF (∀ i : Fin 2, Q i))
    (k₀ : Q 0 → PMF (A 0)) (k₁ : Q 1 → PMF (A 1)) {ε₁ ε₂ : ℝ}
    (h₁ : dist (P.map fun qa => (qa.1, qa.2 0)) (μ.bind fun q => (k₀ (q 0)).map (q, ·)) ≤ ε₁)
    (h₂ : dist (P.map fun qa => (qa.1, qa.2 1)) (μ.bind fun q => (k₁ (q 1)).map (q, ·)) ≤ ε₂) :
    ∃ S : KPlayerNoSignalingStrategy (Fin 2) Q A,
      (∀ q, (S.answers q).map (fun a => a 0) = k₀ (q 0)) ∧
      (∀ q, (S.answers q).map (fun a => a 1) = k₁ (q 1)) ∧
      dist P (μ.bind fun q => (S.answers q).map (q, ·)) ≤ 3 * ε₁ + 2 * ε₂ := by
  let Pq := P.map Prod.fst
  choose ans hans₀ hans₁ hdist using fun q =>
    exists_bipartite_marginal_adjust (conditionalSnd P q) (k₀ (q 0)) (k₁ (q 1))
  let S := mkTwoPlayerNoSignaling ans k₀ k₁ hans₀ hans₁
  have hSans : S.answers = ans := KPlayerNoSignalingStrategy.ofSingleUpdate_answers ans _
  obtain ⟨hPqμ, hA⟩ := dist_map_pair_bind_marginal_le P μ (fun a => a 0) (fun q => k₀ (q 0)) h₁
  obtain ⟨-, hB⟩ := dist_map_pair_bind_marginal_le P μ (fun a => a 1) (fun q => k₁ (q 1)) h₂
  have hmid : dist P (Pq.bind fun q => (ans q).map (q, ·)) ≤ 2 * ε₁ + 2 * ε₂ := by
    have hsum : dist P (Pq.bind fun q => (ans q).map (q, ·)) =
        ∑ q, (Pq q).toReal * dist (conditionalSnd P q) (ans q) := by
      conv_lhs => rw [(Cslib.Probability.PMF.bind_conditionalSnd P).symm]
      exact dist_bind_pair Pq (conditionalSnd P) ans
    have hsum₀ := Cslib.Probability.PMF.dist_map_pair_bind_eq P (fun a => a 0) (fun q => k₀ (q 0))
    have hsum₁ := Cslib.Probability.PMF.dist_map_pair_bind_eq P (fun a => a 1) (fun q => k₁ (q 1))
    rw [hsum]
    calc ∑ q, (Pq q).toReal * dist (conditionalSnd P q) (ans q)
        ≤ ∑ q, (Pq q).toReal * (dist ((conditionalSnd P q).map fun a => a 0) (k₀ (q 0)) +
            dist ((conditionalSnd P q).map fun a => a 1) (k₁ (q 1))) :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hdist q) ENNReal.toReal_nonneg
      _ = (∑ q, (Pq q).toReal * dist ((conditionalSnd P q).map fun a => a 0) (k₀ (q 0))) +
            ∑ q, (Pq q).toReal * dist ((conditionalSnd P q).map fun a => a 1) (k₁ (q 1)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ 2 * ε₁ + 2 * ε₂ := add_le_add (hsum₀ ▸ hA) (hsum₁ ▸ hB)
  have htail : dist (Pq.bind fun q => (ans q).map (q, ·))
      (μ.bind fun q => (ans q).map (q, ·)) ≤ ε₁ :=
    (dist_bind_le Pq μ _).trans hPqμ
  refine ⟨S, hSans ▸ hans₀, hSans ▸ hans₁, ?_⟩
  rw [hSans]
  exact (dist_triangle P (Pq.bind fun q => (ans q).map (q, ·))
    (μ.bind fun q => (ans q).map (q, ·))).trans (by linarith)

end AlmostNoSignalingRounding

/-! ### Coordinate-subset winning events and probabilities for parallel repetition -/

section CoordinateEvents

variable {P : Type u} {Q : P → Type v} {A : P → Type w} (G : KPlayerGame P Q A)

/-- The joint question-answer transcript distribution of `G.pow n` played with answer kernel
`ans`. -/
noncomputable def powTranscript [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (ans : (∀ i : P, Fin n → Q i) → PMF (∀ i : P, Fin n → A i)) :
    PMF ((∀ i : P, Fin n → Q i) × (∀ i : P, Fin n → A i)) :=
  (G.pow n).questions.bind fun x => (ans x).map (x, ·)

/-- Unfolding equation for `KPlayerGame.powTranscript`. -/
@[scoped grind =]
theorem powTranscript_eq [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (ans : (∀ i : P, Fin n → Q i) → PMF (∀ i : P, Fin n → A i)) :
    G.powTranscript n ans = (G.pow n).questions.bind fun x => (ans x).map (x, ·) := by
  rw [powTranscript]

/-- The transcript event that `G` accepts every coordinate in `C : Finset (Fin n)`. -/
def powWinsOn (n : ℕ) (C : Finset (Fin n)) :
    Set ((∀ i : P, Fin n → Q i) × (∀ i : P, Fin n → A i)) :=
  {xa | ∀ r ∈ C, G.accepts (fun i => xa.1 i r) (fun i => xa.2 i r)}

/-- Membership characterization for `KPlayerGame.powWinsOn`. -/
@[simp, scoped grind =]
theorem mem_powWinsOn_iff (n : ℕ) (C : Finset (Fin n))
    (xa : (∀ i : P, Fin n → Q i) × (∀ i : P, Fin n → A i)) :
    xa ∈ G.powWinsOn n C ↔ ∀ r ∈ C, G.accepts (fun i => xa.1 i r) (fun i => xa.2 i r) := by
  rw [powWinsOn]
  rfl

/-- Probability that answer kernel `ans` wins every coordinate in `C` under `G.pow n`. -/
noncomputable def powWinProbOn [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (ans : (∀ i : P, Fin n → Q i) → PMF (∀ i : P, Fin n → A i)) (C : Finset (Fin n)) : ℝ :=
  ((G.powTranscript n ans).toOuterMeasure (G.powWinsOn n C)).toReal

/-- Unfolding equation for `KPlayerGame.powWinProbOn`. -/
@[scoped grind =]
theorem powWinProbOn_eq [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (ans : (∀ i : P, Fin n → Q i) → PMF (∀ i : P, Fin n → A i)) (C : Finset (Fin n)) :
    G.powWinProbOn n ans C = ((G.powTranscript n ans).toOuterMeasure (G.powWinsOn n C)).toReal := by
  rw [powWinProbOn]

/-- Winning the empty coordinate set has probability `1`. -/
@[simp, scoped grind =]
theorem powWinProbOn_empty [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (ans : (∀ i : P, Fin n → Q i) → PMF (∀ i : P, Fin n → A i)) :
    G.powWinProbOn n ans ∅ = 1 := by
  rw [powWinProbOn_eq, ENNReal.toReal_eq_one_iff, PMF.toOuterMeasure_apply_eq_one_iff]
  intro _ _
  simp

/-- Winning all coordinates equals `(G.pow n).answersWinProb ans`. -/
@[simp, scoped grind =]
theorem powWinProbOn_univ [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (ans : (∀ i : P, Fin n → Q i) → PMF (∀ i : P, Fin n → A i)) :
    G.powWinProbOn n ans Finset.univ = (G.pow n).answersWinProb ans := by
  rw [powWinProbOn_eq, powTranscript_eq, answersWinProb_eq]
  congr 2
  ext xa
  simp [pow_accepts]

/-- `powWinProbOn` is nonnegative. -/
theorem powWinProbOn_nonneg [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (ans : (∀ i : P, Fin n → Q i) → PMF (∀ i : P, Fin n → A i)) (C : Finset (Fin n)) :
    0 ≤ G.powWinProbOn n ans C :=
  ENNReal.toReal_nonneg

/-- `powWinProbOn` is at most `1`. -/
theorem powWinProbOn_le_one [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (ans : (∀ i : P, Fin n → Q i) → PMF (∀ i : P, Fin n → A i)) (C : Finset (Fin n)) :
    G.powWinProbOn n ans C ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

/-- Requiring more coordinates to win cannot increase `powWinProbOn`. -/
theorem powWinProbOn_anti [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (ans : (∀ i : P, Fin n → Q i) → PMF (∀ i : P, Fin n → A i))
    {C D : Finset (Fin n)} (hCD : C ⊆ D) :
    G.powWinProbOn n ans D ≤ G.powWinProbOn n ans C :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun _ h r hr => h r (hCD hr)

scoped grind_pattern powWinProbOn_nonneg => G.powWinProbOn n ans C
scoped grind_pattern powWinProbOn_le_one => G.powWinProbOn n ans C

end CoordinateEvents

/-! ### Single-step conditioning bound via `sum_dist_filter_sideJoint_le` (Holenstein Lemma 9.6) -/

section SingleStepConditioning

variable {Q : Fin 2 → Type u} {A : Fin 2 → Type v}

/-- Factorization of `(G.pow n).questions` into Alice's i.i.d. questions followed by Bob's
conditionally independent questions. -/
theorem pow_questions_eq_bind_conditionalSnd [∀ i, Finite (Q i)]
    (G : KPlayerGame (Fin 2) Q A) (n : ℕ) :
    (G.pow n).questions =
      (pi fun _ : Fin n => (G.questions.map fun q => (q 0, q 1)).map Prod.fst).bind fun xs =>
        (pi fun r : Fin n => conditionalSnd (G.questions.map fun q => (q 0, q 1)) (xs r)).map
          fun ys => (piFinTwoEquiv (fun i : Fin 2 => Fin n → Q i)).symm (xs, ys) := by
  let qPair := G.questions.map fun q => (q 0, q 1)
  have hpair_apply (q : ∀ i : Fin 2, Q i) : qPair (q 0, q 1) = G.questions q :=
    Cslib.Probability.PMF.map_apply_of_injective G.questions (piFinTwoEquiv Q).injective q
  ext x
  rw [pow_questions,
    Cslib.Probability.PMF.map_apply_of_injective _ (fun q₁ q₂ h => funext fun r => funext fun i =>
      congrFun (congrFun h i) r) (fun r i => x i r),
    Cslib.Probability.PMF.bind_map_apply_eq_of_unique _ (a₀ := x 0) (b₀ := x 1)
      ((piFinTwoEquiv (fun i : Fin 2 => Fin n → Q i)).symm_apply_apply x)]
  · simp only [Cslib.Probability.PMF.pi_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ =>
      ((Cslib.Probability.PMF.marginal_mul_conditionalSnd qPair (x 0 r) (x 1 r)).trans
        (hpair_apply fun i => x i r)).symm
  · intro a _ b _ h
    have h' := congrArg (piFinTwoEquiv (fun i : Fin 2 => Fin n → Q i)) h
    simp only [Equiv.apply_symm_apply] at h'
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

/-- Auxiliary `sideJoint` reconstruction of `G.powTranscript n S.answers` exposing Bob's free
questions `Y_{Cᶜ}` as conditionally independent coordinates given `(X, A, Y_C, f)` with trivial
side information `V = Unit`. -/
private theorem sideJoint_map_eq_powTranscript [∀ i, Fintype (Q i)] [∀ i, Finite (A i)]
    (G : KPlayerGame (Fin 2) Q A) {n : ℕ}
    (S : KPlayerNoSignalingStrategy (Fin 2) (fun i => Fin n → Q i) (fun i => Fin n → A i))
    (C : Finset (Fin n)) :
    let eQ := (piFinTwoEquiv (fun i : Fin 2 => Fin n → Q i)).symm
    let eA := (piFinTwoEquiv (fun i : Fin 2 => Fin n → A i)).symm
    let qPair := G.questions.map fun q => (q 0, q 1)
    let qY := fun x : Q 0 => conditionalSnd qPair x
    let ys₀ : Fin n → Q 1 := fun _ => G.questions.support_nonempty.choose 1
    let sA := fun xs : Fin n → Q 0 => (S.answers (eQ (xs, ys₀))).map fun a => a 0
    let sB := fun (xs : Fin n → Q 0) (ys : Fin n → Q 1) (as : Fin n → A 0) =>
      conditionalSnd ((S.answers (eQ (xs, ys))).map eA.symm) as
    let μ := (pi fun _ : Fin n => qPair.map Prod.fst).bind fun xs =>
      (sA xs).bind fun as => (pi fun i : {i // i ∈ C} => qY (xs i.val)).bind fun yC =>
        (pi fun ys : Fin n → Q 1 => sB xs ys as).map fun f => (xs, as, yC, f)
    let J := fun t : (Fin n → Q 0) × (Fin n → A 0) × ({i // i ∈ C} → Q 1) ×
        ((Fin n → Q 1) → Fin n → A 1) =>
      (pi fun j : {i // i ∉ C} => qY (t.1 j.val)).map (·, ())
    (Cslib.Probability.PMF.sideJoint μ J).map (fun (((xs, as, yC, f), _), yF) =>
      let ys := (Equiv.piEquivPiSubtypeProd (· ∈ C) (fun _ => Q 1)).symm (yC, yF)
      (eQ (xs, ys), eA (as, f ys))) = G.powTranscript n S.answers := by
  intro eQ eA qPair qY ys₀ sA sB μ J
  let combineY (yC : {i // i ∈ C} → Q 1) (yF : {i // i ∉ C} → Q 1) : Fin n → Q 1 :=
    (Equiv.piEquivPiSubtypeProd (· ∈ C) (fun _ => Q 1)).symm (yC, yF)
  have hns (xs : Fin n → Q 0) (ys : Fin n → Q 1) :
      (sA xs).bind (fun as => (sB xs ys as).map fun bs => eA (as, bs)) =
        S.answers (eQ (xs, ys)) := by
    have hrec := Cslib.Probability.PMF.bind_conditionalSnd ((S.answers (eQ (xs, ys))).map eA.symm)
    rw [show ((S.answers (eQ (xs, ys))).map eA.symm).map Prod.fst = sA xs from
      (PMF.map_comp _ _ _).trans (S.answers_map_eval_eq 0 rfl)] at hrec
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, Equiv.apply_symm_apply,
      show (fun x => x) = id from rfl, PMF.map_id] using congrArg (PMF.map eA) hrec
  rw [powTranscript_eq, pow_questions_eq_bind_conditionalSnd]
  simp only [μ, J, qPair, Cslib.Probability.PMF.sideJoint, PMF.map_bind, PMF.bind_bind,
    PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun xs => ?_)
  have hinner (as : Fin n → A 0) :
      ((pi fun i : {i // i ∈ C} => qY (xs i.val)).bind fun yC =>
        (pi fun ys : Fin n → Q 1 => sB xs ys as).bind fun f =>
          (pi fun j : {i // i ∉ C} => qY (xs j.val)).map fun yF =>
            (eQ (xs, combineY yC yF), eA (as, f (combineY yC yF)))) =
      (pi fun r : Fin n => qY (xs r)).bind fun ys =>
        (sB xs ys as).map fun bs => (eQ (xs, ys), eA (as, bs)) := by
    rw [Cslib.Probability.PMF.pi_eq_bind_map_piEquivPiSubtypeProd_symm (· ∈ C)
      (fun r : Fin n => qY (xs r)), PMF.bind_bind]
    have hcomm (yC : {i // i ∈ C} → Q 1) :
        ((pi fun ys : Fin n → Q 1 => sB xs ys as).bind fun f =>
          (pi fun j : {i // i ∉ C} => qY (xs j.val)).map fun yF =>
            (eQ (xs, combineY yC yF), eA (as, f (combineY yC yF)))) =
        (pi fun j : {i // i ∉ C} => qY (xs j.val)).bind fun yF =>
          (sB xs (combineY yC yF) as).map fun bs => (eQ (xs, combineY yC yF), eA (as, bs)) := by
      simp only [PMF.map]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun yF => by
        simpa only [PMF.map_comp, Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind] using
          congrArg (PMF.map fun bs => (eQ (xs, combineY yC yF), eA (as, bs)))
            (Cslib.Probability.PMF.pi_map_eval (fun ys : Fin n → Q 1 => sB xs ys as)
              (combineY yC yF)))
    simp_rw [hcomm, PMF.bind_map, Function.comp_def, combineY]
    convert rfl
  refine (congrArg (PMF.bind (sA xs)) (funext hinner)).trans ?_
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ys => ?_)
  rw [← hns xs ys]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rfl

/-- Bounding the average conditioning distance of Bob's free questions `Y_j` given `(X_j, A_j)`
via landed `sum_dist_filter_sideJoint_le` with trivial side information (`V = Unit`). -/
theorem sum_dist_filter_player0_cond_le [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (G : KPlayerGame (Fin 2) Q A) {n : ℕ}
    (S : KPlayerNoSignalingStrategy (Fin 2) (fun i => Fin n → Q i) (fun i => Fin n → A i))
    {C : Finset (Fin n)}
    (hC : ∃ z ∈ G.powWinsOn n C, z ∈ (G.powTranscript n S.answers).support) :
    let qPair := G.questions.map fun q => (q 0, q 1)
    let Qgame := (G.powTranscript n S.answers).filter (G.powWinsOn n C) hC
    ∑ j : {i // i ∉ C},
      dist (Qgame.map fun qa => (fun i => qa.1 i j.val, qa.2 0 j.val))
        ((Qgame.map fun qa => (qa.1 0 j.val, qa.2 0 j.val)).bind fun xa =>
          (conditionalSnd qPair xa.1).map fun y0 => ((piFinTwoEquiv Q).symm (xa.1, y0), xa.2)) ≤
      Real.sqrt (#Cᶜ * Real.log (1 / G.powWinProbOn n S.answers C) / 2) := by
  let eQ := (piFinTwoEquiv (fun i : Fin 2 => Fin n → Q i)).symm
  let eA := (piFinTwoEquiv (fun i : Fin 2 => Fin n → A i)).symm
  let qY (x : Q 0) := conditionalSnd (G.questions.map fun q => (q 0, q 1)) x
  let sA (xs : Fin n → Q 0) :=
    (S.answers (eQ (xs, fun _ => G.questions.support_nonempty.choose 1))).map fun a => a 0
  let sB (xs : Fin n → Q 0) (ys : Fin n → Q 1) (as : Fin n → A 0) :=
    conditionalSnd ((S.answers (eQ (xs, ys))).map eA.symm) as
  let T := (Fin n → Q 0) × (Fin n → A 0) × ({i // i ∈ C} → Q 1) × ((Fin n → Q 1) → Fin n → A 1)
  let : DecidableEq (Fin n → Q 1) := Classical.decEq _
  let μ : PMF T := (pi fun _ : Fin n => (G.questions.map fun q => (q 0, q 1)).map Prod.fst).bind
    fun xs => (sA xs).bind fun as => (pi fun i : {i // i ∈ C} => qY (xs i.val)).bind fun yC =>
      (pi fun ys : Fin n → Q 1 => sB xs ys as).map fun f => (xs, as, yC, f)
  let K (j : {i // i ∉ C}) (t : T) : PMF (Q 1) := qY (t.1 j.val)
  let J (t : T) : PMF (({i // i ∉ C} → Q 1) × Unit) := (pi fun j => K j t).map (·, ())
  let Φ (z : (T × Unit) × ({i // i ∉ C} → Q 1)) :=
    let ys := (Equiv.piEquivPiSubtypeProd (· ∈ C) (fun _ => Q 1)).symm (z.1.1.2.2.1, z.2)
    (eQ (z.1.1.1, ys), eA (z.1.1.2.1, z.1.1.2.2.2 ys))
  have hΦ : (Cslib.Probability.PMF.sideJoint μ J).map Φ = G.powTranscript n S.answers :=
    sideJoint_map_eq_powTranscript G S C
  have hW : ∃ z ∈ Φ ⁻¹' G.powWinsOn n C, z ∈ (Cslib.Probability.PMF.sideJoint μ J).support :=
    let ⟨qa, hqaW, hqaS⟩ := hC
    let ⟨z, hzS, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp (hΦ.symm ▸ hqaS)
    ⟨z, show Φ z ∈ G.powWinsOn n C from hz.symm ▸ hqaW, hzS⟩
  have hside := Cslib.Probability.PMF.sum_dist_filter_sideJoint_le μ K J
    (fun _ => (PMF.map_comp _ _ _).trans (PMF.map_id _)) (Φ ⁻¹' G.powWinsOn n C) hW
  rw [show Fintype.card {i // i ∉ C} = #Cᶜ by simp [← Finset.mem_compl], Fintype.card_unit,
    Nat.cast_one, show ((Cslib.Probability.PMF.sideJoint μ J).toOuterMeasure
      (Φ ⁻¹' G.powWinsOn n C)).toReal = G.powWinProbOn n S.answers C by
      rw [← PMF.toOuterMeasure_map_apply, hΦ, powWinProbOn_eq]] at hside
  have hfilt : ((Cslib.Probability.PMF.sideJoint μ J).filter (Φ ⁻¹' G.powWinsOn n C) hW).map Φ =
      (G.powTranscript n S.answers).filter (G.powWinsOn n C) hC :=
    (Cslib.Probability.PMF.filter_map _ Φ (G.powWinsOn n C) (hΦ.symm ▸ hC) hW).symm.trans (by
      congr 1)
  refine (Finset.sum_le_sum fun j _ => ?_).trans hside
  let proj (z : (T × Unit) × Q 1) : (∀ i : Fin 2, Q i) × A 0 :=
    ((piFinTwoEquiv Q).symm (z.1.1.1 j.val, z.2), z.1.1.2.1 j.val)
  rw [← show (((Cslib.Probability.PMF.sideJoint μ J).filter (Φ ⁻¹' G.powWinsOn n C) hW).map
        fun z => (z.1, z.2 j)).map proj =
      ((G.powTranscript n S.answers).filter (G.powWinsOn n C) hC).map
        fun qa => (fun i => qa.1 i j.val, qa.2 0 j.val) by
      rw [← hfilt, PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun ⟨⟨⟨xs, as, yC, f⟩, _⟩, yF⟩ =>
        Prod.ext (funext fun i => by
          fin_cases i
          · rfl
          · simp [proj, Φ, eQ, Equiv.piEquivPiSubtypeProd_symm_apply, j.property]) rfl),
    ← show ((((Cslib.Probability.PMF.sideJoint μ J).filter (Φ ⁻¹' G.powWinsOn n C) hW).map
        Prod.fst).bind fun s => (K j s.1).map (s, ·)).map proj =
      (((G.powTranscript n S.answers).filter (G.powWinsOn n C) hC).map
        fun qa => (qa.1 0 j.val, qa.2 0 j.val)).bind fun xa =>
        (qY xa.1).map fun y0 => ((piFinTwoEquiv Q).symm (xa.1, y0), xa.2) by
      rw [← hfilt, PMF.map_bind, PMF.bind_map, PMF.map_comp, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun _ => PMF.map_comp _ _ _)]
  exact dist_map_le _ _ proj

/-- Average distance of conditioned free-coordinate question pairs from `G.questions` via Raz's
lemma with side information (`sum_sq_dist_map_filter_le`). -/
theorem sum_dist_filter_questions_le [∀ i, Fintype (Q i)] [∀ i, Finite (A i)]
    (G : KPlayerGame (Fin 2) Q A) {n : ℕ}
    (ans : (∀ i : Fin 2, Fin n → Q i) → PMF (∀ i : Fin 2, Fin n → A i)) {C : Finset (Fin n)}
    (hC : ∃ z ∈ G.powWinsOn n C, z ∈ (G.powTranscript n ans).support) :
    ∑ j : {i // i ∉ C},
      dist (((G.powTranscript n ans).filter (G.powWinsOn n C) hC).map fun qa i => qa.1 i j.val)
        G.questions ≤
      Real.sqrt (#Cᶜ * Real.log (1 / G.powWinProbOn n ans C) / 2) := by
  let fwd : ((∀ i : Fin 2, Fin n → Q i) × (∀ i : Fin 2, Fin n → A i)) →
      ((Fin n → ∀ i : Fin 2, Q i) × (∀ i : Fin 2, Fin n → A i)) :=
    fun qa => (fun r i => qa.1 i r, qa.2)
  let bwd : ((Fin n → ∀ i : Fin 2, Q i) × (∀ i : Fin 2, Fin n → A i)) →
      ((∀ i : Fin 2, Fin n → Q i) × (∀ i : Fin 2, Fin n → A i)) :=
    fun qa => (fun i r => qa.1 r i, qa.2)
  let J := (G.powTranscript n ans).map fwd
  have hJ : J.map Prod.fst = pi fun _ : Fin n => G.questions := by
    have h1 := Cslib.Probability.PMF.bind_map_const (pi fun _ : Fin n => G.questions)
      (fun q => ans fun i r => q r i) id
    rw [PMF.map_id] at h1
    rw [← h1]
    simp only [J, powTranscript_eq, pow_questions, PMF.map_comp, PMF.map_bind, PMF.bind_map,
      Function.comp_def, fwd, id_eq]
  have hW : ∃ z ∈ bwd ⁻¹' G.powWinsOn n C, z ∈ J.support := by
    obtain ⟨qa, h1, h2⟩ := hC
    exact ⟨fwd qa, h1, (PMF.mem_support_map_iff _ _ _).mpr ⟨qa, h2, rfl⟩⟩
  have hraz := Cslib.Probability.PMF.sum_sq_dist_map_filter_le (fun _ : Fin n => G.questions) J hJ
    (bwd ⁻¹' G.powWinsOn n C) hW
  have hprob : (J.toOuterMeasure (bwd ⁻¹' G.powWinsOn n C)).toReal = G.powWinProbOn n ans C := by
    rw [PMF.toOuterMeasure_map_apply, show fwd ⁻¹' (bwd ⁻¹' G.powWinsOn n C) = G.powWinsOn n C from
      rfl, powWinProbOn_eq]
  have hfilt : J.filter (bwd ⁻¹' G.powWinsOn n C) hW =
      ((G.powTranscript n ans).filter (G.powWinsOn n C) hC).map fwd :=
    Cslib.Probability.PMF.filter_map (G.powTranscript n ans) fwd (bwd ⁻¹' G.powWinsOn n C) hW hC
  rw [hprob, hfilt] at hraz
  set Qgame := (G.powTranscript n ans).filter (G.powWinsOn n C) hC
  have hsub : ∑ j : {i // i ∉ C},
      dist (Qgame.map fun qa i => qa.1 i j.val) G.questions ^ 2 ≤
      Real.log (1 / G.powWinProbOn n ans C) / 2 := by
    rw [(Finset.sum_subtype Cᶜ (fun _ => Finset.mem_compl)
      (fun r => dist (Qgame.map fun qa i => qa.1 i r) G.questions ^ 2)).symm]
    refine (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
      ((Finset.sum_congr rfl fun r _ => by
        rw [PMF.map_comp]
        rfl).le.trans hraz)
  refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := univ)).trans ?_)
  rw [show (#(univ : Finset {i // i ∉ C}) : ℝ) = #Cᶜ by simp [← Finset.mem_compl], mul_div_assoc]
  gcongr

/-- Combined player-`0` almost-no-signaling error across free coordinates `j ∉ C`: triangle
inequality combining `sum_dist_filter_player0_cond_le` and `sum_dist_filter_questions_le`. -/
theorem sum_dist_filter_player0_le [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (G : KPlayerGame (Fin 2) Q A) {n : ℕ}
    (S : KPlayerNoSignalingStrategy (Fin 2) (fun i => Fin n → Q i) (fun i => Fin n → A i))
    {C : Finset (Fin n)}
    (hC : ∃ z ∈ G.powWinsOn n C, z ∈ (G.powTranscript n S.answers).support) :
    let Qgame := (G.powTranscript n S.answers).filter (G.powWinsOn n C) hC
    let k₀ (j : {i // i ∉ C}) (x0 : Q 0) : PMF (A 0) :=
      conditionalSnd (Qgame.map fun qa => (qa.1 0 j.val, qa.2 0 j.val)) x0
    ∑ j : {i // i ∉ C},
      dist (Qgame.map fun qa => (fun i => qa.1 i j.val, qa.2 0 j.val))
        (G.questions.bind fun q => (k₀ j (q 0)).map (q, ·)) ≤
      2 * Real.sqrt (#Cᶜ * Real.log (1 / G.powWinProbOn n S.answers C) / 2) := by
  let qPair := G.questions.map fun q => (q 0, q 1)
  let Qgame := (G.powTranscript n S.answers).filter (G.powWinsOn n C) hC
  let k₀ (j : {i // i ∉ C}) (x0 : Q 0) : PMF (A 0) :=
    conditionalSnd (Qgame.map fun qa => (qa.1 0 j.val, qa.2 0 j.val)) x0
  have hG : G.questions = (G.questions.map fun q => q 0).bind fun x0 =>
      (conditionalSnd qPair x0).map fun y0 => (piFinTwoEquiv Q).symm (x0, y0) := by
    have hrec := congrArg (PMF.map (piFinTwoEquiv Q).symm)
      (Cslib.Probability.PMF.bind_conditionalSnd qPair)
    simp only [qPair, PMF.map_bind, PMF.map_comp, Function.comp_def] at hrec
    simpa only [show (fun q : ∀ i : Fin 2, Q i => (piFinTwoEquiv Q).symm (q 0, q 1)) = id from
      funext fun q => (piFinTwoEquiv Q).symm_apply_apply q, PMF.map_id] using hrec.symm
  have htri (j : {i // i ∉ C}) :
      dist ((Qgame.map fun qa => (qa.1 0 j.val, qa.2 0 j.val)).bind fun xa =>
          (conditionalSnd qPair xa.1).map fun y0 => ((piFinTwoEquiv Q).symm (xa.1, y0), xa.2))
        (G.questions.bind fun q => (k₀ j (q 0)).map (q, ·)) ≤
      dist (Qgame.map fun qa i => qa.1 i j.val) G.questions := by
    let ker (x0 : Q 0) : PMF ((∀ i : Fin 2, Q i) × A 0) :=
      (conditionalSnd qPair x0).bind fun y0 =>
        (k₀ j x0).map fun a0 => ((piFinTwoEquiv Q).symm (x0, y0), a0)
    have hL : ((Qgame.map fun qa => (qa.1 0 j.val, qa.2 0 j.val)).bind fun xa =>
          (conditionalSnd qPair xa.1).map fun y0 => ((piFinTwoEquiv Q).symm (xa.1, y0), xa.2)) =
        (Qgame.map fun qa => qa.1 0 j.val).bind ker := by
      rw [← Cslib.Probability.PMF.bind_conditionalSnd
        (Qgame.map fun qa => (qa.1 0 j.val, qa.2 0 j.val)), PMF.map_comp, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun x0 => ?_)
      simp only [ker, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      exact PMF.bind_comm (k₀ j x0) (conditionalSnd qPair x0) _
    have hR : (G.questions.bind fun q => (k₀ j (q 0)).map (q, ·)) =
        (G.questions.map fun q => q 0).bind ker := by
      conv_lhs => rw [hG]
      simp only [ker, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rfl
    rw [hL, hR]
    refine (dist_bind_le _ _ ker).trans ?_
    have hdm := dist_map_le (Qgame.map fun qa i => qa.1 i j.val) G.questions (fun q => q 0)
    rwa [show (Qgame.map fun qa i => qa.1 i j.val).map (fun q => q 0) =
      Qgame.map fun qa => qa.1 0 j.val from PMF.map_comp _ _ _] at hdm
  have hsum : ∑ j : {i // i ∉ C},
      dist (Qgame.map fun qa => (fun i => qa.1 i j.val, qa.2 0 j.val))
        (G.questions.bind fun q => (k₀ j (q 0)).map (q, ·)) ≤
      (∑ j : {i // i ∉ C},
        dist (Qgame.map fun qa => (fun i => qa.1 i j.val, qa.2 0 j.val))
          ((Qgame.map fun qa => (qa.1 0 j.val, qa.2 0 j.val)).bind fun xa =>
            (conditionalSnd qPair xa.1).map fun y0 => ((piFinTwoEquiv Q).symm (xa.1, y0), xa.2))) +
      ∑ j : {i // i ∉ C}, dist (Qgame.map fun qa i => qa.1 i j.val) G.questions := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      linarith [dist_triangle
        (Qgame.map fun qa => (fun i => qa.1 i j.val, qa.2 0 j.val))
        ((Qgame.map fun qa => (qa.1 0 j.val, qa.2 0 j.val)).bind fun xa =>
          (conditionalSnd qPair xa.1).map fun y0 => ((piFinTwoEquiv Q).symm (xa.1, y0), xa.2))
        (G.questions.bind fun q => (k₀ j (q 0)).map (q, ·)), htri j]
  linarith [hsum, sum_dist_filter_player0_cond_le G S hC,
    sum_dist_filter_questions_le G S.answers hC]

/-- Symmetric player-`1` almost-no-signaling error across free coordinates `j ∉ C`, obtained from
`sum_dist_filter_player0_le` by relabeling players along `Equiv.swap 0 1`. -/
theorem sum_dist_filter_player1_le [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (G : KPlayerGame (Fin 2) Q A) {n : ℕ}
    (S : KPlayerNoSignalingStrategy (Fin 2) (fun i => Fin n → Q i) (fun i => Fin n → A i))
    {C : Finset (Fin n)}
    (hC : ∃ z ∈ G.powWinsOn n C, z ∈ (G.powTranscript n S.answers).support) :
    let Qgame := (G.powTranscript n S.answers).filter (G.powWinsOn n C) hC
    let k₁ (j : {i // i ∉ C}) (y0 : Q 1) : PMF (A 1) :=
      conditionalSnd (Qgame.map fun qa => (qa.1 1 j.val, qa.2 1 j.val)) y0
    ∑ j : {i // i ∉ C},
      dist (Qgame.map fun qa => (fun i => qa.1 i j.val, qa.2 1 j.val))
        (G.questions.bind fun q => (k₁ j (q 1)).map (q, ·)) ≤
      2 * Real.sqrt (#Cᶜ * Real.log (1 / G.powWinProbOn n S.answers C) / 2) := by
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let G' := G.relabel e
  let S' := S.relabel e
  let swT : ((∀ i : Fin 2, Fin n → Q i) × (∀ i : Fin 2, Fin n → A i)) →
      ((∀ i : Fin 2, Fin n → Q (e i)) × (∀ i : Fin 2, Fin n → A (e i))) :=
    fun qa => (fun i => qa.1 (e i), fun i => qa.2 (e i))
  have htr : G'.powTranscript n S'.answers = (G.powTranscript n S.answers).map swT := by
    simp only [powTranscript_eq, pow_questions, relabel_questions, G', S',
      KPlayerNoSignalingStrategy.relabel_answers, Cslib.Probability.PMF.pi_map, PMF.map_bind,
      PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind (pi fun _ : Fin n => G.questions)) (funext fun q => ?_)
    rw [show Equiv.piCongrLeft (fun i => Fin n → Q i) e (fun i r => q r (e i)) = fun i r => q r i
      from (Equiv.piCongrLeft (fun i => Fin n → Q i) e).apply_symm_apply (fun i r => q r i)]
  have hpre : swT ⁻¹' G'.powWinsOn n C = G.powWinsOn n C := by
    ext ⟨x, a⟩
    simp only [Set.mem_preimage, mem_powWinsOn_iff, G', relabel_accepts, swT]
    refine forall₂_congr fun r _ => ?_
    rw [show Equiv.piCongrLeft Q e (fun i => x (e i) r) = fun i => x i r from
        (Equiv.piCongrLeft Q e).apply_symm_apply (fun i => x i r),
      show Equiv.piCongrLeft A e (fun i => a (e i) r) = fun i => a i r from
        (Equiv.piCongrLeft A e).apply_symm_apply (fun i => a i r)]
  have hC' : ∃ z ∈ G'.powWinsOn n C, z ∈ (G'.powTranscript n S'.answers).support := by
    obtain ⟨qa, h1, h2⟩ := hC
    exact ⟨swT qa, (Set.ext_iff.mp hpre qa).mpr h1,
      htr ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨qa, h2, rfl⟩⟩
  have hprob : G'.powWinProbOn n S'.answers C = G.powWinProbOn n S.answers C := by
    rw [powWinProbOn_eq, powWinProbOn_eq, htr, PMF.toOuterMeasure_map_apply, hpre]
  have hfilt : (G'.powTranscript n S'.answers).filter (G'.powWinsOn n C) hC' =
      ((G.powTranscript n S.answers).filter (G.powWinsOn n C) hC).map swT :=
    (by congr 1 : _ = ((G.powTranscript n S.answers).map swT).filter _ (htr ▸ hC')).trans
      ((Cslib.Probability.PMF.filter_map _ swT _ (htr ▸ hC') (hpre.symm ▸ hC)).trans (by congr 2))
  have hbound := hprob ▸ sum_dist_filter_player0_le G' S' hC'
  refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans hbound
  let mapQ : ((∀ i : Fin 2, Q i) × A 1) → ((∀ i : Fin 2, Q (e i)) × A (e 0)) :=
    fun qa => (fun i => qa.1 (e i), qa.2)
  have hinj : Function.Injective mapQ := fun ⟨q₁, a₁⟩ ⟨q₂, a₂⟩ h =>
    Prod.ext ((Equiv.piCongrLeft Q e).symm.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  rw [← Cslib.Probability.PMF.dist_map_of_injective _ _ hinj]
  congr 1
  · rw [hfilt, PMF.map_comp, PMF.map_comp]
    rfl
  · rw [hfilt, relabel_questions, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind G.questions) (funext fun q => ?_)
    have hk : ((G.powTranscript n S.answers).filter (G.powWinsOn n C) hC).map
          (fun qa => (qa.1 1 j.val, qa.2 1 j.val)) =
        (((G.powTranscript n S.answers).filter (G.powWinsOn n C) hC).map swT).map
          (fun qa => (qa.1 0 j.val, qa.2 0 j.val)) := by
      rw [PMF.map_comp]
      rfl
    simp only [PMF.map_comp, Function.comp_def, mapQ, ← hk]
    rfl

/-- **Holenstein Lemma 9.6** ([Holenstein, Section 9, Lemma 9.6, p. 166][Holenstein2009]),
multiplied out so it never divides by `Pr[W_C]`: for any finite two-player game `G`, any
no-signaling strategy `S` of `G.pow n`, and any proper coordinate subset `C ≠ Finset.univ`, there
exists a free coordinate `j ∉ C` such that
`Pr[W_{C ∪ {j}}] ≤ Pr[W_C] (v_ns(G) + 5 √2 √(ln (1 / Pr[W_C]) / (n - #C)))`. -/
theorem exists_powWinProbOn_insert_le_noSignaling [∀ i, Finite (Q i)] [∀ i, Finite (A i)]
    (G : KPlayerGame (Fin 2) Q A) {n : ℕ}
    (S : KPlayerNoSignalingStrategy (Fin 2) (fun i => Fin n → Q i) (fun i => Fin n → A i))
    {C : Finset (Fin n)} (hCu : C ≠ Finset.univ) :
    ∃ j ∉ C, G.powWinProbOn n S.answers (insert j C) ≤ G.powWinProbOn n S.answers C *
      (G.noSignalingValue + 5 * Real.sqrt 2 *
        Real.sqrt (Real.log (1 / G.powWinProbOn n S.answers C) / (n - #C))) := by
  have := fun i => Fintype.ofFinite (Q i)
  have := fun i => Fintype.ofFinite (A i)
  have hne : Cᶜ.Nonempty := (Finset.compl_ne_univ_iff_nonempty Cᶜ).mp (by rwa [compl_compl])
  rcases (G.powWinProbOn_nonneg n S.answers C).eq_or_lt with hp | hp
  · obtain ⟨j, hj⟩ := hne
    exact ⟨j, Finset.mem_compl.mp hj, by
      rw [← hp, zero_mul]
      exact hp ▸ G.powWinProbOn_anti n S.answers (Finset.subset_insert j C)⟩
  have hC : ∃ z ∈ G.powWinsOn n C, z ∈ (G.powTranscript n S.answers).support :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hp
  let Qgame := (G.powTranscript n S.answers).filter (G.powWinsOn n C) hC
  let k₀ (j : {i // i ∉ C}) := conditionalSnd (Qgame.map fun qa => (qa.1 0 j.val, qa.2 0 j.val))
  let k₁ (j : {i // i ∉ C}) := conditionalSnd (Qgame.map fun qa => (qa.1 1 j.val, qa.2 1 j.val))
  let ε₁ (j : {i // i ∉ C}) := dist (Qgame.map fun qa => (fun i => qa.1 i j.val, qa.2 0 j.val))
    (G.questions.bind fun q => (k₀ j (q 0)).map (q, ·))
  let ε₂ (j : {i // i ∉ C}) := dist (Qgame.map fun qa => (fun i => qa.1 i j.val, qa.2 1 j.val))
    (G.questions.bind fun q => (k₁ j (q 1)).map (q, ·))
  have hk : (0 : ℝ) < #Cᶜ := by exact_mod_cast Finset.card_pos.mpr hne
  have hcard : Fintype.card {i // i ∉ C} = #Cᶜ := by simp [← Finset.mem_compl]
  have hfree : (univ : Finset {i // i ∉ C}).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (hcard ▸ Finset.card_pos.mpr hne))
  have hsum : ∑ j : {i // i ∉ C}, (3 * ε₁ j + 2 * ε₂ j) ≤
      #(univ : Finset {i // i ∉ C}) * (5 * Real.sqrt 2 *
        Real.sqrt (Real.log (1 / G.powWinProbOn n S.answers C) / #Cᶜ)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.card_univ, hcard]
    have h1 := sum_dist_filter_player0_le G S hC
    have h2 := sum_dist_filter_player1_le G S hC
    have hL : 0 ≤ Real.log (1 / G.powWinProbOn n S.answers C) :=
      Real.log_nonneg ((one_le_div hp).mpr (G.powWinProbOn_le_one n S.answers C))
    have hsq : 10 * Real.sqrt (#Cᶜ * Real.log (1 / G.powWinProbOn n S.answers C) / 2) =
        #Cᶜ * (5 * Real.sqrt 2 *
          Real.sqrt (Real.log (1 / G.powWinProbOn n S.answers C) / #Cᶜ)) := by
      rw [Real.sqrt_div' _ zero_le_two, Real.sqrt_mul hk.le, Real.sqrt_div hL]
      field_simp [show Real.sqrt 2 ≠ 0 by positivity, show Real.sqrt #Cᶜ ≠ 0 by positivity]
      rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hk.le]
      ring
    linarith
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le_card_mul hfree hsum
  let Pj := Qgame.map fun qa => (fun i => qa.1 i j.val, fun i => qa.2 i j.val)
  obtain ⟨Sj, -, -, hSj⟩ := exists_noSignaling_round Pj G.questions (k₀ j) (k₁ j)
    (show dist (Pj.map fun qa => (qa.1, qa.2 0)) _ ≤ ε₁ j from
      le_of_eq (congrArg (dist · _) (PMF.map_comp _ _ _)))
    (show dist (Pj.map fun qa => (qa.1, qa.2 1)) _ ≤ ε₂ j from
      le_of_eq (congrArg (dist · _) (PMF.map_comp _ _ _)))
  have hdiff := (abs_le.mp (Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist Pj
    (G.questions.bind fun q => (Sj.answers q).map (q, ·)) {qa | G.accepts qa.1 qa.2})).2
  have hmul_eq : (Pj.toOuterMeasure {qa | G.accepts qa.1 qa.2}).toReal *
      G.powWinProbOn n S.answers C = G.powWinProbOn n S.answers (insert j.val C) := by
    rw [powWinProbOn_eq, powWinProbOn_eq, ← ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_filter_mul_eq_inter]
    congr 2
    ext qa
    simp [and_comm]
  refine ⟨j.val, j.property, ?_⟩
  rw [← show (#Cᶜ : ℝ) = n - #C by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using Finset.card_le_univ C)],
    ← hmul_eq, mul_comm]
  have hSj_le := G.noSignalingWinProb_le_noSignalingValue Sj
  rw [noSignalingWinProb_eq, answersWinProb_eq] at hSj_le
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le

end SingleStepConditioning

/-! ### `L = 0` recursion (Holenstein Lemma 8.6) and Theorem 9.3 -/

section RecursionAndTheorem

/-- **Holenstein's `L = 0` recursion** ([Holenstein, Section 8, Lemma 8.6, p. 161][Holenstein2009]),
proved directly via `ParallelRepetition.le_pow_of_step`: if `p 0 = 1`, `p` is nonnegative and
nonincreasing, `0 ≤ v ≤ 1`, `0 ≤ C` with `C ^ 2 ≤ 50`, and every step satisfies
`p (m + 1) ≤ p m * (v + C * √(ln (1 / p m) / (n - m)))`, then
`p n ≤ (1 - (1 - v) ^ 2 / 1000) ^ n`. -/
theorem noSignaling_le_pow_of_step {v C : ℝ} {n : ℕ} {p : ℕ → ℝ}
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hC : C ^ 2 ≤ 50)
    (hp0 : p 0 = 1) (hnn : ∀ m, 0 ≤ p m) (hmono : ∀ m, p (m + 1) ≤ p m)
    (hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + C * Real.sqrt (Real.log (1 / p m) / (n - m)))) :
    p n ≤ (1 - (1 - v) ^ 2 / 1000) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hp0]
  have hanti : Antitone p := antitone_nat_of_succ_le hmono
  have hp1 : p 1 ≤ v := by simpa [hp0] using hstep 0 hn
  set u := 1 - v with hu
  have hu0 : 0 ≤ u := sub_nonneg.mpr hv1
  have hu1 : u ≤ 1 := sub_le_self _ hv
  have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
  rcases le_or_gt (u * (n : ℝ)) 1000 with hsmall | hbig
  · have hbern := one_add_mul_le_pow (a := -(u ^ 2 / 1000)) (by linarith) n
    rw [← sub_eq_add_neg] at hbern
    have h1 : 1 - u ≤ 1 + (n : ℝ) * -(u ^ 2 / 1000) := by
      rw [show (n : ℝ) * -(u ^ 2 / 1000) = -(u * (u * (n : ℝ))) / 1000 by ring]
      nlinarith
    exact (hanti hn).trans (hp1.trans (by linarith))
  have hupos : 0 < u := hu0.lt_of_ne fun h => by
    rw [← h, zero_mul] at hbig
    norm_num at hbig
  set b := 1 - u / 2 with hb
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have hlogb : Real.log (1 / b) ≤ u :=
    (Real.log_le_sub_one_of_pos (one_div_pos.mpr hb0)).trans <| by
      linarith [(div_le_iff₀ hb0).mpr (by nlinarith : (1 : ℝ) ≤ (1 + u) * b)]
  set M := ⌊u * (n : ℝ) / 210⌋₊
  have hMle : (M : ℝ) ≤ u * (n : ℝ) / 210 := Nat.floor_le (by positivity)
  have hMgt : u * (n : ℝ) / 210 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hun : u * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg n) hu1
  have hMn : M ≤ n := Nat.cast_le (α := ℝ).mp (by linarith)
  have hpM : p M ≤ b ^ M := ParallelRepetition.le_pow_of_step (v := v) (C := C) (L := 0)
    hb0 (by linarith) hp0 hnn hmono (by simpa only [mul_zero, zero_add] using hstep) hMn
    fun m _ hmM _ => by
      have hm1 : (m : ℝ) + 1 ≤ M := by exact_mod_cast hmM
      have hlog_nn : 0 ≤ Real.log (1 / b) := Real.log_nonneg ((one_le_div hb0).mpr hb1.le)
      have h1 : ((m : ℝ) + 1) * Real.log (1 / b) ≤ (u * (n : ℝ) / 210) * u :=
        mul_le_mul (hm1.trans hMle) hlogb hlog_nn (by positivity)
      have h2 := mul_le_mul hC h1 (mul_nonneg (by positivity) hlog_nn) (by norm_num)
      have hbv : (b - v) ^ 2 = u ^ 2 / 4 := by
        simp only [b, u]
        ring
      rw [mul_zero, zero_add, hbv]
      nlinarith [show (0 : ℝ) ≤ u ^ 2 by positivity]
  have hbern : b ^ (u / 300) ≤ 1 - u ^ 2 / 1000 := by
    have h := rpow_one_add_le_one_add_mul_self (s := -(u / 2)) (by linarith)
      (by positivity : (0 : ℝ) ≤ u / 300) (by linarith : u / 300 ≤ 1)
    rw [← sub_eq_add_neg, ← hb] at h
    linarith [show u / 300 * -(u / 2) = -(u ^ 2 / 600) by ring,
      show (0 : ℝ) ≤ u ^ 2 by positivity]
  have hpow : b ^ M ≤ (1 - u ^ 2 / 1000) ^ n := by
    calc b ^ M = b ^ (M : ℝ) := (Real.rpow_natCast b M).symm
      _ ≤ b ^ (u / 300 * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le (by linarith)
      _ = (b ^ (u / 300)) ^ n := by rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
      _ ≤ (1 - u ^ 2 / 1000) ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hb0.le _) hbern n
  exact (hanti hMn).trans (hpM.trans hpow)

variable {Q : Fin 2 → Type u} {A : Fin 2 → Type v}

/-- **Holenstein Theorem 9.3 (strategy form)** ([Holenstein, Section 9, Theorem 9.3,
p. 164][Holenstein2009]): every no-signaling strategy `S` for the `n`-fold parallel repetition of a
finite two-player game `G` wins with probability at most `(1 - (1 - G.noSignalingValue) ^ 2 /
1000) ^ n`. -/
theorem noSignalingWinProb_pow_le [∀ i, Finite (Q i)] [∀ i, Finite (A i)]
    (G : KPlayerGame (Fin 2) Q A) (n : ℕ)
    (S : KPlayerNoSignalingStrategy (Fin 2) (fun i => Fin n → Q i) (fun i => Fin n → A i)) :
    (G.pow n).noSignalingWinProb S ≤ (1 - (1 - G.noSignalingValue) ^ 2 / 1000) ^ n := by
  obtain ⟨p, hp0, hpn, hCmem, hmono, hstep⟩ := ParallelRepetition.exists_antitone_chain
    (G.powWinProbOn n S.answers)
    (fun m x => x * (G.noSignalingValue + 5 * Real.sqrt 2 *
      Real.sqrt (Real.log (1 / x) / (n - m))))
    (fun _ _ h => G.powWinProbOn_anti n S.answers h)
    (fun C hC => G.exists_powWinProbOn_insert_le_noSignaling S
      ((Finset.card_lt_iff_ne_univ C).mp (by simpa [Fintype.card_fin] using hC)))
  have hnn (m : ℕ) : 0 ≤ p m := by
    obtain ⟨C, hC⟩ := hCmem m
    rw [hC]
    exact G.powWinProbOn_nonneg n S.answers C
  have hCsq : (5 * Real.sqrt 2) ^ 2 ≤ 50 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hrec := noSignaling_le_pow_of_step G.noSignalingValue_nonneg G.noSignalingValue_le_one
    hCsq (hp0.trans (G.powWinProbOn_empty n S.answers)) hnn hmono hstep
  simpa only [hpn, G.powWinProbOn_univ n S.answers, ← noSignalingWinProb_eq] using hrec

/-- **Holenstein Theorem 9.3** ([Holenstein, Section 9, Theorem 9.3, p. 164][Holenstein2009]): for
every finite two-player one-round game `G : KPlayerGame (Fin 2) Q A` and every `n : ℕ`,
`(G.pow n).noSignalingValue ≤ (1 - (1 - G.noSignalingValue) ^ 2 / 1000) ^ n`. -/
theorem noSignalingValue_pow_le [∀ i, Finite (Q i)] [∀ i, Finite (A i)]
    (G : KPlayerGame (Fin 2) Q A) (n : ℕ) :
    (G.pow n).noSignalingValue ≤ (1 - (1 - G.noSignalingValue) ^ 2 / 1000) ^ n :=
  (G.pow n).noSignalingValue_le (pow_nonneg (sub_nonneg.mpr <| (div_le_one (by norm_num)).mpr <|
    (pow_le_one₀ (sub_nonneg.mpr G.noSignalingValue_le_one)
      (sub_le_self _ G.noSignalingValue_nonneg)).trans (by norm_num)) n)
    (G.noSignalingWinProb_pow_le n)

/-- **Holenstein Theorem 9.3 (`1 - ε` form)**: if `0 ≤ ε` and `G.noSignalingValue ≤ 1 - ε`, then
`(G.pow n).noSignalingValue ≤ (1 - ε ^ 2 / 1000) ^ n`. -/
theorem noSignalingValue_pow_le_of_le [∀ i, Finite (Q i)] [∀ i, Finite (A i)]
    (G : KPlayerGame (Fin 2) Q A) {ε : ℝ} (hε : 0 ≤ ε) (hv : G.noSignalingValue ≤ 1 - ε) (n : ℕ) :
    (G.pow n).noSignalingValue ≤ (1 - ε ^ 2 / 1000) ^ n :=
  (G.noSignalingValue_pow_le n).trans <| pow_le_pow_left₀
    (sub_nonneg.mpr <| (div_le_one (by norm_num)).mpr <|
      (pow_le_one₀ (sub_nonneg.mpr G.noSignalingValue_le_one)
        (sub_le_self _ G.noSignalingValue_nonneg)).trans (by norm_num))
    (by linarith [pow_le_pow_left₀ hε (by linarith : ε ≤ 1 - G.noSignalingValue) 2]) n

/-- **Holenstein Theorem 9.3 corollary for `TwoProverGame`** via `ofTwoProverGame`: for every
finite two-prover game `G : TwoProverGame X Y A B` and `n : ℕ`,
`((ofTwoProverGame G).pow n).noSignalingValue ≤
  (1 - (1 - (ofTwoProverGame G).noSignalingValue) ^ 2 / 1000) ^ n`. -/
theorem noSignalingValue_pow_ofTwoProverGame_le {X Y : Type u} {A B : Type v}
    [Finite X] [Finite Y] [Finite A] [Finite B] (G : TwoProverGame X Y A B) (n : ℕ) :
    ((ofTwoProverGame G).pow n).noSignalingValue ≤
      (1 - (1 - (ofTwoProverGame G).noSignalingValue) ^ 2 / 1000) ^ n := by
  have : ∀ i : Fin 2, Finite (KPlayerXORGame.twoPlayerAlph X Y i) := fun i => by
    fin_cases i <;> assumption
  have : ∀ i : Fin 2, Finite (KPlayerXORGame.twoPlayerAlph A B i) := fun i => by
    fin_cases i <;> assumption
  exact (ofTwoProverGame G).noSignalingValue_pow_le n

end RecursionAndTheorem

/-! ### Inline non-vacuity and boundary witnesses -/

section BoundaryWitnesses

/-- Boundary witness exercising Holenstein Theorem 9.3 on `n = 0`, on CHSH (where
`noSignalingValue = 1`), and on a rejecting two-player game with `noSignalingValue = 0` where
`(G.pow n).noSignalingValue ≤ (999 / 1000) ^ n`. -/
private example (n : ℕ) :
    let G0 : TwoProverGame Bool Bool Bool Bool :=
      { questions := Probability.PMF.uniformOfFintype (Bool × Bool)
        accepts := fun _ _ _ _ => False }
    ((ofTwoProverGame TwoProverGame.chsh).pow n).noSignalingValue ≤ 1 ∧
    ((ofTwoProverGame G0).pow 0).noSignalingValue = 1 ∧
    ((ofTwoProverGame G0).pow n).noSignalingValue ≤ (999 / 1000 : ℝ) ^ n := by
  intro G0
  have h0 : (ofTwoProverGame G0).noSignalingValue = 0 := le_antisymm
    ((ofTwoProverGame G0).noSignalingValue_le le_rfl fun _ => by
      simp [noSignalingWinProb_eq, answersWinProb_eq, G0])
    (ofTwoProverGame G0).noSignalingValue_nonneg
  refine ⟨by
      simpa only [noSignalingValue_ofTwoProverGame_chsh, sub_self, zero_pow two_ne_zero, zero_div,
        sub_zero, one_pow] using noSignalingValue_pow_ofTwoProverGame_le TwoProverGame.chsh n,
    (ofTwoProverGame G0).noSignalingValue_pow_zero, ?_⟩
  simpa only [h0, sub_zero, one_pow, show (1 : ℝ) - 1 / 1000 = 999 / 1000 by norm_num] using
    noSignalingValue_pow_ofTwoProverGame_le G0 n

end BoundaryWitnesses

end KPlayerGame

end Cslib.PCP
