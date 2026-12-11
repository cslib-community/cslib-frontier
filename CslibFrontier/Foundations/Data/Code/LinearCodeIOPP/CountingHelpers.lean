/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal Counting, Slicing, and Soundness Tail Helpers for `LinearCodeIOPP`

Internal proof-support module (imported proof-only by downstream `LinearCodeIOPP` modules and not
re-exported by `LinearCodeIOPP.lean`) collecting shared finite counting, Markov/threshold splitting,
coordinate-slice bijections, multi-round verifier tail bounds, Cauchy–Schwarz collision bounds,
unit-weight gap identities, and minimum-weight codeword extraction.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Complement fraction identity `1 - k / n = (n - k) / n` for `k ≤ n` and `0 < n`. -/
theorem one_sub_natDiv_eq_sub_div {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Nat.cast_sub hk]
  field_simp [hn_pos.ne']

/-- Unit-weight (`B = 1`, `A_thr = n - e`) proximity-gap denominator identity. -/
theorem unitWeight_gap_eq {n d e r : ℕ} (hn : 0 < n) (he : e ≤ n) :
    (((n - e : ℕ) : ℝ) / ((1 : ℕ) * n)) ^ (r + 2) - (1 - (d : ℝ) / n) =
      (1 - (e : ℝ) / n) ^ (r + 2) - (1 - (d : ℝ) / n) := by
  rw [Nat.cast_one, one_mul, ← one_sub_natDiv_eq_sub_div hn he]

/-- A strict `(r + 2)`-th power proximity gap `(1 - e/n)^(r + 2) > 1 - d/n` implies the quadratic
Johnson gap `(1 - e/n)^2 > 1 - d/n`. -/
theorem sq_gap_of_pow_gap {n d e r : ℕ} (hn : 0 < n) (he : e ≤ n)
    (hη : 0 < (1 - (e : ℝ) / n) ^ (r + 2) - (1 - (d : ℝ) / n)) :
    0 < (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1me_nn : 0 ≤ 1 - (e : ℝ) / n := by
    have : (e : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr he)
    linarith
  have h1me_le1 : 1 - (e : ℝ) / n ≤ 1 := by
    have : 0 ≤ (e : ℝ) / n := by positivity
    linarith
  have hpow : (1 - (e : ℝ) / n) ^ (r + 2) ≤ (1 - (e : ℝ) / n) ^ 2 := by
    rw [pow_add]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h1me_nn h1me_le1)
  linarith

/-- Partition of coordinates into joint agreement and joint disagreement sets for two word families
`u, v : κ → ι → F`. -/
theorem card_disagree_add_agree {F ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq F]
    (u v : κ → ι → F) :
    (Finset.univ.filter (fun i : ι => ∀ j : κ, u j i = v j i)).card +
      (Finset.univ.filter (fun i : ι => ∃ j : κ, u j i ≠ v j i)).card = Fintype.card ι := by
  classical
  simpa only [not_forall, Finset.card_univ] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i : ι => ∀ j : κ, u j i = v j i)

/-- Threshold-splitting upper bound for a real-valued sum on a finite set: elements where `f x > M`
contribute at most `U`, and the remaining elements contribute at most `M`. -/
theorem sum_filter_split_le_of_threshold {α : Type*} (s : Finset α) (f : α → ℝ) (U M : ℝ)
    [DecidablePred (fun x => M < f x)] (hU : ∀ x ∈ s, f x ≤ U) :
    ∑ x ∈ s, f x ≤
      ((s.filter (fun x => M < f x)).card : ℝ) * U +
        ((s.card : ℝ) - ((s.filter (fun x => M < f x)).card : ℝ)) * M := by
  classical
  set T := s.filter (fun x => M < f x)
  have hsub : T ⊆ s := Finset.filter_subset _ _
  have hsplit : ∑ x ∈ s, f x = ∑ x ∈ T, f x + ∑ x ∈ s \ T, f x :=
    ((add_comm _ _).trans (Finset.sum_sdiff hsub)).symm
  rw [hsplit]
  have h1 : ∑ x ∈ T, f x ≤ (T.card : ℝ) * U := by
    calc ∑ x ∈ T, f x ≤ ∑ _x ∈ T, U := Finset.sum_le_sum (fun x hx => hU x (hsub hx))
      _ = (T.card : ℝ) * U := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_sdiff : ((s \ T).card : ℝ) = (s.card : ℝ) - (T.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub]
    exact Nat.cast_sub (Finset.card_le_card hsub)
  have h2 : ∑ x ∈ s \ T, f x ≤ ((s.card : ℝ) - (T.card : ℝ)) * M := by
    calc ∑ x ∈ s \ T, f x ≤ ∑ _x ∈ s \ T, M := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have hnot : ¬ (M < f x) := fun hlt =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hlt⟩)
          exact le_of_not_gt hnot
      _ = ((s \ T).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((s.card : ℝ) - (T.card : ℝ)) * M := by rw [hcard_sdiff]
  linarith

/-- Nonnegative-threshold corollary of `sum_filter_split_le_of_threshold`, dropping the negative
`- |T| * M` term. -/
theorem sum_filter_split_le_card_mul {α : Type*} (s : Finset α) (f : α → ℝ) (U M : ℝ)
    [DecidablePred (fun x => M < f x)] (hU : ∀ x ∈ s, f x ≤ U) (hM : 0 ≤ M) :
    ∑ x ∈ s, f x ≤ ((s.filter (fun x => M < f x)).card : ℝ) * U + (s.card : ℝ) * M := by
  have h := sum_filter_split_le_of_threshold s f U M hU
  have hdrop : (((s.filter (fun x => M < f x)).card : ℝ)) * M ≥ 0 :=
    mul_nonneg (Nat.cast_nonneg _) hM
  linarith

/-- Slicing cardinality identity along an equivalence `e : β × γ ≃ α`. -/
theorem card_eq_sum_equiv_slice {α β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq α]
    (e : β × γ ≃ α) (S : Finset α) :
    S.card = ∑ b : β, (Finset.univ.filter (fun c : γ => e (b, c) ∈ S)).card := by
  classical
  have hbij : S.card =
      ((Finset.univ : Finset β).sigma
        (fun b => Finset.univ.filter (fun c : γ => e (b, c) ∈ S))).card := by
    refine Finset.card_bij (fun a _ => ⟨(e.symm a).1, (e.symm a).2⟩) ?_ ?_ ?_
    · intro a ha
      refine Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using ha
    · intro a₁ _ a₂ _ h
      have h1 : (e.symm a₁).1 = (e.symm a₂).1 := congr_arg Sigma.fst h
      have h2 : (e.symm a₁).2 = (e.symm a₂).2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact e.symm.injective (Prod.ext h1 h2)
    · rintro ⟨b, c⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at h
      refine ⟨e (b, c), h, ?_⟩
      simp only [Equiv.symm_apply_apply]
  rw [hbij, Finset.card_sigma]

/-- Slicing cardinality identity for `S ⊆ (Fin (k + 1) → F)` along the last coordinate via
`Fin.snoc`. -/
private lemma card_eq_sum_snoc_slice {F : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (S : Finset (Fin (k + 1) → F)) :
    S.card = ∑ xbar : Fin k → F, (Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card :=
  card_eq_sum_equiv_slice
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun x => (Fin.init x, x (Fin.last k))
      left_inv := fun ⟨xbar, α⟩ => by
        simp only [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun x => Fin.snoc_init_self x }
    S

/-- Slicing cardinality identity for `S ⊆ (Fin k → F)` along a single coordinate `r : Fin k`. -/
theorem card_eq_sum_patch_coord {F : Type*} [Fintype F] [DecidableEq F] {k : ℕ}
    (r : Fin k) (S : Finset (Fin k → F)) :
    S.card = ∑ ρ : {j : Fin k // j ≠ r} → F,
      (Finset.univ.filter (fun β : F =>
        (fun j : Fin k => if h : j = r then β else ρ ⟨j, h⟩) ∈ S)).card := by
  let e : (({j : Fin k // j ≠ r} → F) × F) ≃ (Fin k → F) :=
    { toFun := fun p j => if h : j = r then p.2 else p.1 ⟨j, h⟩
      invFun := fun α => (fun j => α j.val, α r)
      left_inv := fun ⟨ρ, β⟩ => by
        refine Prod.ext ?_ (by simp only [↓reduceDIte])
        ext j
        simp only [j.property, ↓reduceDIte]
      right_inv := fun α => by
        ext j
        by_cases hj : j = r
        · subst hj
          simp only [↓reduceDIte]
        · simp only [hj, ↓reduceDIte] }
  exact card_eq_sum_equiv_slice e S

/-- Fiber-sum cardinality identity for a filtered sigma type `Σ a, β a`. -/
theorem card_filter_sigma {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    (P : (Σ a, β a) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ a : α, (Finset.univ.filter (fun b : β a => P ⟨a, b⟩)).card := by
  classical
  have hbij : (Finset.univ.filter P).card =
      ((Finset.univ : Finset α).sigma (fun a =>
        Finset.univ.filter (fun b : β a => P ⟨a, b⟩))).card := by
    refine Finset.card_bij (fun p _ => p) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).right⟩⟩
    · intro _ _ _ _ h
      exact h
    · rintro ⟨a, b⟩ h
      exact ⟨⟨a, b⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp h).right).right⟩, rfl⟩
  rw [hbij, Finset.card_sigma]

/-- Upper bound `|S| ≤ M ^ t` for a set of `t`-tuples whose coordinates all land in a finset `Good`
of size at most `M`. -/
theorem card_filter_pi_le_pow {β : Type*} [Fintype β] {t M : ℕ}
    (P : (Fin t → β) → Prop) [DecidablePred P] (Good : Finset β)
    (hGood : Good.card ≤ M) (hsub : ∀ qs, P qs → ∀ ℓ : Fin t, qs ℓ ∈ Good) :
    (Finset.univ.filter P).card ≤ M ^ t := by
  classical
  have hsub_pi : Finset.univ.filter P ⊆ Fintype.piFinset (fun _ : Fin t => Good) := by
    intro qs hqs
    exact Fintype.mem_piFinset.mpr (hsub qs (Finset.mem_filter.mp hqs).2)
  calc (Finset.univ.filter P).card
      ≤ (Fintype.piFinset (fun _ : Fin t => Good)).card := Finset.card_le_card hsub_pi
    _ = Good.card ^ t := by rw [Fintype.card_piFinset_const]
    _ ≤ M ^ t := Nat.pow_le_pow_left hGood t

/-- Soundness acceptance-set tail bound splitting over bad verifier challenges `Bad` and good
challenges whose accepted `t`-query tuples number at most `M ^ t`. -/
theorem card_acc_le_bad_add_good_pow {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {t M : ℕ}
    (Acc : Finset (α × (Fin t → β))) (Bad : Finset α)
    (hgood : ∀ a ∉ Bad, (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card ≤ M ^ t) :
    Acc.card ≤ Bad.card * (Fintype.card β) ^ t + Fintype.card α * M ^ t := by
  have hslice : Acc.card =
      ∑ a : α, (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card :=
    card_eq_sum_equiv_slice (Equiv.refl _) Acc
  rw [hslice]
  have hsplit :
      ∑ a : α, (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card =
        ∑ a ∈ Bad, (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card +
        ∑ a ∈ Finset.univ \ Bad,
          (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card :=
    ((add_comm _ _).trans (Finset.sum_sdiff (Finset.subset_univ Bad))).symm
  rw [hsplit]
  refine add_le_add ?_ ?_
  · calc ∑ a ∈ Bad, (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card
        ≤ ∑ _a ∈ Bad, (Fintype.card β) ^ t := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          have hle := Finset.card_le_univ
            (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc))
          rwa [Fintype.card_fun, Fintype.card_fin] at hle
      _ = Bad.card * (Fintype.card β) ^ t := by rw [Finset.sum_const, smul_eq_mul]
  · calc ∑ a ∈ Finset.univ \ Bad,
            (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card
        ≤ ∑ _a ∈ Finset.univ \ Bad, M ^ t :=
          Finset.sum_le_sum (fun a ha => hgood a (Finset.mem_sdiff.mp ha).2)
      _ = (Finset.univ \ Bad).card * M ^ t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Fintype.card α * M ^ t := Nat.mul_le_mul_right _ (Finset.card_le_univ _)

/-- Markov slicing bound on `F ^ (k + 1)`: splitting last-coordinate slices of `S` at threshold
`M ≥ 0` bounds `|S| / |F| ^ (k + 1)` by `M / |F| + |Heavy| / |F| ^ k`. -/
theorem heavy_slice_markov_bound {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F] {k : ℕ}
    (S : Finset (Fin (k + 1) → F)) {M : ℝ} (hM : 0 ≤ M) :
    (S.card : ℝ) / (Fintype.card F : ℝ) ^ (k + 1) ≤
      M / (Fintype.card F : ℝ) +
        ((Finset.univ.filter (fun xbar : Fin k → F =>
          M < ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ))).card : ℝ) /
          (Fintype.card F : ℝ) ^ k := by
  classical
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hS_real : (S.card : ℝ) = ∑ xbar : Fin k → F,
      ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ) := by
    exact_mod_cast card_eq_sum_snoc_slice S
  have hsum_ub : (S.card : ℝ) ≤
      ((Finset.univ.filter (fun xbar : Fin k → F =>
        M < ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ))).card : ℝ) *
          (q : ℝ) + (q : ℝ) ^ k * M := by
    rw [hS_real]
    have h := sum_filter_split_le_card_mul (Finset.univ : Finset (Fin k → F))
      (fun xbar => ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ))
      (q : ℝ) M (fun _ _ => Nat.cast_le.mpr (Finset.card_le_univ _)) hM
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h
  rw [div_le_iff₀ (pow_pos hq_pos (k + 1))]
  have hRHS : (M / (q : ℝ) +
      ((Finset.univ.filter (fun xbar : Fin k → F =>
        M < ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ))).card : ℝ) /
        (q : ℝ) ^ k) * (q : ℝ) ^ (k + 1) =
      (q : ℝ) ^ k * M +
        ((Finset.univ.filter (fun xbar : Fin k → F =>
          M < ((Finset.univ.filter (fun α : F => Fin.snoc xbar α ∈ S)).card : ℝ))).card : ℝ) *
          (q : ℝ) := by
    rw [pow_succ]
    field_simp [hq_pos.ne', (pow_pos hq_pos k).ne']
  linarith

/-- Sum of a function supported on three pairwise distinct indices `{i₁, i₂, i₃}`. -/
theorem sum_triple_support {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (f : ι → M) (hzero : ∀ i, i ≠ i₁ → i ≠ i₂ → i ≠ i₃ → f i = 0) :
    ∑ i : ι, f i = f i₁ + f i₂ + f i₃ := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂, i₃} : Finset ι))]
  · have hn1 : i₁ ∉ ({i₂, i₃} : Finset ι) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, h12, h13, or_self, not_false_eq_true]
    have hn2 : i₂ ∉ ({i₃} : Finset ι) := by
      simp only [Finset.mem_singleton, h23, not_false_eq_true]
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton, add_assoc]
  · intro i _ hi
    exact hzero i (fun h => hi (h ▸ Finset.mem_insert_self _ _))
      (fun h => hi (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      (fun h => hi (h ▸ Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))

/-- Extract a nonzero minimum-weight codeword of exact Hamming weight `d` from a linear code `C`
whose `minDist` equals `(d : ℕ∞)`. -/
theorem exists_minDist_witness_of_nontrivial {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d : ℕ}
    (hmin : minDist (C : Set (ι → F)) = (d : ℕ∞)) :
    ∃ c ∈ C, c ≠ 0 ∧ hammingDist c 0 = d := by
  have hnt : (C : Set (ι → F)).Nontrivial := by
    rw [← Set.not_subsingleton_iff, ← minDist_eq_top_iff, hmin]
    exact ENat.natCast_ne_top d
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_hammingDist_eq_minDist hnt
  refine ⟨x - y, C.sub_mem hx hy, sub_ne_zero.mpr hxy, ?_⟩
  have hhd : hammingDist (x - y) 0 = hammingDist x y := by
    simp only [hammingDist, Pi.sub_apply, Pi.zero_apply, ne_eq, sub_eq_zero]
  rw [hhd]
  exact ENat.natCast_inj.mp (hdist.trans hmin)

/-- Cauchy–Schwarz image-size lower bound in terms of the collision count of `f` on `P`:
`|P|² ≤ |f(P)| * |{(p₁, p₂) ∈ P × P | f p₁ = f p₂}|`. -/
theorem card_sq_le_card_image_mul_card_collisions {α β : Type*} [DecidableEq β]
    (P : Finset α) (f : α → β) :
    (P.card : ℝ) ^ 2 ≤
      ((P.image f).card : ℝ) * (((P ×ˢ P).filter (fun q => f q.1 = f q.2)).card : ℝ) := by
  classical
  have hP_sum : P.card = ∑ v ∈ P.image f, (P.filter (fun p => f p = v)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ hp => Finset.mem_image_of_mem f hp)
  have hColl_eq :
      ((P ×ˢ P).filter (fun q => f q.1 = f q.2)).card =
        ∑ v ∈ P.image f, (P.filter (fun p => f p = v)).card ^ 2 := by
    have hbij : ((P ×ˢ P).filter (fun q => f q.1 = f q.2)).card =
        ((P.image f).sigma (fun v =>
          (P.filter (fun p => f p = v)) ×ˢ (P.filter (fun p => f p = v)))).card := by
      refine Finset.card_bij (fun q _ => ⟨f q.1, q⟩) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hpr, hfeq⟩
        rcases Finset.mem_product.mp hpr with ⟨h1, h2⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem f h1,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, rfl⟩,
            Finset.mem_filter.mpr ⟨h2, hfeq.symm⟩⟩⟩
      · intro _ _ _ _ h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
      · rintro ⟨v, ⟨p₁, p₂⟩⟩ h
        rcases Finset.mem_sigma.mp h with ⟨_, hpr⟩
        rcases Finset.mem_product.mp hpr with ⟨h1, h2⟩
        rcases Finset.mem_filter.mp h1 with ⟨hp1, hf1⟩
        rcases Finset.mem_filter.mp h2 with ⟨hp2, hf2⟩
        exact ⟨(p₁, p₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, hf1.trans hf2.symm⟩,
          by rw [hf1]⟩
    rw [hbij, Finset.card_sigma]
    refine Finset.sum_congr rfl (fun _ _ => by rw [Finset.card_product, sq])
  have hCS := sq_sum_le_card_mul_sum_sq (s := P.image f)
    (f := fun v => ((P.filter (fun p => f p = v)).card : ℝ))
  have h1 : (∑ v ∈ P.image f, ((P.filter (fun p => f p = v)).card : ℝ)) = (P.card : ℝ) := by
    exact_mod_cast hP_sum.symm
  have h2 : (∑ v ∈ P.image f, ((P.filter (fun p => f p = v)).card : ℝ) ^ 2) =
      (((P ×ˢ P).filter (fun q => f q.1 = f q.2)).card : ℝ) := by
    exact_mod_cast hColl_eq.symm
  rwa [h1, h2] at hCS

/-- Exact count of strictly ordered pairs `1 ≤ a < b ≤ K`: equals `C(K, 2)`. -/
theorem card_orderedPairs_Icc (K : ℕ) :
    ((Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun p : ℕ × ℕ => p.1 < p.2)).card =
      Nat.choose K 2 := by
  have hbij :
      ((Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun p : ℕ × ℕ => p.1 < p.2)).card =
        ((Finset.Icc 1 K).powersetCard 2).card := by
    refine Finset.card_bij (fun q _ => {q.1, q.2}) ?_ ?_ ?_
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hpr, hlt⟩
      rcases Finset.mem_product.mp hpr with ⟨h1, h2⟩
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt hlt)⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h1
      · rw [Finset.mem_singleton.mp hx2]
        exact h2
    · intro q₁ hq₁ q₂ hq₂ heq
      have hlt1 : q₁.1 < q₁.2 := (Finset.mem_filter.mp hq₁).2
      have hlt2 : q₂.1 < q₂.2 := (Finset.mem_filter.mp hq₂).2
      have hmem1 : q₁.1 ∈ ({q₂.1, q₂.2} : Finset ℕ) := heq ▸ Finset.mem_insert_self _ _
      have hmem2 : q₁.2 ∈ ({q₂.1, q₂.2} : Finset ℕ) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hmem3 : q₂.1 ∈ ({q₁.1, q₁.2} : Finset ℕ) := heq.symm ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3
      ext <;> omega
    · intro s hs
      rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
      rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hsub (Finset.mem_insert_self _ _),
           hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩, hlt⟩, rfl⟩
      · refine ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
           hsub (Finset.mem_insert_self _ _)⟩, hgt⟩, Finset.pair_comm y x⟩
  rw [hbij, Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]

end Cslib.Code.LinearCodeIOPP
