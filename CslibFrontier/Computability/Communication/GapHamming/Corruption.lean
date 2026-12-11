/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Computability.Communication.GapHamming.Projection
import CslibFrontier.Computability.Communication.GapHamming.SpectralCore
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangle Anti-Concentration and Corruption for Gap Orthogonality

For any combinatorial rectangle `A × B ⊆ BitString n × BitString n` (`256 ≤ n`) where at most a
`10⁻⁶`-fraction of pairs satisfy `|⟨x, y⟩| > √n / 4`, inductive deterministic averaging over `A`
extracts `k = ⌊n / 50⌋` near-orthogonal vectors preserving a `(1 - 4 · 10⁻⁶)ᵏ` fraction of `B`.
Combining this extraction with the spectral core anti-concentration bound
(`card_filter_forall_abs_signInner_le`) forces `#A * #B ≤ 2 * 4^n * exp (-n / 500000)`
(`card_mul_card_le_of_almost_orthogonal`), yielding Sherstov's uniform rectangle corruption
inequality (`gapOrth_rectangle_corrupted`) [Sherstov2012].

## Main results

* `Cslib.Communication.card_mul_card_le_of_almost_orthogonal`: Sherstov's rectangle
  anti-concentration bound [Sherstov2012].
* `Cslib.Communication.gapOrth_rectangle_corrupted`: uniform rectangle corruption inequality for
  `GapOrthRel`.

## References

* [A. A. Sherstov, *The Communication Complexity of Gap Hamming Distance*][Sherstov2012]
-/

public section

namespace Cslib.Communication

open BitString Finset InnerProductSpace Probability Real
open scoped BigOperators RealInnerProductSpace

/-- Splitting a finite set into elements with `f x ≤ c` and elements with `c < f x`. -/
private theorem card_filter_le_add_card_filter_gt {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    (#(s.filter fun x => f x ≤ c) : ℝ) + (#(s.filter fun x => c < f x) : ℝ) = (#s : ℝ) := by
  exact_mod_cast (by
    simpa only [not_le] using Finset.card_filter_add_card_filter_not (s := s) (fun x => f x ≤ c))

/-- Markov pruning on a rectangle: if at most an `ε`-fraction of `A × B` satisfies a bad predicate,
at least `#B / 2` elements of `B` have at most `2 * ε * #A` bad partners in `A`. -/
private theorem card_filter_good_partners_ge_half {α β : Type*}
    (A : Finset α) (B : Finset β) (bad : α → β → Prop) [DecidableRel bad]
    {ε : ℝ} (hε : 0 < ε) (hA : (0 : ℝ) < #A)
    (hfrac : (#{q ∈ A ×ˢ B | bad q.1 q.2} : ℝ) ≤ ε * (#A : ℝ) * (#B : ℝ)) :
    (#B : ℝ) / 2 ≤
      (#(B.filter fun y => (#(A.filter fun x => bad x y) : ℝ) ≤ 2 * ε * (#A : ℝ)) : ℝ) := by
  classical
  let B' := B.filter fun y => (#(A.filter fun x => bad x y) : ℝ) ≤ 2 * ε * (#A : ℝ)
  let Bbad := B.filter fun y => 2 * ε * (#A : ℝ) < (#(A.filter fun x => bad x y) : ℝ)
  have hcard_sum : (#B' : ℝ) + (#Bbad : ℝ) = (#B : ℝ) :=
    card_filter_le_add_card_filter_gt B (fun y => (#(A.filter fun x => bad x y) : ℝ))
      (2 * ε * (#A : ℝ))
  have hbad_sum : (2 * ε * (#A : ℝ)) * (#Bbad : ℝ) ≤ (#{q ∈ A ×ˢ B | bad q.1 q.2} : ℝ) := by
    have h1 : (2 * ε * (#A : ℝ)) * (#Bbad : ℝ) ≤
        ∑ y ∈ Bbad, (#(A.filter fun x => bad x y) : ℝ) := by
      calc (2 * ε * (#A : ℝ)) * (#Bbad : ℝ)
          = ∑ _y ∈ Bbad, (2 * ε * (#A : ℝ)) := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ Bbad, (#(A.filter fun x => bad x y) : ℝ) :=
            sum_le_sum fun y hy => (mem_filter.mp hy).2.le
    have h2 : ∑ y ∈ Bbad, (#(A.filter fun x => bad x y) : ℝ) ≤
        ∑ y ∈ B, (#(A.filter fun x => bad x y) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have h3 : ∑ y ∈ B, #(A.filter fun x => bad x y) = #{q ∈ A ×ˢ B | bad q.1 q.2} := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, ← Finset.sum_product']
    cast_linarith [h1, h2, h3]
  have h2ε : 0 < 2 * ε * (#A : ℝ) := by positivity
  nlinarith

/-- Upper tail bound on vectors with squared projection `≥ n / 9` onto a subspace of dimension at
most `n / 50`. -/
private theorem card_subspace_proj_ge_ninth_le {n m : ℕ} (hm : m ≤ n / 50)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hdim : Module.finrank ℝ V ≤ m) :
    (#{x : BitString n | (n : ℝ) / 9 ≤ ‖V.starProjection (signWord x)‖ ^ 2} : ℝ) ≤
      (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 50) := by
  have h2le_exp : (2 : ℝ) ≤ Real.exp (3 / 4) := by
    linarith [Real.quadratic_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num)]
  have hup := card_subspace_proj_ge_le V (lam := 1 / 4) (t := (n : ℝ) / 9)
    (by norm_num) (by norm_num)
  refine hup.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num]
  real_log [h2le_exp, show (Module.finrank ℝ V : ℝ) ≤ m by exact_mod_cast hdim,
    show (m : ℝ) * 50 ≤ n by exact_mod_cast (show m * 50 ≤ n by omega)]

/-- Averaging step: given `Agood ⊆ A` with `#A / 2 ≤ #Agood` and `Bprev ⊆ B'` where every `y ∈ B'`
has at most `2 * ε * #A` bad partners in `A`, some `a_new ∈ Agood` preserves at least
`(1 - 4 * ε) * #Bprev` elements of `Bprev`. -/
private theorem exists_good_partner_avg {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (A Agood Bprev : Finset (BitString n)) (hsub : Agood ⊆ A)
    (hAgood_ge : (#A : ℝ) / 2 ≤ (#Agood : ℝ)) (hAgood_pos : (0 : ℝ) < #Agood)
    (hBprev_bad : ∀ y ∈ Bprev,
      (#(A.filter fun a => Real.sqrt n / 4 < |(signInner a y : ℝ)|) : ℝ) ≤ 2 * ε * (#A : ℝ)) :
    ∃ a ∈ Agood,
      (1 - 4 * ε) * (#Bprev : ℝ) ≤
        (#(Bprev.filter fun y => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) := by
  have hAgood_ne : Agood.Nonempty := card_pos.mp (by exact_mod_cast hAgood_pos)
  have hswapR :
      ∑ a ∈ Agood, (#(Bprev.filter fun y => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) =
      ∑ y ∈ Bprev, (#(Agood.filter fun a => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) := by
    have hswap_cnt :
        ∑ a ∈ Agood, #(Bprev.filter fun y => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) =
        ∑ y ∈ Bprev, #(Agood.filter fun a => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    exact_mod_cast hswap_cnt
  have hsum_good :
      (1 - 4 * ε) * (#Agood : ℝ) * (#Bprev : ℝ) ≤
      ∑ a ∈ Agood, (#(Bprev.filter fun y => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) := by
    rw [hswapR]
    calc (1 - 4 * ε) * (#Agood : ℝ) * (#Bprev : ℝ)
        = ∑ _y ∈ Bprev, ((1 - 4 * ε) * (#Agood : ℝ)) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ Bprev,
            (#(Agood.filter fun a => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) := by
          refine sum_le_sum fun y hy => ?_
          have hsplit := card_filter_le_add_card_filter_gt Agood
            (fun a => |(signInner a y : ℝ)|) (Real.sqrt n / 4)
          have hsub_bad := filter_subset_filter
            (fun a => Real.sqrt n / 4 < |(signInner a y : ℝ)|) hsub
          have h1 : (#(Agood.filter fun a => Real.sqrt n / 4 < |(signInner a y : ℝ)|) : ℝ) ≤
              2 * ε * (#A : ℝ) :=
            (Nat.cast_le.mpr (card_le_card hsub_bad)).trans (hBprev_bad y hy)
          nlinarith
  by_contra hall
  push Not at hall
  have hlt : ∑ a ∈ Agood,
      (#(Bprev.filter fun y => |(signInner a y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) <
      ∑ _a ∈ Agood, (1 - 4 * ε) * (#Bprev : ℝ) :=
    sum_lt_sum_of_nonempty hAgood_ne fun a ha => hall a ha
  rw [sum_const, nsmul_eq_mul] at hlt
  linarith

/-- Extending a near-orthogonal sequence `xprev` by `a_new` via `Fin.snoc` preserves the prefix
projection invariant. -/
private theorem snoc_proj_invariant {n m : ℕ} (xprev : Fin m → BitString n) (a_new : BitString n)
    (hproj_prev : ∀ i : Fin m,
      ‖(Submodule.span ℝ (Set.image (fun j : Fin m => signWord (xprev j))
        {j | j < i})).starProjection (signWord (xprev i))‖ ^ 2 ≤ (n : ℝ) / 9)
    (hnew : ‖(Submodule.span ℝ (Set.range fun j : Fin m => signWord (xprev j))).starProjection
      (signWord a_new)‖ ^ 2 ≤ (n : ℝ) / 9)
    (i : Fin (m + 1)) :
    ‖(Submodule.span ℝ (Set.image
      (fun j : Fin (m + 1) => signWord (Fin.snoc (α := fun _ => BitString n) xprev a_new j))
      {j | j < i})).starProjection
      (signWord (Fin.snoc (α := fun _ => BitString n) xprev a_new i))‖ ^ 2 ≤ (n : ℝ) / 9 := by
  let xnext : Fin (m + 1) → BitString n := Fin.snoc xprev a_new
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hset : Set.image (fun l : Fin (m + 1) => signWord (xnext l)) {l | l < Fin.last m} =
        Set.range (fun j : Fin m => signWord (xprev j)) := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨l, hl, rfl⟩
        refine ⟨⟨l.val, hl⟩, ?_⟩
        have hsnoc : xnext l = xprev ⟨l.val, hl⟩ := by
          have h1 : l = (⟨l.val, hl⟩ : Fin m).castSucc := Fin.ext rfl
          conv_lhs => rw [h1]
          dsimp only [xnext]
          rw [Fin.snoc_castSucc]
        rw [hsnoc]
      · rintro ⟨j, rfl⟩
        exact ⟨j.castSucc, j.castSucc_lt_last, by simp [xnext]⟩
    rw [hset]
    simpa [xnext, Fin.snoc_last] using hnew
  · have hset : Set.image (fun l : Fin (m + 1) => signWord (xnext l)) {l | l < j.castSucc} =
        Set.image (fun l : Fin m => signWord (xprev l)) {l | l < j} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨l, hl, rfl⟩
        have hlt : l.val < m := lt_trans hl j.isLt
        refine ⟨⟨l.val, hlt⟩, hl, ?_⟩
        have hsnoc : xnext l = xprev ⟨l.val, hlt⟩ := by
          have h1 : l = (⟨l.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
          conv_lhs => rw [h1]
          dsimp only [xnext]
          rw [Fin.snoc_castSucc]
        rw [hsnoc]
      · rintro ⟨l, hl, rfl⟩
        exact ⟨l.castSucc, hl, by simp [xnext]⟩
    rw [hset]
    simpa [xnext, Fin.snoc_castSucc] using hproj_prev j

/-- Inductive extraction of `m ≤ n / 50` near-orthogonal vectors from `A` preserving a
`(1 - 4 * ε) ^ m` fraction of `B'`. -/
private theorem exists_near_orthogonal_core {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (h4ε : 4 * ε ≤ 1)
    (A B' : Finset (BitString n))
    (hA_large : 2 * (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 50) ≤ (#A : ℝ))
    (hB'_bad : ∀ y ∈ B',
      (#(A.filter fun x => Real.sqrt n / 4 < |(signInner x y : ℝ)|) : ℝ) ≤ 2 * ε * (#A : ℝ)) :
    ∀ m : ℕ, m ≤ n / 50 →
      ∃ x : Fin m → BitString n,
        (∀ i : Fin m,
          ‖(Submodule.span ℝ (Set.image (fun j : Fin m => signWord (x j))
            {j | j < i})).starProjection (signWord (x i))‖ ^ 2 ≤ (n : ℝ) / 9) ∧
        (1 - 4 * ε) ^ m * (#B' : ℝ) ≤
          (#(B'.filter fun y => ∀ i : Fin m, |(signInner (x i) y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) := by
  intro m
  induction m with
  | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ m ih =>
      intro hm
      obtain ⟨xprev, hproj_prev, hB_prev⟩ := ih (by omega)
      let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
        Submodule.span ℝ (Set.range fun j : Fin m => signWord (xprev j))
      have hdimV : Module.finrank ℝ V ≤ m := by
        have h1 := finrank_span_le_card (R := ℝ) (Set.range fun j : Fin m => signWord (xprev j))
        rw [Set.toFinset_card] at h1
        have h2 : Fintype.card (Set.range fun j : Fin m => signWord (xprev j)) ≤ m := by
          simpa using Fintype.card_range_le fun j : Fin m => signWord (xprev j)
        exact h1.trans h2
      let Agood := A.filter fun a => ‖V.starProjection (signWord a)‖ ^ 2 ≤ (n : ℝ) / 9
      have hAgood_ge : (#A : ℝ) / 2 ≤ (#Agood : ℝ) := by
        let Abad := A.filter fun a => (n : ℝ) / 9 < ‖V.starProjection (signWord a)‖ ^ 2
        have hsum_A : (#Agood : ℝ) + (#Abad : ℝ) = (#A : ℝ) :=
          card_filter_le_add_card_filter_gt A
            (fun a => ‖V.starProjection (signWord a)‖ ^ 2) ((n : ℝ) / 9)
        have hAbad_sub : Abad ⊆ univ.filter fun a : BitString n =>
            (n : ℝ) / 9 ≤ ‖V.starProjection (signWord a)‖ ^ 2 := fun a ha => by
          simp only [Abad, mem_filter, mem_univ, true_and] at ha ⊢
          exact ha.2.le
        have hAbad_le : (#Abad : ℝ) ≤ (#A : ℝ) / 2 :=
          ((Nat.cast_le.mpr (card_le_card hAbad_sub)).trans
            (card_subspace_proj_ge_ninth_le (by omega) V hdimV)).trans (by linarith)
        linarith
      have hAgood_pos : (0 : ℝ) < #Agood :=
        lt_of_lt_of_le (by positivity)
          (by linarith : (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 50) ≤ (#Agood : ℝ))
      let Bprev := B'.filter fun y => ∀ i : Fin m, |(signInner (xprev i) y : ℝ)| ≤ Real.sqrt n / 4
      obtain ⟨a_new, ha_new, hB_new⟩ := exists_good_partner_avg hε A Agood Bprev
        (filter_subset _ _) hAgood_ge hAgood_pos fun y hy => hB'_bad y (mem_filter.mp hy).1
      let xnext : Fin (m + 1) → BitString n := Fin.snoc xprev a_new
      refine ⟨xnext, snoc_proj_invariant xprev a_new hproj_prev (mem_filter.mp ha_new).2, ?_⟩
      have hfilter_eq :
          (B'.filter fun y =>
            ∀ i : Fin (m + 1), |(signInner (xnext i) y : ℝ)| ≤ Real.sqrt n / 4) =
          (Bprev.filter fun y => |(signInner a_new y : ℝ)| ≤ Real.sqrt n / 4) := by
        ext y
        simp only [Bprev, mem_filter]
        refine ⟨fun ⟨hy, hall⟩ =>
            ⟨⟨hy, fun j => by simpa [xnext, Fin.snoc_castSucc] using hall j.castSucc⟩,
              by simpa [xnext, Fin.snoc_last] using hall (Fin.last m)⟩,
          fun ⟨⟨hy, hprev⟩, hlast⟩ => ⟨hy, fun i =>
            Fin.lastCases (by simpa [xnext, Fin.snoc_last] using hlast)
              (fun j => by simpa [xnext, Fin.snoc_castSucc] using hprev j) i⟩⟩
      rw [hfilter_eq, pow_succ']
      calc (1 - 4 * ε) * (1 - 4 * ε) ^ m * (#B' : ℝ)
          = (1 - 4 * ε) * ((1 - 4 * ε) ^ m * (#B' : ℝ)) := by ring
        _ ≤ (1 - 4 * ε) * (#Bprev : ℝ) := mul_le_mul_of_nonneg_left hB_prev (by linarith)
        _ ≤ (#(Bprev.filter fun y => |(signInner a_new y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) := hB_new

/-- Exponent-cancellation step converting `(1 - 4 * 10⁻⁶)^k * (b / 2) ≤ 2^n * exp (-k² / (128 n))`
(`k = n / 50`, `256 ≤ n`) into `b ≤ 2 * 2^n * exp (-n / 500000)`. -/
private theorem le_two_mul_pow_exp_of_core_bound {n : ℕ} (hn : 256 ≤ n) {b : ℝ} (hb : 0 ≤ b)
    (hchain : (1 - 4 * (1 / 1000000 : ℝ)) ^ (n / 50) * (b / 2) ≤
      (2 : ℝ) ^ n * Real.exp (-(((n / 50 : ℕ) : ℝ) ^ 2 / (128 * n)))) :
    b ≤ 2 * (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 500000) := by
  set ε : ℝ := 1 / 1000000
  set k := n / 50
  rcases hb.eq_or_lt with rfl | hbpos
  · positivity
  have hexp_1m4 : Real.exp (-(8 * ε)) ≤ 1 - 4 * ε := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num [ε])]
    exact (by norm_num [ε] : (1 - 4 * ε)⁻¹ ≤ 1 + 8 * ε).trans
      (by linarith [Real.add_one_le_exp (8 * ε)])
  have hexp_net : 8 * ε * k - (k : ℝ) ^ 2 / (128 * n) ≤ -(n : ℝ) / 500000 := by
    have hk_lo : (n : ℝ) / 60 ≤ k := by cast_linarith [show n ≤ 60 * k by omega]
    have hk_hi : (k : ℝ) ≤ (n : ℝ) / 50 := by cast_linarith [show 50 * k ≤ n by omega]
    have hNR : (0 : ℝ) < n := by positivity
    have hk2 : (n : ℝ) / 460800 ≤ (k : ℝ) ^ 2 / (128 * n) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    norm_num [ε] at hk_hi ⊢
    linarith
  have h1m4_pos : 0 < 1 - 4 * ε := by norm_num [ε]
  real_log [ε, k, hexp_1m4, hchain, hexp_net]

/-- **Rectangle anti-concentration for near-orthogonal sets** [Sherstov2012]:
if `256 ≤ n` and `A, B : Finset (BitString n)` satisfy
`#{q ∈ A ×ˢ B | √n / 4 < |⟨q.1, q.2⟩|} ≤ 10⁻⁶ * #A * #B`, then
`#A * #B ≤ 2 * 4^n * exp (-n / 500000)`. -/
theorem card_mul_card_le_of_almost_orthogonal {n : ℕ} (hn : 256 ≤ n)
    (A B : Finset (BitString n))
    (hfrac : (#{q ∈ A ×ˢ B | Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)|} : ℝ) ≤
      (1 / 1000000 : ℝ) * (#A : ℝ) * (#B : ℝ)) :
    (#A : ℝ) * (#B : ℝ) ≤ 2 * (4 : ℝ) ^ n * Real.exp (-(n : ℝ) / 500000) := by
  have h4pow : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have hA_max : (#A : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (card_le_univ A).trans_eq (by simp)
  have hB_max : (#B : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (card_le_univ B).trans_eq (by simp)
  by_cases hA_small : (#A : ℝ) < 2 * (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 50)
  · rw [h4pow]
    have hexp : Real.exp (-(n : ℝ) / 50) ≤ Real.exp (-(n : ℝ) / 500000) :=
      Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc (#A : ℝ) * (#B : ℝ)
        ≤ (2 * (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 50)) * (2 : ℝ) ^ n :=
          mul_le_mul hA_small.le hB_max (Nat.cast_nonneg _) (by positivity)
      _ = 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * Real.exp (-(n : ℝ) / 50) := by ring
      _ ≤ 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * Real.exp (-(n : ℝ) / 500000) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  push Not at hA_small
  set ε : ℝ := 1 / 1000000
  let B' := B.filter fun y =>
    (#(A.filter fun x => Real.sqrt n / 4 < |(signInner x y : ℝ)|) : ℝ) ≤ 2 * ε * (#A : ℝ)
  have hB'_ge : (#B : ℝ) / 2 ≤ (#B' : ℝ) := card_filter_good_partners_ge_half A B
    (fun x y => Real.sqrt n / 4 < |(signInner x y : ℝ)|) (by positivity)
    (lt_of_lt_of_le (by positivity) hA_small) hfrac
  set k := n / 50
  obtain ⟨xk, hproj_k, hB_k⟩ := exists_near_orthogonal_core (by positivity) (by norm_num [ε]) A B'
    hA_small (fun y hy => (mem_filter.mp hy).2) k le_rfl
  have hB_chain :
      (1 - 4 * ε) ^ k * ((#B : ℝ) / 2) ≤ (2 : ℝ) ^ n * Real.exp (-((k : ℝ) ^ 2 / (128 * n))) := by
    have hsub_all :
        (B'.filter fun y => ∀ i : Fin k, |(signInner (xk i) y : ℝ)| ≤ Real.sqrt n / 4) ⊆
        (univ.filter fun y : BitString n =>
          ∀ i : Fin k, |(signInner (xk i) y : ℝ)| ≤ Real.sqrt n / 4) := fun y hy => by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact hy.2
    calc (1 - 4 * ε) ^ k * ((#B : ℝ) / 2)
        ≤ (1 - 4 * ε) ^ k * (#B' : ℝ) :=
          mul_le_mul_of_nonneg_left hB'_ge (pow_nonneg (by norm_num [ε]) k)
      _ ≤ (#(B'.filter fun y => ∀ i : Fin k, |(signInner (xk i) y : ℝ)| ≤ Real.sqrt n / 4) : ℝ) :=
          hB_k
      _ ≤ (#{y : BitString n | ∀ i : Fin k, |(signInner (xk i) y : ℝ)| ≤ Real.sqrt n / 4} : ℝ) :=
          Nat.cast_le.mpr (card_le_card hsub_all)
      _ ≤ (2 : ℝ) ^ n * Real.exp (-((k : ℝ) ^ 2 / (128 * n))) :=
          card_filter_forall_abs_signInner_le (by omega) (by omega) xk hproj_k
  have hB_le := le_two_mul_pow_exp_of_core_bound hn (Nat.cast_nonneg _) hB_chain
  rw [h4pow]
  calc (#A : ℝ) * (#B : ℝ)
      ≤ (2 : ℝ) ^ n * (2 * (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / 500000)) :=
        mul_le_mul hA_max hB_le (Nat.cast_nonneg _) (by positivity)
    _ = 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * Real.exp (-(n : ℝ) / 500000) := by ring

/-- **Uniform rectangle corruption for Gap Orthogonality**: under the uniform distribution
`ν = PMF.uniformOfFintype (BitString n × BitString n)` (`256 ≤ n`), every rectangle `A × B`
satisfies
`10⁻⁶ * ν(A × B ∩ {|⟨x, y⟩| ≤ √n / 8}) ≤ ν(A × B ∩ {|⟨x, y⟩| > √n / 4}) + 2 exp (-n / 500000)`. -/
theorem gapOrth_rectangle_corrupted {n : ℕ} (hn : 256 ≤ n)
    (A B : Finset (BitString n)) :
    (1 / 1000000 : ℝ) *
        ∑ x ∈ A, ∑ y ∈ B,
          (if |(signInner x y : ℝ)| ≤ Real.sqrt n / 8 then
            ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal else 0) ≤
      (∑ x ∈ A, ∑ y ∈ B,
        if Real.sqrt n / 4 < |(signInner x y : ℝ)| then
          ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal else 0) +
      2 * Real.exp (-(n : ℝ) / 500000) := by
  have hcard_prod : (Fintype.card (BitString n × BitString n) : ℝ) = (4 : ℝ) ^ n := by
    rw [Fintype.card_prod, BitString.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  have hyes_le :
      (∑ x ∈ A, ∑ y ∈ B,
        if |(signInner x y : ℝ)| ≤ Real.sqrt n / 8 then
          ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal else 0) ≤
      (#A : ℝ) * (#B : ℝ) / (4 : ℝ) ^ n := by
    calc _ ≤ ∑ _x ∈ A, ∑ _y ∈ B, (1 / (4 : ℝ) ^ n) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => by
            rw [PMF.uniformOfFintype_apply_toReal, hcard_prod, one_div]
            split_ifs
            · exact le_rfl
            · positivity
      _ = (#A : ℝ) * (#B : ℝ) / (4 : ℝ) ^ n := by
          simp only [sum_const, nsmul_eq_mul]
          ring
  have hno_eq :
      (∑ x ∈ A, ∑ y ∈ B,
        if Real.sqrt n / 4 < |(signInner x y : ℝ)| then
          ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal else 0) =
      (#{q ∈ A ×ˢ B | Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)|} : ℝ) / (4 : ℝ) ^ n := by
    simp only [PMF.uniformOfFintype_apply_toReal, hcard_prod, ← one_div]
    have hcnt :
        (∑ x ∈ A, ∑ y ∈ B, if Real.sqrt n / 4 < |(signInner x y : ℝ)| then (1 : ℝ) else 0) =
        (#{q ∈ A ×ˢ B | Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)|} : ℝ) := by
      rw [← Finset.sum_product', Finset.card_filter, Nat.cast_sum]
      exact sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [← hcnt]
    sum_ring [ite_div, zero_div]
  by_cases hbig :
      (1 / 1000000 : ℝ) * (#A : ℝ) * (#B : ℝ) ≤
        (#{q ∈ A ×ˢ B | Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)|} : ℝ)
  · rw [hno_eq]
    have h1 : (1 / 1000000 : ℝ) * ((#A : ℝ) * (#B : ℝ) / (4 : ℝ) ^ n) ≤
        (#{q ∈ A ×ˢ B | Real.sqrt n / 4 < |(signInner q.1 q.2 : ℝ)|} : ℝ) / (4 : ℝ) ^ n := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hyes_le (by norm_num : (0 : ℝ) ≤ 1 / 1000000),
      Real.exp_pos (-(n : ℝ) / 500000)]
  · push Not at hbig
    have hsh := card_mul_card_le_of_almost_orthogonal hn A B hbig.le
    have hdiv : (#A : ℝ) * (#B : ℝ) / (4 : ℝ) ^ n ≤ 2 * Real.exp (-(n : ℝ) / 500000) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hno_nn : 0 ≤ ∑ x ∈ A, ∑ y ∈ B,
        if Real.sqrt n / 4 < |(signInner x y : ℝ)| then
          ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal else 0 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
    linarith [mul_le_mul_of_nonneg_left (hyes_le.trans hdiv) (by norm_num : (0 : ℝ) ≤ 1 / 1000000),
      Real.exp_pos (-(n : ℝ) / 500000)]

end Cslib.Communication
