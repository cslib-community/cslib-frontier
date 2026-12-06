/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cover-Free Set Families and Ground-Set Lower Bounds

Defines `r`-cover-free families of subsets of a finite ground set and proves a library-original
non-asymptotic, explicit-constant ground-set lower bound: every `r`-cover-free family `F ⊆ 2^S`
with `r ≥ 2` and `|F| ≥ r ^ 2` satisfies `|S| ≥ (1 / 64) * r ^ 2 * log₂ |F| / log₂ r`
(equivalently `log₂ |F| / |S| ≤ 64 log₂ r / r ^ 2`), proved by randomized peeling together with
private-subset counting.

For comparison with the classical literature, [Ruszinko1994] (§2, p. 303; §2, eq. (2), p. 304)
recalls D'yachkov and Rykov's bound [DyachkovRykov1982] in the form
`log T(r, n) / n ≤ c₃ · log r / r ^ 2` for some absolute constant `c₃` and any `n`, and gives an
elementary combinatorial proof via set-compression peeling (§3, Lemma 3.3, p. 307) establishing
Theorem 3.1, eq. (6), p. 307 (proof pp. 307–308; with "for `n` sufficiently large" in Abstract,
p. 302 and §2, p. 303): `log₂ T(r, n) / n ≤ 8 log₂ r / r ^ 2`. Subsequent elementary improvements
were given by Füredi [Furedi1996]. The theorem `coverFree_groundSet_lower` here is not a
formalization of [Ruszinko1994] Theorem 3.1: its leading constant `1 / 64` (rate
`64 log₂ r / r ^ 2`) is `8×` weaker than Ruszinkó's `8 log₂ r / r ^ 2`, and it holds in the
non-asymptotic regime `r ^ 2 ≤ |F|` over arbitrary finite `S` rather than for fixed `r` and
sufficiently large `|S|`.

We also show in `coverFree_boundary_counterexample` that weakening `|F| ≥ r ^ 2` to `|F| ≥ r + 1`
causes every bound of the form `|S| ≥ c * r ^ 2 * log₂ |F| / log₂ r` (`c > 0`) to fail for large
`r`, witnessed by the family of `r + 1` singletons on `Fin (r + 1)`.

## Main definitions

* `Cslib.Combinatorics.SetFamily.IsRCoverFree`: predicate asserting that a finite set family has
  size at least `r + 1` and no member is covered by the union of `r` other members.

## Main results

* `Cslib.Combinatorics.SetFamily.IsRCoverFree.not_subset_biUnion_of_card_le`: in an
  `r`-cover-free family, no member is contained in the union of *at most* `r` other members.
* `Cslib.Combinatorics.SetFamily.coverFree_groundSet_lower`: library-original non-asymptotic
  explicit-constant ground-set lower bound `(1 / 64) * r ^ 2 * log₂ |F| / log₂ r ≤ |S|` for
  `2 ≤ r` and `r ^ 2 ≤ |F|`.
* `Cslib.Combinatorics.SetFamily.coverFree_boundary_counterexample`: separation showing that
  `|F| ≥ r + 1` does not suffice for any positive constant `c`.

## References

* [A. G. D'yachkov, V. V. Rykov, *Bounds on the Length of Disjunctive Codes*][DyachkovRykov1982]
* [M. Ruszinkó, *On the Upper Bound of the Size of the r-Cover-Free Families*][Ruszinko1994]
* [Z. Füredi, *On r-Cover-Free Families*][Furedi1996]
-/

public section

namespace Cslib.Combinatorics.SetFamily

open Finset Real

section CoverFree

/-- A family `F ⊆ 2^S` of at least `r + 1` subsets is `r`-cover-free if no set `A ∈ F` is
contained in the union of any `r` other distinct sets of `F`.

The cardinality lower bound `r + 1 ≤ F.card` is an added non-degeneracy guard not present in
[Ruszinko1994] (§2, p. 303), ensuring that `r`-element subfamilies of `F.erase A` exist. -/
@[expose] def IsRCoverFree {S : Type*} [DecidableEq S] (r : ℕ) (F : Finset (Finset S)) : Prop :=
  r + 1 ≤ F.card ∧ ∀ A ∈ F, ∀ G ⊆ F.erase A, G.card = r → ¬ (A ⊆ G.biUnion id)

/-- In an `r`-cover-free family `F`, no member `A ∈ F` is contained in the union of at most `r`
other distinct members of `F` (obtained by padding any subfamily of size `≤ r` to size `r`). -/
theorem IsRCoverFree.not_subset_biUnion_of_card_le {S : Type*} [DecidableEq S]
    {r : ℕ} {F : Finset (Finset S)} (hcf : IsRCoverFree r F)
    {A : Finset S} (hA : A ∈ F) {G₀ : Finset (Finset S)}
    (hG₀_sub : G₀ ⊆ F.erase A) (hG₀_card : G₀.card ≤ r) :
    ¬ (A ⊆ G₀.biUnion id) := by
  intro hA_cov
  have hrem : r - G₀.card ≤ ((F.erase A) \ G₀).card := by
    rw [Finset.card_sdiff_of_subset hG₀_sub, Finset.card_erase_of_mem hA]
    have := hcf.1
    omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
  have hdisj : Disjoint G₀ E := Finset.disjoint_left.mpr fun z hz hE ↦
    (Finset.mem_sdiff.mp (hEsub hE)).2 hz
  exact hcf.2 A hA (G₀ ∪ E) (Finset.union_subset hG₀_sub (hEsub.trans Finset.sdiff_subset))
    (by rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega)
    (hA_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left id Finset.subset_union_left))

/-- Boundary counterexample showing that the hypothesis `r ^ 2 ≤ |F|` in
`coverFree_groundSet_lower` cannot be weakened to `r + 1 ≤ |F|`: for every `c > 0`, the family of
`N = r + 1` singletons on `Fin (r + 1)` is `r`-cover-free while
`|S| = r + 1 < c * r ^ 2 * log₂ N / log₂ r` once `r` is large enough. -/
theorem coverFree_boundary_counterexample :
    ∀ c : ℝ, 0 < c →
      ∃ (r N : ℕ) (F : Finset (Finset (Fin N))),
        2 ≤ r ∧ r + 1 ≤ N ∧ F.card = N ∧ IsRCoverFree r F ∧
        (N : ℝ) < c * (r : ℝ) ^ 2 * Real.logb 2 (N : ℝ) / Real.logb 2 (r : ℝ) := by
  intro c hc
  set r := max 2 (Nat.ceil (2 / c) + 1)
  have hr2 : 2 ≤ r := le_max_left _ _
  have hr_gt : 2 / c < (r : ℝ) := by
    have hle : (Nat.ceil (2 / c) : ℝ) + 1 ≤ r := by exact_mod_cast le_max_right 2 _
    linarith [Nat.le_ceil (2 / c)]
  let F : Finset (Finset (Fin (r + 1))) := univ.image fun i : Fin (r + 1) ↦ {i}
  have hFcard : F.card = r + 1 := by
    rw [card_image_of_injective _ singleton_injective, card_univ, Fintype.card_fin]
  have hcf : IsRCoverFree r F := by
    refine ⟨by omega, fun A hA G hG _ hsub ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    obtain ⟨B, hBG, hiB⟩ := mem_biUnion.mp (hsub (mem_singleton_self i))
    obtain ⟨hBne, hBF⟩ := mem_erase.mp (hG hBG)
    obtain ⟨j, _, rfl⟩ := mem_image.mp hBF
    exact hBne (by rw [mem_singleton.mp hiB])
  refine ⟨r, r + 1, F, hr2, le_rfl, hFcard, hcf, ?_⟩
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hlogr_pos : 0 < Real.logb 2 (r : ℝ) := Real.logb_pos one_lt_two (by linarith)
  have hlog_lt : Real.logb 2 (r : ℝ) < Real.logb 2 ((r + 1 : ℕ) : ℝ) :=
    Real.logb_lt_logb one_lt_two (by linarith) (by push_cast; linarith)
  have hcr : (2 : ℝ) < c * (r : ℝ) := by linarith [(div_lt_iff₀ hc).mp hr_gt]
  have h1 : ((r + 1 : ℕ) : ℝ) < c * (r : ℝ) ^ 2 := by push_cast; nlinarith
  rw [lt_div_iff₀ hlogr_pos]
  exact (mul_lt_mul_of_pos_right h1 hlogr_pos).trans
    (mul_lt_mul_of_pos_left hlog_lt (by positivity))

/-- Private-subset counting bound: in an `r`-cover-free family `F ⊆ 2^S` whose members all have
size at most `r * d`, each member contains a private subset of size at most `d`, so
`|F| ≤ ∑ i ≤ d, C(|S|, i)`. -/
private theorem IsRCoverFree.card_le_sum_choose {S : Type*} [Fintype S] [DecidableEq S]
    {r d : ℕ} {F : Finset (Finset S)} (hcf : IsRCoverFree r F)
    (hcard : ∀ A ∈ F, A.card ≤ r * d) :
    F.card ≤ ∑ i ∈ range (d + 1), (Fintype.card S).choose i := by
  classical
  have hpriv : ∀ A ∈ F, ∃ P ⊆ A, P.card ≤ d ∧ ∀ B ∈ F, B ≠ A → ¬ P ⊆ B := by
    intro A hA
    by_contra hnone
    push Not at hnone
    have hcov : ∀ k (T : Finset S), T ⊆ A → T.card ≤ k * d →
        ∃ G ⊆ F.erase A, G.card ≤ k ∧ T ⊆ G.biUnion id := by
      intro k
      induction k with
      | zero =>
        intro T _ hT
        have hT0 : T = ∅ := card_eq_zero.mp (by omega)
        exact ⟨∅, empty_subset _, by simp, by simp [hT0]⟩
      | succ k ih =>
        intro T hTA hT
        obtain ⟨P, hPT, hPcard⟩ := exists_subset_card_eq (Nat.min_le_left T.card d)
        obtain ⟨B, hBF, hBne, hPB⟩ :=
          hnone P (hPT.trans hTA) (hPcard.le.trans (Nat.min_le_right _ _))
        have hrem : (T \ P).card ≤ k * d := by
          rw [Nat.succ_mul] at hT
          rw [card_sdiff_of_subset hPT, hPcard]
          omega
        obtain ⟨G, hGsub, hGcard, hGcov⟩ := ih (T \ P) (sdiff_subset.trans hTA) hrem
        refine ⟨insert B G, insert_subset (mem_erase.mpr ⟨hBne, hBF⟩) hGsub,
          (card_insert_le _ _).trans (by omega), ?_⟩
        rw [biUnion_insert, id_eq, ← union_sdiff_of_subset hPT]
        exact union_subset_union hPB hGcov
    obtain ⟨G, hGsub, hGcard, hGcov⟩ := hcov r A Subset.rfl (hcard A hA)
    exact hcf.not_subset_biUnion_of_card_le hA hGsub hGcard hGcov
  choose! priv hsub hpcard huniq using hpriv
  rw [← card_filter_card_le_eq_sum_choose (α := S) d]
  refine card_le_card_of_injOn priv (fun A hA ↦ by simp [hpcard A hA])
    fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_
  by_contra hne
  exact huniq A₁ hA₁ A₂ hA₂ (Ne.symm hne) (hEq ▸ hsub A₂ hA₂)

/-- Deleting the union `U = Bset.biUnion id` of at most `q < r` members of an `r`-cover-free family
`F` acts injectively on any remaining subfamily `F₂ ⊆ F \ Bset` and yields an `(r - q)`-cover-free
family provided `r - q + 1 ≤ F₂.card`. -/
private theorem isRCoverFree_image_sdiff {S : Type*} [DecidableEq S]
    {r q : ℕ} {F Bset F₂ : Finset (Finset S)} (hcf : IsRCoverFree r F)
    (hBsub : Bset ⊆ F) (hBcard : Bset.card ≤ q) (hq : q < r)
    (hF₂sub : F₂ ⊆ F \ Bset) (hF₂card : r - q + 1 ≤ F₂.card) :
    (F₂.image (· \ Bset.biUnion id)).card = F₂.card ∧
      IsRCoverFree (r - q) (F₂.image (· \ Bset.biUnion id)) := by
  set U := Bset.biUnion id
  have hnot_cov : ∀ {A : Finset S}, A ∈ F \ Bset → ∀ {H : Finset (Finset S)},
      H ⊆ F.erase A → H.card ≤ r - q → ¬ (A \ U ⊆ H.biUnion id) := by
    intro A hAF₁ H hH_sub hH_card hcov
    obtain ⟨hAF, hAnotB⟩ := mem_sdiff.mp hAF₁
    refine hcf.not_subset_biUnion_of_card_le hAF
      (union_subset hH_sub fun C hC ↦ mem_erase.mpr ⟨fun h ↦ hAnotB (h ▸ hC), hBsub hC⟩)
      ((card_union_le H Bset).trans (by omega)) ?_
    rw [union_biUnion]
    exact subset_union_left.trans (by
      rw [← sdiff_union_self_eq_union]
      exact union_subset_union hcov Subset.rfl)
  have hinj : Set.InjOn (· \ U) (F₂ : Set (Finset S)) := by
    intro A₁ hA₁ A₂ hA₂ hEq
    dsimp only at hEq
    by_contra hne
    refine hnot_cov (hF₂sub hA₁)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨Ne.symm hne, (mem_sdiff.mp (hF₂sub hA₂)).1⟩))
      (by simp; omega) ?_
    rw [singleton_biUnion, id_eq, hEq]
    exact sdiff_subset
  refine ⟨card_image_of_injOn hinj, by rwa [card_image_of_injOn hinj],
    fun A' hA' G' hG' hG'card hcov ↦ ?_⟩
  obtain ⟨A, hAF₂, rfl⟩ := mem_image.mp hA'
  set H := F₂.filter fun C ↦ C \ U ∈ G'
  have hH_sub : H ⊆ F.erase A := fun C hC ↦ by
    obtain ⟨hCF₂, hCG'⟩ := mem_filter.mp hC
    exact mem_erase.mpr ⟨fun h ↦ (mem_erase.mp (hG' hCG')).1 (h ▸ rfl),
      (mem_sdiff.mp (hF₂sub hCF₂)).1⟩
  have hH_card : H.card ≤ r - q :=
    (card_le_card_of_injOn (· \ U) (fun _ hC ↦ (mem_filter.mp hC).2)
      (hinj.mono (filter_subset _ _))).trans hG'card.le
  refine hnot_cov (hF₂sub hAF₂) hH_sub hH_card (hcov.trans fun x hx ↦ ?_)
  obtain ⟨C', hC'G', hxC'⟩ := mem_biUnion.mp hx
  obtain ⟨C, hCF₂, rfl⟩ := mem_image.mp (mem_erase.mp (hG' hC'G')).2
  exact mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨hCF₂, hC'G'⟩, (mem_sdiff.mp hxC').1⟩

/-- Randomized peeling step (analogous to set compression in [Ruszinko1994], §3, Lemma 3.3,
p. 307): from an `r`-cover-free family `F ⊆ 2^S` (`r ≥ 17`, `|F| ≥ r ^ 2`), removing the union `U`
of `q = r / 2` well-chosen members yields an `(r - q)`-cover-free family `F''` of size `≥ |F| / 4`
whose members all satisfy `q * |A'| ≤ 2 * |S|`. -/
private theorem exists_peeled_coverFree_subfamily {S : Type*} [Fintype S] [DecidableEq S]
    {r : ℕ} (hr17 : 17 ≤ r) {F : Finset (Finset S)} (hN : r ^ 2 ≤ F.card)
    (hcf : IsRCoverFree r F) :
    ∃ F'' : Finset (Finset S),
      F.card ≤ 4 * F''.card ∧
      IsRCoverFree (r - r / 2) F'' ∧
      ∀ A' ∈ F'', (r / 2) * A'.card ≤ 2 * Fintype.card S := by
  classical
  set m := Fintype.card S
  set N := F.card
  set q := r / 2
  have h17r : 17 * r ≤ N := (Nat.mul_le_mul_right r hr17).trans (by simpa [sq] using hN)
  have hm_pos : 0 < m := by
    by_contra h0
    have hle : N ≤ 2 ^ m := by simpa [Fintype.card_finset] using card_le_univ F
    rw [show m = 0 by omega] at hle
    omega
  set Ω : Finset (Fin q → Finset S) := Fintype.piFinset fun _ ↦ F
  have hsum_eq : ∑ B ∈ Ω, ∑ A ∈ F, (A \ univ.biUnion B).card =
      ∑ x : S, (F.filter (x ∉ ·)).card ^ q * (F.filter (x ∈ ·)).card := by
    have hinner : ∀ B : Fin q → Finset S, ∑ A ∈ F, (A \ univ.biUnion B).card =
        ∑ x : S, if ∀ i, x ∉ B i then (F.filter (x ∈ ·)).card else 0 := fun B ↦ by
      have hcard : ∀ A ∈ F, (A \ univ.biUnion B).card =
          ∑ x : S, if x ∈ A ∧ ∀ i, x ∉ B i then 1 else 0 := fun A _ ↦ by
        rw [← card_filter]; congr 1; ext x; simp
      rw [sum_congr rfl hcard, sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : ∀ i, x ∉ B i <;> simp [hx]
    rw [sum_congr rfl fun B _ ↦ hinner B, sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_ite, sum_const, sum_const_zero, add_zero, smul_eq_mul]
    congr 1
    have hflt : Ω.filter (fun B ↦ ∀ i, x ∉ B i) =
        Fintype.piFinset fun _ : Fin q ↦ F.filter (x ∉ ·) := by
      ext B; simp [Ω, Fintype.mem_piFinset, forall_and]
    rw [hflt, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have havg : ∑ B ∈ Ω, q * ∑ A ∈ F, (A \ univ.biUnion B).card ≤ ∑ _B ∈ Ω, m * N := by
    rw [← mul_sum, hsum_eq, mul_sum, sum_const, smul_eq_mul,
      show Ω.card = N ^ q by simp [Ω, Fintype.card_piFinset, N]]
    calc ∑ x : S, q * ((F.filter (x ∉ ·)).card ^ q * (F.filter (x ∈ ·)).card)
        ≤ ∑ _x : S, N ^ (q + 1) := sum_le_sum fun x _ ↦ by
          set a := (F.filter (x ∈ ·)).card
          set b := (F.filter (x ∉ ·)).card
          have hab : a + b = N := card_filter_add_card_filter_not _
          calc q * (b ^ q * a) ≤ (q + 1) * (b ^ q * a) := Nat.mul_le_mul_right _ (Nat.le_succ q)
            _ = a ^ 1 * b ^ (q + 1 - 1) * (q + 1).choose 1 := by simp; ring
            _ ≤ ∑ k ∈ range (q + 2), a ^ k * b ^ (q + 1 - k) * (q + 1).choose k :=
                single_le_sum (f := fun k ↦ a ^ k * b ^ (q + 1 - k) * (q + 1).choose k)
                  (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))
            _ = N ^ (q + 1) := by simpa [hab] using (add_pow a b (q + 1)).symm
      _ = N ^ q * (m * N) := by rw [sum_const, card_univ, smul_eq_mul, pow_succ]; ring
  have hΩ_ne : Ω.Nonempty := by
    obtain ⟨A₀, hA₀⟩ := card_pos.mp (by omega : 0 < F.card)
    exact ⟨fun _ ↦ A₀, Fintype.mem_piFinset.mpr fun _ ↦ hA₀⟩
  obtain ⟨B, hBΩ, hBavg⟩ := exists_le_of_sum_le hΩ_ne havg
  set Bset := univ.image B
  set U := Bset.biUnion id
  have hU_eq : U = univ.biUnion B := by ext x; simp [U, Bset]
  have hBset_sub : Bset ⊆ F := image_subset_iff.mpr fun i _ ↦ Fintype.mem_piFinset.mp hBΩ i
  have hBset_card : Bset.card ≤ q := by simpa [Bset] using card_image_le (s := univ) (f := B)
  set F₁ := F \ Bset
  set F₂ := F₁.filter fun A ↦ q * (A \ U).card ≤ 2 * m
  have hbad : 2 * (F₁.filter fun A ↦ ¬ q * (A \ U).card ≤ 2 * m).card ≤ N := by
    have hmarkov := mul_card_filter_le_sum F₁ (fun A ↦ ¬ q * (A \ U).card ≤ 2 * m)
      (fun A ↦ q * (A \ U).card) (m := 2 * m) (fun _ _ h ↦ by omega)
    have hsum_le : ∑ A ∈ F₁, q * (A \ U).card ≤ m * N := by
      rw [← mul_sum, hU_eq]
      exact (Nat.mul_le_mul_left q (sum_le_sum_of_subset sdiff_subset)).trans hBavg
    exact Nat.le_of_mul_le_mul_left
      (by rw [← mul_assoc, mul_comm m 2]; exact hmarkov.trans hsum_le) hm_pos
  have hF₂_card : N ≤ 4 * F₂.card := by
    have hF₁_card : F₁.card = N - Bset.card := card_sdiff_of_subset hBset_sub
    have hsplit : F₂.card + (F₁.filter fun A ↦ ¬ q * (A \ U).card ≤ 2 * m).card = F₁.card :=
      card_filter_add_card_filter_not _
    omega
  obtain ⟨hcard_eq, hcf''⟩ :=
    isRCoverFree_image_sdiff (F₂ := F₂) hcf hBset_sub hBset_card (by omega) (filter_subset _ _)
      (by omega)
  refine ⟨F₂.image (· \ U), by rwa [hcard_eq], hcf'', fun A' hA' ↦ ?_⟩
  obtain ⟨A, hAF₂, rfl⟩ := mem_image.mp hA'
  exact (mem_filter.mp hAF₂).2

/-- Library-original non-asymptotic explicit-constant ground-set lower bound for `r`-cover-free
families: every `r`-cover-free family `F ⊆ 2^S` with `r ≥ 2` and `|F| ≥ r ^ 2` satisfies
`|S| ≥ (1 / 64) * r ^ 2 * log₂ |F| / log₂ r` (equivalently `log₂ |F| / |S| ≤ 64 log₂ r / r ^ 2`).

This is not a formalization of [Ruszinko1994] Theorem 3.1, eq. (6), p. 307 (proof pp. 307–308;
"for `n` sufficiently large" in Abstract, p. 302 and §2, p. 303), which proves the tighter
asymptotic rate `log₂ T(r, n) / n ≤ 8 log₂ r / r ^ 2`. -/
theorem coverFree_groundSet_lower {S : Type*} [Fintype S] [DecidableEq S] {r : ℕ} (hr : 2 ≤ r)
    {F : Finset (Finset S)} (hN : r ^ 2 ≤ F.card) (hcf : IsRCoverFree r F) :
    (1 / 64 : ℝ) * (r : ℝ) ^ 2 * Real.logb 2 (F.card : ℝ) / Real.logb 2 (r : ℝ) ≤
      (Fintype.card S : ℝ) := by
  classical
  set m := Fintype.card S
  set N := F.card
  have hN4 : 4 ≤ N := (Nat.pow_le_pow_left hr 2).trans hN
  -- For `2 ≤ r ≤ 16`, `2 ^ (r ^ 2) ≤ r ^ 64`, so `r ^ 2 ≤ 64 * log₂ r` and `m ≥ log₂ N` suffices.
  by_cases hr16 : r ≤ 16
  · have hlogr_pos : 0 < Real.logb 2 (r : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < r))
    have hm_ge_logN : Real.logb 2 (N : ℝ) ≤ (m : ℝ) := by
      rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
      exact_mod_cast (by simpa [Fintype.card_finset] using card_le_univ F : N ≤ 2 ^ m)
    have hr_ineq : (r : ℝ) ^ 2 ≤ 64 * Real.logb 2 (r : ℝ) := by
      have hnat : 2 ^ (r ^ 2) ≤ r ^ 64 := by interval_cases r <;> norm_num
      simpa [Real.logb_pow, Real.logb_self_eq_one one_lt_two] using
        Real.logb_le_logb_of_le one_lt_two (by positivity)
          (by exact_mod_cast hnat : (2 : ℝ) ^ (r ^ 2) ≤ (r : ℝ) ^ 64)
    rw [div_le_iff₀ hlogr_pos]
    have h1 := mul_le_mul_of_nonneg_right hr_ineq
      (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N))
    have h2 := mul_le_mul_of_nonneg_left hm_ge_logN hlogr_pos.le
    linarith
  -- Main regime `r ≥ 17`, `N ≥ r ^ 2 ≥ 289`: peel via `exists_peeled_coverFree_subfamily`.
  have hr17 : 17 ≤ r := by omega
  have hr2_289 : 289 ≤ r ^ 2 := by simpa using Nat.pow_le_pow_left hr17 2
  set q := r / 2
  set s := q * (r - q)
  have hs_lb : 2 * r ^ 2 ≤ 9 * s := by
    have h4s : (r - 1) * r ≤ 4 * s :=
      (Nat.mul_le_mul (by omega : r - 1 ≤ 2 * q) (by omega : r ≤ 2 * (r - q))).trans_eq
        (by dsimp only [s]; ring)
    have h9r : 9 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
    rw [Nat.sub_mul, one_mul] at h4s
    rw [sq]
    omega
  obtain ⟨F'', hF''_card, hF''_cf, hF''_small'⟩ := exists_peeled_coverFree_subfamily hr17 hN hcf
  -- Apply private-subset counting with `d = ⌊2m / (q(r - q))⌋ + 1`.
  set d := 2 * m / s + 1
  have hF''_le_binom : F''.card ≤ ∑ i ∈ range (d + 1), m.choose i :=
    hF''_cf.card_le_sum_choose fun A' hA' ↦
      Nat.le_of_mul_le_mul_left ((hF''_small' A' hA').trans (by
        rw [← mul_assoc]
        exact (Nat.lt_mul_div_succ (2 * m) (Nat.mul_pos (by omega) (by omega))).le)) (by omega)
  -- Check `r ^ 2 ≤ 9 * m` (else `d = 1` gives `N ≤ 4 * (m + 1)`, contradicting `N ≥ r ^ 2`).
  have hm_ge_r2 : r ^ 2 ≤ 9 * m := by
    by_contra hlt
    have hd1 : d = 1 := by
      dsimp only [d]
      rw [Nat.div_eq_of_lt (by omega : 2 * m < s)]
    rw [hd1] at hF''_le_binom
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right] at hF''_le_binom
    omega
  have hd_le : r ^ 2 * d ≤ 18 * m := by
    have h1 : 2 * (r ^ 2 * (2 * m / s)) ≤ 9 * (2 * m) := by
      calc 2 * (r ^ 2 * (2 * m / s))
          = 2 * r ^ 2 * (2 * m / s) := (mul_assoc ..).symm
        _ ≤ 9 * s * (2 * m / s) := Nat.mul_le_mul_right _ hs_lb
        _ = 9 * (s * (2 * m / s)) := mul_assoc ..
        _ ≤ 9 * (2 * m) := Nat.mul_le_mul_left 9 (Nat.mul_div_le _ _)
    dsimp only [d]
    rw [mul_add, mul_one]
    omega
  -- Bound the binomial sum via `Cslib.sum_choose_le_exp_mul_pow` at `T = r ^ 2 / 18`.
  set T : ℝ := (r : ℝ) ^ 2 / 18
  have hT1 : 1 ≤ T := (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : 18 ≤ r ^ 2))
  have hN4_le : (N : ℝ) / 4 ≤ Real.exp ((m : ℝ) / T) * T ^ d := by
    calc (N : ℝ) / 4 ≤ (F''.card : ℝ) := by
          linarith [show (N : ℝ) ≤ 4 * (F''.card : ℝ) by exact_mod_cast hF''_card]
      _ ≤ ∑ i ∈ range (d + 1), (m.choose i : ℝ) := by exact_mod_cast hF''_le_binom
      _ ≤ Real.exp ((m : ℝ) / T) * T ^ d := Cslib.sum_choose_le_exp_mul_pow m d T hT1
  have hlog_T : 1 + Real.log T ≤ 2 * Real.log (r : ℝ) := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    have h18 : 1 ≤ Real.log 18 :=
      (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_three])
    push_cast
    linarith
  have hlog_N4 : (r : ℝ) ^ 2 * Real.log ((N : ℝ) / 4) ≤ 36 * (m : ℝ) * Real.log (r : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hN4_le) (sq_nonneg (r : ℝ))
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow, mul_add,
      show (r : ℝ) ^ 2 * ((m : ℝ) / T) = 18 * m by
        dsimp only [T]
        rw [div_div_eq_mul_div, ← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
        ring,
      ← mul_assoc] at h
    have hdR : (r : ℝ) ^ 2 * (d : ℝ) ≤ 18 * (m : ℝ) := by exact_mod_cast hd_le
    have h1 := mul_le_mul_of_nonneg_right hdR (Real.log_nonneg hT1)
    have h2 := mul_le_mul_of_nonneg_left hlog_T (by positivity : (0 : ℝ) ≤ 18 * m)
    linarith
  have hlog_div4 : (3 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N : ℝ) / 4) := by
    have hpow : (N : ℝ) ^ 3 ≤ ((N : ℝ) / 4) ^ 4 := by
      rw [div_pow, le_div_iff₀ (by norm_num), pow_succ]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 4 ^ 4 ≤ N)) (by positivity)
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  rw [mul_div_assoc, Real.logb, Real.logb,
    div_div_div_cancel_right₀ (Real.log_pos one_lt_two).ne', ← mul_div_assoc,
    div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < r)))]
  have hmul := (mul_le_mul_of_nonneg_left hlog_div4 (sq_nonneg (r : ℝ))).trans hlog_N4
  have hr2_logN_nn : 0 ≤ (r : ℝ) ^ 2 * Real.log (N : ℝ) :=
    mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  linarith [show (r : ℝ) ^ 2 * ((3 / 4 : ℝ) * Real.log (N : ℝ)) =
    (3 / 4 : ℝ) * ((r : ℝ) ^ 2 * Real.log (N : ℝ)) by ring]

end CoverFree

end Cslib.Combinatorics.SetFamily
