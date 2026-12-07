/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Bernoulli
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Iterative Halving Core for the Spread Lemma

Formalizes the single-round encoding inequality and multi-round halving analysis underlying the
self-contained robust sunflower / spread lemma [AlweissLovettWuZhang2021], [Rao2020],
[BellChueluechaWarnke2021].

Given an `r`-spread family `H ⊆ 2^U` of width at most `ℓ` and independent `Ber(q)^U` samples
`W_0, ..., W_{k-1}`, each halving round replaces every surviving set `A` by a minimum-cardinality
residual `F(A) = B \ W` (for some `B ∈ G.image F_prev` with `B ⊆ W ∪ F_prev(A)`) and retains those
sets whose residual shrinks to at most half the previous width bound. The encoding argument bounds
the expected number of dropped sets per round by `(1 / 4) * (4 * α) ^ (w / 2 + 1) * |H|` where
`α = (1 - q) / (q * r)`.

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.SpreadRoundState`: surviving subfamily and residual map
  after `k` halving rounds.
* `Cslib.Circuits.Monotone.RealWPluck.roundState`: deterministic `k`-round halving state driven by
  a sequence `W : Fin k → Finset U` of random subsets.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.roundState_invariants`: after `k` rounds, the surviving
  subfamily lies in `H`, each residual is contained in its set with cardinality `≤ ℓ / 2 ^ k`,
  and each residual equals `B \ ⋃ i, W i` for some `B ∈ H`.
* `Cslib.Circuits.Monotone.RealWPluck.roundState_drop_sum`: expected drop bound over `k`
  independent `Ber(q)^U` rounds.

## References

* [R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021]
* [T. Bell, S. Chueluecha, and L. Warnke, *Note on sunflowers*][BellChueluechaWarnke2021]
* [A. Rao, *Coding for sunflowers*][Rao2020]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open scoped BigOperators

/-! ### Binomial upper-half tail bound -/

private lemma four_mul_sum_choose_tail_le {n : ℕ} :
    4 * (∑ s ∈ Finset.Icc (n / 2 + 1) n, Nat.choose n s) ≤ 4 ^ (n / 2 + 1) := by
  let S_hi := Finset.Icc (n / 2 + 1) n
  let S_lo := S_hi.image (fun s => n - s)
  have hdisj : Disjoint S_hi S_lo := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨s, hs, rfl⟩
    rw [Finset.mem_Icc] at hx1 hs
    omega
  have hinj : Set.InjOn (fun s => n - s) (S_hi : Set ℕ) := by
    intro a ha b hb hEq
    dsimp only at hEq
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    omega
  have hsum_lo : ∑ s ∈ S_lo, Nat.choose n s = ∑ s ∈ S_hi, Nat.choose n s := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun s hs => ?_
    exact Nat.choose_symm (Finset.mem_Icc.mp hs).right
  have hsub : S_hi ∪ S_lo ⊆ Finset.range (n + 1) := by
    intro x hx
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rw [Finset.mem_Icc] at hx1
      omega
    · rcases Finset.mem_image.mp hx2 with ⟨s, hs, rfl⟩
      rw [Finset.mem_Icc] at hs
      omega
  have h2 : 2 * (∑ s ∈ S_hi, Nat.choose n s) ≤ 2 ^ n := by
    calc
      2 * (∑ s ∈ S_hi, Nat.choose n s)
        = (∑ s ∈ S_hi, Nat.choose n s) + (∑ s ∈ S_lo, Nat.choose n s) := by
            rw [hsum_lo]
            omega
      _ = ∑ s ∈ S_hi ∪ S_lo, Nat.choose n s := (Finset.sum_union hdisj).symm
      _ ≤ ∑ s ∈ Finset.range (n + 1), Nat.choose n s := Finset.sum_le_sum_of_subset hsub
      _ = 2 ^ n := Nat.sum_range_choose n
  have hexp : n + 1 ≤ 2 * (n / 2 + 1) := by omega
  calc
    4 * (∑ s ∈ S_hi, Nat.choose n s)
      = 2 * (2 * (∑ s ∈ S_hi, Nat.choose n s)) := by ring
    _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 h2
    _ = 2 ^ (n + 1) := by rw [pow_succ']
    _ ≤ 2 ^ (2 * (n / 2 + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = 4 ^ (n / 2 + 1) := by rw [pow_mul]; norm_num

private lemma sum_choose_tail_le_real (n : ℕ) :
    (∑ s ∈ Finset.Icc (n / 2 + 1) n, (Nat.choose n s : ℝ)) ≤
      (1 / 4 : ℝ) * (4 : ℝ) ^ (n / 2 + 1) := by
  have h := four_mul_sum_choose_tail_le (n := n)
  have hR : ((4 * (∑ s ∈ Finset.Icc (n / 2 + 1) n, Nat.choose n s) : ℕ) : ℝ) ≤
      ((4 ^ (n / 2 + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h
  push_cast at hR
  linarith

/-! ### Single-round residual encoding and halving step -/

private noncomputable def stepMinSet {U : Type*} [DecidableEq U]
    (G : Finset (Finset U)) (F : Finset U → Finset U)
    (W : Finset U) (A : Finset U) : Finset U :=
  let cands := (G.image F).filter (fun B => B ⊆ W ∪ F A)
  if h : cands.Nonempty then
    Classical.choose (Finset.exists_min_image cands (fun B => (B \ W).card) h)
  else ∅

private lemma stepMinSet_spec {U : Type*} [DecidableEq U]
    {G : Finset (Finset U)} {F : Finset U → Finset U}
    {W A : Finset U} (hA : A ∈ G) :
    stepMinSet G F W A ∈ G.image F ∧
    stepMinSet G F W A ⊆ W ∪ F A ∧
    ∀ B ∈ G.image F, B ⊆ W ∪ F A →
      (stepMinSet G F W A \ W).card ≤ (B \ W).card := by
  have hne : ((G.image F).filter (fun B => B ⊆ W ∪ F A)).Nonempty :=
    ⟨F A, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem F hA, Finset.subset_union_right⟩⟩
  simp only [stepMinSet, hne, ↓reduceDIte]
  have hspec := Classical.choose_spec
    (Finset.exists_min_image ((G.image F).filter (fun B => B ⊆ W ∪ F A))
      (fun B => (B \ W).card) hne)
  rcases Finset.mem_filter.mp hspec.left with ⟨hmem, hsub⟩
  refine ⟨hmem, hsub, fun B hB hBsub => ?_⟩
  exact hspec.right B (Finset.mem_filter.mpr ⟨hB, hBsub⟩)

private noncomputable def stepF {U : Type*} [DecidableEq U]
    (G : Finset (Finset U)) (F : Finset U → Finset U)
    (W : Finset U) (A : Finset U) : Finset U :=
  stepMinSet G F W A \ W

private lemma stepF_subset {U : Type*} [DecidableEq U]
    {G : Finset (Finset U)} {F : Finset U → Finset U}
    {W A : Finset U} (hA : A ∈ G) :
    stepF G F W A ⊆ F A := by
  rcases stepMinSet_spec (F := F) (W := W) hA with ⟨_, hBsub, _⟩
  intro x hx
  rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxW⟩
  rcases Finset.mem_union.mp (hBsub hxB) with hxW' | hxFA
  · exact absurd hxW' hxW
  · exact hxFA

private noncomputable def stepG {U : Type*} [DecidableEq U]
    (G : Finset (Finset U)) (F : Finset U → Finset U)
    (W : Finset U) (w_next : ℕ) : Finset (Finset U) :=
  G.filter (fun A => (stepF G F W A).card ≤ w_next)

private noncomputable def repSet {U : Type*} [DecidableEq U]
    (M : Finset (Finset U)) (Z0 : Finset U) : Finset U :=
  if h : ∃ B ∈ M, B ⊆ Z0 then Classical.choose h else ∅

private lemma repSet_spec {U : Type*} [DecidableEq U]
    {M : Finset (Finset U)} {Z0 : Finset U} (h : ∃ B ∈ M, B ⊆ Z0) :
    repSet M Z0 ∈ M ∧ repSet M Z0 ⊆ Z0 := by
  simp only [repSet, h, ↓reduceDIte]
  exact Classical.choose_spec h

private lemma repSet_card_le {U : Type*} [DecidableEq U]
    {G : Finset (Finset U)} {F : Finset U → Finset U} {w_prev : ℕ}
    (hF_card : ∀ A ∈ G, (F A).card ≤ w_prev) (Z0 : Finset U) :
    (repSet (G.image F) Z0).card ≤ w_prev := by
  by_cases h : ∃ B ∈ G.image F, B ⊆ Z0
  · have hmem : repSet (G.image F) Z0 ∈ G.image F := (repSet_spec h).left
    rcases Finset.mem_image.mp hmem with ⟨A, hA, hEq⟩
    rw [← hEq]
    exact hF_card A hA
  · simp only [repSet, h, ↓reduceDIte, Finset.card_empty, Nat.zero_le]

private lemma stepEnc_weight {U : Type*} [Fintype U] [DecidableEq U]
    {G : Finset (Finset U)} {F : Finset U → Finset U} {q : ℝ} {s : ℕ}
    (hq0 : 0 < q) (p : Finset U × Finset U) (hcard : (stepF G F p.fst p.snd).card = s) :
    bernoulliWeight q p.fst =
      bernoulliWeight q (p.fst ∪ stepF G F p.fst p.snd) * ((1 - q) / q) ^ s := by
  have hdisj : Disjoint p.fst (stepF G F p.fst p.snd) := Finset.disjoint_sdiff
  have hZcard : (p.fst ∪ stepF G F p.fst p.snd).card = p.fst.card + s := by
    rw [Finset.card_union_of_disjoint hdisj, hcard]
  have hZle : (p.fst ∪ stepF G F p.fst p.snd).card ≤ Fintype.card U := Finset.card_le_univ _
  have hrem : Fintype.card U - p.fst.card =
      (Fintype.card U - (p.fst ∪ stepF G F p.fst p.snd).card) + s := by omega
  unfold bernoulliWeight
  rw [hrem, hZcard, pow_add, pow_add, div_pow]
  have hqne : q ^ s ≠ 0 := pow_ne_zero s (ne_of_gt hq0)
  field_simp [hqne]

private lemma stepEnc_injOn {U : Type*} [DecidableEq U]
    (G : Finset (Finset U)) (F : Finset U → Finset U) (P : Finset (Finset U × Finset U)) :
    Set.InjOn (fun p : Finset U × Finset U =>
        (p.fst ∪ stepF G F p.fst p.snd, stepF G F p.fst p.snd, p.snd))
      (P : Set (Finset U × Finset U)) := by
  intro p₁ _ p₂ _ hEq
  have hZ : p₁.fst ∪ stepF G F p₁.fst p₁.snd = p₂.fst ∪ stepF G F p₂.fst p₂.snd :=
    congrArg Prod.fst hEq
  have hF : stepF G F p₁.fst p₁.snd = stepF G F p₂.fst p₂.snd :=
    congrArg (fun ⟨_, F', _⟩ => F') hEq
  have hA : p₁.snd = p₂.snd := congrArg (fun ⟨_, _, A⟩ => A) hEq
  have h1 : (p₁.fst ∪ stepF G F p₁.fst p₁.snd) \ stepF G F p₁.fst p₁.snd = p₁.fst :=
    Finset.union_sdiff_cancel_right Finset.disjoint_sdiff
  have h2 : (p₂.fst ∪ stepF G F p₂.fst p₂.snd) \ stepF G F p₂.fst p₂.snd = p₂.fst :=
    Finset.union_sdiff_cancel_right Finset.disjoint_sdiff
  exact Prod.ext (by rw [← h1, hZ, hF, h2]) hA

private lemma stepEnc_mem_target {U : Type*} [Fintype U] [DecidableEq U]
    {H G : Finset (Finset U)} {F : Finset U → Finset U} {s : ℕ}
    (hG_sub : G ⊆ H) (hF_sub : ∀ A ∈ G, F A ⊆ A)
    {W A : Finset U} (hA : A ∈ G) (hcard : (stepF G F W A).card = s) :
    (W ∪ stepF G F W A, stepF G F W A, A) ∈
      Finset.univ.biUnion (fun Z0 : Finset U =>
        ((repSet (G.image F) Z0).powersetCard s).biUnion (fun F' =>
          (H.filter (fun A' => F' ⊆ A')).image (fun A' => (Z0, F', A')))) := by
  rcases stepMinSet_spec (F := F) (W := W) hA with ⟨hBmem, _, hBmin⟩
  let F' := stepF G F W A
  let Z0 := W ∪ F'
  have hB_in_Z0 : stepMinSet G F W A ⊆ Z0 := fun x hx => by
    by_cases hxW : x ∈ W
    · exact Finset.mem_union_left _ hxW
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxW⟩)
  rcases repSet_spec ⟨stepMinSet G F W A, hBmem, hB_in_Z0⟩ with ⟨hRepMem, hRepSubZ0⟩
  have hF'_sub_FA : F' ⊆ F A := stepF_subset hA
  have hRepSub : repSet (G.image F) Z0 ⊆ W ∪ F A :=
    Finset.Subset.trans hRepSubZ0 (Finset.union_subset_union_right hF'_sub_FA)
  have hRepSdiffSub : repSet (G.image F) Z0 \ W ⊆ F' := fun x hx => by
    rcases Finset.mem_sdiff.mp hx with ⟨hxRep, hxW⟩
    rcases Finset.mem_union.mp (hRepSubZ0 hxRep) with hxW' | hxF'
    · exact absurd hxW' hxW
    · exact hxF'
  have hEqF' : repSet (G.image F) Z0 \ W = F' :=
    Finset.eq_of_subset_of_card_le hRepSdiffSub (hBmin _ hRepMem hRepSub)
  have hF'_mem : F' ∈ (repSet (G.image F) Z0).powersetCard s :=
    Finset.mem_powersetCard.mpr ⟨hEqF' ▸ Finset.sdiff_subset, hcard⟩
  have hA_mem : A ∈ H.filter (fun A' => F' ⊆ A') :=
    Finset.mem_filter.mpr ⟨hG_sub hA, Finset.Subset.trans hF'_sub_FA (hF_sub A hA)⟩
  refine Finset.mem_biUnion.mpr ⟨Z0, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨F', hF'_mem, ?_⟩⟩
  exact Finset.mem_image.mpr ⟨A, hA_mem, rfl⟩

private lemma stepTarget_sum_eq {U : Type*} [Fintype U] [DecidableEq U]
    (H M : Finset (Finset U)) (q : ℝ) (s : ℕ) :
    (∑ t ∈ Finset.univ.biUnion (fun Z0 : Finset U =>
        ((repSet M Z0).powersetCard s).biUnion (fun F' =>
          (H.filter (fun A => F' ⊆ A)).image (fun A => (Z0, F', A)))),
        bernoulliWeight q t.fst * ((1 - q) / q) ^ s) =
      ∑ Z0 : Finset U, ∑ F' ∈ (repSet M Z0).powersetCard s,
        ∑ _A ∈ H.filter (fun A => F' ⊆ A), bernoulliWeight q Z0 * ((1 - q) / q) ^ s := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun Z0 _ => ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun F' _ => ?_
      rw [Finset.sum_image]
      intro A₁ _ A₂ _ hEq
      exact congrArg (fun ⟨_, _, A⟩ => A) hEq
    · intro F₁ _ F₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨_, _, hEq⟩
      exact hne (congrArg (fun ⟨_, F', _⟩ => F') hEq).symm
  · intro Z₁ _ Z₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rcases Finset.mem_biUnion.mp ht1 with ⟨_, _, ht1'⟩
    rcases Finset.mem_image.mp ht1' with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp ht2 with ⟨_, _, ht2'⟩
    rcases Finset.mem_image.mp ht2' with ⟨_, _, hEq⟩
    exact hne (congrArg Prod.fst hEq).symm

private lemma single_round_fixed_s {U : Type*} [Fintype U] [DecidableEq U]
    {H G : Finset (Finset U)} {F : Finset U → Finset U}
    {q r : ℝ} {w_prev s : ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 < r)
    (hG_sub : G ⊆ H)
    (hF_sub : ∀ A ∈ G, F A ⊆ A)
    (hF_card : ∀ A ∈ G, (F A).card ≤ w_prev)
    (hH_spread : ∀ S : Finset U,
      ((H.filter (fun A => S ⊆ A)).card : ℝ) ≤ (r ^ S.card)⁻¹ * (H.card : ℝ)) :
    ∑ W : Finset U, bernoulliWeight q W *
      ((G.filter (fun A => (stepF G F W A).card = s)).card : ℝ) ≤
    (Nat.choose w_prev s : ℝ) * ((1 - q) / (q * r)) ^ s * (H.card : ℝ) := by
  let M : Finset (Finset U) := G.image F
  let P : Finset (Finset U × Finset U) :=
    (Finset.univ ×ˢ G).filter (fun p => (stepF G F p.fst p.snd).card = s)
  let φ : Finset U × Finset U → Finset U × Finset U × Finset U :=
    fun p => (p.fst ∪ stepF G F p.fst p.snd, stepF G F p.fst p.snd, p.snd)
  let Q : Finset (Finset U × Finset U × Finset U) :=
    Finset.univ.biUnion (fun Z0 : Finset U =>
      ((repSet M Z0).powersetCard s).biUnion (fun F' =>
        (H.filter (fun A => F' ⊆ A)).image (fun A => (Z0, F', A))))
  let g : Finset U × Finset U × Finset U → ℝ :=
    fun t => bernoulliWeight q t.fst * ((1 - q) / q) ^ s
  have hLHS :
      (∑ W : Finset U, bernoulliWeight q W *
        ((G.filter (fun A => (stepF G F W A).card = s)).card : ℝ)) =
      ∑ p ∈ P, bernoulliWeight q p.fst := by
    have h1 : ∀ W : Finset U,
        bernoulliWeight q W * ((G.filter (fun A => (stepF G F W A).card = s)).card : ℝ) =
        ∑ A ∈ G, if (stepF G F W A).card = s then bernoulliWeight q W else 0 := fun W => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [h1]
    rw [← Finset.sum_product']
    exact (Finset.sum_filter _ _).symm
  have hsubQ : P.image φ ⊆ Q := fun t ht => by
    rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hpMem, hcard⟩
    exact stepEnc_mem_target hG_sub hF_sub (Finset.mem_product.mp hpMem).right hcard
  have hQle : ∑ t ∈ Q, g t ≤
      ∑ Z0 : Finset U, bernoulliWeight q Z0 *
        ((Nat.choose w_prev s : ℝ) * ((1 - q) / (q * r)) ^ s * (H.card : ℝ)) := by
    rw [stepTarget_sum_eq H M q s]
    refine Finset.sum_le_sum fun Z0 _ => ?_
    have hinner :
        (∑ F' ∈ (repSet M Z0).powersetCard s,
          ∑ _A ∈ H.filter (fun A => F' ⊆ A), bernoulliWeight q Z0 * ((1 - q) / q) ^ s) =
        bernoulliWeight q Z0 * ((1 - q) / q) ^ s *
          ∑ F' ∈ (repSet M Z0).powersetCard s, ((H.filter (fun A => F' ⊆ A)).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun F' _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hinner]
    have hFsum :
        (∑ F' ∈ (repSet M Z0).powersetCard s, ((H.filter (fun A => F' ⊆ A)).card : ℝ)) ≤
        (Nat.choose w_prev s : ℝ) * ((r ^ s)⁻¹ * (H.card : ℝ)) := by
      calc (∑ F' ∈ (repSet M Z0).powersetCard s, ((H.filter (fun A => F' ⊆ A)).card : ℝ))
          ≤ ∑ _F' ∈ (repSet M Z0).powersetCard s, ((r ^ s)⁻¹ * (H.card : ℝ)) :=
            Finset.sum_le_sum fun F' hF' =>
              (Finset.mem_powersetCard.mp hF').right ▸ hH_spread F'
        _ = (Nat.choose (repSet M Z0).card s : ℝ) * ((r ^ s)⁻¹ * (H.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
        _ ≤ (Nat.choose w_prev s : ℝ) * ((r ^ s)⁻¹ * (H.card : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Nat.choose_le_choose s (repSet_card_le hF_card Z0)))
              (mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hr0) s)) (Nat.cast_nonneg _))
    have hmul_nn : 0 ≤ bernoulliWeight q Z0 * ((1 - q) / q) ^ s :=
      mul_nonneg (bernoulliWeight_nonneg (le_of_lt hq0) (le_of_lt hq1) Z0)
        (pow_nonneg (div_nonneg (sub_nonneg.mpr (le_of_lt hq1)) (le_of_lt hq0)) s)
    have hle := mul_le_mul_of_nonneg_left hFsum hmul_nn
    have halg : bernoulliWeight q Z0 * ((1 - q) / q) ^ s *
          ((Nat.choose w_prev s : ℝ) * ((r ^ s)⁻¹ * (H.card : ℝ))) =
        bernoulliWeight q Z0 *
          ((Nat.choose w_prev s : ℝ) * ((1 - q) / (q * r)) ^ s * (H.card : ℝ)) := by
      rw [div_pow, div_pow, mul_pow]
      have hqne : q ^ s ≠ 0 := pow_ne_zero s (ne_of_gt hq0)
      have hrne : r ^ s ≠ 0 := pow_ne_zero s (ne_of_gt hr0)
      field_simp [hqne, hrne]
    linarith
  calc (∑ W : Finset U, bernoulliWeight q W *
        ((G.filter (fun A => (stepF G F W A).card = s)).card : ℝ))
      = ∑ p ∈ P, g (φ p) := by
          rw [hLHS]
          exact Finset.sum_congr rfl fun p hp => stepEnc_weight hq0 p (Finset.mem_filter.mp hp).2
    _ = ∑ t ∈ P.image φ, g t := (Finset.sum_image (stepEnc_injOn G F P)).symm
    _ ≤ ∑ t ∈ Q, g t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubQ fun t _ _ =>
          mul_nonneg (bernoulliWeight_nonneg (le_of_lt hq0) (le_of_lt hq1) t.fst)
            (pow_nonneg (div_nonneg (sub_nonneg.mpr (le_of_lt hq1)) (le_of_lt hq0)) s)
    _ ≤ (Nat.choose w_prev s : ℝ) * ((1 - q) / (q * r)) ^ s * (H.card : ℝ) := by
        simpa only [← Finset.sum_mul, sum_bernoulliWeight, one_mul] using hQle

private lemma single_round_drop {U : Type*} [Fintype U] [DecidableEq U]
    {H G : Finset (Finset U)} {F : Finset U → Finset U}
    {q r : ℝ} {w_prev : ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 < r)
    (hα1 : (1 - q) / (q * r) ≤ 1)
    (hG_sub : G ⊆ H)
    (hF_sub : ∀ A ∈ G, F A ⊆ A)
    (hF_card : ∀ A ∈ G, (F A).card ≤ w_prev)
    (hH_spread : ∀ S : Finset U,
      ((H.filter (fun A => S ⊆ A)).card : ℝ) ≤ (r ^ S.card)⁻¹ * (H.card : ℝ)) :
    ∑ W : Finset U, bernoulliWeight q W *
      ((G \ stepG G F W (w_prev / 2)).card : ℝ) ≤
    (1 / 4 : ℝ) * (4 * ((1 - q) / (q * r))) ^ (w_prev / 2 + 1) * (H.card : ℝ) := by
  let α : ℝ := (1 - q) / (q * r)
  let m : ℕ := w_prev / 2 + 1
  have hα0 : 0 ≤ α :=
    div_nonneg (sub_nonneg.mpr (le_of_lt hq1)) (mul_nonneg (le_of_lt hq0) (le_of_lt hr0))
  have hsplit : ∀ W : Finset U,
      ((G \ stepG G F W (w_prev / 2)).card : ℝ) =
      ∑ s ∈ Finset.Icc m w_prev,
        ((G.filter (fun A => (stepF G F W A).card = s)).card : ℝ) := by
    intro W
    have hEq : G \ stepG G F W (w_prev / 2) =
        (Finset.Icc m w_prev).biUnion
          (fun s => G.filter (fun A => (stepF G F W A).card = s)) := by
      ext A
      simp only [Finset.mem_sdiff, stepG, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨hA, hnot⟩
        have hgt : w_prev / 2 < (stepF G F W A).card := by
          by_contra hle
          exact hnot ⟨hA, not_lt.mp hle⟩
        have hle : (stepF G F W A).card ≤ w_prev :=
          le_trans (Finset.card_le_card (stepF_subset hA)) (hF_card A hA)
        exact ⟨(stepF G F W A).card, ⟨by omega, hle⟩, hA, rfl⟩
      · rintro ⟨s, ⟨hs1, _⟩, hA, hcard⟩
        refine ⟨hA, ?_⟩
        intro ⟨_, hle⟩
        omega
    rw [hEq, Finset.card_biUnion]
    · push_cast
      rfl
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A h1 h2
      have hc1 := (Finset.mem_filter.mp h1).right
      have hc2 := (Finset.mem_filter.mp h2).right
      exact hne (hc1.symm.trans hc2)
  calc
    (∑ W : Finset U, bernoulliWeight q W * ((G \ stepG G F W (w_prev / 2)).card : ℝ))
      = ∑ W : Finset U, ∑ s ∈ Finset.Icc m w_prev,
          bernoulliWeight q W * ((G.filter (fun A => (stepF G F W A).card = s)).card : ℝ) := by
            refine Finset.sum_congr rfl fun W _ => ?_
            rw [hsplit W, Finset.mul_sum]
    _ = ∑ s ∈ Finset.Icc m w_prev, ∑ W : Finset U,
          bernoulliWeight q W * ((G.filter (fun A => (stepF G F W A).card = s)).card : ℝ) :=
            Finset.sum_comm
    _ ≤ ∑ s ∈ Finset.Icc m w_prev, (Nat.choose w_prev s : ℝ) * α ^ s * (H.card : ℝ) := by
            refine Finset.sum_le_sum fun s _ => ?_
            exact single_round_fixed_s hq0 hq1 hr0 hG_sub hF_sub hF_card hH_spread
    _ ≤ ∑ s ∈ Finset.Icc m w_prev, (Nat.choose w_prev s : ℝ) * α ^ m * (H.card : ℝ) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hms : m ≤ s := (Finset.mem_Icc.mp hs).left
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact pow_le_pow_of_le_one hα0 hα1 hms
    _ = (∑ s ∈ Finset.Icc m w_prev, (Nat.choose w_prev s : ℝ)) * α ^ m * (H.card : ℝ) := by
            rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ ((1 / 4 : ℝ) * (4 : ℝ) ^ m) * α ^ m * (H.card : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα0 m)
            exact sum_choose_tail_le_real w_prev
    _ = (1 / 4 : ℝ) * (4 * α) ^ m * (H.card : ℝ) := by
            rw [mul_pow]
            ring

/-! ### Multi-round halving state and drop bound -/

/-- State after `k` halving rounds in the spread lemma: `active` is the surviving subfamily
`G_k ⊆ H`, and `residual` assigns each `A ∈ G_k` its residual subset `F_k(A) ⊆ A` of cardinality
at most `ℓ / 2 ^ k`. -/
structure SpreadRoundState (U : Type*) where
  /-- Surviving subfamily `G_k ⊆ H` after `k` rounds. -/
  active : Finset (Finset U)
  /-- Residual map `F_k : Finset U → Finset U` after `k` rounds. -/
  residual : Finset U → Finset U

/-- Deterministic `k`-round halving state driven by `W : Fin k → Finset U`. -/
noncomputable def roundState {U : Type*} [DecidableEq U]
    (H : Finset (Finset U)) (ℓ : ℕ) :
    (k : ℕ) → (Fin k → Finset U) → SpreadRoundState U
  | 0, _ => ⟨H, id⟩
  | k + 1, W =>
    let st := roundState H ℓ k (Fin.init W)
    ⟨stepG st.active st.residual (W (Fin.last k)) (ℓ / 2 ^ (k + 1)),
     stepF st.active st.residual (W (Fin.last k))⟩

private lemma roundState_snoc {U : Type*} [DecidableEq U]
    (H : Finset (Finset U)) (ℓ k : ℕ)
    (W₀ : Fin k → Finset U) (W_last : Finset U) :
    roundState H ℓ (k + 1) (Fin.snoc W₀ W_last) =
      ⟨stepG (roundState H ℓ k W₀).active (roundState H ℓ k W₀).residual
        W_last (ℓ / 2 ^ (k + 1)),
       stepF (roundState H ℓ k W₀).active (roundState H ℓ k W₀).residual W_last⟩ := by
  have hinit : Fin.init (Fin.snoc W₀ W_last : Fin (k + 1) → Finset U) = W₀ := by
    ext i
    simp only [Fin.init, Fin.snoc_castSucc]
  have hlast : (Fin.snoc W₀ W_last : Fin (k + 1) → Finset U) (Fin.last k) = W_last := by
    simp only [Fin.snoc_last]
  simp only [roundState, hinit, hlast]

/-- Loop invariants of `roundState H ℓ k W` after `k` halving rounds. -/
theorem roundState_invariants {U : Type*} [DecidableEq U]
    {H : Finset (Finset U)} {ℓ : ℕ} (hwidth : ∀ A ∈ H, A.card ≤ ℓ) :
    ∀ (k : ℕ) (W : Fin k → Finset U),
      let st := roundState H ℓ k W
      st.active ⊆ H ∧
      (∀ A ∈ st.active, st.residual A ⊆ A) ∧
      (∀ A ∈ st.active, (st.residual A).card ≤ ℓ / 2 ^ k) ∧
      (∀ A ∈ st.active, ∃ B ∈ H, st.residual A = B \ Finset.univ.biUnion W) := by
  intro k
  induction k with
  | zero =>
    intro W
    dsimp only [roundState, id]
    refine ⟨Finset.Subset.refl H, fun A _ => Finset.Subset.refl A, fun A hA => ?_,
      fun A hA => ?_⟩
    · simpa only [pow_zero, Nat.div_one] using hwidth A hA
    · exact ⟨A, hA, by simp only [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.sdiff_empty]⟩
  | succ k ih =>
    intro W
    have hW : W = Fin.snoc (Fin.init W) (W (Fin.last k)) :=
      ((snocEquiv k).right_inv W).symm
    rw [hW, roundState_snoc, biUnion_snoc]
    set W₀ := Fin.init W
    set W_last := W (Fin.last k)
    rcases ih W₀ with ⟨hGsub, hFsub, _, hFrep⟩
    set G := (roundState H ℓ k W₀).active
    set F := (roundState H ℓ k W₀).residual
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Finset.Subset.trans (Finset.filter_subset _ G) hGsub
    · intro A hA
      have hAG : A ∈ G := (Finset.mem_filter.mp hA).left
      exact Finset.Subset.trans (stepF_subset hAG) (hFsub A hAG)
    · intro A hA
      exact (Finset.mem_filter.mp hA).right
    · intro A hA
      have hAG : A ∈ G := (Finset.mem_filter.mp hA).left
      have hBmem : stepMinSet G F W_last A ∈ G.image F :=
        (stepMinSet_spec (F := F) (W := W_last) hAG).left
      rcases Finset.mem_image.mp hBmem with ⟨A', hA', hEq⟩
      rcases hFrep A' hA' with ⟨B, hBH, hFA'⟩
      refine ⟨B, hBH, ?_⟩
      dsimp only [stepF]
      rw [← hEq, hFA']
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto

private noncomputable def roundStepDrop {U : Type*} [DecidableEq U]
    (H : Finset (Finset U)) (ℓ k : ℕ) (W₀ : Fin k → Finset U) (W_last : Finset U) : ℝ :=
  (((roundState H ℓ k W₀).active \
    stepG (roundState H ℓ k W₀).active (roundState H ℓ k W₀).residual W_last
      (ℓ / 2 ^ (k + 1))).card : ℝ)

private lemma roundState_drop_snoc_card {U : Type*} [DecidableEq U]
    {H : Finset (Finset U)} {ℓ : ℕ} (hwidth : ∀ A ∈ H, A.card ≤ ℓ)
    (k : ℕ) (W₀ : Fin k → Finset U) (W_last : Finset U) :
    ((H \ (roundState H ℓ (k + 1) (Fin.snoc W₀ W_last)).active).card : ℝ) =
      ((H \ (roundState H ℓ k W₀).active).card : ℝ) + roundStepDrop H ℓ k W₀ W_last := by
  rw [roundState_snoc]
  set G := (roundState H ℓ k W₀).active
  set G' := stepG G (roundState H ℓ k W₀).residual W_last (ℓ / 2 ^ (k + 1))
  have hGsub : G ⊆ H := (roundState_invariants hwidth k W₀).left
  have hG'sub : G' ⊆ G := Finset.filter_subset _ G
  have hEq : H \ G' = (H \ G) ∪ (G \ G') := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxH, hxG'⟩
      by_cases hxG : x ∈ G
      · exact Or.inr ⟨hxG, hxG'⟩
      · exact Or.inl ⟨hxH, hxG⟩
    · rintro (⟨hxH, hxG⟩ | ⟨hxG, hxG'⟩)
      · exact ⟨hxH, fun hxG' => hxG (hG'sub hxG')⟩
      · exact ⟨hGsub hxG, hxG'⟩
  have hdisj : Disjoint (H \ G) (G \ G') :=
    Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h1).right (Finset.mem_sdiff.mp h2).left
  dsimp only
  rw [hEq, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  rfl

private lemma roundState_drop_succ_sum {U : Type*} [Fintype U] [DecidableEq U]
    {H : Finset (Finset U)} {ℓ : ℕ} (hwidth : ∀ A ∈ H, A.card ≤ ℓ) (q : ℝ) (k : ℕ) :
    (∑ W : Fin (k + 1) → Finset U, prodWeight q W *
        ((H \ (roundState H ℓ (k + 1) W).active).card : ℝ)) =
      (∑ W₀ : Fin k → Finset U, prodWeight q W₀ * ((H \ (roundState H ℓ k W₀).active).card : ℝ)) +
      (∑ W₀ : Fin k → Finset U, prodWeight q W₀ *
        bernoulliExpect q (roundStepDrop H ℓ k W₀)) := by
  rw [← Equiv.sum_comp (snocEquiv k), Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun W₀ _ => ?_
  simp only [snocEquiv, Equiv.coe_fn_mk, prodWeight_snoc, roundState_drop_snoc_card hwidth]
  have hadd :
      (∑ W_last : Finset U, prodWeight q W₀ * bernoulliWeight q W_last *
          (((H \ (roundState H ℓ k W₀).active).card : ℝ) + roundStepDrop H ℓ k W₀ W_last)) =
      (prodWeight q W₀ * ((H \ (roundState H ℓ k W₀).active).card : ℝ)) *
        (∑ W_last : Finset U, bernoulliWeight q W_last) +
      prodWeight q W₀ * bernoulliExpect q (roundStepDrop H ℓ k W₀) := by
    unfold bernoulliExpect
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun W_last _ => by ring
  rw [hadd, sum_bernoulliWeight, mul_one]

/-- Expected number of sets dropped from `H` across `k` independent `Ber(q)^U` halving rounds. -/
theorem roundState_drop_sum {U : Type*} [Fintype U] [DecidableEq U]
    {H : Finset (Finset U)} {ℓ : ℕ} {q r : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 < r)
    (hα1 : (1 - q) / (q * r) ≤ 1)
    (hwidth : ∀ A ∈ H, A.card ≤ ℓ)
    (hH_spread : ∀ S : Finset U,
      ((H.filter (fun A => S ⊆ A)).card : ℝ) ≤ (r ^ S.card)⁻¹ * (H.card : ℝ))
    (k : ℕ) :
    ∑ W : Fin k → Finset U, prodWeight q W * ((H \ (roundState H ℓ k W).active).card : ℝ) ≤
      (∑ i : Fin k, (1 / 4 : ℝ) * (4 * ((1 - q) / (q * r))) ^ (ℓ / 2 ^ (i.val + 1) + 1)) *
        (H.card : ℝ) := by
  let α : ℝ := (1 - q) / (q * r)
  induction k with
  | zero =>
    simp only [roundState, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, mul_zero,
      Finset.sum_const_zero, Finset.univ_eq_empty, Finset.sum_empty, zero_mul, le_refl]
  | succ k ih =>
    rw [roundState_drop_succ_sum hwidth q k]
    have hdiv : ℓ / 2 ^ (k + 1) = (ℓ / 2 ^ k) / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have hsecond :
        (∑ W₀ : Fin k → Finset U, prodWeight q W₀ *
          bernoulliExpect q (roundStepDrop H ℓ k W₀)) ≤
        (1 / 4 : ℝ) * (4 * α) ^ (ℓ / 2 ^ (k + 1) + 1) * (H.card : ℝ) := by
      calc (∑ W₀ : Fin k → Finset U, prodWeight q W₀ *
              bernoulliExpect q (roundStepDrop H ℓ k W₀))
          ≤ ∑ W₀ : Fin k → Finset U, prodWeight q W₀ *
              ((1 / 4 : ℝ) * (4 * α) ^ (ℓ / 2 ^ (k + 1) + 1) * (H.card : ℝ)) := by
            refine Finset.sum_le_sum fun W₀ _ => mul_le_mul_of_nonneg_left ?_
              (prodWeight_nonneg (le_of_lt hq0) (le_of_lt hq1) W₀)
            rcases roundState_invariants hwidth k W₀ with ⟨hGsub, hFsub, hFcard, _⟩
            unfold bernoulliExpect roundStepDrop
            rw [hdiv]
            exact single_round_drop hq0 hq1 hr0 hα1 hGsub hFsub hFcard hH_spread
        _ = (1 / 4 : ℝ) * (4 * α) ^ (ℓ / 2 ^ (k + 1) + 1) * (H.card : ℝ) := by
            rw [← Finset.sum_mul, sum_prodWeight, one_mul]
    calc _ ≤ (∑ i : Fin k, (1 / 4 : ℝ) * (4 * α) ^ (ℓ / 2 ^ (i.val + 1) + 1)) * (H.card : ℝ) +
            (1 / 4 : ℝ) * (4 * α) ^ (ℓ / 2 ^ (k + 1) + 1) * (H.card : ℝ) := add_le_add ih hsecond
      _ = (∑ i : Fin (k + 1), (1 / 4 : ℝ) * (4 * α) ^ (ℓ / 2 ^ (i.val + 1) + 1)) * (H.card : ℝ) :=
            by rw [Fin.sum_univ_castSucc, add_mul]; simp only [Fin.val_castSucc, Fin.val_last]

end Cslib.Circuits.Monotone.RealWPluck
