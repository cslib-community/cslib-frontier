/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Asymmetric.CellProbe
public import CslibFrontier.Computability.Communication.Asymmetric.Protocol
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-!
# The MNSW98 Richness Lemma and exponential asymmetric / static cell-probe lower bounds

This module formalizes the deterministic and one-sided randomized Richness Lemmas of
[Miltersen, Nisan, Safra and Wigderson, Section 3.1, Lemma 5][MiltersenNisanSafraWigderson1998],
together with their asymmetric communication and static cell-probe lower bounds for Index,
Asymmetric Set Disjointness, and Partial Match.

## Main definitions

* `Cslib.Communication.IsRich`: `(u, v)`-richness of a Boolean matrix.
* `Cslib.Communication.indexFun`, `Cslib.Communication.asymDisj`,
  `Cslib.Communication.partialMatch`: explicit hard problems for asymmetric communication and
  static data structures.

## Main results

* `Cslib.Communication.Protocol.richness_lemma`,
  `Cslib.Communication.PublicCoin.oneSided_richness_lemma`: deterministic and one-sided public-coin
  Richness Lemmas.
* `Cslib.Communication.indexFun_asym_lower_bound`,
  `Cslib.Communication.indexFun_staticCellProbe_lower_bound`: Index lower bounds.
* `Cslib.Communication.asymDisj_asym_lower_bound`,
  `Cslib.Communication.asymDisj_staticCellProbe_lower_bound`: Asymmetric Set Disjointness lower
  bounds.
* `Cslib.Communication.partialMatch_asym_lower_bound_of_disj`,
  `Cslib.Communication.partialMatch_asym_lower_bound_of_index`,
  `Cslib.Communication.partialMatch_staticCellProbe_lower_bound_of_disj`,
  `Cslib.Communication.partialMatch_staticCellProbe_lower_bound_of_index`: Partial Match lower
  bounds in both regimes.

## References

* [P. B. Miltersen, N. Nisan, S. Safra, A. Wigderson, *On Data Structures and Asymmetric
  Communication Complexity*][MiltersenNisanSafraWigderson1998]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.Probability
open scoped BigOperators

/-- A Boolean matrix `f : X → Y → Bool` is **`(u, v)`-rich** when at least `v` columns `y : Y`
each contain at least `u` `true`-entries
[Miltersen, Nisan, Safra and Wigderson, Section 3.1][MiltersenNisanSafraWigderson1998]. -/
@[expose]
def IsRich {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) (u v : ℕ) : Prop :=
  v ≤ #{y : Y | u ≤ #{x : X | f x y = true}}

/-- Doubling step for richness bounds: `(n + 1) / 2 ≤ 2 ^ k' * c` with `k' + 1 ≤ k` yields
`n ≤ 2 ^ k * c`. -/
private theorem le_two_pow_mul_of_half {n k' k c : ℕ}
    (h : (n + 1) / 2 ≤ 2 ^ k' * c) (hk : k' + 1 ≤ k) : n ≤ 2 ^ k * c := by
  calc n ≤ 2 * ((n + 1) / 2) := by omega
    _ ≤ 2 * (2 ^ k' * c) := Nat.mul_le_mul_left 2 h
    _ = 2 ^ (k' + 1) * c := by
        rw [pow_succ']
        ring
    _ ≤ 2 ^ k * c := Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by omega) hk)

/-- Two-way pigeonhole for a finset covered by two Boolean-indexed pieces. -/
private theorem exists_bool_half_le_card {α : Type*} [DecidableEq α] {m : ℕ}
    {A : Finset α} {G : Bool → Finset α} (hm : m ≤ A.card)
    (hcov : A ⊆ G false ∪ G true) : ∃ b, (m + 1) / 2 ≤ (G b).card := by
  have hsum : m ≤ (G false).card + (G true).card :=
    hm.trans ((card_le_card hcov).trans (card_union_le _ _))
  exact if h0 : (m + 1) / 2 ≤ (G false).card then ⟨false, h0⟩ else ⟨true, by omega⟩

/-- Sub-rectangle inductive form of the MNSW98 Richness Lemma. -/
private theorem richness_lemma_aux {X Y : Type*} (p : Protocol X Y Bool) :
    ∀ (S : Finset X) (T : Finset Y) (u v : ℕ), 1 ≤ u → 1 ≤ v →
      v ≤ (T.filter fun y => u ≤ (S.filter fun x => p.run x y = true).card).card →
      ∃ (A : Finset X) (B : Finset Y), A ⊆ S ∧ B ⊆ T ∧
        (∀ x ∈ A, ∀ y ∈ B, p.run x y = true) ∧
        u ≤ 2 ^ p.aliceBits * A.card ∧
        v ≤ 2 ^ (p.aliceBits + p.bobBits) * B.card := by
  classical
  induction p with
  | output b =>
      intro S T u v hu hv hrich
      cases b with
      | false =>
          have h0 : (T.filter fun _ => u ≤ (S.filter fun _ => false = true).card).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ => by
              simp
              omega)
          change v ≤ (T.filter fun _ => u ≤ (S.filter fun _ => false = true).card).card at hrich
          omega
      | true =>
          change v ≤ (T.filter fun y => u ≤ (S.filter fun x => true = true).card).card at hrich
          obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hrich)
          have huS : u ≤ S.card := by simpa using (mem_filter.mp hy₀).2
          exact ⟨S, T, subset_rfl, subset_rfl, fun _ _ _ _ => rfl, by simpa using huS,
            by simpa using hrich.trans (card_filter_le _ _)⟩
  | bob send p₀ p₁ ih₀ ih₁ =>
      intro S T u v hu hv hrich
      let T_b (b : Bool) := T.filter fun y => send y = b
      let p_b (b : Bool) := cond b p₁ p₀
      let G_b (b : Bool) :=
        (T_b b).filter fun y => u ≤ (S.filter fun x => (p_b b).run x y = true).card
      obtain ⟨b, hb⟩ := exists_bool_half_le_card hrich (G := G_b) fun y hy => by
        rcases mem_filter.mp hy with ⟨hyT, hyu⟩
        cases hsy : send y <;> simp_all [G_b, T_b, p_b]
      obtain ⟨A, B, hAS, hBTb, hacc, hA, hB⟩ : ∃ A B, A ⊆ S ∧ B ⊆ T_b b ∧
          (∀ x ∈ A, ∀ y ∈ B, (p_b b).run x y = true) ∧
          u ≤ 2 ^ (p_b b).aliceBits * A.card ∧
          (v + 1) / 2 ≤ 2 ^ ((p_b b).aliceBits + (p_b b).bobBits) * B.card := by
        cases b
        · exact ih₀ S (T_b false) u ((v + 1) / 2) hu (by omega) hb
        · exact ih₁ S (T_b true) u ((v + 1) / 2) hu (by omega) hb
      have hbits : (p_b b).aliceBits ≤ (Protocol.bob send p₀ p₁).aliceBits ∧
          (p_b b).bobBits + 1 ≤ (Protocol.bob send p₀ p₁).bobBits := by
        cases b <;> simp only [p_b, Bool.cond_false, Bool.cond_true, Protocol.aliceBits_bob,
          Protocol.bobBits_bob] <;> omega
      refine ⟨A, B, hAS, hBTb.trans (filter_subset _ _), fun x hx y hy => ?_,
        hA.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hbits.1)),
        le_two_pow_mul_of_half hB (by omega)⟩
      have hsy : send y = b := (mem_filter.mp (hBTb hy)).2
      cases b <;> simpa [p_b, Protocol.run_bob, hsy] using hacc x hx y hy
  | alice send p₀ p₁ ih₀ ih₁ =>
      intro S T u v hu hv hrich
      let S_b (b : Bool) := S.filter fun x => send x = b
      let p_b (b : Bool) := cond b p₁ p₀
      set u' := (u + 1) / 2
      set v' := (v + 1) / 2
      let G_b (b : Bool) :=
        T.filter fun y => u' ≤ ((S_b b).filter fun x => (p_b b).run x y = true).card
      obtain ⟨b, hb⟩ := exists_bool_half_le_card hrich (G := G_b) fun y hy => by
        rcases mem_filter.mp hy with ⟨hyT, hyu⟩
        obtain ⟨c, hc⟩ := exists_bool_half_le_card hyu
          (G := fun c => (S_b c).filter fun x => (p_b c).run x y = true) fun x hx => by
            rcases mem_filter.mp hx with ⟨hxS, hxr⟩
            cases hsx : send x <;> simp_all [S_b, p_b]
        cases c
        · exact mem_union_left _ (mem_filter.mpr ⟨hyT, hc⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hyT, hc⟩)
      obtain ⟨A, B, hASb, hBT, hacc, hA, hB⟩ : ∃ A B, A ⊆ S_b b ∧ B ⊆ T ∧
          (∀ x ∈ A, ∀ y ∈ B, (p_b b).run x y = true) ∧
          u' ≤ 2 ^ (p_b b).aliceBits * A.card ∧
          v' ≤ 2 ^ ((p_b b).aliceBits + (p_b b).bobBits) * B.card := by
        cases b
        · exact ih₀ (S_b false) T u' v' (by omega) (by omega) hb
        · exact ih₁ (S_b true) T u' v' (by omega) (by omega) hb
      have hbits : (p_b b).aliceBits + 1 ≤ (Protocol.alice send p₀ p₁).aliceBits ∧
          (p_b b).bobBits ≤ (Protocol.alice send p₀ p₁).bobBits := by
        cases b <;> simp only [p_b, Bool.cond_false, Bool.cond_true, Protocol.aliceBits_alice,
          Protocol.bobBits_alice] <;> omega
      refine ⟨A, B, hASb.trans (filter_subset _ _), hBT, fun x hx y hy => ?_,
        le_two_pow_mul_of_half hA hbits.1, le_two_pow_mul_of_half hB (by omega)⟩
      have hsx : send x = b := (mem_filter.mp (hASb hx)).2
      cases b <;> simpa [p_b, Protocol.run_alice, hsx] using hacc x hx y hy

/-- **MNSW98 Richness Lemma** (deterministic step)
[Miltersen, Nisan, Safra and Wigderson, Section 3.1, Lemma 5 and
Appendix][MiltersenNisanSafraWigderson1998]:
if a `(u, v)`-rich Boolean function `f : X → Y → Bool` (`1 ≤ u`, `1 ≤ v`) is computed by a
deterministic `Protocol X Y Bool` `p`, then `f` contains a monochromatic `1`-rectangle `A × B`
satisfying `u ≤ 2 ^ p.aliceBits * A.card` and `v ≤ 2 ^ (p.aliceBits + p.bobBits) * B.card`. -/
theorem Protocol.richness_lemma {X Y : Type*} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hrich : IsRich f u v)
    (p : Protocol X Y Bool) (hp : ∀ x y, p.run x y = f x y) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, f x y = true) ∧
      u ≤ 2 ^ p.aliceBits * A.card ∧
      v ≤ 2 ^ (p.aliceBits + p.bobBits) * B.card := by
  have hrich_p :
      v ≤ (univ.filter fun y => u ≤ (univ.filter fun x => p.run x y = true).card).card := by
    change v ≤ (univ.filter fun y => u ≤ (univ.filter fun x => f x y = true).card).card at hrich
    simpa only [hp] using hrich
  obtain ⟨A, B, -, -, hacc, hA, hB⟩ := richness_lemma_aux p univ univ u v hu hv hrich_p
  exact ⟨A, B, fun x hx y hy => (hp x y).symm.trans (hacc x hx y hy), hA, hB⟩

/-- **One-sided-error public-coin Richness Lemma**
[Miltersen, Nisan, Safra and Wigderson, Section 3.1, Lemma 5][MiltersenNisanSafraWigderson1998]:
if `μ : PublicCoin X Y Bool` uses at most `a` Alice bits and `b` Bob bits on its support, never
accepts a `false`-entry of `f`, and errs with probability at most `1 / 2` on every `true`-entry of
`(u, v)`-rich `f` (`4 ≤ u`, `4 ≤ v`), then `f` contains a monochromatic `1`-rectangle `A × B` with
`u ≤ 8 * 2 ^ a * A.card` and `v ≤ 8 * 2 ^ (a + b) * B.card`. -/
theorem PublicCoin.oneSided_richness_lemma {X Y : Type*} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {u v a b : ℕ} (hu : 4 ≤ u) (hv : 4 ≤ v) (hrich : IsRich f u v)
    (μ : PublicCoin X Y Bool)
    (hbits : ∀ p ∈ μ.support, p.aliceBits ≤ a ∧ p.bobBits ≤ b)
    (hzero : ∀ p ∈ μ.support, ∀ x y, p.run x y = true → f x y = true)
    (herr : ∀ x y, f x y = true → μ.errorProb (fun x y z => f x y = z) x y ≤ 1 / 2) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, f x y = true) ∧
      u ≤ 8 * 2 ^ a * A.card ∧
      v ≤ 8 * 2 ^ (a + b) * B.card := by
  classical
  -- Mark exactly `u` true-entries in each of the `≥ v` rich columns via `Finset.sigma`.
  set R : Finset Y := univ.filter fun y => u ≤ #{x : X | f x y = true}
  have hR_ge : v ≤ R.card := hrich
  let Sy (y : Y) : Finset X :=
    if hy : y ∈ R then (exists_subset_card_eq (mem_filter.mp hy).2).choose else ∅
  have hSy (y : Y) (hy : y ∈ R) :
      Sy y ⊆ univ.filter (fun x => f x y = true) ∧ (Sy y).card = u := by
    simpa only [Sy, dite_eq_left hy] using (exists_subset_card_eq (mem_filter.mp hy).2).choose_spec
  let swapEmb : (Σ _ : Y, X) ↪ X × Y :=
    ⟨fun p => (p.2, p.1), fun _ _ h => Sigma.ext (Prod.mk.inj h).2 (heq_of_eq (Prod.mk.inj h).1)⟩
  let M : Finset (X × Y) := (R.sigma Sy).map swapEmb
  have hM_card : M.card = R.card * u := by
    rw [card_map, card_sigma, Finset.sum_congr rfl fun y hy => (hSy y hy).2, sum_const, smul_eq_mul]
  have hM_true : ∀ xy ∈ M, f xy.1 xy.2 = true := by
    rintro xy hxy
    rcases mem_map.mp hxy with ⟨⟨y, x⟩, hmem, rfl⟩
    exact (mem_filter.mp ((hSy y (mem_sigma.mp hmem).1).1 (mem_sigma.mp hmem).2)).2
  -- Pick a deterministic `p ∈ μ.support` achieving distributional error `≤ 1 / 2` on `Unif(M)`.
  have hM_ne : M.Nonempty := Finset.card_pos.mp (hM_card ▸ Nat.mul_pos (by omega) (by omega))
  have hsol : (Protocol.randomizedCost X Y Bool).Solves μ (1 / 2)
      (fun xy z => f xy.1 xy.2 = z) (↑M : Set (X × Y)) :=
    fun xy hxy => herr xy.1 xy.2 (hM_true xy hxy)
  obtain ⟨p, hp_supp, hp_err⟩ :=
    RandomizedCost.Solves.exists_distributionalError_le hsol
      (ν := PMF.uniformOfFinset M hM_ne)
      (fun xy hxy => by simpa [PMF.mem_support_uniformOfFinset_iff] using hxy)
  -- Convert distributional error `≤ 1 / 2` on `Unif(M)` to `M.card ≤ 2 * #{xy ∈ M | p.run = true}`.
  have hacc_count : M.card ≤ 2 * (M.filter fun xy => p.run xy.1 xy.2 = true).card := by
    rw [RandomizedCost.distributionalError, PMF.errorProb,
      PMF.toOuterMeasure_uniformOfFinset_toReal] at hp_err
    have hfilt : M.filter (· ∈ {xy : X × Y | ¬ f xy.1 xy.2 =
        (Protocol.randomizedCost X Y Bool).eval p xy}) =
        M.filter fun xy => ¬ p.run xy.1 xy.2 = true :=
      filter_congr fun xy hxy => by
        simp only [Set.mem_ofPred_eq, Protocol.randomizedCost, hM_true xy hxy]
        exact not_congr eq_comm
    rw [hfilt, div_le_iff₀ (Nat.cast_pos.mpr hM_ne.card_pos)] at hp_err
    have hfail : 2 * (M.filter fun xy => ¬ p.run xy.1 xy.2 = true).card ≤ M.card :=
      Nat.cast_le (α := ℝ).mp (by cast_linarith)
    have hpart := Finset.card_filter_add_card_filter_not (s := M) (fun xy => p.run xy.1 xy.2 = true)
    omega
  -- Markov across columns `y ∈ R`: at least `v / 4` columns have `≥ u / 4` accepted entries.
  set u' := u / 4
  set v' := v / 4
  set G : Finset Y := R.filter fun y => u' ≤ (univ.filter fun x => p.run x y = true).card
  have hG_ge : v' ≤ G.card := by
    have hfilt_eq : (M.filter fun xy => p.run xy.1 xy.2 = true) =
        (R.sigma fun y => (Sy y).filter fun x => p.run x y = true).map swapEmb := by
      rw [Finset.filter_map]
      congr 1
      ext ⟨y, x⟩
      simp only [mem_filter, mem_sigma, and_assoc]
      exact Iff.rfl
    have hacc_upper : (M.filter fun xy => p.run xy.1 xy.2 = true).card ≤
        G.card * u + R.card * u' :=
      calc (M.filter fun xy => p.run xy.1 xy.2 = true).card
          = ∑ y ∈ R, ((Sy y).filter fun x => p.run x y = true).card := by
              rw [hfilt_eq, card_map, card_sigma]
        _ ≤ ∑ y ∈ R, ((if y ∈ G then u else 0) + u') := Finset.sum_le_sum fun y hy => by
              split_ifs with hyG
              · exact ((card_filter_le _ _).trans (hSy y hy).2.le).trans (Nat.le_add_right _ _)
              · have hnot : ¬ u' ≤ (univ.filter fun x => p.run x y = true).card := fun h =>
                  hyG (mem_filter.mpr ⟨hy, h⟩)
                have hle : ((Sy y).filter fun x => p.run x y = true).card ≤
                    (univ.filter fun x => p.run x y = true).card :=
                  card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
                omega
        _ = G.card * u + R.card * u' := by
              rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (filter_subset _ _), Finset.sum_const, Finset.sum_const,
                smul_eq_mul, smul_eq_mul]
    rw [hM_card] at hacc_count
    have hru : 4 * (R.card * u') ≤ R.card * u := by
      simpa [mul_left_comm] using Nat.mul_le_mul_left R.card (Nat.mul_div_le u 4)
    have h4 : R.card * u ≤ (4 * G.card) * u := by
      rw [mul_assoc]
      omega
    have hRG : R.card ≤ 4 * G.card := Nat.le_of_mul_le_mul_right h4 (by omega)
    exact Nat.div_le_of_le_mul (by omega)
  have hrich_p :
      v' ≤ (univ.filter fun y => u' ≤ (univ.filter fun x => p.run x y = true).card).card :=
    hG_ge.trans (card_le_card fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2⟩)
  obtain ⟨A, B, -, -, hacc, hA, hB⟩ :=
    richness_lemma_aux p univ univ u' v' (by omega) (by omega) hrich_p
  obtain ⟨hpa, hpb⟩ := hbits p hp_supp
  have hscale {w k k' c : ℕ} (hw : 4 ≤ w) (h : w / 4 ≤ 2 ^ k * c) (hk : k ≤ k') :
      w ≤ 8 * 2 ^ k' * c := by
    calc w ≤ 8 * (w / 4) := by omega
      _ ≤ 8 * (2 ^ k' * c) := Nat.mul_le_mul_left 8
          (h.trans (Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by omega) hk)))
      _ = 8 * 2 ^ k' * c := by ring
  exact ⟨A, B, fun x hx y hy => hzero p hp_supp x y (hacc x hx y hy),
    hscale hu hA hpa, hscale hv hB (Nat.add_le_add hpa hpb)⟩

/-! ### Richness Lemma applications: Index, Asymmetric Set Disjointness, and Partial Match -/

/-- The **Index** function on `n` bits: Alice holds `i : Fin n`, Bob holds `y : BitString n`,
output is `y i`. -/
@[expose]
def indexFun (n : ℕ) (i : Fin n) (y : BitString n) : Bool :=
  y i

/-- At least `2 ^ (n - 1)` strings in `BitString n` (`1 ≤ n`) have at least `(n + 1) / 2` `true`
bits (by the bit-flip involution `y ↦ (! ·) ∘ y`). -/
theorem indexFun_isRich {n : ℕ} (hn : 1 ≤ n) :
    IsRich (indexFun n) ((n + 1) / 2) (2 ^ (n - 1)) := by
  set H : Finset (BitString n) := univ.filter fun y => (n + 1) / 2 ≤ #{i : Fin n | y i = true}
  let flip : BitString n → BitString n := fun y i => !y i
  have hflip_invol : ∀ y, flip (flip y) = y := fun y => funext fun i => Bool.not_not (y i)
  have hflip_inj : Function.Injective flip := Function.LeftInverse.injective hflip_invol
  have hcov : (univ : Finset (BitString n)) ⊆ H ∪ H.image flip := by
    intro y _
    by_cases hy : y ∈ H
    · exact mem_union_left _ hy
    · refine mem_union_right _ (mem_image.mpr ⟨flip y, ?_, hflip_invol y⟩)
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hnot : ¬ (n + 1) / 2 ≤ #{i : Fin n | y i = true} := fun h =>
        hy (mem_filter.mpr ⟨mem_univ y, h⟩)
      have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i => y i = true)
      have hcard_flip : #{i : Fin n | flip y i = true} = #{i : Fin n | ¬ y i = true} :=
        congrArg Finset.card (Finset.filter_congr fun i _ => by simp [flip])
      rw [card_univ, Fintype.card_fin] at hpart
      omega
  have h2H : 2 ^ n ≤ 2 * H.card := by
    calc 2 ^ n = (univ : Finset (BitString n)).card := by simp [BitString]
      _ ≤ (H ∪ H.image flip).card := card_le_card hcov
      _ ≤ H.card + (H.image flip).card := card_union_le _ _
      _ = H.card + H.card := by rw [card_image_of_injective _ hflip_inj]
      _ = 2 * H.card := by omega
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [hpow] at h2H
  exact Nat.le_of_mul_le_mul_left h2H (by omega)

private theorem card_le_of_bitString_fixed_on {n c : ℕ} {B : Finset (BitString n)}
    {U : Finset (Fin n)} {b₀ : Bool}
    (hB : 2 ^ (n - 1) ≤ 2 ^ c * B.card)
    (hfix : ∀ y ∈ B, ∀ i ∈ U, y i = b₀) :
    U.card ≤ c + 1 := by
  classical
  have hB_le : B.card ≤ 2 ^ (n - U.card) := by
    have hinj : Function.Injective (fun y : B => fun i : ↥Uᶜ => y.val i.val) := by
      intro y₁ y₂ heq
      refine Subtype.ext (funext fun i => ?_)
      by_cases hi : i ∈ U
      · rw [hfix y₁.val y₁.property i hi, hfix y₂.val y₂.property i hi]
      · exact congrFun heq ⟨i, mem_compl.mpr hi⟩
    have hcard_le : Fintype.card B ≤ Fintype.card (↥Uᶜ → Bool) :=
      Fintype.card_le_of_injective _ hinj
    have hcU : Uᶜ.card = n - U.card := by
      have := card_compl_add_card U
      rw [Fintype.card_fin] at this
      omega
    simpa [Fintype.card_pi, hcU] using hcard_le
  have h1 : 2 ^ (n - 1) ≤ 2 ^ c * 2 ^ (n - U.card) := hB.trans (Nat.mul_le_mul_left _ hB_le)
  rw [← pow_add] at h1
  have h2 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h1
  have hUn : U.card ≤ n := by simpa using card_le_univ U
  omega

/-- **Asymmetric communication lower bound for Index**
(cf. [Miltersen, Nisan, Safra and Wigderson, Section 3.2,
Theorem 7][MiltersenNisanSafraWigderson1998]):
every deterministic `Protocol` computing `indexFun n` (`1 ≤ n`) satisfies
`n ≤ 2 ^ (p.aliceBits + 1) * (p.aliceBits + p.bobBits + 1)`. -/
theorem indexFun_asym_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (p : Protocol (Fin n) (BitString n) Bool) (hp : ∀ i y, p.run i y = indexFun n i y) :
    n ≤ 2 ^ (p.aliceBits + 1) * (p.aliceBits + p.bobBits + 1) := by
  obtain ⟨A, B, hacc, hA, hB⟩ :=
    p.richness_lemma (by omega) (Nat.one_le_pow _ 2 (by omega)) (indexFun_isRich hn) hp
  have hA_le_ab : A.card ≤ p.aliceBits + p.bobBits + 1 :=
    card_le_of_bitString_fixed_on hB fun y hy i hi => hacc i hi y hy
  exact (le_two_pow_mul_of_half hA le_rfl).trans (Nat.mul_le_mul_left _ hA_le_ab)

/-- **Static cell-probe lower bound for Index**: every `t`-probe `StaticCellProbe` (`0 < S`)
answering `indexFun n` (`1 ≤ n`) satisfies
`n ≤ 2 ^ (t * Nat.clog 2 S + 2) * (t * Nat.clog 2 S + t * w + 2)`. -/
theorem indexFun_staticCellProbe_lower_bound {n S w t : ℕ} (hn : 1 ≤ n) (hS : 0 < S)
    (ds : StaticCellProbe (Fin n) (BitString n) Bool S w) (hrun : ds.RunsInProbes t)
    (hds : ∀ i y, ds.eval i y = indexFun n i y) :
    n ≤ 2 ^ (t * Nat.clog 2 S + 2) * (t * Nat.clog 2 S + t * w + 2) := by
  have hlb := indexFun_asym_lower_bound hn (ds.toProtocol hS t) fun i y =>
    (ds.run_toProtocol hS hrun i y).trans (hds i y)
  have ha := ds.aliceBits_toProtocol_le hS t
  have hb := ds.bobBits_toProtocol_le hS t
  exact hlb.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega) (by omega)) (by omega))

/-- **Asymmetric Set Disjointness**: Alice holds a `k`-element subset `x ⊆ Fin n`, Bob holds a
characteristic vector `y : BitString n`, output is `true` iff `∀ i ∈ x, y i = false`. -/
@[expose]
def asymDisj (n k : ℕ) (x : {s : Finset (Fin n) // s.card = k}) (y : BitString n) : Bool :=
  decide (∀ i ∈ x.val, y i = false)

/-- `asymDisj n k` is `(Nat.choose (n / 2) k, 2 ^ (n - 1))`-rich (`1 ≤ n`). -/
theorem asymDisj_isRich {n k : ℕ} (hn : 1 ≤ n) :
    IsRich (asymDisj n k) (Nat.choose (n / 2) k) (2 ^ (n - 1)) := by
  classical
  -- At least `2 ^ (n - 1)` strings `y` have at least `(n + 1) / 2 ≥ n / 2` zeros.
  have hzeros : 2 ^ (n - 1) ≤ #{y : BitString n | n / 2 ≤ #{i : Fin n | y i = false}} := by
    have hrich := indexFun_isRich hn
    let flip : BitString n → BitString n := fun y i => !y i
    have hbij : #{y : BitString n | (n + 1) / 2 ≤ #{i : Fin n | y i = true}} ≤
        #{y : BitString n | n / 2 ≤ #{i : Fin n | y i = false}} := by
      refine Finset.card_le_card_of_injOn flip ?_ ?_
      · intro y hy
        rw [mem_coe, mem_filter] at hy ⊢
        refine ⟨mem_univ _, ?_⟩
        have hcnt : #{i : Fin n | flip y i = false} = #{i : Fin n | y i = true} := by
          congr 1
          ext i
          simp [flip]
        rw [hcnt]
        omega
      · intro y₁ _ y₂ _ h
        exact funext fun i => by
          have := congrFun h i
          simpa [flip] using this
    exact hrich.trans hbij
  refine hzeros.trans (card_le_card fun y hy => ?_)
  rw [mem_filter] at hy ⊢
  refine ⟨mem_univ y, ?_⟩
  set Z : Finset (Fin n) := univ.filter fun i => y i = false
  have hZ_ge : n / 2 ≤ Z.card := hy.2
  have hbij : (Z.powersetCard k).card ≤
      #{x : {s : Finset (Fin n) // s.card = k} | asymDisj n k x y = true} := by
    have hattach : (Z.powersetCard k).attach.card ≤
        #{x : {s : Finset (Fin n) // s.card = k} | asymDisj n k x y = true} := by
      refine Finset.card_le_card_of_injOn
        (fun s : {t // t ∈ Z.powersetCard k} =>
          (⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩ : {t : Finset (Fin n) // t.card = k}))
        ?_ ?_
      · intro s _
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        simp only [asymDisj, decide_eq_true_eq]
        intro i hi
        exact (mem_filter.mp ((Finset.mem_powersetCard.mp s.property).1 hi)).2
      · intro s₁ _ s₂ _ h
        exact Subtype.ext (Subtype.mk.inj h)
    rwa [card_attach] at hattach
  calc Nat.choose (n / 2) k ≤ Nat.choose Z.card k := Nat.choose_le_choose k hZ_ge
    _ = (Z.powersetCard k).card := (Finset.card_powersetCard k Z).symm
    _ ≤ _ := hbij

/-- **Exponential asymmetric communication lower bound for Asymmetric Set Disjointness**
(cf. [Miltersen, Nisan, Safra and Wigderson, Section 3.3,
Theorem 9][MiltersenNisanSafraWigderson1998]):
every deterministic `Protocol` computing `asymDisj n k` (`1 ≤ n`, `k ≤ n / 2`) satisfies
`(n / 2 - k) ^ k ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k`. -/
theorem asymDisj_asym_lower_bound {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2)
    (p : Protocol {s : Finset (Fin n) // s.card = k} (BitString n) Bool)
    (hp : ∀ x y, p.run x y = asymDisj n k x y) :
    (n / 2 - k) ^ k ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k := by
  classical
  have hchoose_pos : 1 ≤ Nat.choose (n / 2) k := Nat.choose_pos hk
  obtain ⟨A, B, hacc, hA, hB⟩ := p.richness_lemma hchoose_pos (Nat.one_le_pow _ 2 (by omega))
    (asymDisj_isRich hn) hp
  set U : Finset (Fin n) := A.biUnion Subtype.val
  -- Every `x ∈ A` is a `k`-subset of `U`, so `A.card ≤ Nat.choose U.card k`.
  have hA_le_choose : A.card ≤ Nat.choose U.card k := by
    rw [← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
    · intro x hx
      rw [mem_coe, Finset.mem_powersetCard]
      exact ⟨fun i hi => mem_biUnion.mpr ⟨x, hx, hi⟩, x.property⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
  -- Every `y ∈ B` is `false` on all of `U`, so `U.card ≤ p.aliceBits + p.bobBits + 1`.
  have hU_le_ab : U.card ≤ p.aliceBits + p.bobBits + 1 :=
    card_le_of_bitString_fixed_on hB fun y hy i hi => by
      rcases mem_biUnion.mp hi with ⟨x, hxA, hix⟩
      have := hacc x hxA y hy
      simp only [asymDisj, decide_eq_true_eq] at this
      exact this i hix
  -- Convert `Nat.choose (n / 2) k ≤ 2 ^ a * Nat.choose U.card k` to powers via `descFactorial`.
  have hdesc : (n / 2).descFactorial k ≤ 2 ^ p.aliceBits * U.card.descFactorial k := by
    have hmul : k.factorial * Nat.choose (n / 2) k ≤
        k.factorial * (2 ^ p.aliceBits * Nat.choose U.card k) :=
      Nat.mul_le_mul_left _ (hA.trans (Nat.mul_le_mul_left _ hA_le_choose))
    rw [← Nat.descFactorial_eq_factorial_mul_choose,
      show k.factorial * (2 ^ p.aliceBits * Nat.choose U.card k) =
        2 ^ p.aliceBits * (k.factorial * Nat.choose U.card k) by ring,
      ← Nat.descFactorial_eq_factorial_mul_choose] at hmul
    exact hmul
  calc (n / 2 - k) ^ k
      ≤ (n / 2 + 1 - k) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ (n / 2).descFactorial k := Nat.pow_sub_le_descFactorial (n / 2) k
    _ ≤ 2 ^ p.aliceBits * U.card.descFactorial k := hdesc
    _ ≤ 2 ^ p.aliceBits * U.card ^ k := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow U.card k)
    _ ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU_le_ab k)

/-- **Static cell-probe lower bound for Asymmetric Set Disjointness**: every `t`-probe
`StaticCellProbe` (`0 < S`) answering `asymDisj n k` (`1 ≤ n`, `k ≤ n / 2`) satisfies
`(n / 2 - k) ^ k ≤ 2 ^ (t * Nat.clog 2 S + 1) * (t * Nat.clog 2 S + t * w + 2) ^ k`. -/
theorem asymDisj_staticCellProbe_lower_bound {n k S w t : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2)
    (hS : 0 < S) (ds : StaticCellProbe {s : Finset (Fin n) // s.card = k} (BitString n) Bool S w)
    (hrun : ds.RunsInProbes t) (hds : ∀ x y, ds.eval x y = asymDisj n k x y) :
    (n / 2 - k) ^ k ≤ 2 ^ (t * Nat.clog 2 S + 1) * (t * Nat.clog 2 S + t * w + 2) ^ k := by
  have hlb := asymDisj_asym_lower_bound hn hk (ds.toProtocol hS t) fun x y =>
    (ds.run_toProtocol hS hrun x y).trans (hds x y)
  have ha := ds.aliceBits_toProtocol_le hS t
  have hb := ds.bobBits_toProtocol_le hS t
  exact hlb.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega) ha)
    (Nat.pow_le_pow_left (by omega) k))

/-- **Partial Match** on `d` strings of length `m`: Alice holds a query `q : Fin m → Option Bool`
(`none` = wildcard `*`, `some b` = required bit `b`), Bob holds `D : Fin d → BitString m`,
output is `true` iff some string `D j` matches `q` on all non-wildcard coordinates
[Miltersen, Nisan, Safra and Wigderson, Section 2][MiltersenNisanSafraWigderson1998]. -/
@[expose]
def partialMatch (m d : ℕ) (q : Fin m → Option Bool) (D : Fin d → BitString m) : Bool :=
  decide (∃ j : Fin d, ∀ i : Fin m, ∀ b : Bool, q i = some b → D j i = b)

/-- **Asymmetric communication lower bound for Partial Match (disjointness regime)**: for every
`1 ≤ d`, `1 ≤ m`, `k ≤ m / 2`, every `Protocol` computing `partialMatch m d` satisfies
`(m / 2 - k) ^ k ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k`. -/
theorem partialMatch_asym_lower_bound_of_disj {m d k : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hk : k ≤ m / 2)
    (p : Protocol (Fin m → Option Bool) (Fin d → BitString m) Bool)
    (hp : ∀ q D, p.run q D = partialMatch m d q D) :
    (m / 2 - k) ^ k ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k := by
  let φ : {s : Finset (Fin m) // s.card = k} → (Fin m → Option Bool) :=
    fun x i => if i ∈ x.val then some false else none
  let ψ : BitString m → (Fin d → BitString m) := fun y _ => y
  have hcomp : ∀ x y, (p.comap φ ψ).run x y = asymDisj m k x y := by
    intro x y
    rw [Protocol.run_comap, hp, Bool.eq_iff_iff]
    simp only [partialMatch, asymDisj, φ, ψ, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hj⟩ i hi
      exact hj i false (by simp [hi])
    · intro h
      refine ⟨⟨0, hd⟩, fun i b hb => ?_⟩
      by_cases hi : i ∈ x.val
      · simp only [hi, ite_true, Option.some.injEq] at hb
        subst hb
        exact h i hi
      · simp [hi] at hb
  have hlb := asymDisj_asym_lower_bound hm hk (p.comap φ ψ) hcomp
  simpa only [Protocol.aliceBits_comap, Protocol.bobBits_comap] using hlb

/-- **Asymmetric communication lower bound for Partial Match (index regime)**: for every `1 ≤ n`
and `Nat.clog 2 n + 1 ≤ m`, every `Protocol` computing `partialMatch m n` satisfies
`n ≤ 2 ^ (p.aliceBits + 1) * (p.aliceBits + p.bobBits + 1)`. -/
theorem partialMatch_asym_lower_bound_of_index {m n : ℕ} (hn : 1 ≤ n) (hm : Nat.clog 2 n + 1 ≤ m)
    (p : Protocol (Fin m → Option Bool) (Fin n → BitString m) Bool)
    (hp : ∀ q D, p.run q D = partialMatch m n q D) :
    n ≤ 2 ^ (p.aliceBits + 1) * (p.aliceBits + p.bobBits + 1) := by
  let enc : Fin n → BitString (Nat.clog 2 n) := BitString.indexBits
  have henc_inj : Function.Injective enc := BitString.indexBits_injective
  let φ : Fin n → (Fin m → Option Bool) := fun i k =>
    if h : k.val < Nat.clog 2 n then some (enc i ⟨k.val, h⟩)
    else if k.val = Nat.clog 2 n then some true else none
  let ψ : BitString n → (Fin n → BitString m) := fun y j k =>
    if h : k.val < Nat.clog 2 n then enc j ⟨k.val, h⟩
    else if k.val = Nat.clog 2 n then y j else false
  have hcomp : ∀ i y, (p.comap φ ψ).run i y = indexFun n i y := by
    intro i y
    rw [Protocol.run_comap, hp, Bool.eq_iff_iff]
    simp only [partialMatch, indexFun, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj⟩
      have heq_enc : enc j = enc i := funext fun r => by
        have hr : r.val < m := lt_of_lt_of_le r.isLt (by omega)
        have hstep := hj ⟨r.val, hr⟩ (enc i r) (by simp [φ, r.isLt])
        simpa [ψ, r.isLt] using hstep
      have hji : j = i := henc_inj heq_enc
      subst hji
      have hstep := hj ⟨Nat.clog 2 n, by omega⟩ true (by simp [φ])
      simpa [ψ] using hstep
    · intro hyi
      refine ⟨i, fun k b hb => ?_⟩
      by_cases hlt : k.val < Nat.clog 2 n
      · simp only [φ, hlt, dite_true, Option.some.injEq] at hb
        subst hb
        simp [ψ, hlt]
      · by_cases heq : k.val = Nat.clog 2 n
        · simp only [φ, hlt, dite_false] at hb
          simp only [heq, ite_true, Option.some.injEq] at hb
          subst hb
          simp [ψ, heq, hyi]
        · simp [φ, hlt, heq] at hb
  have hlb := indexFun_asym_lower_bound hn (p.comap φ ψ) hcomp
  simpa only [Protocol.aliceBits_comap, Protocol.bobBits_comap] using hlb

/-- **Static cell-probe lower bound for Partial Match (disjointness regime)**. -/
theorem partialMatch_staticCellProbe_lower_bound_of_disj {m d k S w t : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hk : k ≤ m / 2) (hS : 0 < S)
    (ds : StaticCellProbe (Fin m → Option Bool) (Fin d → BitString m) Bool S w)
    (hrun : ds.RunsInProbes t) (hds : ∀ q D, ds.eval q D = partialMatch m d q D) :
    (m / 2 - k) ^ k ≤ 2 ^ (t * Nat.clog 2 S + 1) * (t * Nat.clog 2 S + t * w + 2) ^ k := by
  have hlb := partialMatch_asym_lower_bound_of_disj hm hd hk (ds.toProtocol hS t) fun q D =>
    (ds.run_toProtocol hS hrun q D).trans (hds q D)
  have ha := ds.aliceBits_toProtocol_le hS t
  have hb := ds.bobBits_toProtocol_le hS t
  exact hlb.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega) ha)
    (Nat.pow_le_pow_left (by omega) k))

/-- **Static cell-probe lower bound for Partial Match (index regime)**. -/
theorem partialMatch_staticCellProbe_lower_bound_of_index {m n S w t : ℕ}
    (hn : 1 ≤ n) (hm : Nat.clog 2 n + 1 ≤ m) (hS : 0 < S)
    (ds : StaticCellProbe (Fin m → Option Bool) (Fin n → BitString m) Bool S w)
    (hrun : ds.RunsInProbes t) (hds : ∀ q D, ds.eval q D = partialMatch m n q D) :
    n ≤ 2 ^ (t * Nat.clog 2 S + 2) * (t * Nat.clog 2 S + t * w + 2) := by
  have hlb := partialMatch_asym_lower_bound_of_index hn hm (ds.toProtocol hS t) fun q D =>
    (ds.run_toProtocol hS hrun q D).trans (hds q D)
  have ha := ds.aliceBits_toProtocol_le hS t
  have hb := ds.bobBits_toProtocol_le hS t
  exact hlb.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega) (by omega)) (by omega))

end Cslib.Communication
