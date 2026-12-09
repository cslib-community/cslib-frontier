/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SetFamily.RaoEncodingStep
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import CslibFrontier.Foundations.Combinatorics.Sunflower.LowerBound
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-`Real` Sharpened Spread Lemma, ALWZ Robust Sunflowers, and Random Matchings

Strictly zero-`Real`, zero-`Complex`, zero-`noncomputable` (`assert_not_exists Real`,
`assert_not_exists Complex`), pure-`Foundations` formalization over `ℚ` built atop the `C = 4`
Rao coding-fragmentation engine
(`CslibFrontier.Foundations.Combinatorics.SetFamily.RaoEncodingStep`) of:

1. **Spread-Lemma & Fractional Kahn–Kalai Corollaries** (after [Rao2020]; [ParkPham2024];
   [BellChueluechaWarnke2021]): single-pass `C = 10` compatibility bounds deduced directly from
   `rao_coverCost_le_min` and `rao_spread_miss_prob_le`, arbitrary-`(α, ε)` spread, canonical
   half-cost (`1 / 2`) fractional expectation-threshold bound at `20 * (Nat.log 2 w + 1) * q`, and
   unit-cost (`< 1`) corollary at `10 * (Nat.log 2 w + 1) * q` (after
   [FrankstonKahnNarayananPark2021]; [KahnKalai2007]; [Talagrand2010Small]).
2. **ALWZ `(α, β)`-Robust Sunflowers, `≤ 18 r (⌊log₂ w⌋ + 1)` Bound & Random Matchings**
   (after [AlweissLovettWuZhang2021], Def. 1.7, Lem. 1.8, Thm. 1.9, Def. 1.10): exact-kernel
   robust-to-classical bridge, `(α, β)`-robust sunflower existence, tight `graphFamily` product
   lower bound up to `β ≤ (1 - α) ^ m`, `18 r (⌊log₂ w⌋ + 1)` bound beating `sunflowerBound`, and
   `G(n, n, p)` perfect-matching threshold `30 * (Nat.log 2 n + 1) / n`.

## Main definitions

* `Cslib.SetFamily.IsRobustSunflower`: exact-kernel `(α, β)`-robust sunflower with core
  `K = ⋂_{A ∈ S} A`.
* `Cslib.SetFamily.ratSunflowerBase`: sharpened integer sunflower base
  `10 * ((50 * (r - 1)) / 29 + 1) * (Nat.log 2 w + 1)`.
* `Cslib.SetFamily.bipartitePerfectMatchings`: family of all `n!` perfect matchings in `K_{n, n}`.

## Main results

* `Cslib.SetFamily.rat_coverCost_sub_le_ratBernProb`: single-pass `C = 10` coding-fragmentation
  threshold theorem (deduced from `rao_coverCost_le_min`).
* `Cslib.SetFamily.ratBernProb_ge_of_isRatFracSpread`: single-pass `C = 10` fractional spread lemma
  (`hit ≥ 29 / 50`, deduced from `rao_ratBernProb_ge_of_isRatFracSpread`).
* `Cslib.SetFamily.rat_spread_lemma`: two-parameter `(α, ε)`-spread lemma (deduced from
  `rao_spread_miss_prob_le`).
* `Cslib.SetFamily.rat_fractional_kahnKalai`: canonical half-cost (`1 / 2`) fractional
  expectation-threshold corollary at `min 1 (20 * (Nat.log 2 w + 1) * q)`.
* `Cslib.SetFamily.rat_unitCost_fractional_kahnKalai`: unit-cost (`< 1`) fractional
  expectation-threshold corollary at `min 1 (10 * (Nat.log 2 w + 1) * q)`.
* `Cslib.SetFamily.IsRobustSunflower.exists_isSunflower`: robust-to-classical sunflower bridge.
* `Cslib.SetFamily.exists_isRobustSunflower_of_pow_lt`: ALWZ `(α, β)`-robust sunflower theorem.
* `Cslib.SetFamily.ratBernProb_graphFamily`: exact product law `(1 - (1 - α) ^ m) ^ w` on
  `Cslib.Sunflower.graphFamily (Fin w) (Fin m)`.
* `Cslib.SetFamily.not_exists_isRobustSunflower_graphFamily`: tight `m ^ w` robust-sunflower-free
  product lower bound on `Cslib.Sunflower.graphFamily` whenever `β ≤ (1 - α) ^ m`.
* `Cslib.SetFamily.ratSunflowerBase_le_eighteen_mul`: linear upper bound
  `ratSunflowerBase r w ≤ 18 * r * (Nat.log 2 w + 1)`.
* `Cslib.SetFamily.containsSunflower_of_ratSunflowerBase_pow_lt`: sharpened
  `≤ (18 r (⌊log₂ w⌋ + 1)) ^ w` sunflower theorem.
* `Cslib.SetFamily.mul_pow_ratSunflowerBase_lt_sunflowerBound_eventually`: exponential improvement
  over Erdős–Rado `Cslib.sunflowerBound`.
* `Cslib.SetFamily.isRatSpread_bipartitePerfectMatchings`: Stirling-free rational
  `(n / 3)`-spreadness of `bipartitePerfectMatchings n`.
* `Cslib.SetFamily.ratBernProb_bipartitePerfectMatchings_ge`: `G(n, n, p)` perfect-matching
  threshold at `min 1 (30 * (⌊log₂ n⌋ + 1) / n)`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.SetFamily

open Finset

/-! ### 1. `C = 10` Spread-Lemma & Fractional Kahn–Kalai Corollaries (via `RaoEncodingStep`) -/

private theorem ratBernProb_four_le_ten {X : Type*} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (w : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    ratBernProb (min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) ≤
      ratBernProb (min 1 (10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) :=
  ratBernProb_mono_p (upperClosure_upper H) (le_min zero_le_one (by positivity))
    (min_le_min_left 1 (by nlinarith [Nat.cast_nonneg (α := ℚ) (Nat.log 2 w + 1)]))
    (min_le_left _ _)

/-- **Single-Pass `C = 10` Coding-Fragmentation Threshold Theorem:** if every integral cover `G`
of a `w`-bounded family `H` satisfies `c ≤ ∑ T ∈ G, q ^ #T` (`0 ≤ q`), then
`c - 21 / 50 ≤ ratBernProb (min 1 (10 * (Nat.log 2 w + 1) * q)) (upperClosure H)`. -/
theorem rat_coverCost_sub_le_ratBernProb {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q c : ℚ} (hq : 0 ≤ q)
    (hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      c ≤ ∑ T ∈ G, q ^ T.card) :
    c - 21 / 50 ≤
      ratBernProb (min 1 (10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) := by
  have hmain := rao_coverCost_le_min hw hq hcov
  have hle1 : ratBernProb (min 1 (4 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) ≤ 1 :=
    ratBernProb_le_one (le_min zero_le_one (by positivity)) (min_le_left _ _) _
  have hmono := ratBernProb_four_le_ten H w hq
  linarith

/-- **Single-Pass `C = 10` Fractional Spread Lemma (`hit ≥ 29 / 50 > 1 / 2`).** -/
theorem ratBernProb_ge_of_isRatFracSpread {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q : ℚ} (hq : 0 ≤ q)
    (hsp : IsRatFracSpread q H) :
    (29 / 50 : ℚ) ≤
      ratBernProb (min 1 (10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) := by
  have hhit := rao_ratBernProb_ge_of_isRatFracSpread hw hq hsp
  have hmono := ratBernProb_four_le_ten H w hq
  linarith

/-- **Two-Parameter `(α, ε)`-Spread Lemma** (after [AlweissLovettWuZhang2021], Thm. 1.9,
[Rao2020], [FrankstonKahnNarayananPark2021], [BellChueluechaWarnke2021], and [ParkPham2024]:
`log log`-free `C = 10` bound). -/
theorem rat_spread_lemma {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ} {F : Finset (Finset X)}
    (hne : F.Nonempty) (hw : ∀ S ∈ F, S.card ≤ w) {α ε κ : ℚ}
    (hα1 : α ≤ 1) (hε0 : 0 < ε) (hκ : 0 < κ)
    (hsp : IsRatSpread κ F)
    (hthresh : ((10 * max 1 (Nat.clog 2 ⌈ε⁻¹⌉₊) * (Nat.log 2 w + 1) : ℕ) : ℚ) ≤ α * κ) :
    1 - ε < ratBernProb α (upperClosure F) := by
  set t : ℕ := max 1 (Nat.clog 2 ⌈ε⁻¹⌉₊)
  have ht1 : 1 ≤ t := le_max_left _ _
  have htlog : Nat.clog 2 ⌈ε⁻¹⌉₊ ≤ t := le_max_right _ _
  have hthresh4 : ((4 * t * (Nat.log 2 w + 1) : ℕ) : ℚ) ≤ α * κ := by
    have hnat : 4 * t * (Nat.log 2 w + 1) ≤ 10 * t * (Nat.log 2 w + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact (Nat.cast_le.2 hnat).trans hthresh
  have hmiss := rao_spread_miss_prob_le hne hw hα1 hκ hsp hthresh4
  have hpow2 : (1 / 5 : ℚ) ^ t < (1 / 2 : ℚ) ^ t :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have h2t : (⌈ε⁻¹⌉₊ : ℚ) ≤ (2 : ℚ) ^ t := by
    exact_mod_cast (Nat.le_pow_clog (by omega : 1 < 2) ⌈ε⁻¹⌉₊).trans
      (Nat.pow_le_pow_right (by omega) htlog)
  have hepsinv : ε⁻¹ ≤ (2 : ℚ) ^ t := (Nat.le_ceil ε⁻¹).trans h2t
  have h2t_inv : (1 / 2 : ℚ) ^ t ≤ ε := by
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ t := by positivity
    rw [one_div, inv_pow]
    calc
      ((2 : ℚ) ^ t)⁻¹ ≤ (ε⁻¹)⁻¹ := (inv_le_inv₀ h2pos (inv_pos.2 hε0)).2 hepsinv
      _ = ε := inv_inv ε
  linarith

private theorem hasRatFracCoverLe_of_integralCover {X : Type*} [Fintype X]
    {q : ℚ} {G H : Finset (Finset X)} (hG : ∀ S ∈ H, ∃ T ∈ G, T ⊆ S) :
    HasRatFracCoverLe q (∑ T ∈ G, q ^ T.card) H := by
  classical
  refine ⟨fun T => if T ∈ G then 1 else 0, ?_, ?_, ?_⟩
  · intro T
    dsimp only
    split_ifs <;> norm_num
  · intro S hS
    obtain ⟨T₀, hT₀G, hT₀S⟩ := hG S hS
    have h1 : (1 : ℚ) ≤ (if T₀ ∈ G then (1 : ℚ) else 0) := by
      simp only [hT₀G, ↓reduceIte, le_refl]
    exact h1.trans (single_le_sum (f := fun T : Finset X => if T ∈ G then (1 : ℚ) else 0)
      (fun T _ => by split_ifs <;> norm_num) (mem_powerset.2 hT₀S))
  · have hsum : ∑ T : Finset X, (if T ∈ G then (1 : ℚ) else 0) * q ^ T.card =
        ∑ T ∈ G, q ^ T.card := by
      simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    exact hsum.le

/-- **Fractional Expectation-Threshold Corollary (`20 (⌊log₂ w⌋ + 1) q`)**
(after [FrankstonKahnNarayananPark2021], Thm. 1.1; [KahnKalai2007]; [Talagrand2010Small];
[ParkPham2024]): if `H` is `w`-bounded and admits no rational fractional `q`-cover of total weight
at most `1 / 2` (`¬ HasRatFracCoverLe q (1 / 2) H`, matching the canonical half-cost definition of
`q_f(H)` and `Cslib.Threshold.IsSmall`), then
`1 / 2 < ratBernProb (min 1 (20 * (Nat.log 2 w + 1) * q)) (upperClosure H)`. -/
theorem rat_fractional_kahnKalai {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q : ℚ} (hq : 0 ≤ q)
    (hnocov : ¬ HasRatFracCoverLe q (1 / 2) H) :
    (1 / 2 : ℚ) <
      ratBernProb (min 1 (20 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) := by
  have hcov2 : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      (1 : ℚ) ≤ ∑ T ∈ G, (2 * q) ^ T.card := by
    intro G hG
    by_cases hemp : (∅ : Finset X) ∈ G
    · have h1 : (1 : ℚ) ≤ (2 * q) ^ (∅ : Finset X).card := by
        simp only [card_empty, pow_zero, le_refl]
      exact h1.trans (single_le_sum (f := fun T : Finset X => (2 * q) ^ T.card)
        (fun T _ => pow_nonneg (by linarith) _) hemp)
    · have hgt : (1 / 2 : ℚ) < ∑ T ∈ G, q ^ T.card := by
        by_contra hle
        obtain ⟨g, hg0, hgcov, hgwt⟩ := hasRatFracCoverLe_of_integralCover (q := q) hG
        exact hnocov ⟨g, hg0, hgcov, hgwt.trans (le_of_not_gt hle)⟩
      have h2le : 2 * ∑ T ∈ G, q ^ T.card ≤ ∑ T ∈ G, (2 * q) ^ T.card := by
        rw [mul_sum]
        refine sum_le_sum fun T hT => ?_
        have hTne : T ≠ ∅ := fun h => hemp (h ▸ hT)
        have hTpos : 1 ≤ T.card := card_pos.2 (ne_empty_iff_nonempty.1 hTne)
        have h2pow : (2 : ℚ) ≤ (2 : ℚ) ^ T.card := by
          simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hTpos
        calc
          2 * q ^ T.card ≤ (2 : ℚ) ^ T.card * q ^ T.card :=
            mul_le_mul_of_nonneg_right h2pow (pow_nonneg hq _)
          _ = (2 * q) ^ T.card := (mul_pow 2 q T.card).symm
      linarith
  have hmain := rat_coverCost_sub_le_ratBernProb hw (by linarith : 0 ≤ 2 * q) hcov2
  have hpeq : 10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * (2 * q) =
      20 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q := by ring
  rw [hpeq] at hmain
  linarith

/-- **Unit-Cost (`< 1`) Fractional Expectation-Threshold Corollary (`10 (⌊log₂ w⌋ + 1) q`)**:
if `H` is `w`-bounded and admits no rational fractional `q`-cover of total weight strictly below
`1`, then `1 / 2 < ratBernProb (min 1 (10 * (Nat.log 2 w + 1) * q)) (upperClosure H)`. -/
theorem rat_unitCost_fractional_kahnKalai {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {H : Finset (Finset X)} (hw : ∀ S ∈ H, S.card ≤ w) {q : ℚ} (hq : 0 ≤ q)
    (hnocov : ∀ c : ℚ, c < 1 → ¬ HasRatFracCoverLe q c H) :
    (1 / 2 : ℚ) <
      ratBernProb (min 1 (10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * q)) (upperClosure H) := by
  have hcov : ∀ G : Finset (Finset X), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      (1 : ℚ) ≤ ∑ T ∈ G, q ^ T.card := by
    intro G hG
    by_contra hlt
    exact hnocov (∑ T ∈ G, q ^ T.card) (lt_of_not_ge hlt) (hasRatFracCoverLe_of_integralCover hG)
  have hmain := rat_coverCost_sub_le_ratBernProb hw hq hcov
  linarith

/-! ### 3. ALWZ `(α, β)`-Robust Sunflowers, `≤ 18 r` Bound, and `G(n, n, p)` Matchings -/

/-- `(α, β)`-robust sunflower with core `K` ([AlweissLovettWuZhang2021], Def. 1.7): `S` is
nonempty, `K` is the exact intersection `⋂_{A ∈ S} A` (`∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A`), `K ∉ S`,
and a random `α`-biased subset contains a petal `A \ K` with probability `> 1 - β`. -/
@[expose] def IsRobustSunflower {X : Type*} [Fintype X] [DecidableEq X] (α β : ℚ)
    (S : Finset (Finset X)) (K : Finset X) : Prop :=
  S.Nonempty ∧ (∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A) ∧ K ∉ S ∧
    1 - β < ratBernProb α (upperClosure (S.image (· \ K)))

private theorem card_colorings_fiber {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} (hm : 1 ≤ m)
    (j : Fin m) (W : Finset X) :
    (((Finset.univ : Finset (X → Fin m)).filter
      (fun c => Finset.univ.filter (fun x => c x = j) = W)).card : ℚ) =
    (m : ℚ) ^ Fintype.card X * ratBernWt (m : ℚ)⁻¹ W := by
  classical
  set S : Finset X := Finset.univ \ W
  set C : Finset (Fin m) := Finset.univ.erase j
  have hScard : S.card = Fintype.card X - W.card := by
    rw [card_sdiff_of_subset (subset_univ W), card_univ]
  have hCcard : C.card = m - 1 := by
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  have hbij : ((Finset.univ : Finset (X → Fin m)).filter
      (fun c => Finset.univ.filter (fun x => c x = j) = W)).card =
      ((Finset.univ : Finset ({x : X // x ∈ S} → {k : Fin m // k ∈ C})).card) := by
    refine card_bij (fun c hc x =>
      ⟨c x.val, mem_erase.2 ⟨?_, mem_univ _⟩⟩) ?_ ?_ ?_
    · have hW := (mem_filter.1 hc).right
      intro hcj
      have hxW : x.val ∈ W := by
        rw [← hW]
        exact mem_filter.2 ⟨mem_univ _, hcj⟩
      exact (mem_sdiff.1 x.property).right hxW
    · intro _ _; exact mem_univ _
    · intro c₁ hc₁ c₂ hc₂ heq
      have hW₁ := (mem_filter.1 hc₁).right
      have hW₂ := (mem_filter.1 hc₂).right
      funext x
      by_cases hxW : x ∈ W
      · have hx1 : x ∈ Finset.univ.filter (fun y => c₁ y = j) := hW₁.symm ▸ hxW
        have hx2 : x ∈ Finset.univ.filter (fun y => c₂ y = j) := hW₂.symm ▸ hxW
        exact (mem_filter.1 hx1).right.trans (mem_filter.1 hx2).right.symm
      · have hxS : x ∈ S := mem_sdiff.2 ⟨mem_univ _, hxW⟩
        exact congrArg Subtype.val (congrFun heq ⟨x, hxS⟩)
    · intro g _
      refine ⟨fun x => if hx : x ∈ W then j else (g ⟨x, mem_sdiff.2 ⟨mem_univ _, hx⟩⟩).val,
        mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · ext x
        simp only [mem_filter, mem_univ, true_and]
        by_cases hxW : x ∈ W
        · simp only [hxW, ↓reduceDIte]
        · simp only [hxW, ↓reduceDIte]
          have hne : (g ⟨x, mem_sdiff.2 ⟨mem_univ _, hxW⟩⟩).val ≠ j :=
            (mem_erase.1 (g ⟨x, mem_sdiff.2 ⟨mem_univ _, hxW⟩⟩).property).left
          simp only [hne]
      · funext x
        have hxW : x.val ∉ W := (mem_sdiff.1 x.property).right
        exact Subtype.ext (by simp only [hxW, ↓reduceDIte])
  have hcard_nat : ((Finset.univ : Finset (X → Fin m)).filter
      (fun c => Finset.univ.filter (fun x => c x = j) = W)).card =
      (m - 1) ^ (Fintype.card X - W.card) := by
    rw [hbij, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hCcard, hScard]
  rw [hcard_nat]
  have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 (by omega)
  have hWle : W.card ≤ Fintype.card X := card_le_univ W
  have h1sub : (1 : ℚ) - (m : ℚ)⁻¹ = ((m - 1 : ℕ) : ℚ) / (m : ℚ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    field_simp [hmpos.ne']
  rw [ratBernWt, h1sub, inv_pow, div_pow]
  have hsplit : (m : ℚ) ^ Fintype.card X =
      (m : ℚ) ^ W.card * (m : ℚ) ^ (Fintype.card X - W.card) := by
    rw [← pow_add, Nat.add_sub_of_le hWle]
  rw [hsplit]
  have hp1 : (m : ℚ) ^ W.card ≠ 0 := pow_ne_zero _ hmpos.ne'
  have hp2 : (m : ℚ) ^ (Fintype.card X - W.card) ≠ 0 := pow_ne_zero _ hmpos.ne'
  push_cast
  field_simp [hp1, hp2]

/-- **Robust-to-Classical Sunflower Bridge** (after [AlweissLovettWuZhang2021], Lem. 1.8,
generalized from `m = r, β = 1 / r` to arbitrary `m ≥ 1` with `r - 1 ≤ m (1 - β)`). -/
theorem IsRobustSunflower.exists_isSunflower {X : Type*} [Fintype X] [DecidableEq X] {r m : ℕ}
    (hm : 1 ≤ m) {β : ℚ} {S : Finset (Finset X)} {K : Finset X}
    (hrob : IsRobustSunflower (m : ℚ)⁻¹ β S K) (hrm : ((r - 1 : ℕ) : ℚ) ≤ (m : ℚ) * (1 - β)) :
    ∃ T ⊆ S, T.card = r ∧ Cslib.IsSunflower T K := by
  classical
  rcases r with _ | r'
  · exact ⟨∅, empty_subset _, card_empty, fun _ h => absurd h (notMem_empty _),
      fun _ h => absurd h (notMem_empty _)⟩
  · obtain ⟨_, hKiff, hKnot, hprob⟩ := hrob
    have hKsub : ∀ A ∈ S, K ⊆ A := fun A hA x hx => (hKiff x).1 hx A hA
    set P : Finset (Finset X) := S.image (· \ K)
    set U : Finset (Finset X) := upperClosure P
    let colorClass : (X → Fin m) → Fin m → Finset X :=
      fun c j => Finset.univ.filter fun x => c x = j
    have hlayer : ∀ j : Fin m,
        (((Finset.univ : Finset (X → Fin m)).filter (fun c => colorClass c j ∈ U)).card : ℚ) =
          (m : ℚ) ^ Fintype.card X * ratBernProb (m : ℚ)⁻¹ U := by
      intro j
      have hpart : ((Finset.univ : Finset (X → Fin m)).filter (fun c => colorClass c j ∈ U)).card =
          ∑ W ∈ U, ((Finset.univ : Finset (X → Fin m)).filter (fun c => colorClass c j = W)).card :=
        by
          rw [← card_biUnion]
          · congr 1
            ext c
            simp only [mem_filter, mem_univ, true_and, mem_biUnion]
            exact ⟨fun h => ⟨colorClass c j, h, rfl⟩, fun ⟨W, hW, heq⟩ => heq ▸ hW⟩
          · intro W₁ _ W₂ _ hne
            refine disjoint_left.2 fun c hc₁ hc₂ => hne ?_
            exact (mem_filter.1 hc₁).right.symm.trans (mem_filter.1 hc₂).right
      rw [hpart, Nat.cast_sum, ratBernProb, mul_sum]
      exact sum_congr rfl fun W _ => card_colorings_fiber hm j W
    have htot : (∑ c : X → Fin m,
          (((Finset.univ : Finset (Fin m)).filter (fun j => colorClass c j ∈ U)).card : ℚ)) =
        (m : ℚ) ^ Fintype.card X * ((m : ℚ) * ratBernProb (m : ℚ)⁻¹ U) := by
      have hswap : (∑ c : X → Fin m,
            (((Finset.univ : Finset (Fin m)).filter (fun j => colorClass c j ∈ U)).card : ℚ)) =
          ∑ j : Fin m,
            (((Finset.univ : Finset (X → Fin m)).filter (fun c => colorClass c j ∈ U)).card : ℚ) :=
        by
          simp only [card_filter, Nat.cast_sum]
          exact sum_comm
      rw [hswap]
      have heq : ∑ j : Fin m,
            (((Finset.univ : Finset (X → Fin m)).filter (fun c => colorClass c j ∈ U)).card : ℚ) =
          ∑ _j : Fin m, (m : ℚ) ^ Fintype.card X * ratBernProb (m : ℚ)⁻¹ U :=
        sum_congr rfl fun j _ => hlayer j
      rw [heq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 (by omega)
    have hpowpos : (0 : ℚ) < (m : ℚ) ^ Fintype.card X := pow_pos hmpos _
    have hstrict : (m : ℚ) ^ Fintype.card X * (r' : ℚ) <
        ∑ c : X → Fin m,
          (((Finset.univ : Finset (Fin m)).filter (fun j => colorClass c j ∈ U)).card : ℚ) := by
      rw [htot]
      refine mul_lt_mul_of_pos_left ?_ hpowpos
      have h1 : (r' : ℚ) ≤ (m : ℚ) * (1 - β) := by
        simpa only [Nat.add_sub_cancel] using hrm
      have h2 : (m : ℚ) * (1 - β) < (m : ℚ) * ratBernProb (m : ℚ)⁻¹ U :=
        mul_lt_mul_of_pos_left hprob hmpos
      exact lt_of_le_of_lt h1 h2
    obtain ⟨c, -, hc⟩ : ∃ c ∈ (Finset.univ : Finset (X → Fin m)),
        (r' : ℚ) < ((Finset.univ : Finset (Fin m)).filter (fun j => colorClass c j ∈ U)).card := by
      by_contra h
      have hall : ∀ c ∈ (Finset.univ : Finset (X → Fin m)),
          (((Finset.univ : Finset (Fin m)).filter (fun j => colorClass c j ∈ U)).card : ℚ) ≤
            (r' : ℚ) := fun c hc => le_of_not_gt fun hgt => h ⟨c, hc, hgt⟩
      have hle : ∑ c : X → Fin m,
            (((Finset.univ : Finset (Fin m)).filter (fun j => colorClass c j ∈ U)).card : ℚ) ≤
          ∑ _c : X → Fin m, (r' : ℚ) := sum_le_sum hall
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        at hle
      linarith
    have hcard_ge : r' + 1 ≤
        ((Finset.univ : Finset (Fin m)).filter (fun j => colorClass c j ∈ U)).card := by
      have hlt : r' < ((Finset.univ : Finset (Fin m)).filter (fun j => colorClass c j ∈ U)).card :=
        Nat.cast_lt.1 hc
      omega
    obtain ⟨J, hJsub, hJcard⟩ := exists_subset_card_eq hcard_ge
    have hpick : ∀ j ∈ J, ∃ A ∈ S, A \ K ⊆ colorClass c j := by
      intro j hj
      have hjU : colorClass c j ∈ U := (mem_filter.1 (hJsub hj)).right
      obtain ⟨B, hBP, hBsub⟩ := (mem_filter.1 hjU).right
      obtain ⟨A, hAS, rfl⟩ := mem_image.1 hBP
      exact ⟨A, hAS, hBsub⟩
    choose A hAS hAsub using hpick
    set T : Finset (Finset X) := J.attach.image fun j => A j.val j.property
    have hne_pet : ∀ j : {j // j ∈ J}, (A j.val j.property \ K).Nonempty := by
      intro j
      by_contra h
      have hemp : A j.val j.property \ K = ∅ := not_nonempty_iff_eq_empty.1 h
      have heq : A j.val j.property = K :=
        Subset.antisymm (sdiff_eq_empty_iff_subset.1 hemp) (hKsub _ (hAS j.val j.property))
      exact hKnot (heq ▸ hAS j.val j.property)
    have hdisj_pet : ∀ j₁ j₂ : {j // j ∈ J}, j₁ ≠ j₂ →
        Disjoint (A j₁.val j₁.property \ K) (A j₂.val j₂.property \ K) := by
      intro j₁ j₂ hne
      have hcc : Disjoint (colorClass c j₁.val) (colorClass c j₂.val) := by
        refine disjoint_left.2 fun x hx₁ hx₂ => hne (Subtype.ext ?_)
        exact (mem_filter.1 hx₁).right.symm.trans (mem_filter.1 hx₂).right
      exact hcc.mono (hAsub j₁.val j₁.property) (hAsub j₂.val j₂.property)
    have hinj : Set.InjOn (fun j : {j // j ∈ J} => A j.val j.property) J.attach := by
      intro j₁ _ j₂ _ heq
      dsimp only at heq
      by_contra hne
      have hd := hdisj_pet j₁ j₂ hne
      rw [heq] at hd
      obtain ⟨x, hx⟩ := hne_pet j₂
      exact disjoint_left.1 hd hx hx
    refine ⟨T, ?_, ?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨j, -, rfl⟩ := mem_image.1 hB
      exact hAS j.val j.property
    · rw [card_image_of_injOn hinj, card_attach, hJcard]
    · intro B hB
      obtain ⟨j, -, rfl⟩ := mem_image.1 hB
      exact hKsub _ (hAS j.val j.property)
    · intro B₁ hB₁ B₂ hB₂ hBne
      obtain ⟨j₁, -, rfl⟩ := mem_image.1 hB₁
      obtain ⟨j₂, -, rfl⟩ := mem_image.1 hB₂
      have hjne : j₁ ≠ j₂ := fun h => hBne (by rw [h])
      have hd := hdisj_pet j₁ j₂ hjne
      ext x
      simp only [mem_inter]
      constructor
      · rintro ⟨hx₁, hx₂⟩
        by_contra hxK
        exact disjoint_left.1 hd (mem_sdiff.2 ⟨hx₁, hxK⟩) (mem_sdiff.2 ⟨hx₂, hxK⟩)
      · intro hxK
        exact ⟨hKsub _ (hAS j₁.val j₁.property) hxK, hKsub _ (hAS j₂.val j₂.property) hxK⟩

/-- Cardinality bijection for a link filter when `T` is disjoint from the core `K`. -/
theorem card_filter_link_image_sdiff {X : Type*} [DecidableEq X] (F : Finset (Finset X))
    {S : Finset (Finset X)} {K T : Finset X} (hdisj : Disjoint T K) (hSK : ∀ A ∈ S, K ⊆ A)
    (hSF : ∀ A, K ∪ T ⊆ A → (A ∈ S ↔ A ∈ F)) :
    ((S.image (· \ K)).filter (T ⊆ ·)).card = (F.filter (K ∪ T ⊆ ·)).card := by
  refine card_bij (fun B _ => B ∪ K) ?_ ?_ ?_
  · intro B hB
    obtain ⟨hBim, hTB⟩ := mem_filter.1 hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hBim
    have hKTA : K ∪ T ⊆ A := union_subset (hSK A hA) (hTB.trans sdiff_subset)
    rw [sdiff_union_of_subset (hSK A hA)]
    exact mem_filter.2 ⟨(hSF A hKTA).1 hA, hKTA⟩
  · intro B₁ hB₁ B₂ hB₂ heq
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.1 (mem_filter.1 hB₁).left
    obtain ⟨A₂, hA₂, rfl⟩ := mem_image.1 (mem_filter.1 hB₂).left
    rw [sdiff_union_of_subset (hSK A₁ hA₁), sdiff_union_of_subset (hSK A₂ hA₂)] at heq
    rw [heq]
  · intro A hA
    obtain ⟨hAF, hKTA⟩ := mem_filter.1 hA
    have hKA : K ⊆ A := subset_union_left.trans hKTA
    exact ⟨A \ K, mem_filter.2 ⟨mem_image.2 ⟨A, (hSF A hKTA).2 hAF, rfl⟩,
      subset_sdiff.2 ⟨subset_union_right.trans hKTA, hdisj⟩⟩, sdiff_union_of_subset hKA⟩

/-- A link filter above `T` is empty whenever `T` is not disjoint from the erased core `K`. -/
theorem filter_link_image_sdiff_eq_empty {X : Type*} [DecidableEq X]
    {S : Finset (Finset X)} {K T : Finset X} (hnot : ¬ Disjoint T K) :
    (S.image (· \ K)).filter (T ⊆ ·) = ∅ := by
  ext B
  simp only [mem_filter, notMem_empty, iff_false, not_and]
  intro hB hTB
  obtain ⟨A, -, rfl⟩ := mem_image.1 hB
  exact hnot (disjoint_sdiff_self_left.mono_left hTB)

private theorem exists_maximal_spread_link {X : Type*} [Finite X] [DecidableEq X] {w : ℕ}
    {F : Finset (Finset X)} (hunif : ∀ A ∈ F, A.card = w) {κ : ℚ} (hκ : 1 < κ)
    (hlarge : κ ^ w < (F.card : ℚ)) :
    ∃ K : Finset X, let S := F.filter (K ⊆ ·)
      S.Nonempty ∧ (∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A) ∧ K ∉ S ∧
        (∀ B ∈ S.image (· \ K), B.card ≤ w) ∧ IsRatSpread κ (S.image (· \ K)) := by
  let _ : Fintype X := Fintype.ofFinite X
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  let Φ : Finset X → ℚ := fun K => κ ^ K.card * ((F.filter (K ⊆ ·)).card : ℚ)
  obtain ⟨K, -, hKmax⟩ := exists_max_image (Finset.univ : Finset (Finset X)) Φ ⟨∅, mem_univ _⟩
  have hΦ_gt : κ ^ w < Φ K := by
    have h0 : Φ ∅ = (F.card : ℚ) := by
      have hflt : F.filter (∅ ⊆ ·) = F := by
        ext A
        simp only [mem_filter, empty_subset, and_true]
      simp only [Φ, card_empty, pow_zero, one_mul, hflt]
    exact lt_of_lt_of_le (h0 ▸ hlarge) (hKmax ∅ (mem_univ _))
  set S : Finset (Finset X) := F.filter (K ⊆ ·)
  have hΦ_pos : 0 < Φ K := (pow_pos hκ0 w).trans hΦ_gt
  have hSne : S.Nonempty := by
    by_contra h
    have h0 : S.card = 0 := card_eq_zero.2 (not_nonempty_iff_eq_empty.1 h)
    have hΦ0 : Φ K = 0 := by simp only [Φ, S, h0, Nat.cast_zero, mul_zero]
    linarith
  have hKiff : ∀ x, x ∈ K ↔ ∀ A ∈ S, x ∈ A := by
    intro x
    refine ⟨fun hx A hA => (mem_filter.1 hA).right hx, fun hall => ?_⟩
    by_contra hxK
    have hflt_eq : F.filter (insert x K ⊆ ·) = S := by
      ext A
      simp only [S, mem_filter]
      refine ⟨fun ⟨hAF, hins⟩ => ⟨hAF, (subset_insert x K).trans hins⟩, fun ⟨hAF, hKA⟩ => ⟨hAF, ?_⟩⟩
      exact insert_subset (hall A (mem_filter.2 ⟨hAF, hKA⟩)) hKA
    have hΦ_ins : Φ (insert x K) = κ * Φ K := by
      simp only [Φ, hflt_eq, S, card_insert_of_notMem hxK, pow_succ']
      ring
    have hle := hKmax (insert x K) (mem_univ _)
    nlinarith
  have hKlt : K.card < w := by
    by_contra hge
    have hge' : w ≤ K.card := Nat.le_of_not_lt hge
    obtain ⟨A₀, hA₀⟩ := hSne
    have hA₀F : A₀ ∈ F := (mem_filter.1 hA₀).left
    have hKA₀ : K ⊆ A₀ := (mem_filter.1 hA₀).right
    have hcard_le : K.card ≤ w := (card_le_card hKA₀).trans_eq (hunif A₀ hA₀F)
    have hKeq : K.card = w := le_antisymm hcard_le hge'
    have hSle1 : S.card ≤ 1 := by
      refine card_le_one.2 fun A hA B hB => ?_
      have hAK : K = A := eq_of_subset_of_card_le (mem_filter.1 hA).right
        (by rw [hunif A (mem_filter.1 hA).left, hKeq])
      have hBK : K = B := eq_of_subset_of_card_le (mem_filter.1 hB).right
        (by rw [hunif B (mem_filter.1 hB).left, hKeq])
      exact hAK.symm.trans hBK
    have hΦle : Φ K ≤ κ ^ w := by
      have h1 : (S.card : ℚ) ≤ 1 := by exact_mod_cast hSle1
      have hpow : 0 ≤ κ ^ w := (pow_pos hκ0 w).le
      simp only [Φ, hKeq]
      nlinarith
    linarith
  have hKnot : K ∉ S := fun hK => by
    have := hunif K (mem_filter.1 hK).left
    omega
  have hinj : Set.InjOn (· \ K) S := by
    intro A hA B hB heq
    dsimp only at heq
    rw [← sdiff_union_of_subset (mem_filter.1 hA).right,
      ← sdiff_union_of_subset (mem_filter.1 hB).right, heq]
  refine ⟨K, hSne, hKiff, hKnot, ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    exact (card_le_card sdiff_subset).trans_eq (hunif A (mem_filter.1 hA).left)
  · intro T
    rw [card_image_of_injOn hinj]
    by_cases hdisj : Disjoint T K
    · rw [card_filter_link_image_sdiff F hdisj (fun A hA => (mem_filter.1 hA).right)
        (fun A hKTA => by
          rw [mem_filter]
          exact and_iff_left (subset_union_left.trans hKTA))]
      have hKpow : (0 : ℚ) < κ ^ K.card := pow_pos hκ0 K.card
      have hmax := hKmax (K ∪ T) (mem_univ _)
      have hcard : (K ∪ T).card = K.card + T.card := card_union_of_disjoint hdisj.symm
      have hmul : κ ^ K.card * (κ ^ T.card * ((F.filter (K ∪ T ⊆ ·)).card : ℚ)) ≤
          κ ^ K.card * (S.card : ℚ) := by
        calc
          κ ^ K.card * (κ ^ T.card * ((F.filter (K ∪ T ⊆ ·)).card : ℚ))
            = Φ (K ∪ T) := by simp only [Φ, hcard, pow_add]; ring
          _ ≤ Φ K := hmax
          _ = κ ^ K.card * (S.card : ℚ) := rfl
      exact le_of_mul_le_mul_left hmul hKpow
    · rw [filter_link_image_sdiff_eq_empty hdisj, card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _

/-- **ALWZ `(α, β)`-Robust Sunflower Theorem** (after [AlweissLovettWuZhang2021], Thm. 1.9,
sharpened to a `log log`-free `C = 10` base via [FrankstonKahnNarayananPark2021],
[BellChueluechaWarnke2021], and [ParkPham2024]). -/
theorem exists_isRobustSunflower_of_pow_lt {X : Type*} [Fintype X] [DecidableEq X] {w : ℕ}
    {F : Finset (Finset X)} (hunif : ∀ A ∈ F, A.card = w) {α β : ℚ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hlarge : (((10 * max 1 (Nat.clog 2 ⌈β⁻¹⌉₊) * (Nat.log 2 w + 1) : ℕ) : ℚ) / α) ^ w <
      (F.card : ℚ)) :
    ∃ S ⊆ F, ∃ K : Finset X, IsRobustSunflower α β S K := by
  set M : ℕ := 10 * max 1 (Nat.clog 2 ⌈β⁻¹⌉₊) * (Nat.log 2 w + 1)
  have hM10 : 10 ≤ M := by
    have h1 : 1 ≤ max 1 (Nat.clog 2 ⌈β⁻¹⌉₊) := le_max_left _ _
    have h2 : 1 ≤ Nat.log 2 w + 1 := Nat.succ_pos _
    dsimp only [M]
    nlinarith
  set κ : ℚ := (M : ℚ) / α
  have hκ1 : 1 < κ := by
    have hMgt : (1 : ℚ) < (M : ℚ) := by exact_mod_cast (show 1 < M by omega)
    exact (one_lt_div hα0).2 (hα1.trans_lt hMgt)
  obtain ⟨K, hSne, hKiff, hKnot, hbw, hsp⟩ := exists_maximal_spread_link hunif hκ1 hlarge
  set S : Finset (Finset X) := F.filter (K ⊆ ·)
  refine ⟨S, filter_subset _ F, K, hSne, hKiff, hKnot, ?_⟩
  have hthresh : (M : ℚ) ≤ α * κ := by
    simp only [κ]
    rw [mul_div_cancel₀ _ hα0.ne']
  exact rat_spread_lemma (hSne.image (· \ K)) hbw hα1 hβ0 (zero_lt_one.trans hκ1) hsp hthresh

/-- Exact product law `(1 - (1 - α) ^ m) ^ w` on `Cslib.Sunflower.graphFamily (Fin w) (Fin m)`. -/
theorem ratBernProb_graphFamily (w m : ℕ) (α : ℚ) :
    ratBernProb α (upperClosure (Cslib.Sunflower.graphFamily (Fin w) (Fin m))) =
      (1 - (1 - α) ^ m) ^ w := by
  classical
  set U : Finset (Finset (Fin w × Fin m)) :=
    upperClosure (Cslib.Sunflower.graphFamily (Fin w) (Fin m))
  let row : Finset (Fin w × Fin m) → Fin w → Finset (Fin m) :=
    fun W i => Finset.univ.filter fun j => (i, j) ∈ W
  let nonEmptyRows : Finset (Finset (Fin m)) := Finset.univ.erase ∅
  have hrow_card : ∀ W : Finset (Fin w × Fin m), W.card = ∑ i : Fin w, (row W i).card := by
    intro W
    have hpart : W = Finset.univ.biUnion fun i : Fin w => (row W i).map
        ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).right⟩ := by
      ext ⟨i, j⟩
      simp only [mem_biUnion, mem_univ, true_and, mem_map, row, mem_filter]
      constructor
      · intro h
        exact ⟨i, j, h, rfl⟩
      · rintro ⟨i', j', h, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact h
    conv_lhs => rw [hpart]
    rw [card_biUnion]
    · exact sum_congr rfl fun i _ => card_map _
    · intro i₁ _ i₂ _ hne
      refine disjoint_left.2 fun x hx₁ hx₂ => hne ?_
      obtain ⟨_, _, rfl⟩ := mem_map.1 hx₁
      obtain ⟨_, _, heq⟩ := mem_map.1 hx₂
      exact (Prod.mk.inj heq).left.symm
  have hrow_rem : ∀ W : Finset (Fin w × Fin m),
      Fintype.card (Fin w × Fin m) - W.card = ∑ i : Fin w, (m - (row W i).card) := by
    intro W
    have hsum_add : ∑ i : Fin w, (m - (row W i).card) + ∑ i : Fin w, (row W i).card =
        ∑ _i : Fin w, m := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => Nat.sub_add_cancel ?_
      exact (card_le_univ (row W i)).trans_eq (Fintype.card_fin m)
    have htot : Fintype.card (Fin w × Fin m) = ∑ _i : Fin w, m := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [hrow_card W, htot]
    omega
  have hmemU : ∀ W : Finset (Fin w × Fin m), W ∈ U ↔ ∀ i : Fin w, row W i ∈ nonEmptyRows := by
    intro W
    simp only [U, upperClosure, mem_filter, mem_univ, true_and, nonEmptyRows, mem_erase,
      and_true]
    constructor
    · rintro ⟨S, hS, hSW⟩ i
      obtain ⟨f, rfl⟩ := Cslib.Sunflower.mem_graphFamily.1 hS
      refine ne_empty_iff_nonempty.2 ⟨f i, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      exact hSW (Cslib.Sunflower.mem_functionGraph.2 rfl)
    · intro hall
      have hex : ∀ i : Fin w, ∃ j : Fin m, (i, j) ∈ W := fun i => by
        obtain ⟨j, hj⟩ := ne_empty_iff_nonempty.1 (hall i)
        exact ⟨j, (mem_filter.1 hj).right⟩
      choose f hf using hex
      refine ⟨Cslib.Sunflower.functionGraph f, Cslib.Sunflower.mem_graphFamily.2 ⟨f, rfl⟩, ?_⟩
      rintro ⟨i, j⟩ hx
      have hfx : f i = j := Cslib.Sunflower.mem_functionGraph.1 hx
      rw [← hfx]
      exact hf i
  have hbij : ratBernProb α U =
      ∑ R ∈ Fintype.piFinset (fun _ : Fin w => nonEmptyRows),
        ∏ i : Fin w, ratBernWt α (R i) := by
    rw [ratBernProb]
    refine sum_bij (fun W _ => row W) ?_ ?_ ?_ ?_
    · intro W hW
      exact Fintype.mem_piFinset.2 ((hmemU W).1 hW)
    · intro W₁ _ W₂ _ heq
      ext ⟨i, j⟩
      have hi : j ∈ row W₁ i ↔ j ∈ row W₂ i := by rw [congrFun heq i]
      simpa only [row, mem_filter, mem_univ, true_and] using hi
    · intro R hR
      let W : Finset (Fin w × Fin m) := Finset.univ.filter fun p => p.snd ∈ R p.fst
      have hrowW : row W = R := by
        funext i
        ext j
        simp only [row, W, mem_filter, mem_univ, true_and]
      exact ⟨W, (hmemU W).2 (hrowW.symm ▸ Fintype.mem_piFinset.1 hR), hrowW⟩
    · intro W _
      rw [hrow_rem W, hrow_card W, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
        ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      simp only [ratBernWt, Fintype.card_fin]
  have hprod_sum :
      (∏ _i : Fin w, ∑ A ∈ nonEmptyRows, ratBernWt α A) =
        ∑ R ∈ Fintype.piFinset (fun _ : Fin w => nonEmptyRows),
          ∏ i : Fin w, ratBernWt α (R i) :=
    Finset.prod_univ_sum (fun _ : Fin w => nonEmptyRows) (fun _ A => ratBernWt α A)
  rw [hbij, ← hprod_sum, prod_const, card_univ, Fintype.card_fin]
  congr 1
  have hsingle : ∑ A ∈ nonEmptyRows, ratBernWt α A = 1 - (1 - α) ^ m := by
    have htot := ratBernProb_univ (X := Fin m) α
    have hsplit : ratBernProb α (Finset.univ : Finset (Finset (Fin m))) =
        ratBernWt α (∅ : Finset (Fin m)) + ∑ A ∈ nonEmptyRows, ratBernWt α A := by
      rw [ratBernProb]
      exact (add_sum_erase Finset.univ (ratBernWt α) (mem_univ (∅ : Finset (Fin m)))).symm
    have hempty : ratBernWt α (∅ : Finset (Fin m)) = (1 - α) ^ m := by
      simp only [ratBernWt, card_empty, pow_zero, one_mul, Fintype.card_fin, Nat.sub_zero]
    linarith
  exact hsingle

/-- **Tight `m ^ w` Robust-Sunflower-Free Product Lower Bound** whenever `β ≤ (1 - α) ^ m`. -/
theorem not_exists_isRobustSunflower_graphFamily {w m : ℕ} {α β : ℚ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : β ≤ (1 - α) ^ m) :
    ¬ ∃ S ⊆ Cslib.Sunflower.graphFamily (Fin w) (Fin m), ∃ K, IsRobustSunflower α β S K := by
  rintro ⟨S, hSF, K, ⟨A₀, hA₀⟩, hKiff, hKnot, hprob⟩
  have hKA₀ : K ⊆ A₀ := fun x hx => (hKiff x).1 hx A₀ hA₀
  have hKneA₀ : K ≠ A₀ := fun h => hKnot (h ▸ hA₀)
  have hKcard : K.card < w := by
    have hlt : K.card < A₀.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hKA₀, hKneA₀⟩)
    have hA₀card : A₀.card = w := by
      simpa only [Fintype.card_fin] using Cslib.Sunflower.card_of_mem_graphFamily (hSF hA₀)
    omega
  have hex_i : ∃ i₀ : Fin w, i₀ ∉ K.image Prod.fst := by
    have hlt : (K.image Prod.fst).card < (Finset.univ : Finset (Fin w)).card := by
      rw [card_univ, Fintype.card_fin]
      exact card_image_le.trans_lt hKcard
    obtain ⟨i₀, _, hi₀⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨i₀, hi₀⟩
  obtain ⟨i₀, hi₀⟩ := hex_i
  set R : Finset (Fin w × Fin m) :=
    (Finset.univ : Finset (Fin m)).map ⟨fun j => (i₀, j), fun _ _ h => (Prod.mk.inj h).right⟩
  have hRcard : R.card = m := by rw [card_map, card_univ, Fintype.card_fin]
  set Rc : Finset (Fin w × Fin m) := Finset.univ \ R
  have hRc_card : Rc.card = Fintype.card (Fin w × Fin m) - m := by
    rw [card_sdiff_of_subset (subset_univ R), card_univ, hRcard]
  have hm_le : m ≤ Fintype.card (Fin w × Fin m) := hRcard.symm.le.trans (card_le_univ R)
  have hdisj_up : Disjoint (upperClosure (S.image (· \ K))) Rc.powerset := by
    refine disjoint_left.2 fun W hW hWRc => ?_
    obtain ⟨B, hB, hBW⟩ := (mem_filter.1 hW).right
    obtain ⟨A, hAS, rfl⟩ := mem_image.1 hB
    obtain ⟨f, rfl⟩ := Cslib.Sunflower.mem_graphFamily.1 (hSF hAS)
    have hmemW : (i₀, f i₀) ∈ W := by
      refine hBW (mem_sdiff.2 ⟨Cslib.Sunflower.mem_functionGraph.2 rfl, fun hmem => hi₀ ?_⟩)
      exact mem_image.2 ⟨(i₀, f i₀), hmem, rfl⟩
    have hmemRc : (i₀, f i₀) ∈ Rc := mem_powerset.1 hWRc hmemW
    exact (mem_sdiff.1 hmemRc).right (mem_map.2 ⟨f i₀, mem_univ _, rfl⟩)
  have hmiss_prob : ratBernProb α Rc.powerset = (1 - α) ^ m := by
    have hpull : ratBernProb α Rc.powerset =
        (1 - α) ^ m * ∑ W ∈ Rc.powerset, α ^ W.card * (1 - α) ^ (Rc.card - W.card) := by
      rw [ratBernProb, mul_sum]
      refine sum_congr rfl fun W hW => ?_
      have hWle : W.card ≤ Rc.card := card_le_card (mem_powerset.1 hW)
      have hrem : Fintype.card (Fin w × Fin m) - W.card = m + (Rc.card - W.card) := by omega
      rw [hrem, pow_add]
      ring
    rw [hpull, sum_powerset_pow_mul_pow, add_sub_cancel, one_pow, mul_one]
  have hsum_le_one :
      ratBernProb α (upperClosure (S.image (· \ K))) + (1 - α) ^ m ≤ 1 := by
    rw [← hmiss_prob]
    have hunion : ratBernProb α (upperClosure (S.image (· \ K))) + ratBernProb α Rc.powerset =
        ratBernProb α (upperClosure (S.image (· \ K)) ∪ Rc.powerset) := by
      simp only [ratBernProb]
      exact (sum_union hdisj_up).symm
    rw [hunion]
    exact ratBernProb_le_one hα0 hα1 _
  linarith

/-- Sharpened integer spread base `10 * ((50 * (r - 1)) / 29 + 1) * (Nat.log 2 w + 1)`. -/
@[expose] def ratSunflowerBase (r w : ℕ) : ℕ :=
  10 * ((50 * (r - 1)) / 29 + 1) * (Nat.log 2 w + 1)

/-- Linear upper bound `ratSunflowerBase r w ≤ 18 * r * (Nat.log 2 w + 1)` for all `1 ≤ r`. -/
theorem ratSunflowerBase_le_eighteen_mul {r : ℕ} (hr : 1 ≤ r) (w : ℕ) :
    ratSunflowerBase r w ≤ 18 * r * (Nat.log 2 w + 1) := by
  have hcoeff : 10 * ((50 * (r - 1)) / 29 + 1) ≤ 18 * r := by omega
  exact Nat.mul_le_mul_right _ hcoeff

private theorem containsSunflower_of_ratSunflowerBase_pow_lt_fintype {X : Type*} [Finite X]
    [DecidableEq X] {r w : ℕ} {F : Finset (Finset X)} (hunif : ∀ A ∈ F, A.card = w)
    (hlarge : (ratSunflowerBase r w) ^ w < F.card) :
    Cslib.ContainsSunflower r F := by
  let _ : Fintype X := Fintype.ofFinite X
  set m : ℕ := (50 * (r - 1)) / 29 + 1
  have hm : 1 ≤ m := by omega
  have hm_strict : 50 * (r - 1) < 29 * m := by omega
  set κ : ℚ := (ratSunflowerBase r w : ℚ)
  have hκ1 : 1 < κ := by
    have hgt1 : 1 < ratSunflowerBase r w := by
      have h1 : 10 ≤ 10 * m := by omega
      have h2 : 1 ≤ Nat.log 2 w + 1 := Nat.succ_pos _
      simp only [ratSunflowerBase, m] at *
      nlinarith
    simp only [κ]
    exact_mod_cast hgt1
  have hκ : 0 < κ := zero_lt_one.trans hκ1
  have hlargeQ : κ ^ w < (F.card : ℚ) := by
    simp only [κ]
    exact_mod_cast hlarge
  obtain ⟨K, hSne, hKiff, hKnot, hbw, hsp⟩ := exists_maximal_spread_link hunif hκ1 hlargeQ
  set S : Finset (Finset X) := F.filter (K ⊆ ·)
  have hfrac : IsRatFracSpread κ⁻¹ (S.image (· \ K)) :=
    isRatFracSpread_of_isRatSpread (hSne.image (· \ K)) hκ hsp
  have hhit := ratBernProb_ge_of_isRatFracSpread hbw (inv_nonneg.2 hκ.le) hfrac
  have hmin_eq : min (1 : ℚ) (10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹) = (m : ℚ)⁻¹ := by
    have hlogpos : (0 : ℚ) < ((Nat.log 2 w + 1 : ℕ) : ℚ) := Nat.cast_pos.2 (by omega)
    have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 hm
    have hκeq : κ = 10 * (m : ℚ) * ((Nat.log 2 w + 1 : ℕ) : ℚ) := by
      simp only [κ, ratSunflowerBase, m]
      push_cast
      ring
    have hval : 10 * ((Nat.log 2 w + 1 : ℕ) : ℚ) * κ⁻¹ = (m : ℚ)⁻¹ := by
      rw [hκeq]
      field_simp [hlogpos.ne', hmpos.ne']
    rw [hval]
    have hle1 : (m : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
    exact min_eq_right hle1
  rw [hmin_eq] at hhit
  set β : ℚ := 1 - ((r - 1 : ℕ) : ℚ) / (m : ℚ)
  have hrm : ((r - 1 : ℕ) : ℚ) ≤ (m : ℚ) * (1 - β) := by
    have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 hm
    simp only [β, sub_sub_cancel]
    rw [mul_div_cancel₀ _ hmpos.ne']
  have h1sub : 1 - β < (29 / 50 : ℚ) := by
    have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 hm
    simp only [β, sub_sub_cancel]
    rw [div_lt_div_iff₀ hmpos (by norm_num)]
    have hstrictQ : ((50 * (r - 1) : ℕ) : ℚ) < ((29 * m : ℕ) : ℚ) := Nat.cast_lt.2 hm_strict
    push_cast at hstrictQ
    linarith
  have hrob : IsRobustSunflower (m : ℚ)⁻¹ β S K :=
    ⟨hSne, hKiff, hKnot, lt_of_lt_of_le h1sub hhit⟩
  obtain ⟨T, hTS, hTcard, hTsun⟩ := hrob.exists_isSunflower hm hrm
  exact ⟨T, hTS.trans (filter_subset _ F), hTcard, K, hTsun⟩

/-- Restrict a set `A : Finset X` to the finite union `F.biUnion id` of a set family `F`. -/
@[expose] def toBiUnionSub {X : Type*} [DecidableEq X] (F : Finset (Finset X)) (A : Finset X) :
    Finset {x : X // x ∈ F.biUnion id} :=
  Finset.univ.filter fun y => y.val ∈ A

/-- Recovering a member `A ∈ F` from its restriction `toBiUnionSub F A` via `Subtype.val`. -/
theorem image_val_toBiUnionSub {X : Type*} [DecidableEq X] {F : Finset (Finset X)}
    {A : Finset X} (hA : A ∈ F) :
    (toBiUnionSub F A).image Subtype.val = A := by
  ext x
  simp only [toBiUnionSub, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨⟨_, _⟩, hy, rfl⟩ => hy, fun hx => ⟨⟨x, mem_biUnion.2 ⟨A, hA, hx⟩⟩, hx, rfl⟩⟩

/-- `toBiUnionSub F` is injective on `F`. -/
theorem toBiUnionSub_injOn {X : Type*} [DecidableEq X] (F : Finset (Finset X)) :
    Set.InjOn (toBiUnionSub F) F := fun _ hA _ hB heq => by
  rw [← image_val_toBiUnionSub hA, ← image_val_toBiUnionSub hB, heq]

/-- `toBiUnionSub F` preserves cardinalities of members `A ∈ F`. -/
theorem card_toBiUnionSub {X : Type*} [DecidableEq X] {F : Finset (Finset X)}
    {A : Finset X} (hA : A ∈ F) :
    (toBiUnionSub F A).card = A.card := by
  rw [← card_image_of_injective _ Subtype.val_injective, image_val_toBiUnionSub hA]

/-- Lifting a subtype `Finset` via `Subtype.val` is injective. -/
theorem image_val_injective {X : Type*} [DecidableEq X] {U : Finset X} :
    Function.Injective (fun B : Finset {x : X // x ∈ U} => B.image Subtype.val) :=
  fun _ _ heq => by
    ext y
    simpa only [mem_image, Subtype.val_inj, exists_eq_right] using Finset.ext_iff.1 heq y.val

/-- Lifting an `r`-sunflower from the finite ground-set restriction `F.image (toBiUnionSub F)`
back to `F`. -/
theorem containsSunflower_of_image_toBiUnionSub {X : Type*} [DecidableEq X] {r : ℕ}
    {F : Finset (Finset X)}
    (hfin : Cslib.ContainsSunflower r (F.image (toBiUnionSub F))) :
    Cslib.ContainsSunflower r F := by
  obtain ⟨T', hT'F, hT'c, K', hT'sun⟩ := hfin
  refine ⟨T'.image (·.image Subtype.val), ?_,
    by rw [card_image_of_injective _ image_val_injective, hT'c], K'.image Subtype.val, ?_, ?_⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
    obtain ⟨A₀, hA₀, rfl⟩ := mem_image.1 (hT'F hB)
    rwa [image_val_toBiUnionSub hA₀]
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
    exact image_subset_image (hT'sun.subset_of_mem hB)
  · intro A₁ h₁ A₂ h₂ hne
    obtain ⟨B₁, hB₁, rfl⟩ := mem_image.1 h₁
    obtain ⟨B₂, hB₂, rfl⟩ := mem_image.1 h₂
    rw [← image_inter B₁ B₂ Subtype.val_injective, hT'sun.right hB₁ hB₂ fun h => hne (by rw [h])]

/-- **Sharpened Zero-`Real` `≤ (18 r (⌊log₂ w⌋ + 1)) ^ w` Sunflower Theorem** (after [Rao2020],
Thm. 1; [BellChueluechaWarnke2021]; [ParkPham2024]). -/
theorem containsSunflower_of_ratSunflowerBase_pow_lt {X : Type*} [DecidableEq X] {r w : ℕ}
    {F : Finset (Finset X)} (hunif : ∀ A ∈ F, A.card = w)
    (hlarge : (ratSunflowerBase r w) ^ w < F.card) :
    Cslib.ContainsSunflower r F := by
  refine containsSunflower_of_image_toBiUnionSub ?_
  have hF'_card : (F.image (toBiUnionSub F)).card = F.card :=
    card_image_of_injOn (toBiUnionSub_injOn F)
  have hF'_unif : ∀ B ∈ F.image (toBiUnionSub F), B.card = w := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    rw [card_toBiUnionSub hA, hunif A hA]
  exact containsSunflower_of_ratSunflowerBase_pow_lt_fintype hF'_unif (hF'_card.symm ▸ hlarge)

private theorem pow_three_lt_two_pow_pred : ∀ k : ℕ, 16 ≤ k → (k + 1) ^ 3 < 2 ^ (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
    rw [hstep]
    have hpoly : (k + 1 + 1) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
      have hk1 : 16 ≤ k := hk
      have hsq : 16 * 16 ≤ k * k := Nat.mul_le_mul hk1 hk1
      have hcu : 16 * 16 * 16 ≤ k * k * k := Nat.mul_le_mul hsq hk1
      nlinarith
    omega

private theorem half_pow_le_factorial_sq (w : ℕ) : (w / 2) ^ w ≤ w.factorial ^ 2 := by
  have h1 : (w / 2) ^ (w - w / 2) ≤ w.factorial := by
    have hsub : Ico (w / 2 + 1) (w + 1) ⊆ Ico 1 (w + 1) := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_Ico.1 hx
      exact mem_Ico.2 ⟨by omega, h2⟩
    have hprod_le : ∏ _i ∈ Ico (w / 2 + 1) (w + 1), (w / 2) ≤ ∏ i ∈ Ico (w / 2 + 1) (w + 1), i :=
      Finset.prod_le_prod fun i hi => by have := (mem_Ico.1 hi).left; omega
    have hprod_card : ∏ _i ∈ Ico (w / 2 + 1) (w + 1), (w / 2) = (w / 2) ^ (w - w / 2) := by
      rw [prod_const, Nat.card_Ico]
      congr 1
      omega
    have hprod_fac : ∏ i ∈ Ico (w / 2 + 1) (w + 1), i ≤ ∏ i ∈ Ico 1 (w + 1), i :=
      prod_le_prod_of_subset_of_one_le hsub fun i hi _ => (mem_Ico.1 hi).left
    rw [hprod_card] at hprod_le
    exact hprod_le.trans (hprod_fac.trans_eq (Finset.prod_Ico_id_eq_factorial w))
  have hsq : (w / 2) ^ (2 * (w - w / 2)) ≤ w.factorial ^ 2 := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h1 2
  by_cases hw : w / 2 = 0
  · rw [hw]
    rcases w with _ | w
    · simp only [pow_zero, Nat.factorial_zero, one_pow, le_refl]
    · simp only [zero_pow (Nat.succ_ne_zero w), Nat.zero_le]
  · have hpos : 1 ≤ w / 2 := by omega
    have hexp : w ≤ 2 * (w - w / 2) := by omega
    exact (Nat.pow_le_pow_right hpos hexp).trans hsq

/-- Exponential improvement over Erdős–Rado `Cslib.sunflowerBound r w = (r - 1) ^ w * w!`. -/
theorem mul_pow_ratSunflowerBase_lt_sunflowerBound_eventually {r C : ℕ} (hr : 2 ≤ r) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, C ^ w * (ratSunflowerBase r w) ^ w < Cslib.sunflowerBound r w := by
  set M : ℕ := 18 * r * C + 1
  set k₀ : ℕ := max 16 (M ^ 2 + 1)
  refine ⟨2 ^ k₀, fun w hw => ?_⟩
  set k : ℕ := Nat.log 2 w
  have hk0 : k₀ ≤ k := by
    have hlog2 : Nat.log 2 (2 ^ k₀) = k₀ := Nat.log_pow (by omega) k₀
    rw [← hlog2]
    exact Nat.log_mono_right hw
  have hk16 : 16 ≤ k := (le_max_left _ _).trans hk0
  have hM2 : M ^ 2 < k + 1 := by
    have := (le_max_right 16 (M ^ 2 + 1)).trans hk0
    omega
  have h2k : 2 ^ k ≤ w := Nat.pow_log_le_self 2 (by
    have hpos : 0 < 2 ^ k₀ := Nat.pow_pos (by omega)
    omega)
  have hhalf : 2 ^ (k - 1) ≤ w / 2 := by
    have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    omega
  have hbase_lt : (M * (k + 1)) ^ 2 < w / 2 := by
    have h1 : (M * (k + 1)) ^ 2 = M ^ 2 * (k + 1) ^ 2 := mul_pow M (k + 1) 2
    have h2 : M ^ 2 * (k + 1) ^ 2 < (k + 1) * (k + 1) ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hM2 (Nat.pow_pos (by omega))
    have h3 : (k + 1) * (k + 1) ^ 2 = (k + 1) ^ 3 := by ring
    have h4 : (k + 1) ^ 3 < 2 ^ (k - 1) := pow_three_lt_two_pow_pred k hk16
    omega
  have hwpos : 0 < w := lt_of_lt_of_le (Nat.pow_pos (by omega)) hw
  have hpow_lt : (M * (k + 1)) ^ (2 * w) < w.factorial ^ 2 := by
    calc
      (M * (k + 1)) ^ (2 * w)
        = ((M * (k + 1)) ^ 2) ^ w := pow_mul _ 2 w
      _ < (w / 2) ^ w := Nat.pow_lt_pow_left hbase_lt hwpos.ne'
      _ ≤ w.factorial ^ 2 := half_pow_le_factorial_sq w
  have hfac_lt : (M * (k + 1)) ^ w < w.factorial := by
    by_contra h
    have hge : w.factorial ≤ (M * (k + 1)) ^ w := Nat.le_of_not_lt h
    have hsq := Nat.pow_le_pow_left hge 2
    rw [← pow_mul, mul_comm w 2] at hsq
    omega
  have hbase_le : C * ratSunflowerBase r w ≤ M * (k + 1) := by
    have h1 := ratSunflowerBase_le_eighteen_mul (by omega : 1 ≤ r) w
    have h2 : C * ratSunflowerBase r w ≤ C * (18 * r * (k + 1)) := Nat.mul_le_mul_left C h1
    have h3 : C * (18 * r * (k + 1)) ≤ M * (k + 1) := by
      have : C * (18 * r) ≤ M := by simp only [M]; nlinarith
      calc
        C * (18 * r * (k + 1)) = (C * (18 * r)) * (k + 1) := by ring
        _ ≤ M * (k + 1) := Nat.mul_le_mul_right (k + 1) this
    exact h2.trans h3
  have hle1 : C ^ w * (ratSunflowerBase r w) ^ w ≤ (M * (k + 1)) ^ w := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hbase_le w
  have hle2 : w.factorial ≤ Cslib.sunflowerBound r w := by
    rw [Cslib.sunflowerBound]
    have h1 : 1 ≤ (r - 1) ^ w := Nat.pow_pos (by omega)
    exact Nat.le_mul_of_pos_left w.factorial h1
  exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hfac_lt hle2)

private theorem two_pow_le_succ_factorial : ∀ k : ℕ, 2 ^ k ≤ (k + 1).factorial
  | 0 => by decide
  | k + 1 => by
    have ih := two_pow_le_succ_factorial k
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private theorem sum_inv_factorial_le :
    ∀ k : ℕ, ∑ i ∈ range (k + 1), (1 : ℚ) / (i.factorial : ℚ) ≤ 3 - 2 * (1 / 2 : ℚ) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := sum_inv_factorial_le k
    rw [sum_range_succ]
    have h2 : (2 : ℚ) ^ k ≤ ((k + 1).factorial : ℚ) := by
      exact_mod_cast two_pow_le_succ_factorial k
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    have hinv : (1 : ℚ) / ((k + 1).factorial : ℚ) ≤ (1 / 2 : ℚ) ^ k := by
      rw [one_div, one_div, inv_pow]
      exact inv_anti₀ h2pos h2
    have hpow : (1 / 2 : ℚ) ^ (k + 1) = (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ k := pow_succ' _ k
    linarith

private theorem succ_pow_le_three_mul_pow (m : ℕ) : (m + 1) ^ m ≤ 3 * m ^ m := by
  have hm0 : ∀ i ∈ range (m + 1),
      (m.choose i : ℚ) * (m : ℚ) ^ (m - i) ≤ (m : ℚ) ^ m / (i.factorial : ℚ) := by
    intro i hi
    have hdesc : i.factorial * m.choose i ≤ m ^ i := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m i
    have hdescQ : (i.factorial : ℚ) * (m.choose i : ℚ) ≤ (m : ℚ) ^ i := by
      exact_mod_cast hdesc
    have hfac_pos : (0 : ℚ) < (i.factorial : ℚ) := Nat.cast_pos.2 (Nat.factorial_pos i)
    have him : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [le_div_iff₀ hfac_pos]
    calc
      (m.choose i : ℚ) * (m : ℚ) ^ (m - i) * (i.factorial : ℚ)
        = ((i.factorial : ℚ) * (m.choose i : ℚ)) * (m : ℚ) ^ (m - i) := by ring
      _ ≤ (m : ℚ) ^ i * (m : ℚ) ^ (m - i) :=
          mul_le_mul_of_nonneg_right hdescQ (by positivity)
      _ = (m : ℚ) ^ m := by rw [← pow_add, Nat.add_sub_cancel' him]
  have hQ : ((m + 1 : ℕ) : ℚ) ^ m ≤ 3 * (m : ℚ) ^ m := by
    calc
      ((m + 1 : ℕ) : ℚ) ^ m = (1 + (m : ℚ)) ^ m := by push_cast; ring
      _ = ∑ i ∈ range (m + 1), (1 : ℚ) ^ i * (m : ℚ) ^ (m - i) * (m.choose i : ℚ) :=
          add_pow 1 (m : ℚ) m
      _ = ∑ i ∈ range (m + 1), (m.choose i : ℚ) * (m : ℚ) ^ (m - i) := by
          refine sum_congr rfl fun i _ => by rw [one_pow, one_mul, mul_comm]
      _ ≤ ∑ i ∈ range (m + 1), (m : ℚ) ^ m * ((1 : ℚ) / (i.factorial : ℚ)) :=
          sum_le_sum fun i hi => by
            simpa only [mul_one_div] using hm0 i hi
      _ = (m : ℚ) ^ m * ∑ i ∈ range (m + 1), (1 : ℚ) / (i.factorial : ℚ) := (mul_sum _ _ _).symm
      _ ≤ (m : ℚ) ^ m * (3 - 2 * (1 / 2 : ℚ) ^ m) :=
          mul_le_mul_of_nonneg_left (sum_inv_factorial_le m) (by positivity)
      _ ≤ (m : ℚ) ^ m * 3 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : (0 : ℚ) ≤ 2 * (1 / 2 : ℚ) ^ m := by positivity
          linarith
      _ = 3 * (m : ℚ) ^ m := by ring
  exact_mod_cast hQ

private theorem pow_self_le_three_pow_mul_factorial :
    ∀ n : ℕ, n ^ n ≤ 3 ^ n * n.factorial
  | 0 => by decide
  | n + 1 => by
    have ih := pow_self_le_three_pow_mul_factorial n
    have hsucc := succ_pow_le_three_mul_pow n
    calc
      (n + 1) ^ (n + 1) = (n + 1) * (n + 1) ^ n := pow_succ' _ n
      _ ≤ (n + 1) * (3 * n ^ n) := Nat.mul_le_mul_left (n + 1) hsucc
      _ ≤ (n + 1) * (3 * (3 ^ n * n.factorial)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 ih)
      _ = 3 ^ (n + 1) * (n + 1).factorial := by
          rw [pow_succ', Nat.factorial_succ]
          ring

private theorem succ_pow_mul_sub_le (m : ℕ) :
    ∀ k : ℕ, k ≤ m → (m + 1) ^ k * (m + 1 - k) ≤ m ^ k * (m + 1)
  | 0, _ => by simp only [pow_zero, one_mul, Nat.sub_zero, le_refl]
  | k + 1, hk => by
    have ih := succ_pow_mul_sub_le m k (by omega)
    have hstep : (m + 1) * (m + 1 - (k + 1)) ≤ m * (m + 1 - k) := by
      have h1 : m + 1 - (k + 1) = m - k := by omega
      have h2 : m + 1 - k = (m - k) + 1 := by omega
      rw [h1, h2]
      calc
        (m + 1) * (m - k) = m * (m - k) + (m - k) := by ring
        _ ≤ m * (m - k) + m := Nat.add_le_add_left (Nat.sub_le m k) _
        _ = m * (m - k + 1) := by ring
    calc
      (m + 1) ^ (k + 1) * (m + 1 - (k + 1))
        = (m + 1) ^ k * ((m + 1) * (m + 1 - (k + 1))) := by rw [pow_succ]; ring
      _ ≤ (m + 1) ^ k * (m * (m + 1 - k)) := Nat.mul_le_mul_left _ hstep
      _ = m * ((m + 1) ^ k * (m + 1 - k)) := by ring
      _ ≤ m * (m ^ k * (m + 1)) := Nat.mul_le_mul_left m ih
      _ = m ^ (k + 1) * (m + 1) := by rw [pow_succ]; ring

private theorem pow_mul_sub_factorial_le :
    ∀ {n k : ℕ}, k ≤ n → n ^ k * (n - k).factorial ≤ 3 ^ k * n.factorial
  | n, k, hkn => by
    induction n generalizing k with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [pow_zero, Nat.sub_zero, Nat.factorial_zero, mul_one, le_refl]
    | succ m ih =>
      by_cases hk : k = m + 1
      · subst hk
        simpa only [Nat.sub_self, Nat.factorial_zero, mul_one] using
          pow_self_le_three_pow_mul_factorial (m + 1)
      · have hkm : k ≤ m := by omega
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        have h1 := succ_pow_mul_sub_le m k hkm
        have h2 := ih k hkm
        calc
          (m + 1) ^ k * (m + 1 - k).factorial
            = ((m + 1) ^ k * (m + 1 - k)) * (m - k).factorial := by
                rw [hsub, Nat.factorial_succ]; ring
          _ ≤ (m ^ k * (m + 1)) * (m - k).factorial := Nat.mul_le_mul_right _ h1
          _ = (m + 1) * (m ^ k * (m - k).factorial) := by ring
          _ ≤ (m + 1) * (3 ^ k * m.factorial) := Nat.mul_le_mul_left _ h2
          _ = 3 ^ k * (m + 1).factorial := by rw [Nat.factorial_succ]; ring

/-- Family of all `n!` perfect matchings `{(i, σ i) | i : Fin n}` in `K_{n, n}`. -/
@[expose] def bipartitePerfectMatchings (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image
    (fun σ : Equiv.Perm (Fin n) => Cslib.Sunflower.functionGraph (σ : Fin n → Fin n))

/-- Stirling-free rational `(n / 3)`-spreadness of `bipartitePerfectMatchings n`. -/
theorem isRatSpread_bipartitePerfectMatchings (n : ℕ) :
    IsRatSpread ((n : ℚ) / 3) (bipartitePerfectMatchings n) := by
  classical
  have hinj_fg : Function.Injective (fun σ : Equiv.Perm (Fin n) =>
      Cslib.Sunflower.functionGraph (σ : Fin n → Fin n)) :=
    fun σ₁ σ₂ heq => Equiv.ext fun i => congrFun (Cslib.Sunflower.functionGraph_injective heq) i
  have hcard_all : (bipartitePerfectMatchings n).card = n.factorial := by
    rw [bipartitePerfectMatchings, card_image_of_injective _ hinj_fg, card_univ,
      Fintype.card_perm, Fintype.card_fin]
  intro T
  rw [hcard_all]
  by_cases hex : ∃ σ₀ : Equiv.Perm (Fin n),
      T ⊆ Cslib.Sunflower.functionGraph (σ₀ : Fin n → Fin n)
  · obtain ⟨σ₀, hσ₀⟩ := hex
    set I : Finset (Fin n) := T.image Prod.fst
    have hIcard : I.card = T.card := by
      refine card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
      have h1 : σ₀ p₁.fst = p₁.snd := Cslib.Sunflower.mem_functionGraph.1 (hσ₀ hp₁)
      have h2 : σ₀ p₂.fst = p₂.snd := Cslib.Sunflower.mem_functionGraph.1 (hσ₀ hp₂)
      exact Prod.ext heq (by rw [← h1, ← h2, heq])
    have hTn : T.card ≤ n := by
      rw [← hIcard]
      exact (card_le_univ I).trans_eq (Fintype.card_fin n)
    have hflt_card : ((bipartitePerfectMatchings n).filter (T ⊆ ·)).card ≤
        (n - T.card).factorial := by
      set S : Finset (Fin n) := Finset.univ \ I
      have hScard : S.card = n - T.card := by
        rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin, hIcard]
      have hflt_eq : ((bipartitePerfectMatchings n).filter (T ⊆ ·)).card =
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => ∀ i ∈ I, σ i = σ₀ i)).card := by
        symm
        refine card_bij (fun σ _ => Cslib.Sunflower.functionGraph (σ : Fin n → Fin n)) ?_ ?_ ?_
        · intro σ hσ
          have hTσ : T ⊆ Cslib.Sunflower.functionGraph (σ : Fin n → Fin n) := by
            intro p hp
            have h1 : σ p.fst = σ₀ p.fst :=
              (mem_filter.1 hσ).right p.fst (mem_image.2 ⟨p, hp, rfl⟩)
            have h2 : σ₀ p.fst = p.snd := Cslib.Sunflower.mem_functionGraph.1 (hσ₀ hp)
            exact Cslib.Sunflower.mem_functionGraph.2 (h1.trans h2)
          exact mem_filter.2 ⟨mem_image.2 ⟨σ, mem_univ _, rfl⟩, hTσ⟩
        · intro σ₁ _ σ₂ _ heq
          exact hinj_fg heq
        · intro A hA
          obtain ⟨hAbpm, hTA⟩ := mem_filter.1 hA
          obtain ⟨σ, -, rfl⟩ := mem_image.1 hAbpm
          refine ⟨σ, mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩, rfl⟩
          obtain ⟨p, hpT, rfl⟩ := mem_image.1 hi
          have h1 : σ p.fst = p.snd := Cslib.Sunflower.mem_functionGraph.1 (hTA hpT)
          have h2 : σ₀ p.fst = p.snd := Cslib.Sunflower.mem_functionGraph.1 (hσ₀ hpT)
          exact h1.trans h2.symm
      rw [hflt_eq]
      have hcard_perm : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ => ∀ i ∈ I, σ i = σ₀ i)).card = (n - T.card).factorial := by
        have hbij : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ => ∀ i ∈ I, σ i = σ₀ i)).card =
            (Finset.univ : Finset (Equiv.Perm {i : Fin n // i ∈ S})).card := by
          refine card_bij (fun σ hσ =>
            { toFun := fun x => ⟨(σ₀.symm * σ) x.val, mem_sdiff.2 ⟨mem_univ _, fun hmem => by
                have h1 : σ x.val = σ₀ ((σ₀.symm * σ) x.val) := by
                  simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
                have h2 : σ ((σ₀.symm * σ) x.val) = σ₀ ((σ₀.symm * σ) x.val) :=
                  (mem_filter.1 hσ).right _ hmem
                have h3 : x.val = (σ₀.symm * σ) x.val := σ.injective (h1.trans h2.symm)
                exact (mem_sdiff.1 x.property).right (h3 ▸ hmem)⟩⟩
              invFun := fun x => ⟨(σ.symm * σ₀) x.val, mem_sdiff.2 ⟨mem_univ _, fun hmem => by
                have h1 : σ ((σ.symm * σ₀) x.val) = σ₀ x.val := by
                  simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
                have h2 : σ ((σ.symm * σ₀) x.val) = σ₀ ((σ.symm * σ₀) x.val) :=
                  (mem_filter.1 hσ).right _ hmem
                have h3 : x.val = (σ.symm * σ₀) x.val := σ₀.injective (h1.symm.trans h2)
                exact (mem_sdiff.1 x.property).right (h3 ▸ hmem)⟩⟩
              left_inv := fun x => Subtype.ext (by
                simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply])
              right_inv := fun x => Subtype.ext (by
                simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]) })
            ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro σ₁ hσ₁ σ₂ hσ₂ heq
            refine Equiv.ext fun i => ?_
            by_cases hi : i ∈ I
            · exact ((mem_filter.1 hσ₁).right i hi).trans ((mem_filter.1 hσ₂).right i hi).symm
            · have hiS : i ∈ S := mem_sdiff.2 ⟨mem_univ _, hi⟩
              have hval := congrArg
                (fun τ : Equiv.Perm {i : Fin n // i ∈ S} => (τ ⟨i, hiS⟩).val) heq
              simp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply] at hval
              exact σ₀.symm.injective hval
          · intro τ _
            let σ : Equiv.Perm (Fin n) :=
              { toFun := fun i => if hi : i ∈ I then σ₀ i else
                  σ₀ (τ ⟨i, mem_sdiff.2 ⟨mem_univ _, hi⟩⟩).val
                invFun := fun j => if hj : σ₀.symm j ∈ I then σ₀.symm j else
                  (τ.symm ⟨σ₀.symm j, mem_sdiff.2 ⟨mem_univ _, hj⟩⟩).val
                left_inv := fun i => by
                  dsimp only
                  by_cases hi : i ∈ I
                  · simp only [hi, ↓reduceDIte, Equiv.symm_apply_apply]
                  · simp only [hi, ↓reduceDIte, Equiv.symm_apply_apply]
                    set y : {x : Fin n // x ∈ S} := τ ⟨i, mem_sdiff.2 ⟨mem_univ _, hi⟩⟩
                    have hnot : y.val ∉ I := (mem_sdiff.1 y.property).right
                    change (if h : y.val ∈ I then _ else _) = i
                    simp only [hnot, ↓reduceDIte]
                    have hy :
                        (⟨y.val, mem_sdiff.2 ⟨mem_univ _, hnot⟩⟩ : {x : Fin n // x ∈ S}) = y :=
                      Subtype.ext rfl
                    rw [hy]
                    exact congrArg Subtype.val
                      (τ.symm_apply_apply ⟨i, mem_sdiff.2 ⟨mem_univ _, hi⟩⟩)
                right_inv := fun j => by
                  dsimp only
                  by_cases hj : σ₀.symm j ∈ I
                  · simp only [hj, ↓reduceDIte, Equiv.apply_symm_apply]
                  · simp only [hj, ↓reduceDIte]
                    set y : {x : Fin n // x ∈ S} :=
                      τ.symm ⟨σ₀.symm j, mem_sdiff.2 ⟨mem_univ _, hj⟩⟩
                    have hnot : y.val ∉ I := (mem_sdiff.1 y.property).right
                    change (if h : y.val ∈ I then _ else _) = j
                    simp only [hnot, ↓reduceDIte]
                    have hy :
                        (⟨y.val, mem_sdiff.2 ⟨mem_univ _, hnot⟩⟩ : {x : Fin n // x ∈ S}) = y :=
                      Subtype.ext rfl
                    rw [hy]
                    have htau : (τ y).val = σ₀.symm j :=
                      congrArg Subtype.val
                        (τ.apply_symm_apply ⟨σ₀.symm j, mem_sdiff.2 ⟨mem_univ _, hj⟩⟩)
                    rw [htau, Equiv.apply_symm_apply] }
            refine ⟨σ, mem_filter.2 ⟨mem_univ _, fun i hi => by simp only [σ, Equiv.coe_fn_mk, hi,
              ↓reduceDIte]⟩, ?_⟩
            refine Equiv.ext fun x => Subtype.ext ?_
            have hxI : x.val ∉ I := (mem_sdiff.1 x.property).right
            simp only [σ, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, hxI, ↓reduceDIte,
              Equiv.symm_apply_apply]
        rw [hbij, card_univ, Fintype.card_perm, Fintype.card_coe, hScard]
      exact hcard_perm.le
    have hbound_nat : n ^ T.card * (n - T.card).factorial ≤ 3 ^ T.card * n.factorial :=
      pow_mul_sub_factorial_le hTn
    have hboundQ : (n : ℚ) ^ T.card * ((n - T.card).factorial : ℚ) ≤
        (3 : ℚ) ^ T.card * (n.factorial : ℚ) := by
      exact_mod_cast hbound_nat
    have h3pos : (0 : ℚ) < (3 : ℚ) ^ T.card := by positivity
    have hfltQ : (((bipartitePerfectMatchings n).filter (T ⊆ ·)).card : ℚ) ≤
        ((n - T.card).factorial : ℚ) := Nat.cast_le.2 hflt_card
    rw [div_pow]
    calc
      (n : ℚ) ^ T.card / (3 : ℚ) ^ T.card *
          (((bipartitePerfectMatchings n).filter (T ⊆ ·)).card : ℚ)
        ≤ (n : ℚ) ^ T.card / (3 : ℚ) ^ T.card * ((n - T.card).factorial : ℚ) :=
          mul_le_mul_of_nonneg_left hfltQ (by positivity)
      _ = ((n : ℚ) ^ T.card * ((n - T.card).factorial : ℚ)) / (3 : ℚ) ^ T.card := by ring
      _ ≤ ((3 : ℚ) ^ T.card * (n.factorial : ℚ)) / (3 : ℚ) ^ T.card :=
          div_le_div_of_nonneg_right hboundQ h3pos.le
      _ = (n.factorial : ℚ) := by field_simp [h3pos.ne']
  · have hemp : (bipartitePerfectMatchings n).filter (T ⊆ ·) = ∅ := by
      ext A
      simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hA hTA
      obtain ⟨σ, -, rfl⟩ := mem_image.1 hA
      exact hex ⟨σ, hTA⟩
    rw [hemp, card_empty, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _

/-- **Zero-`Real` `G(n, n, p)` Perfect Matching Threshold** at `min 1 (30 * (⌊log₂ n⌋ + 1) / n)`. -/
theorem ratBernProb_bipartitePerfectMatchings_ge {n : ℕ} (hn : 1 ≤ n) {p : ℚ}
    (hp : min 1 (30 * ((Nat.log 2 n + 1 : ℕ) : ℚ) / (n : ℚ)) ≤ p) (hp1 : p ≤ 1) :
    (29 / 50 : ℚ) ≤ ratBernProb p (upperClosure (bipartitePerfectMatchings n)) := by
  have hne : (bipartitePerfectMatchings n).Nonempty :=
    ⟨Cslib.Sunflower.functionGraph ((1 : Equiv.Perm (Fin n)) : Fin n → Fin n),
      mem_image.2 ⟨(1 : Equiv.Perm (Fin n)), mem_univ _, rfl⟩⟩
  have hw : ∀ S ∈ bipartitePerfectMatchings n, S.card ≤ n := by
    intro S hS
    obtain ⟨σ, -, rfl⟩ := mem_image.1 hS
    simpa only [Fintype.card_fin] using
      (Cslib.Sunflower.card_functionGraph (σ : Fin n → Fin n)).le
  have hnpos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.2 hn
  have hsp : IsRatSpread ((n : ℚ) / 3) (bipartitePerfectMatchings n) :=
    isRatSpread_bipartitePerfectMatchings n
  have hfrac : IsRatFracSpread (((n : ℚ) / 3)⁻¹) (bipartitePerfectMatchings n) :=
    isRatFracSpread_of_isRatSpread hne (by positivity) hsp
  have hhit := ratBernProb_ge_of_isRatFracSpread hw (by positivity) hfrac
  have hpeq : 10 * ((Nat.log 2 n + 1 : ℕ) : ℚ) * ((n : ℚ) / 3)⁻¹ =
      30 * ((Nat.log 2 n + 1 : ℕ) : ℚ) / (n : ℚ) := by
    field_simp [hnpos.ne']
    ring
  rw [hpeq] at hhit
  have hp0 : 0 ≤ min 1 (30 * ((Nat.log 2 n + 1 : ℕ) : ℚ) / (n : ℚ)) :=
    le_min zero_le_one (by positivity)
  exact hhit.trans (ratBernProb_mono_p (upperClosure_upper _) hp0 hp hp1)

end Cslib.SetFamily
