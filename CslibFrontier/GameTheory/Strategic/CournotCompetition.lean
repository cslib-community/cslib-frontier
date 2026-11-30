/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Strategic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cournot quantity competition and monopoly-to-oligopoly revenue bounds

Consider `n` firms indexed by a finite type `ι` producing a homogeneous good with negligible
production cost and inverse demand (demand-price) curve `p : ℝ → ℝ`. Each firm `i` chooses a
nonnegative production quantity `q i : {x : ℝ // 0 ≤ x}`, total market supply is
`cournotTotalProduction q = ∑ j, (q j : ℝ)`, and firm `i` earns income
`cournotRevenue p q i = (q i : ℝ) * p (∑ j, (q j : ℝ))` ([TardosVazirani2007], Exercise 1.7,
pp. 27–28). Note that [TardosVazirani2007], Exercise 1.7 refers to this quantity-competition model
as "The classical Bertrand game", whereas standard economics literature calls quantity competition
with payoffs `q_i p(∑_j q_j)` **Cournot competition**.

Embedding the game into `CostGame ι (fun _ => {x : ℝ // 0 ≤ x})` via negated revenue
(`cournotGame ι p`), we formalize both parts of [TardosVazirani2007], Exercise 1.7 (pp. 27–28):

1. **Part (a) — Linear demand and unbounded monopoly-to-oligopoly ratio** (`linearDemand`):
   For `p(d) = 1 - d`, a monopolist maximizes `d (1 - d)` at `d = 1 / 2` with income `1 / 4`
   (`linearDemand_monopoly_le`), whereas the `n`-firm game (`n ≥ 1`) has the unique pure Nash
   equilibrium `q_i = 1 / (n + 1)` (`isPureNash_cournotGame_linearDemand_iff`) with total revenue
   `n / (n + 1)²` (`cournotTotalRevenue_linearDemand_of_isPureNash`). Thus the ratio of monopoly
   income to competitive total income is `(n + 1)² / (4 n)`, which grows unboundedly in `n`
   (`exists_cournot_monopoly_ratio_gt`).
2. **Part (b) — Concave decreasing demand bound**:
   When `p` is continuous and antitone on `[0, ∞)` and twice differentiable on `(0, ∞)` with
   `p''(d) ≤ 0` (so `deriv p` is antitone on `(0, ∞)`), every pure Nash equilibrium `q` of the
   `n`-firm game (`n ≥ 1`) satisfies the sharp revenue bound
   `d * p d ≤ ((n + 1)² / (4 n)) * cournotTotalRevenue p q` for every `d ≥ 0`
   (`monopolyRevenue_le_sharp_mul_cournotTotalRevenue`), attained with equality by `linearDemand`.
   Because `(n + 1)² / (4 n) ≤ n` for all `n ≥ 1`, this immediately implies
   `d * p d ≤ n * cournotTotalRevenue p q` (`monopolyRevenue_le_card_mul_cournotTotalRevenue`).

## Main definitions

* `Cslib.GameTheory.cournotGame`: the `n`-firm quantity-competition game as a `CostGame`.
* `Cslib.GameTheory.cournotTotalProduction`: aggregate market supply `∑ i, (q i : ℝ)`.
* `Cslib.GameTheory.cournotRevenue`: firm `i`'s income `(q i : ℝ) * p (∑ j, (q j : ℝ))`.
* `Cslib.GameTheory.cournotTotalRevenue`: aggregate market income
  `(∑ j, (q j : ℝ)) * p (∑ j, (q j : ℝ))`.
* `Cslib.GameTheory.linearDemand`: the canonical inverse demand curve `p(d) = 1 - d`.

## Main results

* `Cslib.GameTheory.isPureNash_cournotGame_linearDemand_iff`: exact equilibrium classification for
  `linearDemand`.
* `Cslib.GameTheory.cournotTotalRevenue_linearDemand_of_isPureNash`,
  `Cslib.GameTheory.exists_cournot_monopoly_ratio_gt`: [TardosVazirani2007], Exercise 1.7(a).
* `Cslib.GameTheory.cournotGame_foc_le`,
  `Cslib.GameTheory.cournotGame_foc_eq_of_pos`,
  `Cslib.GameTheory.cournotGame_sum_foc_eq_of_price_pos`: first-order equilibrium conditions.
* `Cslib.GameTheory.monopolyRevenue_le_sharp_mul_cournotTotalRevenue`,
  `Cslib.GameTheory.monopolyRevenue_le_card_mul_cournotTotalRevenue`: sharp `(n + 1)² / (4 n)` and
  `n`-factor monopoly-to-oligopoly revenue bounds ([TardosVazirani2007], Exercise 1.7(b)).

## References

* [É. Tardos and V. V. Vazirani, *Basic Solution Concepts and Computational Issues*, Chapter 1 of
  *Algorithmic Game Theory*][TardosVazirani2007], Exercise 1.7, pp. 27–28.
-/

public section

namespace Cslib.GameTheory

open Finset Filter Set

section Definitions

variable {ι : Type*} [Fintype ι]

/-- Aggregate market supply `∑ i, (q i : ℝ)` under production profile `q`. -/
@[expose] def cournotTotalProduction (q : ι → {x : ℝ // 0 ≤ x}) : ℝ :=
  ∑ j : ι, (q j : ℝ)

theorem cournotTotalProduction_nonneg (q : ι → {x : ℝ // 0 ≤ x}) :
    0 ≤ cournotTotalProduction q :=
  Finset.sum_nonneg fun j _ => (q j).property

private theorem exists_pos_of_cournotTotalProduction_pos {q : ι → {x : ℝ // 0 ≤ x}}
    (hQ : 0 < cournotTotalProduction q) : ∃ i : ι, 0 < (q i : ℝ) := by
  by_contra hall
  push Not at hall
  have h0 : cournotTotalProduction q = 0 :=
    Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (q j).property
  linarith

/-- Income `q_i * p(∑_j q_j)` of firm `i` under demand-price curve `p`
([TardosVazirani2007], Exercise 1.7, pp. 27–28). -/
@[expose] def cournotRevenue (p : ℝ → ℝ) (q : ι → {x : ℝ // 0 ≤ x}) (i : ι) : ℝ :=
  (q i : ℝ) * p (cournotTotalProduction q)

/-- Total market income `(∑_j q_j) * p(∑_j q_j)` of all competing firms. -/
@[expose] def cournotTotalRevenue (p : ℝ → ℝ) (q : ι → {x : ℝ // 0 ≤ x}) : ℝ :=
  cournotTotalProduction q * p (cournotTotalProduction q)

theorem sum_cournotRevenue_eq (p : ℝ → ℝ) (q : ι → {x : ℝ // 0 ≤ x}) :
    ∑ i : ι, cournotRevenue p q i = cournotTotalRevenue p q := by
  simp only [cournotRevenue, cournotTotalRevenue, cournotTotalProduction, ← Finset.sum_mul]

/-- The `n`-firm Cournot quantity-competition game (referred to as "The classical Bertrand game"
in [TardosVazirani2007], Exercise 1.7, pp. 27–28), as a `CostGame` with negated revenues. -/
@[expose] def cournotGame (ι : Type*) [Fintype ι] (p : ℝ → ℝ) :
    CostGame ι (fun _ => {x : ℝ // 0 ≤ x}) where
  cost i q := -cournotRevenue p q i

theorem cournotGame_socialCost (p : ℝ → ℝ) (q : ι → {x : ℝ // 0 ≤ x}) :
    (cournotGame ι p).socialCost q = -cournotTotalRevenue p q := by
  simp only [CostGame.socialCost, cournotGame, Finset.sum_neg_distrib, sum_cournotRevenue_eq]

private theorem cournotTotalProduction_update [DecidableEq ι] (q : ι → {x : ℝ // 0 ≤ x}) (i : ι)
    (x : {x : ℝ // 0 ≤ x}) :
    cournotTotalProduction (Function.update q i x) =
      (cournotTotalProduction q - (q i : ℝ)) + (x : ℝ) := by
  simp only [cournotTotalProduction]
  have h1 := Finset.add_sum_erase Finset.univ (fun j => (Function.update q i x j : ℝ))
    (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => (q j : ℝ)) (Finset.mem_univ i)
  have hrest : ∑ j ∈ Finset.univ.erase i, (Function.update q i x j : ℝ) =
      ∑ j ∈ Finset.univ.erase i, (q j : ℝ) :=
    Finset.sum_congr rfl fun j hj => by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← h1, Function.update_self, hrest]
  linarith

theorem isPureNash_cournotGame_iff [DecidableEq ι] {p : ℝ → ℝ} {q : ι → {x : ℝ // 0 ≤ x}} :
    (cournotGame ι p).IsPureNash q ↔
      ∀ i : ι, ∀ x : ℝ, 0 ≤ x →
        x * p ((cournotTotalProduction q - (q i : ℝ)) + x) ≤ cournotRevenue p q i := by
  constructor
  · intro h i x hx
    have hi := h i ⟨x, hx⟩
    simp only [cournotGame, cournotRevenue, Function.update_self,
      cournotTotalProduction_update, neg_le_neg_iff] at hi
    exact hi
  · intro h i ⟨x, hx⟩
    simp only [cournotGame, cournotRevenue, Function.update_self,
      cournotTotalProduction_update, neg_le_neg_iff]
    exact h i x hx

end Definitions

section LinearDemand

/-- Canonical linear demand-price curve `p(d) = 1 - d` from the hint of
[TardosVazirani2007], Exercise 1.7(a) (p. 28). -/
@[expose] def linearDemand (d : ℝ) : ℝ := 1 - d

theorem linearDemand_monopoly_le (d : ℝ) : d * linearDemand d ≤ 1 / 4 := by
  unfold linearDemand
  nlinarith [sq_nonneg (d - 1 / 2)]

theorem linearDemand_monopoly_at_half : (1 / 2 : ℝ) * linearDemand (1 / 2) = 1 / 4 := by
  unfold linearDemand
  norm_num

/-- **Unique pure Nash equilibrium of linear-demand Cournot competition**: for `p(d) = 1 - d` and
`n ≥ 1` firms, `q` is a pure Nash equilibrium iff every firm produces `1 / (n + 1)`. -/
theorem isPureNash_cournotGame_linearDemand_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {q : ι → {x : ℝ // 0 ≤ x}} :
    (cournotGame ι linearDemand).IsPureNash q ↔
      ∀ i : ι, (q i : ℝ) = 1 / ((Fintype.card ι : ℝ) + 1) := by
  rw [isPureNash_cournotGame_iff]
  constructor
  · intro h
    set Q := cournotTotalProduction q
    have hQ_nonneg : 0 ≤ Q := cournotTotalProduction_nonneg q
    have hQ_lt : Q < 1 := by
      by_contra hge
      push Not at hge
      rcases hge.eq_or_lt with hQ1 | hQ1
      · obtain ⟨i, hi⟩ := exists_pos_of_cournotTotalProduction_pos (by linarith : 0 < Q)
        have hdev := h i ((q i : ℝ) / 2) (by linarith)
        simp only [cournotRevenue, linearDemand] at hdev
        have : (q i : ℝ) / 2 * (1 - (Q - (q i : ℝ) + (q i : ℝ) / 2)) = (q i : ℝ) ^ 2 / 4 := by
          rw [← hQ1]; ring
        have hrev : (q i : ℝ) * (1 - Q) = 0 := by rw [← hQ1]; ring
        rw [this, hrev] at hdev
        nlinarith [sq_pos_of_pos hi]
      · obtain ⟨i, hi⟩ := exists_pos_of_cournotTotalProduction_pos (by linarith : 0 < Q)
        have hdev := h i 0 le_rfl
        simp only [cournotRevenue, linearDemand, zero_mul] at hdev
        nlinarith
    have hqi : ∀ i : ι, (q i : ℝ) = 1 - Q := by
      intro i
      set R := Q - (q i : ℝ)
      have hR_le : R ≤ Q := by linarith [(q i).property]
      have hhalf_nonneg : 0 ≤ (1 - R) / 2 := by linarith
      have hdev := h i ((1 - R) / 2) hhalf_nonneg
      simp only [cournotRevenue, linearDemand] at hdev
      have hsq : ((q i : ℝ) - (1 - R) / 2) ^ 2 ≤ 0 := by
        have h1 : R + (q i : ℝ) = Q := by ring
        nlinarith
      have heq : (q i : ℝ) = (1 - R) / 2 := by nlinarith [sq_nonneg ((q i : ℝ) - (1 - R) / 2)]
      linarith
    have hsum : Q = (Fintype.card ι : ℝ) * (1 - Q) := by
      calc Q = ∑ i : ι, (q i : ℝ) := rfl
        _ = ∑ _i : ι, (1 - Q) := Finset.sum_congr rfl fun i _ => hqi i
        _ = (Fintype.card ι : ℝ) * (1 - Q) := by simp [Finset.card_univ]; ring
    have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
    have h1Q : 1 - Q = 1 / ((Fintype.card ι : ℝ) + 1) := by
      rw [eq_div_iff hn_pos.ne']
      linarith
    intro i
    rw [hqi i, h1Q]
  · intro h i x hx
    have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
    have hQ : cournotTotalProduction q = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) := by
      simp only [cournotTotalProduction, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    simp only [cournotRevenue, linearDemand, h i, hQ]
    have hident : 1 / ((Fintype.card ι : ℝ) + 1) *
        (1 - (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) -
        x * (1 - ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) -
          1 / ((Fintype.card ι : ℝ) + 1) + x)) =
        (x - 1 / ((Fintype.card ι : ℝ) + 1)) ^ 2 := by
      field_simp [hn_pos.ne']
      ring
    nlinarith [sq_nonneg (x - 1 / ((Fintype.card ι : ℝ) + 1))]

/-- Total competitive revenue at the unique equilibrium of `linearDemand` is `n / (n + 1)²`. -/
theorem cournotTotalRevenue_linearDemand_of_isPureNash {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {q : ι → {x : ℝ // 0 ≤ x}}
    (hq : (cournotGame ι linearDemand).IsPureNash q) :
    cournotTotalRevenue linearDemand q =
      (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) ^ 2 := by
  have hqi := (isPureNash_cournotGame_linearDemand_iff).mp hq
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  have hQ : cournotTotalProduction q = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) := by
    simp only [cournotTotalProduction, hqi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [cournotTotalRevenue, hQ, linearDemand]
  field_simp [hn_pos.ne']
  ring

/-- **NRTV Exercise 1.7(a)** ([TardosVazirani2007], p. 28): for the linear demand-price curve
`p(d) = 1 - d`, the ratio between monopoly income (`1 / 4`) and the total equilibrium income of `n`
competing firms (`n / (n + 1)²`) can be made arbitrarily large. -/
theorem exists_cournot_monopoly_ratio_gt (M : ℝ) :
    ∃ n : ℕ, 0 < n ∧
      (∃ q : Fin n → {x : ℝ // 0 ≤ x}, (cournotGame (Fin n) linearDemand).IsPureNash q) ∧
      ∀ q : Fin n → {x : ℝ // 0 ≤ x}, (cournotGame (Fin n) linearDemand).IsPureNash q →
        0 < cournotTotalRevenue linearDemand q ∧
        M * cournotTotalRevenue linearDemand q < (1 / 2 : ℝ) * linearDemand (1 / 2) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * M)
  refine ⟨k + 1, Nat.succ_pos k, ?_, ?_⟩
  · have : Nonempty (Fin (k + 1)) := ⟨⟨0, Nat.succ_pos k⟩⟩
    refine ⟨fun _ => ⟨1 / ((k + 1 : ℕ) + 1 : ℝ), by positivity⟩, ?_⟩
    rw [isPureNash_cournotGame_linearDemand_iff]
    intro i
    simp
  · intro q hq
    have : Nonempty (Fin (k + 1)) := ⟨⟨0, Nat.succ_pos k⟩⟩
    rw [cournotTotalRevenue_linearDemand_of_isPureNash hq, linearDemand_monopoly_at_half,
      Fintype.card_fin]
    have hn : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hden : (0 : ℝ) < ((k + 1 : ℕ) + 1 : ℝ) ^ 2 := by positivity
    refine ⟨div_pos hn hden, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ hden]
    push_cast at hk ⊢
    nlinarith

end LinearDemand

section ConcaveDemandBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At any pure Nash equilibrium with positive total supply, the market price is nonnegative. -/
theorem cournotGame_price_nonneg_of_pos {p : ℝ → ℝ} {q : ι → {x : ℝ // 0 ≤ x}}
    (hq : (cournotGame ι p).IsPureNash q) (hQ : 0 < cournotTotalProduction q) :
    0 ≤ p (cournotTotalProduction q) := by
  obtain ⟨i, hi⟩ := exists_pos_of_cournotTotalProduction_pos hQ
  have hdev := (isPureNash_cournotGame_iff.mp hq) i 0 le_rfl
  rw [zero_mul, cournotRevenue] at hdev
  exact nonneg_of_mul_nonneg_right hdev hi

/-- Right-hand first-order condition at a pure Nash equilibrium: `p(Q) + q_i * p'(Q) ≤ 0`. -/
theorem cournotGame_foc_le {p : ℝ → ℝ} {q : ι → {x : ℝ // 0 ≤ x}}
    (hq : (cournotGame ι p).IsPureNash q) (i : ι) {p' : ℝ}
    (hp' : HasDerivWithinAt p p' (Set.Ici (cournotTotalProduction q))
      (cournotTotalProduction q)) :
    p (cournotTotalProduction q) + (q i : ℝ) * p' ≤ 0 := by
  set Q := cournotTotalProduction q
  set R := Q - (q i : ℝ)
  let f : ℝ → ℝ := fun x => x * p (R + x)
  have hShift : HasDerivWithinAt (fun x => R + x) 1 (Set.Ici (q i : ℝ)) (q i : ℝ) :=
    (hasDerivAt_id (q i : ℝ)).const_add R |>.hasDerivWithinAt
  have hMaps : Set.MapsTo (fun x => R + x) (Set.Ici (q i : ℝ)) (Set.Ici Q) := fun x hx => by
    change Q ≤ R + x
    have hx' : (q i : ℝ) ≤ x := hx
    linarith
  have hp_comp : HasDerivWithinAt (fun x => p (R + x)) (p' * 1) (Set.Ici (q i : ℝ)) (q i : ℝ) := by
    have hp_at : HasDerivWithinAt p p' (Set.Ici Q) (R + (q i : ℝ)) := by
      have hRQ : R + (q i : ℝ) = Q := by ring
      rwa [hRQ]
    exact hp_at.comp (q i : ℝ) hShift hMaps
  have hf_deriv : HasDerivWithinAt f (1 * p (R + (q i : ℝ)) + (q i : ℝ) * (p' * 1))
      (Set.Ici (q i : ℝ)) (q i : ℝ) :=
    (hasDerivAt_id (q i : ℝ)).hasDerivWithinAt.mul hp_comp
  have hf_deriv' : HasDerivWithinAt f (p Q + (q i : ℝ) * p') (Set.Ici (q i : ℝ)) (q i : ℝ) := by
    have hRQ : R + (q i : ℝ) = Q := by ring
    simpa only [one_mul, mul_one, hRQ] using hf_deriv
  have hmax : ∀ x ∈ Set.Ici (q i : ℝ), f x ≤ f (q i : ℝ) := fun x hx => by
    have hx0 : 0 ≤ x := le_trans (q i).property hx
    have hdev := (isPureNash_cournotGame_iff.mp hq) i x hx0
    have hRQ : R + (q i : ℝ) = Q := by ring
    simpa only [f, cournotRevenue, hRQ] using hdev
  have hslope_le : ∀ᶠ x in nhdsWithin (q i : ℝ) (Set.Ioi (q i : ℝ)),
      slope f (q i : ℝ) x ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax x (le_of_lt hx)))
      (sub_nonneg.mpr (le_of_lt hx))
  have htend_x : Tendsto (slope f (q i : ℝ)) (nhdsWithin (q i : ℝ) (Set.Ioi (q i : ℝ)))
      (nhds (p Q + (q i : ℝ) * p')) :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ h)).mp
      (hf_deriv'.mono Set.Ioi_subset_Ici_self)
  exact le_of_tendsto htend_x hslope_le

/-- Interior first-order equality at a pure Nash equilibrium: when `0 < q_i`,
`p(Q) + q_i * p'(Q) = 0`. -/
theorem cournotGame_foc_eq_of_pos {p : ℝ → ℝ} {q : ι → {x : ℝ // 0 ≤ x}}
    (hq : (cournotGame ι p).IsPureNash q) {i : ι} (hi : 0 < (q i : ℝ)) {p' : ℝ}
    (hp' : HasDerivAt p p' (cournotTotalProduction q)) :
    p (cournotTotalProduction q) + (q i : ℝ) * p' = 0 := by
  set Q := cournotTotalProduction q
  set R := Q - (q i : ℝ)
  let f : ℝ → ℝ := fun x => x * p (R + x)
  have hRQ : R + (q i : ℝ) = Q := by ring
  have hf_deriv : HasDerivAt f (p Q + (q i : ℝ) * p') (q i : ℝ) := by
    have hShift : HasDerivAt (fun x => R + x) 1 (q i : ℝ) :=
      (hasDerivAt_id (q i : ℝ)).const_add R
    have hp_at : HasDerivAt p p' (R + (q i : ℝ)) := hRQ.symm ▸ hp'
    have hmul : HasDerivAt (fun x => x * p (R + x))
        (1 * p (R + (q i : ℝ)) + (q i : ℝ) * (p' * 1)) (q i : ℝ) :=
      (hasDerivAt_id (q i : ℝ)).mul (hp_at.comp (q i : ℝ) hShift)
    simpa only [one_mul, mul_one, hRQ] using hmul
  have hloc : IsLocalMax f (q i : ℝ) := by
    filter_upwards [Ici_mem_nhds hi] with x hx
    have hdev := (isPureNash_cournotGame_iff.mp hq) i x hx
    simpa only [f, cournotRevenue, hRQ] using hdev
  exact hloc.hasDerivAt_eq_zero hf_deriv

/-- At a pure Nash equilibrium with strictly positive market price `p(Q) > 0`, every firm produces
a strictly positive quantity and the summed first-order condition `n * p(Q) + Q * p'(Q) = 0` holds.
-/
theorem cournotGame_sum_foc_eq_of_price_pos {p : ℝ → ℝ} {q : ι → {x : ℝ // 0 ≤ x}}
    (hq : (cournotGame ι p).IsPureNash q) {p' : ℝ}
    (hp' : HasDerivAt p p' (cournotTotalProduction q))
    (hp_pos : 0 < p (cournotTotalProduction q)) :
    (∀ i : ι, 0 < (q i : ℝ)) ∧
    (Fintype.card ι : ℝ) * p (cournotTotalProduction q) + cournotTotalProduction q * p' = 0 := by
  have hall_pos : ∀ i : ι, 0 < (q i : ℝ) := fun i => by
    rcases (q i).property.eq_or_lt with h0 | hpos
    · exfalso
      have hfoc := cournotGame_foc_le hq i hp'.hasDerivWithinAt
      rw [← h0, zero_mul, add_zero] at hfoc
      linarith
    · exact hpos
  refine ⟨hall_pos, ?_⟩
  have hsum : ∑ i : ι, (p (cournotTotalProduction q) + (q i : ℝ) * p') = 0 :=
    Finset.sum_eq_zero fun i _ => cournotGame_foc_eq_of_pos hq (hall_pos i) hp'
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_mul] at hsum
  exact hsum

/-- Tangent-line upper bound for a continuous function on `[0, ∞)` with antitone derivative on
`(0, ∞)`. -/
private theorem tangent_le_of_antitoneOn_deriv {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Set.Ici 0))
    (hp_diff : DifferentiableOn ℝ p (Set.Ioi 0))
    (hp'_anti : AntitoneOn (deriv p) (Set.Ioi 0))
    {Q d : ℝ} (hQ : 0 < Q) (hd : 0 ≤ d) :
    p d ≤ p Q + deriv p Q * (d - Q) := by
  rcases lt_trichotomy d Q with hlt | rfl | hgt
  · have hsub : Set.Icc d Q ⊆ Set.Ici 0 := fun x hx => le_trans hd hx.1
    have hsub_open : Set.Ioo d Q ⊆ Set.Ioi 0 := fun x hx => lt_of_le_of_lt hd hx.1
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope p hlt (hp_cont.mono hsub)
      (hp_diff.mono hsub_open)
    have hanti : deriv p Q ≤ deriv p c := hp'_anti (hsub_open hc) hQ hc.2.le
    have hdiff : p Q - p d = deriv p c * (Q - d) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    nlinarith
  · simp
  · have hsub : Set.Icc Q d ⊆ Set.Ici 0 := fun x hx => le_trans hQ.le hx.1
    have hsub_open : Set.Ioo Q d ⊆ Set.Ioi 0 := fun x hx => lt_trans hQ hx.1
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope p hgt (hp_cont.mono hsub)
      (hp_diff.mono hsub_open)
    have hanti : deriv p c ≤ deriv p Q := hp'_anti hQ (hsub_open hc) hc.1.le
    have hdiff : p d - p Q = deriv p c * (d - Q) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
    nlinarith

/-- **Sharp monopoly-to-oligopoly revenue bound for concave decreasing demand** (strengthening
[TardosVazirani2007], Exercise 1.7(b), p. 28): for any `n ≥ 1` firms and any demand-price curve `p`
that is continuous and antitone on `[0, ∞)`, differentiable on `(0, ∞)`, and has antitone
derivative on `(0, ∞)` (in particular whenever `p'' ≤ 0` on `(0, ∞)`), every pure Nash equilibrium
`q` satisfies `d * p d ≤ ((n + 1)² / (4 n)) * cournotTotalRevenue p q` for all `d ≥ 0`. -/
theorem monopolyRevenue_le_sharp_mul_cournotTotalRevenue [Nonempty ι] {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Ici 0)) (hp_anti : AntitoneOn p (Set.Ici 0))
    (hp_diff : DifferentiableOn ℝ p (Set.Ioi 0)) (hp'_anti : AntitoneOn (deriv p) (Set.Ioi 0))
    {q : ι → {x : ℝ // 0 ≤ x}} (hq : (cournotGame ι p).IsPureNash q) {d : ℝ} (hd : 0 ≤ d) :
    d * p d ≤
      ((Fintype.card ι : ℝ) + 1) ^ 2 / (4 * (Fintype.card ι : ℝ)) * cournotTotalRevenue p q := by
  set Q := cournotTotalProduction q
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  rcases (cournotTotalProduction_nonneg q).eq_or_lt with hQ0 | hQpos
  · -- Case `Q = 0`: every firm produces `0`, so `p(0) ≤ 0` by optimality against small `x > 0`.
    have hQ0' : Q = 0 := hQ0.symm
    have hp0_le : p 0 ≤ 0 := by
      by_contra hp0_pos
      push Not at hp0_pos
      have htend : Tendsto p (nhdsWithin 0 (Set.Ici 0)) (nhds (p 0)) := hp_cont 0 Set.self_mem_Ici
      have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < p x :=
        (htend.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).eventually
          (Ioi_mem_nhds hp0_pos)
      obtain ⟨x, hpx_pos, hx_pos⟩ := (hev.and self_mem_nhdsWithin).exists
      have hx_pos' : 0 < x := hx_pos
      have i₀ : ι := Classical.arbitrary ι
      have hqi0 : (q i₀ : ℝ) = 0 := by
        have hle : (q i₀ : ℝ) ≤ Q := Finset.single_le_sum (f := fun j => (q j : ℝ))
          (fun j _ => (q j).property) (Finset.mem_univ i₀)
        linarith [(q i₀).property, hQ0']
      have hdev := (isPureNash_cournotGame_iff.mp hq) i₀ x (le_of_lt hx_pos')
      rw [cournotRevenue, hqi0, zero_mul] at hdev
      have harg : (cournotTotalProduction q - 0) + x = x := by rw [← hQ0]; ring
      rw [harg] at hdev
      linarith [mul_pos hx_pos' hpx_pos]
    have hpd_le : p d ≤ 0 := (hp_anti Set.self_mem_Ici hd hd).trans hp0_le
    rw [cournotTotalRevenue, ← hQ0, zero_mul, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hd hpd_le
  · -- Case `Q > 0`: `p` is differentiable at `Q ∈ (0, ∞)` and `p(Q) ≥ 0`.
    have hp_at : HasDerivAt p (deriv p Q) Q :=
      ((hp_diff Q hQpos).differentiableAt (Ioi_mem_nhds hQpos)).hasDerivAt
    have hpQ_nonneg : 0 ≤ p Q := cournotGame_price_nonneg_of_pos hq hQpos
    rcases hpQ_nonneg.eq_or_lt with hpQ0 | hpQpos
    · -- Subcase `p(Q) = 0`: some firm has `q_i > 0`, forcing `p'(Q) = 0`, hence `p(d) ≤ 0`.
      obtain ⟨i, hi⟩ := exists_pos_of_cournotTotalProduction_pos hQpos
      have hfoc := cournotGame_foc_eq_of_pos hq hi hp_at
      rw [← hpQ0, zero_add] at hfoc
      have hp'0 : deriv p Q = 0 := (mul_eq_zero.mp hfoc).resolve_left hi.ne'
      have htan := tangent_le_of_antitoneOn_deriv hp_cont hp_diff hp'_anti hQpos hd
      rw [← hpQ0, hp'0, zero_mul, add_zero] at htan
      rw [cournotTotalRevenue, ← hpQ0, mul_zero, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hd htan
    · -- Subcase `p(Q) > 0`: exact summed FOC `n * p(Q) + Q * p'(Q) = 0` + tangent bound.
      have hsum_foc := (cournotGame_sum_foc_eq_of_price_pos hq hp_at hpQpos).2
      have htan := tangent_le_of_antitoneOn_deriv hp_cont hp_diff hp'_anti hQpos hd
      have hstep : d * p d ≤ d * (p Q + deriv p Q * (d - Q)) :=
        mul_le_mul_of_nonneg_left htan hd
      have h4nQ : 0 < 4 * n * Q := by positivity
      have hpoly : 4 * n * Q * (d * (p Q + deriv p Q * (d - Q))) ≤
          (n + 1) ^ 2 * Q * (Q * p Q) := by
        have hqp' : Q * deriv p Q = -(n * p Q) := by linarith
        have hid : (n + 1) ^ 2 * Q * (Q * p Q) - 4 * n * Q * (d * (p Q + deriv p Q * (d - Q))) =
            p Q * (2 * n * d - (n + 1) * Q) ^ 2 := by
          have h1 : 4 * n * Q * (d * (p Q + deriv p Q * (d - Q))) =
              4 * n * Q * d * p Q + 4 * n * d * (d - Q) * (Q * deriv p Q) := by ring
          rw [h1, hqp']
          ring
        nlinarith [mul_nonneg hpQpos.le (sq_nonneg (2 * n * d - (n + 1) * Q))]
      have hdiv : d * (p Q + deriv p Q * (d - Q)) ≤
          (n + 1) ^ 2 / (4 * n) * (Q * p Q) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * n)]
        have : (4 * n) * (d * (p Q + deriv p Q * (d - Q))) * Q =
            4 * n * Q * (d * (p Q + deriv p Q * (d - Q))) := by ring
        nlinarith
      exact hstep.trans hdiv

/-- **NRTV Exercise 1.7(b)** ([TardosVazirani2007], p. 28): if `p` is continuous and antitone on
`[0, ∞)` and twice differentiable on `(0, ∞)` with `p''(d) ≤ 0` (`deriv (deriv p) d ≤ 0`), then for
every pure Nash equilibrium `q` of the `n`-firm game (`n ≥ 1`), monopolistic income is at most `n`
times the total income of the `n` competing companies. -/
theorem monopolyRevenue_le_card_mul_cournotTotalRevenue [Nonempty ι] {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Ici 0)) (hp_anti : AntitoneOn p (Set.Ici 0))
    (hp_diff : DifferentiableOn ℝ p (Set.Ioi 0))
    (hp'_diff : DifferentiableOn ℝ (deriv p) (Set.Ioi 0))
    (hp''_nonpos : ∀ x ∈ Set.Ioi (0 : ℝ), deriv (deriv p) x ≤ 0)
    {q : ι → {x : ℝ // 0 ≤ x}} (hq : (cournotGame ι p).IsPureNash q) {d : ℝ} (hd : 0 ≤ d) :
    d * p d ≤ (Fintype.card ι : ℝ) * cournotTotalRevenue p q := by
  have hp'_anti : AntitoneOn (deriv p) (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0) hp'_diff.continuousOn
      (by simpa only [interior_Ioi] using hp'_diff)
      (by simpa only [interior_Ioi] using hp''_nonpos)
  have hsharp := monopolyRevenue_le_sharp_mul_cournotTotalRevenue hp_cont hp_anti hp_diff hp'_anti
    hq hd
  have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hfactor : ((Fintype.card ι : ℝ) + 1) ^ 2 / (4 * (Fintype.card ι : ℝ)) ≤
      (Fintype.card ι : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hrev_nonneg : 0 ≤ cournotTotalRevenue p q := by
    rcases (cournotTotalProduction_nonneg q).eq_or_lt with hQ0 | hQpos
    · rw [cournotTotalRevenue, ← hQ0, zero_mul]
    · exact mul_nonneg hQpos.le (cournotGame_price_nonneg_of_pos hq hQpos)
  exact hsharp.trans (mul_le_mul_of_nonneg_right hfactor hrev_nonneg)

end ConcaveDemandBound

end Cslib.GameTheory
