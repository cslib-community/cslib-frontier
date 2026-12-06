/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Order/BoundedPotential/Repair.lean)

public import CslibFrontier.Foundations.Order.BoundedPotential
import Mathlib.Tactic.Linarith

/-!
# Stable optimal repair of real difference constraints

A potential satisfies the difference constraints `w a b ≤ q b - q a`. For a proposed
potential `p`, take the midpoint of the least feasible majorant and greatest feasible
minorant. Whenever a uniformly bounded repair exists, this midpoint is a nearest repair
in the uniform norm and depends nonexpansively on `p`.

The least possible repair radius is half the largest excess of the least feasible majorant
over `p`. These statements use pointwise bounds and therefore apply to arbitrary vertex types,
without choosing a normed space of bounded functions. The potentials themselves may be unbounded;
only their differences from the proposed potential are uniformly bounded.

For finite nonempty vertex sets, the radius formula specializes the max-plus optimization result in
[Krivulin2014], Corollary 4.5 (p. 371), with its two input vectors equal. The arguments here
use real path suprema on arbitrary types.

The broader geometry of nonexpansive retractions in the uniform norm is studied in
[AkianGaubertVannucci2023], Introduction. The midpoint formula and its guarantees below are
derived directly from the bounded-potential API, rather than presented as a transcription of
one of that paper's theorems.

## Main definitions

* `repair`: the midpoint construction.
* `repairRadius`: half the supremum of the majorant excesses.

## Main results

* `exists_repair_iff_pathBound`: a radius `δ` is feasible precisely when every path excess is
  at most `2 * δ`.
* `PathBound.repair_spec`: the construction attains `repairRadius`.
* `repairRadius_le`: every feasible repair has radius at least `repairRadius`.
* `PathBound.repair_nonexpansive`: uniform perturbations of the input are not amplified.
* `repair_eq_self`: a feasible input is unchanged.

## References

* [M. Akian, S. Gaubert and S. Vannucci, *Ambitropical geometry, hyperconvexity and zero-sum
  games*][AkianGaubertVannucci2023]
* [N. Krivulin, *Complete Solution of a Constrained Tropical Optimization Problem with
  Application to Location Analysis*][Krivulin2014]
-/

public section

namespace Cslib.BoundedPotential

variable {α : Type*}

/-- The midpoint of the least feasible majorant and the greatest feasible minorant.
Theorems about feasibility require a uniform path bound; this is a supremum construction,
not an executable algorithm. -/
@[expose] noncomputable def repair (w : α → α → ℝ) (p : α → ℝ) (a : α) : ℝ :=
  (leastPotential w p a - leastPotential (Function.swap w) (fun a => -p a) a) / 2

/-- Half the supremum of the excesses of the least feasible majorant over the input.
Its optimal-radius interpretation requires a nonempty type and a uniform path bound. -/
@[expose] noncomputable def repairRadius (w : α → α → ℝ) (p : α → ℝ) : ℝ :=
  sSup (Set.range fun a => leastPotential w p a - p a) / 2

/-- Reversing edge directions and negating the proposed potential preserves a uniform path bound. -/
theorem PathBound.transpose {w : α → α → ℝ} {p : α → ℝ} {K : ℝ}
    (h : PathBound w p (fun a => p a + K)) :
    PathBound (Function.swap w) (fun a => -p a) (fun a => -p a + K) := by
  obtain ⟨hb, he⟩ := h.leastPotential_spec
  apply exists_potential_iff_pathBound.mp
  refine ⟨fun a => -leastPotential w p a + K, fun a => ?_, fun a b => ?_⟩
  · constructor <;> linarith [(hb a).1, (hb a).2]
  · dsimp only [Function.swap]
    linarith [he b a]

private theorem repair_bounds {w : α → α → ℝ} {p : α → ℝ} {K : ℝ}
    (h : PathBound w p (fun a => p a + K)) :
    (∀ a, |repair w p a - p a| ≤ K / 2) ∧
      ∀ a b, w a b ≤ repair w p b - repair w p a := by
  obtain ⟨hc, hec⟩ := h.leastPotential_spec
  obtain ⟨hd, hed⟩ := h.transpose.leastPotential_spec
  constructor
  · intro a
    rw [abs_le]
    dsimp only [repair]
    constructor <;> linarith [(hc a).1, (hc a).2, (hd a).1, (hd a).2]
  · intro a b
    dsimp only [repair]
    have hdba := hed b a
    dsimp only [Function.swap] at hdba
    linarith [hec a b]

/-- Exact radius criterion, including negative radii and empty types: every finite path must
fit between its starting payment and its ending payment plus twice the repair radius. -/
theorem exists_repair_iff_pathBound {w : α → α → ℝ} {p : α → ℝ} {δ : ℝ} :
    (∃ q : α → ℝ, (∀ a, |q a - p a| ≤ δ) ∧
      ∀ a b, w a b ≤ q b - q a) ↔
      PathBound w p (fun a => p a + 2 * δ) := by
  rw [← exists_potential_iff_pathBound]
  constructor
  · rintro ⟨q, hb, he⟩
    refine ⟨fun a => q a + δ, fun a => ?_, fun a b => ?_⟩
    · have ha := (abs_le.mp (hb a))
      constructor <;> linarith [ha.1, ha.2]
    · linarith [he a b]
  · rintro ⟨q, hb, he⟩
    refine ⟨fun a => q a - δ, fun a => ?_, fun a b => ?_⟩
    · rw [abs_le]
      constructor <;> linarith [(hb a).1, (hb a).2]
    · linarith [he a b]

/-- Any uniformly bounded feasible repair gives an upper bound on the optimal radius.
The competitor is arbitrary: it need not arise from the supremum construction. -/
theorem repairRadius_le [Nonempty α] {w : α → α → ℝ} {p q : α → ℝ} {δ : ℝ}
    (hb : ∀ a, |q a - p a| ≤ δ) (he : ∀ a b, w a b ≤ q b - q a) :
    repairRadius w p ≤ δ := by
  have h := exists_repair_iff_pathBound.mp ⟨q, hb, he⟩
  have hsup : sSup (Set.range fun a => leastPotential w p a - p a) ≤ 2 * δ := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨a, rfl⟩
    linarith [(h.leastPotential_spec.1 a).2]
  dsimp only [repairRadius]
  linarith

/-- The canonical midpoint is feasible and attains the optimal uniform repair radius. -/
theorem PathBound.repair_spec {w : α → α → ℝ} {p : α → ℝ} {K : ℝ}
    (h : PathBound w p (fun a => p a + K)) :
    (∀ a, |repair w p a - p a| ≤ repairRadius w p) ∧
      ∀ a b, w a b ≤ repair w p b - repair w p a := by
  obtain ⟨hb, he⟩ := h.leastPotential_spec
  have hbounded : BddAbove (Set.range fun a => leastPotential w p a - p a) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨a, rfl⟩
    linarith [(hb a).2]
  have hpath : PathBound w p (fun a => p a + 2 * repairRadius w p) := by
    intro n v
    have hchain := pathWeight_le he v
    have hsup := le_csSup hbounded (Set.mem_range_self (v (Fin.last n)))
    dsimp only [repairRadius]
    linarith [(hb (v 0)).1]
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using repair_bounds hpath

private theorem leastPotential_shift_le {w : α → α → ℝ} {p q : α → ℝ} {K δ : ℝ}
    (hq : PathBound w q (fun a => q a + K)) (hpq : ∀ a, p a ≤ q a + δ) (a : α) :
    leastPotential w p a ≤ leastPotential w q a + δ := by
  obtain ⟨hb, he⟩ := hq.leastPotential_spec
  apply leastPotential_le (p := fun a => leastPotential w q a + δ)
  · intro b
    linarith [hpq b, (hb b).1]
  · intro b c
    linarith [he b c]

/-- The nearest-repair construction does not amplify a uniform perturbation of the input.
Only one input needs a finite uniform path bound; uniform closeness supplies one for the other. -/
theorem PathBound.repair_nonexpansive {w : α → α → ℝ} {p q : α → ℝ} {K δ : ℝ}
    (hp : PathBound w p (fun a => p a + K))
    (hpq : ∀ a, |p a - q a| ≤ δ) (a : α) :
    |repair w p a - repair w q a| ≤ δ := by
  have hab (b : α) := abs_le.mp (hpq b)
  have hq : PathBound w q (fun b => q b + (K + 2 * δ)) := by
    intro n v
    have hpath := hp n v
    linarith [(hab (v 0)).1, (hab (v (Fin.last n))).2]
  have hcpq := leastPotential_shift_le (p := p) (δ := δ) hq
    (fun b => by linarith [(hab b).2]) a
  have hcqp := leastPotential_shift_le (p := q) (δ := δ) hp
    (fun b => by linarith [(hab b).1]) a
  have hdpq := leastPotential_shift_le hq.transpose
    (p := fun b => -p b) (δ := δ) (fun b => by linarith [(hab b).1]) a
  have hdqp := leastPotential_shift_le hp.transpose
    (p := fun b => -q b) (δ := δ) (fun b => by linarith [(hab b).2]) a
  rw [abs_le]
  dsimp only [repair]
  constructor <;> linarith

/-- The canonical repair fixes every already feasible potential. -/
theorem repair_eq_self {w : α → α → ℝ} {p : α → ℝ}
    (hp : ∀ a b, w a b ≤ p b - p a) : repair w p = p := by
  have h : PathBound w p (fun a => p a + 0) :=
    exists_potential_iff_pathBound.mp ⟨p, fun a => ⟨le_rfl, by simp⟩, hp⟩
  funext a
  have ha := (repair_bounds h).1 a
  have hab := abs_le.mp ha
  linarith [hab.1, hab.2]

end Cslib.BoundedPotential
