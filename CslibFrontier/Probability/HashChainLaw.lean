/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.HashChain
public import CslibFrontier.Probability.HashStep

/-!
# The batches of a hash chain are nearly uniform given their reports

**[OpenAI2026HamiltonianPermanent, proof of Lemma 7.2, property 1 of the hash chain].** For a
uniform initial word `x`, let `P_a(h, z)` be the probability that the first `a` reports of its
chain are `h` and its `a`-th batch is `z` (`Cslib.HashChain.lawP`), and let `Q_a(h, z)` be the
same probability for the reports of independent uniform batches and an independent uniform
batch `z` (`Cslib.HashChain.lawQ`). If the step from each batch to the next has the one-step
error `e_a` (`Cslib.HashStep.sum_abs_joint_sub_prod_le`), then `‖P_a - Q_a‖₁ ≤ ∑_{j < a} e_j`
(`Cslib.HashChain.sum_abs_lawP_sub_lawQ_le`): the joint law of a batch and the reports before it
is close to the product of a fresh uniform batch and the reports of independent batches.

Each step pushes `P_a` and `Q_a` forward along the same map `(h, x) ↦ (h ++ R x, σ x)`, which
does not increase their distance (`Cslib.HashStep.sum_abs_push_le`); the pushed `Q_a` differs
from `Q_{a+1}` by the one-step error, weighted by the law of the earlier reports.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.HashChain

variable {A : ℕ → Type} [∀ a, Fintype (A a)] [∀ a, DecidableEq (A a)]
  (σ : ∀ a, A a → A (a + 1)) {Ω : Type} [Fintype Ω] [DecidableEq Ω] (R : ∀ a, A a → Ω)

/-- The first `a` reports of the chain of a word. -/
@[expose] def hist (x : A 0) (a : ℕ) : Fin a → Ω := fun j => R j (chain σ x j)

omit [∀ a, Fintype (A a)] [∀ a, DecidableEq (A a)] [Fintype Ω] [DecidableEq Ω] in
theorem hist_succ (x : A 0) (a : ℕ) :
    hist σ R x (a + 1) = Fin.snoc (hist σ R x a) (R a (chain σ x a)) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [hist]
  · simp [hist]

/-- The law of the first `a` reports and the `a`-th batch of the chain of a uniform word. -/
@[expose] noncomputable def lawP (a : ℕ) (h : Fin a → Ω) (z : A a) : ℝ :=
  ((univ.filter fun x : A 0 => hist σ R x a = h ∧ chain σ x a = z).card : ℝ) /
    Fintype.card (A 0)

/-- The law of the report of a uniform batch. -/
@[expose] noncomputable def repQ (a : ℕ) (ω : Ω) : ℝ :=
  ((univ.filter fun x : A a => R a x = ω).card : ℝ) / Fintype.card (A a)

/-- The comparison law: reports of independent uniform batches and an independent uniform
batch. -/
@[expose] noncomputable def lawQ (a : ℕ) (h : Fin a → Ω) (_z : A a) : ℝ :=
  (∏ j : Fin a, repQ R j (h j)) / Fintype.card (A a)

omit [∀ a, DecidableEq (A a)] [Fintype Ω] in
theorem repQ_nonneg (a : ℕ) (ω : Ω) : 0 ≤ repQ R a ω :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit [∀ a, DecidableEq (A a)] in
theorem sum_repQ [∀ a, Nonempty (A a)] (a : ℕ) : ∑ ω, repQ R a ω = 1 := by
  have h : ∑ ω, ((univ.filter fun x : A a => R a x = ω).card : ℝ) = Fintype.card (A a) := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun x _ => mem_univ (R a x)), card_univ]
  simp only [repQ]
  rw [← sum_div, h, div_self (Nat.cast_pos.2 Fintype.card_pos).ne']

omit [∀ a, DecidableEq (A a)] in
theorem sum_prod_repQ [∀ a, Nonempty (A a)] (a : ℕ) :
    ∑ h : Fin a → Ω, ∏ j : Fin a, repQ R j (h j) = 1 := by
  rw [← Fintype.prod_sum (fun (j : Fin a) ω => repQ R j ω)]
  simp [sum_repQ]

omit [Fintype Ω] [DecidableEq Ω] in
theorem snoc_eq_iff {n : ℕ} {p : Fin n → Ω} {y : Ω} {H : Fin (n + 1) → Ω} :
    (Fin.snoc p y : Fin (n + 1) → Ω) = H ↔ p = Fin.init H ∧ y = H (Fin.last n) := by
  constructor
  · rintro rfl
    simp [Fin.init_snoc]
  · rintro ⟨rfl, rfl⟩
    exact Fin.snoc_init_self H

/-- The fibers of the step map `(h, x) ↦ (h ++ R x, σ x)`. -/
theorem sum_fiber_step (a : ℕ) (H : Fin (a + 1) → Ω) (z : A (a + 1))
    (F : (Fin a → Ω) × A a → ℝ) :
    ∑ y ∈ univ.filter (fun y : (Fin a → Ω) × A a =>
      ((Fin.snoc y.1 (R a y.2) : Fin (a + 1) → Ω), σ a y.2) = (H, z)), F y =
      ∑ x ∈ univ.filter (fun x => R a x = H (Fin.last a) ∧ σ a x = z), F (Fin.init H, x) := by
  have hset : univ.filter (fun y : (Fin a → Ω) × A a =>
      ((Fin.snoc y.1 (R a y.2) : Fin (a + 1) → Ω), σ a y.2) = (H, z)) =
      (univ.filter fun x => R a x = H (Fin.last a) ∧ σ a x = z).image fun x => (Fin.init H, x) := by
    ext ⟨h, x⟩
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, snoc_eq_iff, mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, h2⟩, h3⟩
      exact ⟨x, ⟨h2, h3⟩, rfl, rfl⟩
    · rintro ⟨x', ⟨h2, h3⟩, rfl, rfl⟩
      exact ⟨⟨rfl, h2⟩, h3⟩
  rw [hset, sum_image fun x _ x' _ h => (Prod.mk.inj h).2]

omit [Fintype Ω] in
/-- The law of the chain at step `a + 1` is the law at step `a` pushed along one step. -/
theorem lawP_succ (a : ℕ) (H : Fin (a + 1) → Ω) (z : A (a + 1)) :
    lawP σ R (a + 1) H z = ∑ x ∈ univ.filter (fun x => R a x = H (Fin.last a) ∧ σ a x = z),
      lawP σ R a (Fin.init H) x := by
  simp only [lawP]
  rw [← sum_div]
  congr 1
  rw [← Nat.cast_sum, ← card_biUnion]
  · congr 2
    ext x₀
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, hist_succ, snoc_eq_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨chain σ x₀ a, ⟨h2, h3⟩, h1, rfl⟩
    · rintro ⟨x, ⟨h2, h3⟩, h1, rfl⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  · intro x _ x' _ hxx'
    refine disjoint_filter.2 fun x₀ _ h h' => hxx' ?_
    rw [← h.2, ← h'.2]

/-- **The chain is nearly uniform given its reports** [OpenAI2026HamiltonianPermanent, proof of
Lemma 7.2]: the `L¹` distance between the law of the first `a` reports and the `a`-th batch and
the comparison law is at most the sum of the one-step errors. -/
theorem sum_abs_lawP_sub_lawQ_le [∀ a, Nonempty (A a)] (e : ℕ → ℝ)
    (he : ∀ a, ∑ ω, ∑ z, |((univ.filter fun x => R a x = ω ∧ σ a x = z).card : ℝ) /
      Fintype.card (A a) - ((univ.filter fun x => R a x = ω).card : ℝ) / Fintype.card (A a) *
        (1 / Fintype.card (A (a + 1)))| ≤ e a)
    (a : ℕ) : ∑ h, ∑ z, |lawP σ R a h z - lawQ R a h z| ≤ ∑ j ∈ range a, e j := by
  induction a with
  | zero =>
    rw [range_zero, sum_empty]
    refine le_of_eq (sum_eq_zero fun h _ => sum_eq_zero fun z _ => ?_)
    rw [abs_eq_zero, sub_eq_zero, lawP, lawQ, Fin.prod_univ_zero]
    have hset : (univ.filter fun x : A 0 => hist σ R x 0 = h ∧ chain σ x 0 = z) = {z} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hx => hx.2, fun hx => ⟨Subsingleton.elim _ _, hx⟩⟩
    rw [hset, card_singleton, Nat.cast_one]
  | succ a ih =>
    have hca : (0 : ℝ) < Fintype.card (A a) := Nat.cast_pos.2 Fintype.card_pos
    -- the pushed comparison law
    let M : (Fin (a + 1) → Ω) → A (a + 1) → ℝ := fun H z =>
      ∑ x ∈ univ.filter (fun x => R a x = H (Fin.last a) ∧ σ a x = z), lawQ R a (Fin.init H) x
    let g : (Fin a → Ω) × A a → (Fin (a + 1) → Ω) × A (a + 1) := fun y =>
      ((Fin.snoc y.1 (R a y.2) : Fin (a + 1) → Ω), σ a y.2)
    have h1 : ∑ H, ∑ z, |lawP σ R (a + 1) H z - M H z| ≤
        ∑ h, ∑ x, |lawP σ R a h x - lawQ R a h x| := by
      have := HashStep.sum_abs_push_le g (fun y => lawP σ R a y.1 y.2)
        (fun y => lawQ R a y.1 y.2)
      rw [Fintype.sum_prod_type] at this
      rw [← Fintype.sum_prod_type' (fun h x => |lawP σ R a h x - lawQ R a h x|)]
      refine le_trans (le_of_eq ?_) this
      refine sum_congr rfl fun H _ => sum_congr rfl fun z _ => ?_
      rw [lawP_succ, sum_fiber_step σ R a H z, sum_fiber_step σ R a H z]
    have h2 : ∑ H, ∑ z, |M H z - lawQ R (a + 1) H z| ≤ e a := by
      have hM (H : Fin (a + 1) → Ω) (z : A (a + 1)) : |M H z - lawQ R (a + 1) H z| =
          (∏ j : Fin a, repQ R j (Fin.init H j)) *
            |((univ.filter fun x => R a x = H (Fin.last a) ∧ σ a x = z).card : ℝ) /
              Fintype.card (A a) - ((univ.filter fun x => R a x = H (Fin.last a)).card : ℝ) /
                Fintype.card (A a) * (1 / Fintype.card (A (a + 1)))| := by
        have hW : 0 ≤ ∏ j : Fin a, repQ R j (Fin.init H j) :=
          prod_nonneg fun j _ => repQ_nonneg R _ _
        have heq : M H z - lawQ R (a + 1) H z = (∏ j : Fin a, repQ R j (Fin.init H j)) *
            (((univ.filter fun x => R a x = H (Fin.last a) ∧ σ a x = z).card : ℝ) /
              Fintype.card (A a) - ((univ.filter fun x => R a x = H (Fin.last a)).card : ℝ) /
                Fintype.card (A a) * (1 / Fintype.card (A (a + 1)))) := by
          simp only [M, lawQ, sum_const, nsmul_eq_mul, Fin.prod_univ_castSucc, Fin.init,
            Fin.val_last, Fin.val_castSucc]
          rw [show repQ R a (H (Fin.last a)) =
            ((univ.filter fun x => R a x = H (Fin.last a)).card : ℝ) / Fintype.card (A a) from rfl]
          field_simp
        rw [heq, abs_mul, abs_of_nonneg hW]
      simp only [hM]
      rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => Ω) _ _ fun _ => rfl,
        Fintype.sum_prod_type]
      simp only [Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last, ← mul_sum]
      rw [sum_comm]
      calc ∑ h : Fin a → Ω, ∑ ω, (∏ j : Fin a, repQ R j (h j)) * _ ≤
            ∑ h : Fin a → Ω, (∏ j : Fin a, repQ R j (h j)) * e a := by
            refine sum_le_sum fun h _ => ?_
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (he a) (prod_nonneg fun j _ => repQ_nonneg R _ _)
        _ = e a := by rw [← sum_mul, sum_prod_repQ, one_mul]
    calc ∑ H, ∑ z, |lawP σ R (a + 1) H z - lawQ R (a + 1) H z|
        ≤ ∑ H, ∑ z, (|lawP σ R (a + 1) H z - M H z| + |M H z - lawQ R (a + 1) H z|) :=
          sum_le_sum fun H _ => sum_le_sum fun z _ => abs_sub_le _ _ _
      _ = ∑ H, ∑ z, |lawP σ R (a + 1) H z - M H z| +
            ∑ H, ∑ z, |M H z - lawQ R (a + 1) H z| := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun H _ => sum_add_distrib
      _ ≤ ∑ j ∈ range a, e j + e a := add_le_add (h1.trans ih) h2
      _ = ∑ j ∈ range (a + 1), e j := (sum_range_succ _ _).symm

end Cslib.HashChain
