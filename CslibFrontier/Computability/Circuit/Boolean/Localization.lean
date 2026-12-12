/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Nondeterminism
public import CslibFrontier.Probability.KLocality
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformImage

/-!
# Pairwise localization of Boolean verifiers

A gate equation can involve three different wires. For AND there is nevertheless a
nonnegative quadratic penalty that vanishes exactly on valid rows. Matching pair
marginals keeps its expectation zero. Complementing all three bits gives the OR case.
Together with trace uniqueness this confines every competing distribution to the set
of accepting traces. The uniform law there maximizes entropy.

## Main results

* `isKLocal_acceptingTrace` proves locality of order two, even with fan-out or repeated wires.
* `localizationComplexity_uniformOfFinset_le` charges one hidden bit per gate.
* `localizationComplexity_le_complexity` compares the two minima.
* `localizationComplexity_witnessLaw_le` additionally charges the guessed bits.
* `witnessLaw_apply` counts witnesses. `mem_support_witnessLaw_iff` recovers existential
  acceptance. For example, the verifier `x || r` accepts both inputs, with masses 1/3 and 2/3.

## References

* [Schlesinger and Grochow][SchlesingerGrochow2026], quadratic gate penalties and
  projection of accepting computations. We implement the argument for the De Morgan basis.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Cslib.Probability.PMF
open scoped ENNReal

private noncomputable def hit (b x y : Bool) : ℝ := if x = b ∧ y = b then 1 else 0

private noncomputable def penalty (b x y z : Bool) : ℝ :=
  hit b x y - hit b x z * 2 - hit b y z * 2 + hit b z z * 3

private theorem penalty_spec (b x y z : Bool) :
    0 ≤ penalty b x y z ∧ (penalty b x y z = 0 ↔ (z = b ↔ x = b ∧ y = b)) := by
  cases b <;> cases x <;> cases y <;> cases z <;> norm_num [penalty, hit]

private theorem pair_bound {ι : Type*} (i j : ι) :
    ({i, j} : Set ι).encard ≤ ↑(2 : ℕ) := by
  simpa only [Set.encard_singleton, one_add_one_eq_two, Nat.cast_ofNat] using
    Set.encard_insert_le ({j} : Set ι) i

section Gate

variable {ι : Type*} [Finite ι] {p q : PMF (ι → Bool)} {y : ι → Bool}

private theorem transfer_binary (h : SameMarginals 2 p q) (hy : y ∈ q.support)
    (b : Bool) (i j o : ι) (hp : ∀ x ∈ p.support, x o = b ↔ x i = b ∧ x j = b) :
    y o = b ↔ y i = b ∧ y j = b := by
  classical
  let := Fintype.ofFinite ι
  have hpairs (a d : ι) :
      ∑ x, (p x).toReal * hit b (x a) (x d) = ∑ x, (q x).toReal * hit b (x a) (x d) :=
    h.sum_eq (pair_bound a d) (f := fun x => hit b (x a) (x d))
      fun _ _ he => congrArg₂ (hit b) (he a (by simp)) (he d (by simp))
  have hz : ∑ x, (q x).toReal * penalty b (x i) (x j) (x o) = 0 := by
    calc
      _ = ∑ x, (p x).toReal * penalty b (x i) (x j) (x o) := by
        simp only [penalty, mul_sub, mul_add, ← mul_assoc, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.sum_mul, hpairs]
      _ = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x ∈ p.support
        · rw [(penalty_spec ..).2.mpr (hp x hx), mul_zero]
        · rw [(p.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero, zero_mul]
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
    mul_nonneg ENNReal.toReal_nonneg (penalty_spec b (x i) (x j) (x o)).1)).mp hz y
      (Finset.mem_univ y)
  exact (penalty_spec ..).2.mp
    ((mul_eq_zero.mp ht).resolve_left (ENNReal.toReal_pos hy (q.apply_ne_top y)).ne')

private theorem transfer_gate (h : SameMarginals 2 p q) (hy : y ∈ q.support)
    (op : Op) (u : Fin (signature.Arity op) → ι) (o : ι)
    (hp : ∀ x ∈ p.support, x o = interpretation op (x ∘ u)) :
    y o = interpretation op (y ∘ u) := by
  cases op with
  | const b =>
    obtain ⟨x, hx, he⟩ := h.exists_eqOn (pair_bound o o) hy
    exact (he (show o ∈ ({o, o} : Set ι) by simp)).symm.trans (hp x hx)
  | not =>
    obtain ⟨x, hx, he⟩ := h.exists_eqOn (pair_bound o (u 0)) hy
    change y o = !y (u 0)
    rw [← he (show o ∈ ({o, u 0} : Set ι) by simp),
      ← he (show u 0 ∈ ({o, u 0} : Set ι) by simp)]
    exact hp x hx
  | and =>
    apply Bool.eq_iff_iff.mpr
    simpa [interpretation] using transfer_binary h hy true (u 0) (u 1) o
      (fun x hx => by
        rw [hp x hx]
        simp [interpretation])
  | or =>
    have hs : y o = false ↔ (y (u 0) || y (u 1)) = false := by
      simpa using transfer_binary h hy false (u 0) (u 1) o
        (fun x hx => by
          rw [hp x hx]
          simp [interpretation])
    change y o = (y (u 0) || y (u 1))
    exact Bool.eq_iff_iff.mpr (by simpa only [Bool.eq_false_iff, not_iff_not] using hs)

end Gate

variable {n w : ℕ}

/-- The law of all wires of a uniformly sampled accepting computation is pairwise local. -/
theorem isKLocal_acceptingTrace (c : Circuit signature n 1) (A : Finset (Fin n → Bool))
    (hA : A.Nonempty) (hc : ∀ x, x ∈ A ↔ c.eval interpretation x 0 = true) :
    IsKLocal 2 ((uniformOfFinset A hA).map (c.program.trace interpretation)) := by
  intro q h
  have hinj : Set.InjOn (c.program.trace interpretation) (A : Set (Fin n → Bool)) :=
    fun _ _ _ _ he => funext fun i => congrFun he (.input i)
  rw [map_uniformOfFinset_of_injOn A hA hinj, entropy_uniformOfFinset]
  refine entropy_le_logb_card_of_support_subset q fun y hy => ?_
  have ht : y = c.program.trace interpretation (y ∘ Wire.input) := by
    refine Program.eq_trace_of_forall_gate (fun _ => rfl) fun k =>
      transfer_gate h hy (c.program.lines k).op (c.program.lines k).wires (.gate k) ?_
    intro z hz
    rw [PMF.support_map] at hz
    obtain ⟨x, _, rfl⟩ := hz
    exact c.program.trace_gate interpretation x k
  obtain ⟨z, hz, he⟩ := h.exists_eqOn (pair_bound (c.outputs 0) (c.outputs 0)) hy
  rw [PMF.support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hout : y (c.outputs 0) = true :=
    (he (show c.outputs 0 ∈ ({c.outputs 0, c.outputs 0} : Set _) by simp)).symm.trans
      ((hc x).mp ((mem_support_uniformOfFinset_iff hA x).mp hx))
  refine Finset.mem_image.mpr ⟨y ∘ Wire.input, (hc _).mpr ?_, ht.symm⟩
  exact (congrFun ht (c.outputs 0)).symm.trans hout

/-- Uniform sampling from a nonempty accepting set costs at most one hidden bit per gate. -/
theorem localizationComplexity_uniformOfFinset_le (c : Circuit signature n 1)
    (A : Finset (Fin n → Bool)) (hA : A.Nonempty)
    (hc : ∀ x, x ∈ A ↔ c.eval interpretation x 0 = true) :
    localizationComplexity 2 (uniformOfFinset A hA) ≤ (c.size : ℕ∞) := by
  have h := ((isKLocal_acceptingTrace c A hA hc).reindex
    (Wire.equiv n c.size).symm).localizationComplexity_map_inl_le
  rw [PMF.map_comp, PMF.map_comp, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  change localizationComplexity 2 ((uniformOfFinset A hA).map id) ≤ _ at h
  rwa [PMF.map_id] at h

/-- A lower bound on the pairwise localization cost of the uniform accepting law is a
lower bound on the De Morgan complexity of its membership function. -/
theorem localizationComplexity_le_complexity (A : Finset (BitString n)) (hA : A.Nonempty)
    (f : BooleanFunction n) (hf : ∀ x, x ∈ A ↔ f x = true) :
    localizationComplexity 2 (uniformOfFinset A hA) ≤ ↑(complexity interpretation (single f)) := by
  obtain ⟨c, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  rw [← hs]
  refine localizationComplexity_uniformOfFinset_le c A hA fun x => ?_
  rw [Circuit.computes_single_iff.mp hc x]
  exact hf x

/-- Draw a uniform accepting input-witness pair and forget the witness. -/
noncomputable def witnessLaw (A : Finset (BitString (n + w))) (hA : A.Nonempty) :
    PMF (BitString n) :=
  (uniformOfFinset A hA).map fun z => z ∘ Fin.castAdd w

private def witnessFiberEquiv (A : Finset (BitString (n + w))) (x : BitString n) :
    {a : A // a.val ∘ Fin.castAdd w = x} ≃ {r : BitString w // Fin.append x r ∈ A} where
  toFun a := ⟨a.val.val ∘ Fin.natAdd n, by
    rcases a with ⟨z, hz⟩
    change Fin.append x (z.val ∘ Fin.natAdd n) ∈ A
    rw [← hz]
    simpa only [Function.comp_def, Fin.append_castAdd_natAdd] using z.property⟩
  invFun r := ⟨⟨Fin.append x r.val, r.property⟩, funext (Fin.append_left _ _)⟩
  left_inv a := by
    rcases a with ⟨z, hz⟩
    apply Subtype.ext
    apply Subtype.ext
    change Fin.append x (z.val ∘ Fin.natAdd n) = z.val
    rw [← hz]
    exact Fin.append_castAdd_natAdd
  right_inv r := Subtype.ext (funext (Fin.append_right _ _))

/-- Each accepting witness contributes exactly one equal share of the total mass. -/
theorem witnessLaw_apply (A : Finset (BitString (n + w))) (hA : A.Nonempty)
    (x : BitString n) :
    witnessLaw (n := n) (w := w) A hA x =
      (Nat.card {r : BitString w // Fin.append x r ∈ A} : ℝ≥0∞) / A.card := by
  let : Nonempty A := Finset.nonempty_coe_sort.mpr hA
  rw [witnessLaw, ← uniformOfFintype_finset_map_val A, PMF.map_comp,
    uniformOfFintype_map_apply, Fintype.card_coe]
  exact congrArg (fun t : ℕ => (t : ℝ≥0∞) / A.card) (Nat.card_congr (witnessFiberEquiv A x))

/-- The support of the counting law implements the Boolean existential quantifier. -/
theorem mem_support_witnessLaw_iff (A : Finset (BitString (n + w))) (hA : A.Nonempty)
    (f : BooleanFunction (n + w)) (hf : ∀ z, z ∈ A ↔ f z = true) (x : BitString n) :
    x ∈ (witnessLaw (n := n) (w := w) A hA).support ↔
      existsGuess (p := w) f x = true := by
  rw [witnessLaw, PMF.mem_support_map_iff, existsGuess, decide_eq_true_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ Fin.natAdd n, (hf _).mp ?_⟩
    simpa only [Function.comp_def, Fin.append_castAdd_natAdd] using
      (mem_support_uniformOfFinset_iff hA z).mp hz
  · rintro ⟨r, hr⟩
    exact ⟨Fin.append x r, (mem_support_uniformOfFinset_iff hA _).mpr ((hf _).mpr hr),
      funext (Fin.append_left _ _)⟩

/-- Guessing costs at most one hidden bit per guess in addition to the verifier gates.
The target is the witness-counting distribution, even for an ambiguous verifier. -/
theorem localizationComplexity_witnessLaw_le (c : Circuit signature (n + w) 1)
    (A : Finset (BitString (n + w))) (hA : A.Nonempty)
    (hc : ∀ z, z ∈ A ↔ c.eval interpretation z 0 = true) :
    localizationComplexity 2 (witnessLaw (n := n) (w := w) A hA) ≤ ↑(w + c.size) := by
  let e := (Equiv.sumAssoc (Fin n) (Fin w) (Fin c.size)).symm.trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans (Wire.equiv (n + w) c.size).symm)
  have h := ((isKLocal_acceptingTrace c A hA hc).reindex e).localizationComplexity_map_inl_le
  rw [PMF.map_comp, PMF.map_comp, Nat.card_sum] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h

end Cslib.Circuits.Boolean
