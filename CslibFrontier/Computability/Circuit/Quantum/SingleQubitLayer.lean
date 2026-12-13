/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Parallel layers of single-qubit quantum gates

This module defines a parallel layer `Cslib.Quantum.singleLayer W : Gate N` of single-qubit
unitaries `W : Fin N → Gate 1` directly via `Circuit.matrix` on the `N`-gate circuit
`Cslib.Quantum.singleLayerCircuit W` (avoiding any manual unitarity verification), and proves its
matrix-entry tensor-product formula, wirewise multiplication/adjoint/identity laws, and placement
along an arbitrary wire embedding.

## Main definitions

* `Cslib.Quantum.singleWireEmb`: canonical `Fin 1 ↪ Fin N` embedding targeting qubit `q`.
* `Cslib.Quantum.singleLayerCircuit`: the length-`N` circuit applying `W q` on each qubit `q`.
* `Cslib.Quantum.singleLayer`: the parallel single-qubit unitary
  `⨂_q W q = (singleLayerCircuit W).matrix`.

## Main results

* `Cslib.Quantum.singleLayer_apply`:
  `(singleLayer W) y x = ∏ q, (W q) (fun _ => y q) (fun _ => x q)`.
* `Cslib.Quantum.singleLayer_map_eq`: a nodup list of single-qubit gates implements the masked
  single-qubit layer.
* `Cslib.Quantum.singleLayer_mul`, `Cslib.Quantum.singleLayer_star`,
  `Cslib.Quantum.singleLayer_one`: wirewise group and adjoint laws.
* `Cslib.Quantum.place_singleLayer`: placing `singleLayer V` on wires `w` extends `V` by `1`
  off `w`.
-/

public section

namespace Cslib.Quantum

open Matrix Finset

/-- Embedding of a single-qubit gate onto wire `q` of an `N`-qubit register. -/
def singleWireEmb {N : ℕ} (q : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩

@[simp] theorem singleWireEmb_apply {N : ℕ} (q : Fin N) (i : Fin 1) :
    singleWireEmb q i = q := by
  rfl

/-- The `N`-gate circuit applying single-qubit unitary `W q` to each wire `q : Fin N`. -/
def singleLayerCircuit {N : ℕ} (W : Fin N → Gate 1) : Circuit N :=
  (List.finRange N).map fun q => ⟨1, W q, singleWireEmb q⟩

theorem singleLayerCircuit_eq {N : ℕ} (W : Fin N → Gate 1) :
    singleLayerCircuit W = (List.finRange N).map fun q => ⟨1, W q, singleWireEmb q⟩ := by
  rfl

@[simp] theorem singleLayerCircuit_length {N : ℕ} (W : Fin N → Gate 1) :
    (singleLayerCircuit W).length = N := by
  simp [singleLayerCircuit]

/-- Parallel layer `⨂_{q : Fin N} W q` of single-qubit unitaries, defined as the circuit unitary
of `singleLayerCircuit W`. -/
noncomputable def singleLayer {N : ℕ} (W : Fin N → Gate 1) : Gate N :=
  Circuit.matrix (singleLayerCircuit W)

theorem singleLayer_eq_matrix {N : ℕ} (W : Fin N → Gate 1) :
    singleLayer W = Circuit.matrix (singleLayerCircuit W) := by
  rfl

private lemma gate1_one_apply (a b : Bool) :
    ((1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) =
      if a = b then 1 else 0 := by
  rw [OneMemClass.coe_one, Matrix.one_apply]
  exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl

private lemma singleLayer_list_apply {N : ℕ} (W : Fin N → Gate 1) :
    ∀ (l : List (Fin N)) (_hl : l.Nodup) (y x : Fin N → Bool),
      (Circuit.matrix (l.map fun q => (⟨1, W q, singleWireEmb q⟩ : PlacedGate N)) :
        Matrix _ _ ℂ) y x =
        if ∀ q, q ∉ l → y q = x q then
          ∏ q ∈ l.toFinset,
            (W q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q)
        else 0
  | [], _, y, x => by
    simp only [List.map_nil, Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply,
      List.not_mem_nil, not_false_eq_true, forall_const, List.toFinset_nil, Finset.prod_empty]
    exact if_congr funext_iff rfl rfl
  | a :: l, hl, y, x => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    simp_rw [singleLayer_list_apply W l hl.2, PlacedGate.matrix_apply]
    let z0 : Fin N → Bool := Function.update x a (y a)
    rw [Finset.sum_eq_single z0]
    · have hz0_off : ∀ j, (¬∃ i : Fin 1, singleWireEmb a i = j) → z0 j = x j := fun j hj =>
        Function.update_of_ne (fun h => hj ⟨0, by rw [singleWireEmb_apply, h.symm]⟩) (y a) x
      rw [ite_eq_left hz0_off]
      have hiff : (∀ q, q ∉ l → y q = z0 q) ↔ ∀ q, q ∉ a :: l → y q = x q := by
        refine ⟨fun h q hq => ?_, fun h q hq => ?_⟩
        · rw [List.mem_cons, not_or] at hq
          simpa [z0, Function.update_of_ne hq.1] using h q hq.2
        · by_cases hqa : q = a
          · subst hqa; simp [z0]
          · simpa [z0, Function.update_of_ne hqa] using h q (by simp [hqa, hq])
      rw [if_congr hiff rfl rfl]
      split_ifs
      · rw [List.toFinset_cons, Finset.prod_insert (by simpa using hl.1), mul_comm]
        refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun q hq => ?_)
        · have h1 : z0 ∘ singleWireEmb a = fun _ => y a := funext fun _ => by simp [z0]
          rw [h1]; rfl
        · have hqa : q ≠ a := fun h => hl.1 (h ▸ List.mem_toFinset.mp hq)
          simp [z0, Function.update_of_ne hqa]
      · simp
    · intro z _ hz
      split_ifs with h1 h2
      · exfalso; apply hz; funext q
        by_cases hqa : q = a
        · subst hqa; simpa [z0] using (h1 q hl.1).symm
        · simpa [z0, Function.update_of_ne hqa] using
            h2 q (by rintro ⟨i, hi⟩; exact hqa hi.symm)
      all_goals simp
    · intro h; exact absurd (mem_univ _) h

/-- Matrix entries of `singleLayer W`: the tensor product over all `N` wires. -/
@[simp] theorem singleLayer_apply {N : ℕ} (W : Fin N → Gate 1) (y x : Fin N → Bool) :
    (singleLayer W : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      ∏ q : Fin N,
        (W q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q) := by
  have h := singleLayer_list_apply W (List.finRange N) (List.nodup_finRange N) y x
  rw [singleLayer, singleLayerCircuit, h,
    ite_eq_left (fun q hq => absurd (List.mem_finRange q) hq), List.toFinset_finRange]

/-- A duplicate-free list of single-qubit gates implements the masked `singleLayer`. -/
theorem singleLayer_map_eq {N : ℕ} (W : Fin N → Gate 1) (l : List (Fin N)) (hl : l.Nodup) :
    Circuit.matrix (l.map fun q => (⟨1, W q, singleWireEmb q⟩ : PlacedGate N)) =
      singleLayer (fun q => if q ∈ l then W q else 1) := by
  apply Subtype.ext
  ext y x
  rw [singleLayer_list_apply W l hl, singleLayer_apply]
  by_cases hall : ∀ q, q ∉ l → y q = x q
  · rw [ite_eq_left hall, ← Finset.prod_mul_prod_compl l.toFinset]
    have hon : (∏ q ∈ l.toFinset,
        ((if q ∈ l then W q else 1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => y q) (fun _ => x q)) =
        ∏ q ∈ l.toFinset,
          (W q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q) :=
      Finset.prod_congr rfl fun q hq => by rw [ite_eq_left (List.mem_toFinset.mp hq)]
    have hoff : (∏ q ∈ l.toFinsetᶜ,
        ((if q ∈ l then W q else 1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => y q) (fun _ => x q)) = 1 :=
      Finset.prod_eq_one fun q hq => by
        have hql : q ∉ l := by simpa using hq
        rw [ite_eq_right hql, gate1_one_apply, ite_eq_left (hall q hql)]
    rw [hon, hoff, mul_one]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨q, hql, hne⟩ := hall
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ q)
      (by rw [ite_eq_right hql, gate1_one_apply, ite_eq_right hne])

/-- Composing two parallel single-qubit layers multiplies their gates wirewise. -/
theorem singleLayer_mul {N : ℕ} (W V : Fin N → Gate 1) :
    singleLayer W * singleLayer V = singleLayer (fun q => W q * V q) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, singleLayer_apply]
  simp_rw [singleLayer_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun q b =>
    (W q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => b) *
      (V q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b) (fun _ => x q))]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  symm
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun z => by
    have hz : (fun _ : Fin 1 => z 0) = z := funext fun j => by rw [Fin.eq_zero j]
    simp only [Equiv.funUnique_apply, Fin.default_eq_zero, hz]

/-- Adjoint of a parallel single-qubit layer takes the adjoint wirewise. -/
theorem singleLayer_star {N : ℕ} (W : Fin N → Gate 1) :
    star (singleLayer W) = singleLayer (fun q => star (W q)) := by
  apply Subtype.ext
  ext y x
  change star ((singleLayer W : Matrix _ _ ℂ) x y) =
    (singleLayer (fun q => star (W q)) : Matrix _ _ ℂ) y x
  rw [singleLayer_apply, singleLayer_apply, star_prod]
  exact Finset.prod_congr rfl fun _ _ => rfl

/-- The all-identity single-qubit layer equals the identity unitary. -/
theorem singleLayer_one {N : ℕ} :
    singleLayer (fun _ : Fin N => (1 : Gate 1)) = 1 := by
  apply Subtype.ext
  ext y x
  change (singleLayer (fun _ : Fin N => (1 : Gate 1)) :
      Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
    (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x
  rw [singleLayer_apply, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx; simp [gate1_one_apply]
  · rw [ite_eq_right hyx]
    obtain ⟨q, hq⟩ : ∃ q, y q ≠ x q := by by_contra h; push Not at h; exact hyx (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [gate1_one_apply, ite_eq_right hq])

/-- Placing a `d`-qubit single-qubit layer on wires `w : Fin d ↪ Fin k` produces the `k`-qubit
single-qubit layer extended by the identity gate off `w`. -/
theorem place_singleLayer {k d : ℕ} (w : Fin d ↪ Fin k) (V : Fin d → Gate 1) :
    place w (singleLayer V) = singleLayer (Function.extend w V (fun _ => 1)) := by
  apply Subtype.ext
  ext y x
  rw [place_apply, singleLayer_apply, singleLayer_apply]
  by_cases hagree : ∀ q, (¬∃ i, w i = q) → y q = x q
  · rw [ite_eq_left hagree, ← Finset.prod_mul_prod_compl (Finset.univ.image w)]
    have hon :
        (∏ q ∈ Finset.univ.image w,
          ((Function.extend w V (fun _ => 1) q : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y q) (fun _ => x q)) =
        ∏ i : Fin d,
          (V i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => (y ∘ w) i) (fun _ => (x ∘ w) i) := by
      rw [Finset.prod_image (fun i _ j _ h => w.injective h)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [w.injective.extend_apply]; rfl
    have hoff :
        (∏ q ∈ (Finset.univ.image w)ᶜ,
          ((Function.extend w V (fun _ => 1) q : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y q) (fun _ => x q)) = 1 := by
      refine Finset.prod_eq_one fun q hq => ?_
      have hq' : ¬∃ i, w i = q := by simpa using hq
      rw [Function.extend_apply' _ _ _ hq', gate1_one_apply, ite_eq_left (hagree q hq')]
    rw [hon, hoff, mul_one]
  · rw [ite_eq_right hagree]
    push Not at hagree
    obtain ⟨q, hq, hne⟩ := hagree
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ q)
      (by rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hq i hi), gate1_one_apply,
        ite_eq_right hne])

end Cslib.Quantum
