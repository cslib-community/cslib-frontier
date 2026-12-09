/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-rate local depolarizing noise for layered quantum circuits

This module formalizes an i.i.d. single-qubit depolarizing (stochastic Pauli) noise model for
layered quantum circuits, acting on **every** qubit at every step—state preparation (`t = 0`),
after each of the `D` circuit layers (`t = 1, …, D`), and immediately before computational-basis
readout (`t = D + 1`)—with zero noiseless wires.

## Main definitions

* `Cslib.Quantum.PauliError`, `Cslib.Quantum.pauliErrorGate`, `Cslib.Quantum.depolWeight`:
  single-qubit Pauli errors `X^{e.x} Z^{e.z}` and their depolarizing probability weights
  `(1 - λ)` on identity and `λ / 3` on each of `{X, Z, XZ}`.
* `Cslib.Quantum.FaultTrajectory`, `Cslib.Quantum.pauliLayer`,
  `Cslib.Quantum.faultTrajectoryProb`, `Cslib.Quantum.noisyCircuit`,
  `Cslib.Quantum.noisyEval`, `Cslib.Quantum.noisyMeasureProb`:
  all-layer, all-qubit i.i.d. stochastic Pauli trajectories, noisy circuit execution, and noisy
  measurement probabilities.
* `Cslib.Quantum.depolLayerDensity`, `Cslib.Quantum.noisyCircuitDensity`:
  CPTP density-matrix depolarizing channels and full noisy circuit density-matrix evolution.
* `Cslib.Quantum.pairEmb`, `Cslib.Quantum.pairDataWireEmb`,
  `Cslib.Quantum.pairDisjointLayeredCircuit`, `Cslib.Quantum.pairCoordFaulty`:
  pair-disjoint depth-2 circuit layout on `M + M` qubits and per-pair fault indicators.
* `Cslib.Quantum.bernoulliProb`:
  i.i.d. product Bernoulli probability weights on `Fin M → Bool`.

## Main results

* `Cslib.Quantum.depolWeight_nonneg`, `Cslib.Quantum.sum_depolWeight`,
  `Cslib.Quantum.faultTrajectoryProb_nonneg`, `Cslib.Quantum.sum_faultTrajectoryProb`,
  `Cslib.Quantum.pauliLayer_matrix_apply`, `Cslib.Quantum.noisyMeasureProb_ge_of_good`,
  `Cslib.Quantum.noisyMeasureProb_zero`:
  basic normalization, exact Pauli-layer matrix entries, and zero-noise recovery.
* `Cslib.Quantum.isDensityMatrix_depolLayerDensity`,
  `Cslib.Quantum.isDensityMatrix_noisyCircuitDensity`,
  `Cslib.Quantum.noisyMeasureProb_eq_density_trace`:
  exact equivalence between stochastic Pauli trajectory unraveling and CPTP density-matrix
  depolarizing channel evolution.
* `Cslib.Quantum.pairFactor_noisyEval_support_agreeOff`,
  `Cslib.Quantum.pairDisjoint_noisyEval_support_agreeOff`:
  pair-disjoint fault-isolation theorem showing that every outcome in the support of a noisy
  execution agrees with some ideal-support outcome on all fault-free qubit pairs.
* `Cslib.Quantum.bernoulliProb_nonneg`, `Cslib.Quantum.sum_bernoulliProb_eq_one`,
  `Cslib.Quantum.sum_faultTrajectoryProb_pairCoordFaulty`,
  `Cslib.Quantum.bernoulliProb_split`:
  exact i.i.d. Bernoulli pushforward of per-pair fault indicators with rate
  `1 - (1 - λ) ^ (2 * (D + 2))` and block product factorization.
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped ComplexOrder

/-! ### Section 1: Single-qubit Pauli errors and depolarizing weights -/

/-- A single-qubit Pauli error `X^{e.x} Z^{e.z}`: `⟨false, false⟩ = I`, `⟨true, false⟩ = X`,
`⟨false, true⟩ = Z`, and `⟨true, true⟩ = XZ = -i Y`. -/
@[ext]
structure PauliError where
  /-- Whether an `X` bit-flip component is present. -/
  x : Bool
  /-- Whether a `Z` phase-flip component is present. -/
  z : Bool

instance : DecidableEq PauliError := fun a b =>
  decidable_of_iff (a.x = b.x ∧ a.z = b.z)
    ⟨fun ⟨hx, hz⟩ => PauliError.ext hx hz, fun h => h ▸ ⟨rfl, rfl⟩⟩

instance : Fintype PauliError :=
  Fintype.ofEquiv (Bool × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun e => (e.x, e.z)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The single-qubit unitary gate `X^{e.x} Z^{e.z}` corresponding to a Pauli error `e`. -/
@[expose] noncomputable def pauliErrorGate (e : PauliError) : Gate 1 :=
  (if e.x then Gate.not else 1) * (if e.z then Gate.pauliZ else 1)

@[simp] theorem pauliErrorGate_id : pauliErrorGate ⟨false, false⟩ = 1 := by
  simp only [pauliErrorGate, Bool.false_eq_true, ↓reduceIte, mul_one]

private theorem gate_not_apply (y x : Fin 1 → Bool) :
    (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = !x 0 then 1 else 0 := by
  unfold Gate.not Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  have hiff : y = (fun _ : Fin 1 => !x 0) ↔ y 0 = !x 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i]; exact h⟩
  exact if_congr hiff rfl rfl

@[simp] theorem pauliErrorGate_apply (e : PauliError) (y x : Fin 1 → Bool) :
    (pauliErrorGate e : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = (x 0 ^^ e.x) then (if e.z && x 0 then (-1 : ℂ) else 1) else 0 := by
  rcases e with ⟨bx, bz⟩
  simp only [pauliErrorGate, Submonoid.coe_mul, Matrix.mul_apply]
  have hZ : ∀ w : Fin 1 → Bool,
      ((if bz then Gate.pauliZ else 1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) w x =
        if w = x then (if bz && x 0 then (-1 : ℂ) else 1) else 0 := by
    intro w
    cases bz
    · simp only [Bool.false_eq_true, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply,
        Bool.false_and]
    · simp only [↓reduceIte, Gate.pauliZ_apply, Bool.true_and]
      have hiff : w = x ↔ w 0 = x 0 :=
        ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i]; exact h⟩
      by_cases hw : w 0 = x 0
      · rw [ite_eq_left hw, ite_eq_left (hiff.mpr hw), hw]
      · rw [ite_eq_right hw, ite_eq_right (fun h => hw (hiff.mp h))]
  simp_rw [hZ]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    cases bx
    · simp only [Bool.false_eq_true, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply,
        Bool.xor_false]
      have hiff : y = x ↔ y 0 = x 0 :=
        ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i]; exact h⟩
      rw [if_congr hiff rfl rfl]
      split_ifs <;> simp only [one_mul, zero_mul]
    · simp only [↓reduceIte, gate_not_apply, Bool.xor_true]
      split_ifs <;> simp only [one_mul, zero_mul]
  · intro w _ hwx
    simp only [ite_eq_right hwx, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- Single-qubit depolarizing probability weight: `1 - lam` for the identity error
`⟨false, false⟩`, and `lam / 3` for each of the three non-identity Pauli errors `X, Z, XZ`. -/
@[expose] noncomputable def depolWeight (lam : ℝ) (e : PauliError) : ℝ :=
  if e = ⟨false, false⟩ then 1 - lam else lam / 3

theorem depolWeight_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (e : PauliError) :
    0 ≤ depolWeight lam e := by
  unfold depolWeight
  split_ifs <;> linarith

theorem sum_depolWeight {lam : ℝ} : ∑ e : PauliError, depolWeight lam e = 1 := by
  let eqv : Bool × Bool ≃ PauliError :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun e => (e.x, e.z)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv eqv _ _ fun _ => rfl, Fintype.sum_prod_type]
  simp only [eqv, Equiv.coe_fn_mk, Fintype.sum_bool, depolWeight, PauliError.mk.injEq,
    Bool.true_eq_false, and_false, false_and, and_self, ↓reduceIte]
  ring

/-! ### Section 2: Indexed disjoint-wire tensor products and Pauli noise layers -/

/-- Indexed generalization of `Circuit.matrix_flatMap_mapWires`: placing arbitrary circuits `C a`
on pairwise disjoint embeddings `e a` yields the tensor-product matrix entry. -/
private theorem Circuit.matrix_flatMap_mapWires_indexed {α : Type*} {m N : ℕ}
    (L : List α) (e : α → (Fin m ↪ Fin N)) (C : α → Circuit m)
    (hL : L.Pairwise fun a b => ∀ i j, e a i ≠ e b j) (y x : Fin N → Bool) :
    (Circuit.matrix (L.flatMap fun a => Circuit.mapWires (e a) (C a)) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if ∀ q, (∀ a ∈ L, ∀ i, e a i ≠ q) → y q = x q then
        (L.map fun a => (Circuit.matrix (C a) : Matrix _ _ ℂ) (y ∘ e a) (x ∘ e a)).prod
      else 0 := by
  induction L generalizing y x with
  | nil =>
    simp only [List.flatMap_nil, Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_implies, List.map_nil, List.prod_nil,
      funext_iff]
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.pairwise_cons.mp hL
    rw [List.flatMap_cons, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    simp only [ih hL, Circuit.matrix_mapWires, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
    let z₀ (q : Fin N) : Bool := if ∃ i, e a i = q then y q else x q
    have hdisj (b : α) (hb : b ∈ L) (i j : Fin m) : e b i ≠ e a j :=
      fun h => ha b hb j i h.symm
    rw [Finset.sum_eq_single z₀]
    · have hz₀a : z₀ ∘ e a = y ∘ e a := funext fun i => ite_eq_left ⟨i, rfl⟩
      have hz₀x : AgreeOff (e a) z₀ x := fun q hq =>
        ite_eq_right (fun ⟨i, hi⟩ => hq i hi)
      have hcond : (∀ q, (∀ b ∈ L, ∀ i, e b i ≠ q) → y q = z₀ q) ↔
          ∀ q, (∀ b ∈ a :: L, ∀ i, e b i ≠ q) → y q = x q :=
        ⟨fun h q hq => (h q fun b hb => hq b (List.mem_cons_of_mem _ hb)).trans
            (ite_eq_right fun ⟨i, hi⟩ => hq a List.mem_cons_self i hi),
          fun h q hq => by
            by_cases hq' : ∃ i, e a i = q
            · exact (ite_eq_left hq').symm
            · exact (h q (List.forall_mem_cons.mpr ⟨forall_not_of_not_exists hq', hq⟩)).trans
                (ite_eq_right hq').symm⟩
      simp only [hz₀x, true_and, hcond, hz₀a, List.map_cons, List.prod_cons]
      split_ifs
      · have hz₀L (b : α) (hb : b ∈ L) : z₀ ∘ e b = x ∘ e b :=
          funext fun i => ite_eq_right fun ⟨j, hj⟩ => hdisj b hb i j hj.symm
        rw [List.map_congr_left fun b hb => by rw [hz₀L b hb], mul_comm]
      · rfl
    · intro z _ hz
      refine ite_eq_right fun ⟨h₁, h₂⟩ => hz <| funext fun q => ?_
      dsimp only [z₀]
      split_ifs with hq
      · obtain ⟨i, rfl⟩ := hq
        exact (h₂ _ fun b hb j => hdisj b hb j i).symm
      · exact h₁ q (forall_not_of_not_exists hq)
    · exact fun h => absurd (Finset.mem_univ z₀) h

/-- Sequential composition of two indexed circuits on the same pairwise disjoint embeddings
merges wire-by-wire. -/
private theorem Circuit.matrix_flatMap_mapWires_append {α : Type*} {m N : ℕ}
    (L : List α) (e : α → (Fin m ↪ Fin N)) (C₁ C₂ : α → Circuit m)
    (hL : L.Pairwise fun a b => ∀ i j, e a i ≠ e b j) :
    Circuit.matrix (L.flatMap fun a => Circuit.mapWires (e a) (C₂ a)) *
      Circuit.matrix (L.flatMap fun a => Circuit.mapWires (e a) (C₁ a)) =
      Circuit.matrix (L.flatMap fun a => Circuit.mapWires (e a) (C₁ a ++ C₂ a)) := by
  induction L with
  | nil => simp only [List.flatMap_nil, Circuit.matrix_nil, mul_one]
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.pairwise_cons.mp hL
    have hmap_append : Circuit.mapWires (e a) (C₁ a ++ C₂ a) =
        Circuit.mapWires (e a) (C₁ a) ++ Circuit.mapWires (e a) (C₂ a) :=
      List.map_append
    have hcomm :
        Circuit.matrix (Circuit.mapWires (e a) (C₂ a)) *
          Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₁ b)) =
          Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₁ b)) *
            Circuit.matrix (Circuit.mapWires (e a) (C₂ a)) := by
      let e' : Option α → Fin m ↪ Fin N
        | none => e a
        | some b => e b
      let C' : Option α → Circuit m
        | none => C₂ a
        | some b => C₁ b
      have hL₁ : (L.map some ++ [none]).Pairwise fun x y => ∀ i j, e' x i ≠ e' y j :=
        List.pairwise_append.mpr ⟨List.pairwise_map.mpr hL, List.pairwise_singleton _ _, by
          simp only [List.mem_map, List.mem_singleton, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂, forall_eq]
          exact fun b hb i j h => ha b hb j i h.symm⟩
      have hL₂ : (none :: L.map some).Pairwise fun x y => ∀ i j, e' x i ≠ e' y j :=
        List.pairwise_cons.mpr ⟨by
          simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          exact ha, List.pairwise_map.mpr hL⟩
      have hlhs :
          Circuit.matrix (Circuit.mapWires (e a) (C₂ a)) *
            Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₁ b)) =
          Circuit.matrix ((L.map some ++ [none]).flatMap fun o =>
            Circuit.mapWires (e' o) (C' o)) := by
        simp only [List.flatMap_append, List.flatMap_map, List.flatMap_singleton,
          Circuit.matrix_append, e', C']
      have hrhs :
          Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₁ b)) *
            Circuit.matrix (Circuit.mapWires (e a) (C₂ a)) =
          Circuit.matrix ((none :: L.map some).flatMap fun o =>
            Circuit.mapWires (e' o) (C' o)) := by
        simp only [List.flatMap_cons, List.flatMap_map, Circuit.matrix_append, e', C']
      rw [hlhs, hrhs]
      apply Subtype.ext
      ext y x
      rw [Circuit.matrix_flatMap_mapWires_indexed _ e' C' hL₁,
        Circuit.matrix_flatMap_mapWires_indexed _ e' C' hL₂]
      refine if_congr ?_ ?_ rfl
      · refine forall_congr' fun q => imp_congr_left ?_
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, false_or, or_comm]
      · simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
          List.prod_cons, List.prod_nil, mul_comm, one_mul]
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, hmap_append,
      Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_append]
    calc (Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₂ b)) *
            Circuit.matrix (Circuit.mapWires (e a) (C₂ a))) *
          (Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₁ b)) *
            Circuit.matrix (Circuit.mapWires (e a) (C₁ a)))
        = Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₂ b)) *
          (Circuit.matrix (Circuit.mapWires (e a) (C₂ a)) *
            Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₁ b))) *
          Circuit.matrix (Circuit.mapWires (e a) (C₁ a)) := by simp only [mul_assoc]
      _ = Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₂ b)) *
          (Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₁ b)) *
            Circuit.matrix (Circuit.mapWires (e a) (C₂ a))) *
          Circuit.matrix (Circuit.mapWires (e a) (C₁ a)) := by rw [hcomm]
      _ = (Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₂ b)) *
            Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₁ b))) *
          (Circuit.matrix (Circuit.mapWires (e a) (C₂ a)) *
            Circuit.matrix (Circuit.mapWires (e a) (C₁ a))) := by simp only [mul_assoc]
      _ = Circuit.matrix (L.flatMap fun b => Circuit.mapWires (e b) (C₁ b ++ C₂ b)) *
          (Circuit.matrix (Circuit.mapWires (e a) (C₂ a)) *
            Circuit.matrix (Circuit.mapWires (e a) (C₁ a))) := by rw [ih hL]

/-- Congruence for indexed disjoint-wire circuits: equal local unitaries yield equal global
unitaries. -/
private theorem Circuit.matrix_flatMap_mapWires_congr {α : Type*} {m N : ℕ}
    (L : List α) (e : α → (Fin m ↪ Fin N)) (C₁ C₂ : α → Circuit m)
    (hL : L.Pairwise fun a b => ∀ i j, e a i ≠ e b j)
    (hC : ∀ a ∈ L, Circuit.matrix (C₁ a) = Circuit.matrix (C₂ a)) :
    Circuit.matrix (L.flatMap fun a => Circuit.mapWires (e a) (C₁ a)) =
      Circuit.matrix (L.flatMap fun a => Circuit.mapWires (e a) (C₂ a)) := by
  apply Subtype.ext
  ext y x
  rw [Circuit.matrix_flatMap_mapWires_indexed L e C₁ hL,
    Circuit.matrix_flatMap_mapWires_indexed L e C₂ hL]
  refine if_congr Iff.rfl ?_ rfl
  congr 1
  exact List.map_congr_left fun a ha => by rw [hC a ha]

/-- All-layer, all-qubit i.i.d. Pauli fault trajectory for a depth-`D` circuit on `n` qubits:
`t = 0` is state-preparation / input-wire noise, `t = 1, …, D` is post-layer noise after each of
the `D` gate layers, and `t = D + 1` is measurement readout noise. -/
abbrev FaultTrajectory (D n : ℕ) := Fin (D + 2) → Fin n → PauliError

/-- A full-register Pauli noise layer placing `pauliErrorGate (p q)` on every qubit `q : Fin n`. -/
@[expose] noncomputable def pauliLayer {n : ℕ} (p : Fin n → PauliError) : Circuit n :=
  (List.finRange n).map fun q => PlacedGate.mk 1 (pauliErrorGate (p q)) (wire1 q)

theorem pauliLayer_matrix_apply {n : ℕ} (p : Fin n → PauliError) (y x : Fin n → Bool) :
    (Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = (fun q => x q ^^ (p q).x) then
        ∏ q : Fin n, (if (p q).z && x q then (-1 : ℂ) else 1)
      else 0 := by
  let C : Fin n → Circuit 1 := fun q =>
    [PlacedGate.mk 1 (pauliErrorGate (p q)) (Function.Embedding.refl _)]
  have hcirc :
      pauliLayer p = (List.finRange n).flatMap fun q => Circuit.mapWires (wire1 q) (C q) := by
    simp only [pauliLayer, C, Circuit.mapWires_cons, Circuit.mapWires_nil, PlacedGate.mapWires,
      Function.Embedding.refl_trans]
    exact List.map_eq_flatMap
  have hpair : (List.finRange n).Pairwise fun a b => ∀ i j, wire1 a i ≠ wire1 b j :=
    (List.nodup_finRange n).imp fun hne _ _ h => hne h
  rw [hcirc, Circuit.matrix_flatMap_mapWires_indexed _ wire1 C hpair]
  have htriv : ∀ q : Fin n, (∀ a ∈ List.finRange n, ∀ i, wire1 a i ≠ q) → y q = x q :=
    fun q hq => absurd rfl (hq q (List.mem_finRange q) 0)
  rw [ite_eq_left htriv]
  have hprod :
      ((List.finRange n).map fun q =>
        (Circuit.matrix (C q) : Matrix _ _ ℂ) (y ∘ wire1 q) (x ∘ wire1 q)).prod =
      ∏ q : Fin n,
        if y q = (x q ^^ (p q).x) then (if (p q).z && x q then (-1 : ℂ) else 1) else 0 := by
    rw [← Fin.prod_ofFn]
    congr 1
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [C, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply,
      Function.Embedding.refl_apply, exists_eq, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, ↓reduceIte, Function.Embedding.coe_refl, Function.comp_id,
      pauliErrorGate_apply, Function.comp_apply, wire1_apply]
    rfl
  rw [hprod]
  by_cases hy : y = fun q => x q ^^ (p q).x
  · rw [ite_eq_left hy]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [ite_eq_left (congrFun hy q)]
  · rw [ite_eq_right hy]
    have hne : ∃ q : Fin n, y q ≠ (x q ^^ (p q).x) := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    obtain ⟨q, hq⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

private theorem pauliLayer_id_matrix {n : ℕ} :
    Circuit.matrix (pauliLayer (fun _ : Fin n => ⟨false, false⟩)) = 1 := by
  apply Subtype.ext
  ext y x
  rw [pauliLayer_matrix_apply]
  simp only [Bool.xor_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one,
    OneMemClass.coe_one, Matrix.one_apply]

/-- Probability of a single full-register Pauli layer under rate `lam`. -/
@[expose] noncomputable def pauliLayerProb {n : ℕ} (lam : ℝ) (p : Fin n → PauliError) : ℝ :=
  ∏ q : Fin n, depolWeight lam (p q)

theorem pauliLayerProb_nonneg {n : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (p : Fin n → PauliError) : 0 ≤ pauliLayerProb lam p :=
  Finset.prod_nonneg fun q _ => depolWeight_nonneg h0 h1 (p q)

theorem sum_pauliLayerProb {n : ℕ} {lam : ℝ} :
    ∑ p : Fin n → PauliError, pauliLayerProb lam p = 1 := by
  unfold pauliLayerProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => sum_depolWeight

/-- Joint probability of an i.i.d. Pauli fault trajectory `E` at depolarizing rate `lam`. -/
@[expose] noncomputable def faultTrajectoryProb {D n : ℕ} (lam : ℝ) (E : FaultTrajectory D n) : ℝ :=
  ∏ t : Fin (D + 2), ∏ q : Fin n, depolWeight lam (E t q)

theorem faultTrajectoryProb_nonneg {D n : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (E : FaultTrajectory D n) : 0 ≤ faultTrajectoryProb lam E :=
  Finset.prod_nonneg fun t _ => pauliLayerProb_nonneg h0 h1 (E t)

theorem sum_faultTrajectoryProb {D n : ℕ} {lam : ℝ} :
    ∑ E : FaultTrajectory D n, faultTrajectoryProb lam E = 1 := by
  unfold faultTrajectoryProb
  rw [← Fintype.prod_sum
    (fun (_ : Fin (D + 2)) (p : Fin n → PauliError) => ∏ q : Fin n, depolWeight lam (p q))]
  exact Finset.prod_eq_one fun _ _ => sum_pauliLayerProb

/-- Interleave Pauli noise layers around every layer of `L` (preparation noise `E 0` plus
post-layer noise `E 1, …, E D`), before the final measurement readout noise. -/
@[expose] noncomputable def noisyCircuitBody {n : ℕ} :
    (L : List (List (PlacedGate n))) → (Fin (L.length + 1) → Fin n → PauliError) → Circuit n
  | [], E => pauliLayer (E 0)
  | layer :: rest, E =>
      pauliLayer (E 0) ++ layer ++ noisyCircuitBody rest (fun t => E t.succ)

/-- Full noisy circuit for layered circuit `L` under fault trajectory `E`:
`pauliLayer (E 0) ++ L_0 ++ pauliLayer (E 1) ++ … ++ L_{D-1} ++ pauliLayer (E D) ++`
`pauliLayer (E (D + 1))`. -/
@[expose] noncomputable def noisyCircuit {n : ℕ} (L : List (List (PlacedGate n)))
    (E : FaultTrajectory L.length n) : Circuit n :=
  noisyCircuitBody L (fun t => E t.castSucc) ++ pauliLayer (E (Fin.last (L.length + 1)))

private theorem noisyCircuit_matrix_id {n : ℕ} (L : List (List (PlacedGate n))) :
    Circuit.matrix (noisyCircuit L (fun _ _ => ⟨false, false⟩)) = Circuit.matrix L.flatten := by
  have hbody : ∀ (L : List (List (PlacedGate n))),
      Circuit.matrix (noisyCircuitBody L (fun _ _ => ⟨false, false⟩)) =
        Circuit.matrix L.flatten := by
    intro L
    induction L with
    | nil =>
      simp only [noisyCircuitBody, pauliLayer_id_matrix, List.flatten_nil, Circuit.matrix_nil]
    | cons layer rest ih =>
      simp only [noisyCircuitBody, Circuit.matrix_append, pauliLayer_id_matrix, mul_one, ih,
        List.flatten_cons]
  simp only [noisyCircuit, Circuit.matrix_append, pauliLayer_id_matrix, one_mul, hbody]

/-- Pure state obtained by executing `L` on `ψ` along fault trajectory `E`. -/
@[expose] noncomputable def noisyEval {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (E : FaultTrajectory L.length n) : Qubits n :=
  Circuit.eval (noisyCircuit L E) ψ

/-- Measurement probability of outcomes in `S` for layered circuit `L` on input state `ψ` under
i.i.d. local depolarizing noise of rate `lam`. -/
@[expose] noncomputable def noisyMeasureProb {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (lam : ℝ) (S : Finset (Fin n → Bool)) : ℝ :=
  ∑ E : FaultTrajectory L.length n, faultTrajectoryProb lam E * measureProb (noisyEval L ψ E) S

theorem noisyMeasureProb_nonneg {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (S : Finset (Fin n → Bool)) :
    0 ≤ noisyMeasureProb L ψ lam S :=
  Finset.sum_nonneg fun E _ =>
    mul_nonneg (faultTrajectoryProb_nonneg h0 h1 E) (measureProb_nonneg _ _)

theorem noisyMeasureProb_ge_of_good {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (S : Finset (Fin n → Bool))
    (Good : Finset (FaultTrajectory L.length n))
    (hGood : ∀ E ∈ Good, measureProb (noisyEval L ψ E) S = 1) :
    ∑ E ∈ Good, faultTrajectoryProb lam E ≤ noisyMeasureProb L ψ lam S := by
  calc ∑ E ∈ Good, faultTrajectoryProb lam E
      = ∑ E ∈ Good, faultTrajectoryProb lam E * measureProb (noisyEval L ψ E) S := by
        refine Finset.sum_congr rfl fun E hE => ?_
        rw [hGood E hE, mul_one]
    _ ≤ noisyMeasureProb L ψ lam S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good) fun E _ _ =>
          mul_nonneg (faultTrajectoryProb_nonneg h0 h1 E) (measureProb_nonneg _ _)

/-- Zero depolarizing noise (`lam = 0`) recovers the exact ideal circuit measurement probability. -/
theorem noisyMeasureProb_zero {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    (S : Finset (Fin n → Bool)) :
    noisyMeasureProb L ψ 0 S = measureProb (Circuit.eval L.flatten ψ) S := by
  let E₀ : FaultTrajectory L.length n := fun _ _ => ⟨false, false⟩
  have hprob : ∀ E : FaultTrajectory L.length n,
      faultTrajectoryProb 0 E = if E = E₀ then 1 else 0 := by
    intro E
    by_cases hE : E = E₀
    · subst hE
      rw [ite_eq_left rfl]
      unfold faultTrajectoryProb
      refine Finset.prod_eq_one fun t _ => Finset.prod_eq_one fun q _ => ?_
      simp only [E₀, depolWeight, ↓reduceIte, sub_zero]
    · rw [ite_eq_right hE]
      have hne : ∃ t q, E t q ≠ ⟨false, false⟩ := by
        by_contra hall
        push Not at hall
        exact hE (funext fun t => funext fun q => hall t q)
      obtain ⟨t, q, htq⟩ := hne
      unfold faultTrajectoryProb
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
      simp only [depolWeight, ite_eq_right htq, zero_div]
  unfold noisyMeasureProb
  rw [Finset.sum_eq_single E₀]
  · rw [hprob E₀, ite_eq_left rfl, one_mul]
    simp only [noisyEval, Circuit.eval, E₀, noisyCircuit_matrix_id]
  · intro E _ hE
    rw [hprob E, ite_eq_right hE, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ E₀) h

/-! ### Section 3: Exact CPTP density-matrix depolarizing channel equivalence -/

/-- One-layer all-qubit i.i.d. local depolarizing CPTP channel on `n`-qubit density matrices. -/
@[expose] noncomputable def depolLayerDensity {n : ℕ} (lam : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ p : Fin n → PauliError,
    (((∏ q : Fin n, depolWeight lam (p q)) : ℝ) : ℂ) •
      ((Circuit.matrix (pauliLayer p) : Matrix _ _ ℂ) * ρ *
        (Circuit.matrix (pauliLayer p) : Matrix _ _ ℂ)ᴴ)

private theorem posSemidef_ofReal_smul {ι : Type*} {c : ℝ} (hc : 0 ≤ c)
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : ((c : ℂ) • M).PosSemidef := by
  have hcast : ((c : ℂ) • M) = c • M := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hcast]
  exact hM.smul hc

/-- The local depolarizing layer channel preserves density matrices (`IsDensityMatrix`) for all
`0 ≤ lam ≤ 1`. -/
theorem isDensityMatrix_depolLayerDensity {n : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (depolLayerDensity lam ρ) := by
  constructor
  · unfold depolLayerDensity
    refine Matrix.posSemidef_sum Finset.univ fun p _ => ?_
    exact posSemidef_ofReal_smul (pauliLayerProb_nonneg h0 h1 p)
      (hρ.conj_unitary (Circuit.matrix (pauliLayer p)).property).posSemidef
  · unfold depolLayerDensity
    rw [Matrix.trace_sum]
    have hterm : ∀ p : Fin n → PauliError,
        ((((∏ q : Fin n, depolWeight lam (p q)) : ℝ) : ℂ) •
          ((Circuit.matrix (pauliLayer p) : Matrix _ _ ℂ) * ρ *
            (Circuit.matrix (pauliLayer p) : Matrix _ _ ℂ)ᴴ)).trace =
        ((pauliLayerProb lam p : ℝ) : ℂ) := by
      intro p
      rw [Matrix.trace_smul,
          (hρ.conj_unitary (Circuit.matrix (pauliLayer p)).property).trace_eq_one,
        smul_eq_mul, mul_one]
      rfl
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, sum_pauliLayerProb, Complex.ofReal_one]

/-- Body of the CPTP density-matrix evolution of a layered circuit `L`: initial state-preparation
depolarizing channel followed by each layer's unitary conjugation and post-layer depolarizing
channel. -/
@[expose] noncomputable def noisyCircuitBodyDensity {n : ℕ}
    (L : List (List (PlacedGate n))) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (lam : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  L.foldl (fun σ layer =>
    depolLayerDensity lam
      ((Circuit.matrix layer : Matrix _ _ ℂ) * σ * (Circuit.matrix layer : Matrix _ _ ℂ)ᴴ))
    (depolLayerDensity lam ρ)

/-- Full CPTP density-matrix evolution of a layered circuit `L` under all-layer, all-qubit local
depolarizing noise at rate `lam` (state-preparation noise, post-layer noise after each layer, and
final measurement readout noise). -/
@[expose] noncomputable def noisyCircuitDensity {n : ℕ}
    (L : List (List (PlacedGate n))) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (lam : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  depolLayerDensity lam (noisyCircuitBodyDensity L ρ lam)

private theorem isDensityMatrix_noisyCircuitBodyDensity {n : ℕ}
    (L : List (List (PlacedGate n))) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (noisyCircuitBodyDensity L ρ lam) := by
  induction L generalizing ρ with
  | nil =>
    exact isDensityMatrix_depolLayerDensity h0 h1 hρ
  | cons layer rest ih =>
    unfold noisyCircuitBodyDensity
    rw [List.foldl_cons]
    have h1' : IsDensityMatrix (depolLayerDensity lam ρ) :=
      isDensityMatrix_depolLayerDensity h0 h1 hρ
    have h2' : IsDensityMatrix
        ((Circuit.matrix layer : Matrix _ _ ℂ) * depolLayerDensity lam ρ *
          (Circuit.matrix layer : Matrix _ _ ℂ)ᴴ) :=
      h1'.conj_unitary (Circuit.matrix layer).property
    exact ih h2'

/-- Full noisy circuit density-matrix evolution preserves density matrices (`IsDensityMatrix`) for
all `0 ≤ lam ≤ 1`. -/
theorem isDensityMatrix_noisyCircuitDensity {n : ℕ}
    (L : List (List (PlacedGate n))) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (noisyCircuitDensity L ρ lam) :=
  isDensityMatrix_depolLayerDensity h0 h1 (isDensityMatrix_noisyCircuitBodyDensity L h0 h1 hρ)

private theorem unitary_conj_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (U : Matrix ι ι ℂ) * pureState ψ * (U : Matrix ι ι ℂ)ᴴ = pureState (unitaryEquiv U ψ) := by
  ext y z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply, unitaryEquiv_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul']
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem noisyCircuitBodyDensity_eq_sum_conj {n : ℕ}
    (L : List (List (PlacedGate n))) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (lam : ℝ) :
    noisyCircuitBodyDensity L ρ lam =
      ∑ E : Fin (L.length + 1) → Fin n → PauliError,
        (((∏ t : Fin (L.length + 1), pauliLayerProb lam (E t)) : ℝ) : ℂ) •
          ((Circuit.matrix (noisyCircuitBody L E) : Matrix _ _ ℂ) * ρ *
            (Circuit.matrix (noisyCircuitBody L E) : Matrix _ _ ℂ)ᴴ) := by
  induction L generalizing ρ with
  | nil =>
    unfold noisyCircuitBodyDensity depolLayerDensity
    simp only [List.foldl_nil, List.length_nil]
    let eqv : (Fin n → PauliError) ≃ (Fin 1 → Fin n → PauliError) :=
      { toFun := fun p _ => p
        invFun := fun E => E 0
        left_inv := fun _ => rfl
        right_inv := fun E => funext fun t => by rw [Fin.eq_zero t] }
    refine Fintype.sum_equiv eqv _ _ fun p => ?_
    simp only [eqv, Equiv.coe_fn_mk, noisyCircuitBody, pauliLayerProb]
    rw [Fin.prod_univ_one]
  | cons layer rest ih =>
    have hstep : noisyCircuitBodyDensity (layer :: rest) ρ lam =
        noisyCircuitBodyDensity rest
          ((Circuit.matrix layer : Matrix _ _ ℂ) * depolLayerDensity lam ρ *
            (Circuit.matrix layer : Matrix _ _ ℂ)ᴴ) lam := rfl
    rw [hstep, ih]
    let eqv : (Fin n → PauliError) × (Fin (rest.length + 1) → Fin n → PauliError) ≃
        (Fin (rest.length + 2) → Fin n → PauliError) :=
      { toFun := fun pe => Fin.cons pe.1 pe.2
        invFun := fun E => (E 0, fun t => E t.succ)
        left_inv := fun ⟨p, E'⟩ =>
          Prod.ext rfl (funext fun t => by simp only [Fin.cons_succ])
        right_inv := fun E => by
          funext t
          refine Fin.cases ?_ ?_ t
          · rfl
          · intro i; rfl }
    symm
    have hsum_eqv :
        (∑ E : Fin (rest.length + 2) → Fin n → PauliError,
          (((∏ t : Fin (rest.length + 2), pauliLayerProb lam (E t)) : ℝ) : ℂ) •
            ((Circuit.matrix (noisyCircuitBody (layer :: rest) E) : Matrix _ _ ℂ) * ρ *
              (Circuit.matrix (noisyCircuitBody (layer :: rest) E) : Matrix _ _ ℂ)ᴴ)) =
        ∑ pe : (Fin n → PauliError) × (Fin (rest.length + 1) → Fin n → PauliError),
          (((∏ t : Fin (rest.length + 2), pauliLayerProb lam (eqv pe t)) : ℝ) : ℂ) •
            ((Circuit.matrix (noisyCircuitBody (layer :: rest) (eqv pe)) : Matrix _ _ ℂ) * ρ *
              (Circuit.matrix (noisyCircuitBody (layer :: rest) (eqv pe)) : Matrix _ _ ℂ)ᴴ) :=
      (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
    refine hsum_eqv.trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun E' _ => ?_
    have hinner :
        (Circuit.matrix (noisyCircuitBody rest E') : Matrix _ _ ℂ) *
            ((Circuit.matrix layer : Matrix _ _ ℂ) * depolLayerDensity lam ρ *
              (Circuit.matrix layer : Matrix _ _ ℂ)ᴴ) *
            (Circuit.matrix (noisyCircuitBody rest E') : Matrix _ _ ℂ)ᴴ =
          ∑ p : Fin n → PauliError,
            ((pauliLayerProb lam p : ℝ) : ℂ) •
              ((Circuit.matrix (noisyCircuitBody (layer :: rest) (Fin.cons p E')) : Matrix _ _ ℂ) *
                ρ *
                (Circuit.matrix (noisyCircuitBody (layer :: rest) (Fin.cons p E')) :
                  Matrix _ _ ℂ)ᴴ) := by
      unfold depolLayerDensity
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      have hmat :
          (Circuit.matrix (noisyCircuitBody (layer :: rest) (Fin.cons p E')) :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
            (Circuit.matrix (noisyCircuitBody rest E') : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
              (Circuit.matrix layer : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
              (Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
        simp only [noisyCircuitBody, Fin.cons_zero, Fin.cons_succ, Circuit.matrix_append,
          Submonoid.coe_mul, Matrix.mul_assoc]
      rw [hmat, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hinner, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul]
    congr 1
    rw [Fin.prod_univ_succ]
    simp only [eqv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Complex.ofReal_mul]
    ring

/-- **Exact Kraus/trajectory unraveling of `noisyCircuitDensity`**: the CPTP density-matrix
depolarizing evolution equals the `faultTrajectoryProb`-weighted mixture of unitary conjugations
over all fault trajectories `E`. -/
private theorem noisyCircuitDensity_eq_sum_conj {n : ℕ}
    (L : List (List (PlacedGate n))) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (lam : ℝ) :
    noisyCircuitDensity L ρ lam =
      ∑ E : FaultTrajectory L.length n,
        ((faultTrajectoryProb lam E : ℝ) : ℂ) •
          ((Circuit.matrix (noisyCircuit L E) : Matrix _ _ ℂ) * ρ *
            (Circuit.matrix (noisyCircuit L E) : Matrix _ _ ℂ)ᴴ) := by
  unfold noisyCircuitDensity
  rw [noisyCircuitBodyDensity_eq_sum_conj]
  unfold depolLayerDensity
  let eqv : (Fin (L.length + 1) → Fin n → PauliError) × (Fin n → PauliError) ≃
      FaultTrajectory L.length n :=
    { toFun := fun ep => Fin.snoc ep.1 ep.2
      invFun := fun E => (fun t => E t.castSucc, E (Fin.last (L.length + 1)))
      left_inv := fun ⟨E', p⟩ =>
        Prod.ext (funext fun t => by simp only [Fin.snoc_castSucc]) (by simp only [Fin.snoc_last])
      right_inv := fun E => by
        funext t
        refine Fin.lastCases ?_ ?_ t
        · simp only [Fin.snoc_last]
        · intro i; simp only [Fin.snoc_castSucc] }
  symm
  have hsum_eqv :
      (∑ E : FaultTrajectory L.length n,
        ((faultTrajectoryProb lam E : ℝ) : ℂ) •
          ((Circuit.matrix (noisyCircuit L E) : Matrix _ _ ℂ) * ρ *
            (Circuit.matrix (noisyCircuit L E) : Matrix _ _ ℂ)ᴴ)) =
      ∑ ep : (Fin (L.length + 1) → Fin n → PauliError) × (Fin n → PauliError),
        ((faultTrajectoryProb lam (eqv ep) : ℝ) : ℂ) •
          ((Circuit.matrix (noisyCircuit L (eqv ep)) : Matrix _ _ ℂ) * ρ *
            (Circuit.matrix (noisyCircuit L (eqv ep)) : Matrix _ _ ℂ)ᴴ) :=
    (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
  rw [hsum_eqv, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun E' _ => ?_
  rw [smul_smul]
  have hprob :
      ((faultTrajectoryProb lam (Fin.snoc E' p) : ℝ) : ℂ) =
        (((∏ q : Fin n, depolWeight lam (p q)) : ℝ) : ℂ) *
          (((∏ t : Fin (L.length + 1), pauliLayerProb lam (E' t)) : ℝ) : ℂ) := by
    unfold faultTrajectoryProb pauliLayerProb
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Complex.ofReal_mul]
    ring
  have hmat :
      (Circuit.matrix (noisyCircuit L (Fin.snoc E' p)) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          (Circuit.matrix (noisyCircuitBody L E') : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    have hcirc : noisyCircuit L (Fin.snoc E' p) = noisyCircuitBody L E' ++ pauliLayer p := by
      unfold noisyCircuit
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hcirc, Circuit.matrix_append, Submonoid.coe_mul]
  rw [show eqv (E', p) = Fin.snoc E' p from rfl, hprob, hmat, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **Exact equivalence between stochastic Pauli trajectory probabilities and CPTP density-matrix
Born readout**: for every input state `ψ`, depolarizing rate `lam`, and outcome set `S`,
`noisyMeasureProb L ψ lam S` equals the diagonal trace of `noisyCircuitDensity L (pureState ψ) lam`
over `S`. -/
theorem noisyMeasureProb_eq_density_trace {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (lam : ℝ) (S : Finset (Fin n → Bool)) :
    noisyMeasureProb L ψ lam S =
      ∑ y ∈ S, (noisyCircuitDensity L (pureState ψ) lam y y).re := by
  rw [noisyCircuitDensity_eq_sum_conj]
  have hpure : ∀ E : FaultTrajectory L.length n,
      (Circuit.matrix (noisyCircuit L E) : Matrix _ _ ℂ) * pureState ψ *
        (Circuit.matrix (noisyCircuit L E) : Matrix _ _ ℂ)ᴴ =
        pureState (noisyEval L ψ E) := fun E =>
    unitary_conj_pureState (Circuit.matrix (noisyCircuit L E)) ψ
  simp_rw [hpure]
  unfold noisyMeasureProb measureProb
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [pureState_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### Section 4: Pair-disjoint fault isolation theorem -/

/-- The two-qubit embedding of pair `r : Fin M` inside `M + M` qubits:
wire `0 ↦ r` (input register `blockEmb 0`) and wire `1 ↦ M + r` (data register `blockEmb M`). -/
@[expose] def pairEmb (M : ℕ) (r : Fin M) : Fin 2 ↪ Fin (M + M) where
  toFun q := if q.val = 0 then ⟨r.val, by omega⟩ else ⟨M + r.val, by omega⟩
  inj' q₁ q₂ h := by
    have hv := congrArg Fin.val h
    by_cases h1 : q₁.val = 0 <;> by_cases h2 : q₂.val = 0
    · exact Fin.ext (by omega)
    · simp only [h1, h2, ↓reduceIte] at hv; omega
    · simp only [h1, h2, ↓reduceIte] at hv; omega
    · exact Fin.ext (by omega)

private theorem pairEmb_apply (M : ℕ) (r : Fin M) (q : Fin 2) :
    pairEmb M r q = if q.val = 0 then ⟨r.val, by omega⟩ else ⟨M + r.val, by omega⟩ := rfl

@[simp] theorem pairEmb_zero (M : ℕ) (r : Fin M) :
    pairEmb M r 0 = ⟨r.val, by omega⟩ := rfl

@[simp] theorem pairEmb_one (M : ℕ) (r : Fin M) :
    pairEmb M r 1 = ⟨M + r.val, by omega⟩ := rfl

private theorem pairEmb_disjoint {M : ℕ} {r₁ r₂ : Fin M} (hne : r₁ ≠ r₂) (q₁ q₂ : Fin 2) :
    pairEmb M r₁ q₁ ≠ pairEmb M r₂ q₂ := by
  intro h
  rw [pairEmb_apply, pairEmb_apply] at h
  split_ifs at h
  · have hv := congrArg Fin.val h; dsimp only at hv; exact hne (Fin.ext hv)
  · have hv := congrArg Fin.val h; dsimp only at hv; omega
  · have hv := congrArg Fin.val h; dsimp only at hv; omega
  · have hv := congrArg Fin.val h; dsimp only at hv; exact hne (Fin.ext (by omega))

private theorem pairEmb_surj (M : ℕ) (q : Fin (M + M)) :
    ∃ (r : Fin M) (b : Fin 2), pairEmb M r b = q := by
  by_cases hq : q.val < M
  · exact ⟨⟨q.val, hq⟩, 0, Fin.ext rfl⟩
  · exact ⟨⟨q.val - M, by omega⟩, 1, Fin.ext (by simp only [pairEmb_one]; omega)⟩

/-- The single-qubit embedding of the `r`-th data wire `M + r` inside `M + M` qubits. -/
@[expose] def pairDataWireEmb (M : ℕ) (r : Fin M) : Fin 1 ↪ Fin (M + M) :=
  wire1 ⟨M + r.val, by omega⟩

/-- Layer 1 of a pair-disjoint depth-2 circuit on `M + M` qubits: places a 2-qubit gate `G₁ r`
on `(inWire r, dataWire r)` for each `r : Fin M`. -/
@[expose] noncomputable def pairDisjointLayer1 {M : ℕ} (G₁ : Fin M → Gate 2) :
    List (PlacedGate (M + M)) :=
  (List.finRange M).map fun r => PlacedGate.mk 2 (G₁ r) (pairEmb M r)

/-- Layer 2 of a pair-disjoint depth-2 circuit on `M + M` qubits: places a 1-qubit gate `G₂ r`
on `dataWire r` for each `r : Fin M`. -/
@[expose] noncomputable def pairDisjointLayer2 {M : ℕ} (G₂ : Fin M → Gate 1) :
    List (PlacedGate (M + M)) :=
  (List.finRange M).map fun r => PlacedGate.mk 1 (G₂ r) (pairDataWireEmb M r)

/-- Pair-disjoint depth-2 layered circuit `[L₁, L₂]` on `M + M` qubits. -/
@[expose] noncomputable def pairDisjointLayeredCircuit {M : ℕ}
    (G₁ : Fin M → Gate 2) (G₂ : Fin M → Gate 1) :
    List (List (PlacedGate (M + M))) :=
  [pairDisjointLayer1 G₁, pairDisjointLayer2 G₂]

/-- Every pair-disjoint layered circuit has depth `2`. -/
@[simp] theorem pairDisjointLayeredCircuit_depth {M : ℕ}
    (G₁ : Fin M → Gate 2) (G₂ : Fin M → Gate 1) :
    (pairDisjointLayeredCircuit G₁ G₂).length = 2 :=
  rfl

/-- Every layer of `pairDisjointLayeredCircuit G₁ G₂` consists of pairwise wire-disjoint gates. -/
theorem pairDisjointLayeredCircuit_pairwise {M : ℕ} (G₁ : Fin M → Gate 2) (G₂ : Fin M → Gate 1) :
    ∀ L ∈ pairDisjointLayeredCircuit G₁ G₂,
      L.Pairwise fun g₁ g₂ => ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j := by
  intro L hL
  simp only [pairDisjointLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · unfold pairDisjointLayer1
    rw [List.pairwise_map]
    exact (List.nodup_finRange M).imp fun hne i j => pairEmb_disjoint hne i j
  · unfold pairDisjointLayer2
    rw [List.pairwise_map]
    refine (List.nodup_finRange M).imp fun {r₁ r₂} hne _ _ h => ?_
    have hv : M + r₁.val = M + r₂.val := congrArg Fin.val h
    exact hne (Fin.ext (by omega))

/-- Every gate in every layer of `pairDisjointLayeredCircuit G₁ G₂` has arity at most `2`. -/
theorem pairDisjointLayeredCircuit_arity {M : ℕ} (G₁ : Fin M → Gate 2) (G₂ : Fin M → Gate 1) :
    ∀ L ∈ pairDisjointLayeredCircuit G₁ G₂, ∀ g ∈ L, g.arity ≤ 2 := by
  intro L hL g hg
  simp only [pairDisjointLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · simp only [pairDisjointLayer1, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg
    exact le_rfl
  · simp only [pairDisjointLayer2, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg
    exact Nat.le_succ 1

/-- Boolean fault indicator for qubit pair `r = (inWire r, dataWire r)` across all `D + 2` noise
steps of a fault trajectory `E` on `M + M` qubits. -/
@[expose] def pairCoordFaulty {D M : ℕ} (E : FaultTrajectory D (M + M)) (r : Fin M) : Bool :=
  decide (∃ t : Fin (D + 2),
    E t ⟨r.val, by omega⟩ ≠ ⟨false, false⟩ ∨ E t ⟨M + r.val, by omega⟩ ≠ ⟨false, false⟩)

private noncomputable def pairPauliCircuit {M : ℕ} (p : Fin (M + M) → PauliError) (r : Fin M) :
    Circuit 2 :=
  [PlacedGate.mk 1 (pauliErrorGate (p ⟨r.val, by omega⟩)) (wire1 0),
   PlacedGate.mk 1 (pauliErrorGate (p ⟨M + r.val, by omega⟩)) (wire1 1)]

private theorem pairPauliCircuit_matrix_apply {M : ℕ} (p : Fin (M + M) → PauliError) (r : Fin M)
    (y x : Fin 2 → Bool) :
    (Circuit.matrix (pairPauliCircuit p r) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = (x 0 ^^ (p ⟨r.val, by omega⟩).x) ∧ y 1 = (x 1 ^^ (p ⟨M + r.val, by omega⟩).x) then
        (if (p ⟨r.val, by omega⟩).z && x 0 then (-1 : ℂ) else 1) *
          (if (p ⟨M + r.val, by omega⟩).z && x 1 then (-1 : ℂ) else 1)
      else 0 := by
  let pLocal : Fin 2 → PauliError := fun b =>
    if b = 0 then p ⟨r.val, by omega⟩ else p ⟨M + r.val, by omega⟩
  have hEq : pairPauliCircuit p r = pauliLayer pLocal := by
    simp only [pairPauliCircuit, pauliLayer, List.finRange, List.ofFn, pLocal]
    rfl
  rw [hEq, pauliLayer_matrix_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hiff : (y = fun b : Fin 2 => x b ^^ (pLocal b).x) ↔
      y 0 = (x 0 ^^ (p ⟨r.val, by omega⟩).x) ∧ y 1 = (x 1 ^^ (p ⟨M + r.val, by omega⟩).x) := by
    simp only [funext_iff, Fin.forall_fin_two, pLocal, ↓reduceIte, h10]
  rw [if_congr hiff rfl rfl, Fin.prod_univ_two]
  simp only [pLocal, ↓reduceIte, h10]

private theorem pairPauliCircuit_matrix_id {M : ℕ} (p : Fin (M + M) → PauliError) (r : Fin M)
    (h0 : p ⟨r.val, by omega⟩ = ⟨false, false⟩)
    (h1 : p ⟨M + r.val, by omega⟩ = ⟨false, false⟩) :
    Circuit.matrix (pairPauliCircuit p r) = 1 := by
  simp only [pairPauliCircuit, h0, h1, pauliErrorGate_id, Circuit.matrix_cons, Circuit.matrix_nil,
    PlacedGate.matrix, map_one, mul_one]

private theorem pauliLayer_matrix_eq_pairFlatMap {M : ℕ} (p : Fin (M + M) → PauliError) :
    Circuit.matrix (pauliLayer p) =
      Circuit.matrix ((List.finRange M).flatMap fun r =>
        Circuit.mapWires (pairEmb M r) (pairPauliCircuit p r)) := by
  have hpair : (List.finRange M).Pairwise fun r₁ r₂ => ∀ q₁ q₂, pairEmb M r₁ q₁ ≠ pairEmb M r₂ q₂ :=
    (List.nodup_finRange M).imp fun hne q₁ q₂ => pairEmb_disjoint hne q₁ q₂
  apply Subtype.ext
  ext y x
  rw [pauliLayer_matrix_apply,
    Circuit.matrix_flatMap_mapWires_indexed _ (pairEmb M) (pairPauliCircuit p) hpair]
  have htriv : ∀ q : Fin (M + M), (∀ r ∈ List.finRange M, ∀ b, pairEmb M r b ≠ q) → y q = x q := by
    intro q hq
    obtain ⟨r, b, hrb⟩ := pairEmb_surj M q
    exact absurd hrb (hq r (List.mem_finRange r) b)
  rw [ite_eq_left htriv]
  have hprod :
      ((List.finRange M).map fun r =>
        (Circuit.matrix (pairPauliCircuit p r) : Matrix _ _ ℂ)
          (y ∘ pairEmb M r) (x ∘ pairEmb M r)).prod =
      ∏ r : Fin M,
        if y ⟨r.val, by omega⟩ = (x ⟨r.val, by omega⟩ ^^ (p ⟨r.val, by omega⟩).x) ∧
            y ⟨M + r.val, by omega⟩ = (x ⟨M + r.val, by omega⟩ ^^ (p ⟨M + r.val, by omega⟩).x) then
          (if (p ⟨r.val, by omega⟩).z && x ⟨r.val, by omega⟩ then (-1 : ℂ) else 1) *
            (if (p ⟨M + r.val, by omega⟩).z && x ⟨M + r.val, by omega⟩ then (-1 : ℂ) else 1)
        else 0 := by
    rw [← Fin.prod_ofFn]
    congr 1
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun r _ => ?_
    rw [pairPauliCircuit_matrix_apply]
    rfl
  rw [hprod]
  by_cases hy : y = fun q => x q ^^ (p q).x
  · rw [ite_eq_left hy]
    have hRHS :
        (∏ r : Fin M,
          if y ⟨r.val, by omega⟩ = (x ⟨r.val, by omega⟩ ^^ (p ⟨r.val, by omega⟩).x) ∧
              y ⟨M + r.val, by omega⟩ =
                (x ⟨M + r.val, by omega⟩ ^^ (p ⟨M + r.val, by omega⟩).x) then
            (if (p ⟨r.val, by omega⟩).z && x ⟨r.val, by omega⟩ then (-1 : ℂ) else 1) *
              (if (p ⟨M + r.val, by omega⟩).z && x ⟨M + r.val, by omega⟩ then (-1 : ℂ) else 1)
          else 0) =
        (∏ r : Fin M,
            if (p ⟨r.val, by omega⟩).z && x ⟨r.val, by omega⟩ then (-1 : ℂ) else 1) *
          (∏ r : Fin M,
            if (p ⟨M + r.val, by omega⟩).z && x ⟨M + r.val, by omega⟩ then (-1 : ℂ) else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [ite_eq_left ⟨congrFun hy ⟨r.val, by omega⟩, congrFun hy ⟨M + r.val, by omega⟩⟩]
    rw [hRHS, Fin.prod_univ_add]
    congr 1
  · rw [ite_eq_right hy]
    have hne : ∃ q : Fin (M + M), y q ≠ (x q ^^ (p q).x) := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    obtain ⟨q, hq⟩ := hne
    obtain ⟨r, b, hrb⟩ := pairEmb_surj M q
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    refine ite_eq_right fun ⟨h0, h1⟩ => ?_
    by_cases hb : b.val = 0
    · have hq0 : q = ⟨r.val, by omega⟩ := by
        rw [← hrb, pairEmb_apply, ite_eq_left hb]
      rw [hq0] at hq
      exact hq h0
    · have hq1 : q = ⟨M + r.val, by omega⟩ := by
        rw [← hrb, pairEmb_apply, ite_eq_right hb]
      rw [hq1] at hq
      exact hq h1

private theorem pairFactor_noisyCircuitBody {M : ℕ}
    (L : List (List (PlacedGate (M + M))))
    (hL : ∀ layer ∈ L, ∃ C : Fin M → Circuit 2,
      Circuit.matrix layer =
        Circuit.matrix ((List.finRange M).flatMap fun r => Circuit.mapWires (pairEmb M r) (C r)))
    (E : Fin (L.length + 1) → Fin (M + M) → PauliError) :
    ∃ (C_ideal C_noisy : Fin M → Circuit 2),
      Circuit.matrix L.flatten =
        Circuit.matrix ((List.finRange M).flatMap fun r =>
          Circuit.mapWires (pairEmb M r) (C_ideal r)) ∧
      Circuit.matrix (noisyCircuitBody L E) =
        Circuit.matrix ((List.finRange M).flatMap fun r =>
          Circuit.mapWires (pairEmb M r) (C_noisy r)) ∧
      ∀ r : Fin M,
        (∀ t : Fin (L.length + 1),
          E t ⟨r.val, by omega⟩ = ⟨false, false⟩ ∧ E t ⟨M + r.val, by omega⟩ = ⟨false, false⟩) →
        Circuit.matrix (C_noisy r) = Circuit.matrix (C_ideal r) := by
  have hpair : (List.finRange M).Pairwise fun r₁ r₂ => ∀ q₁ q₂, pairEmb M r₁ q₁ ≠ pairEmb M r₂ q₂ :=
    (List.nodup_finRange M).imp fun hne q₁ q₂ => pairEmb_disjoint hne q₁ q₂
  induction L with
  | nil =>
    refine ⟨fun _ => [], fun r => pairPauliCircuit (E 0) r, ?_, ?_, ?_⟩
    · have hnil : ((List.finRange M).flatMap fun r =>
          Circuit.mapWires (pairEmb M r) ([] : Circuit 2)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
      rw [hnil, List.flatten_nil]
    · exact pauliLayer_matrix_eq_pairFlatMap (E 0)
    · intro r hr
      obtain ⟨h0, h1⟩ := hr 0
      rw [pairPauliCircuit_matrix_id (E 0) r h0 h1, Circuit.matrix_nil]
  | cons layer rest ih =>
    obtain ⟨C_layer, hlayer⟩ := hL layer List.mem_cons_self
    obtain ⟨C_rest_ideal, C_rest_noisy, hrest_ideal, hrest_noisy, hrest_clean⟩ :=
      ih (fun l hl => hL l (List.mem_cons_of_mem _ hl)) (fun t => E t.succ)
    refine ⟨fun r => C_layer r ++ C_rest_ideal r,
      fun r => pairPauliCircuit (E 0) r ++ C_layer r ++ C_rest_noisy r, ?_, ?_, ?_⟩
    · rw [List.flatten_cons, Circuit.matrix_append, hrest_ideal, hlayer,
        Circuit.matrix_flatMap_mapWires_append _ (pairEmb M) C_layer C_rest_ideal hpair]
    · rw [noisyCircuitBody, Circuit.matrix_append, Circuit.matrix_append, hrest_noisy, hlayer,
        pauliLayer_matrix_eq_pairFlatMap (E 0),
        Circuit.matrix_flatMap_mapWires_append _ (pairEmb M) (pairPauliCircuit (E 0)) C_layer hpair,
        Circuit.matrix_flatMap_mapWires_append _ (pairEmb M)
          (fun r => pairPauliCircuit (E 0) r ++ C_layer r) C_rest_noisy hpair]
    · intro r hr
      obtain ⟨h0, h1⟩ := hr 0
      have hclean_rest := hrest_clean r (fun t => hr t.succ)
      simp only [Circuit.matrix_append, pairPauliCircuit_matrix_id (E 0) r h0 h1, mul_one,
        hclean_rest]

/-- **General pair-factored fault-isolation theorem**: for ANY layered circuit `L` on `M + M`
qubits whose layers factor across the disjoint pairs `pairEmb M r` (arbitrary depth `D`), every
computational-basis outcome `u` with nonzero amplitude in `noisyEval L ψ E` agrees on EVERY
fault-free pair `r` (both input and data wires) with some outcome `v` in the support of the ideal
state `Circuit.eval L.flatten ψ`. -/
theorem pairFactor_noisyEval_support_agreeOff {M : ℕ}
    (L : List (List (PlacedGate (M + M))))
    (hL : ∀ layer ∈ L, ∃ C : Fin M → Circuit 2,
      Circuit.matrix layer =
        Circuit.matrix ((List.finRange M).flatMap fun r => Circuit.mapWires (pairEmb M r) (C r)))
    (ψ : Qubits (M + M)) (E : FaultTrajectory L.length (M + M)) (u : Fin (M + M) → Bool)
    (hu : (noisyEval L ψ E).ofLp u ≠ 0) :
    ∃ v : Fin (M + M) → Bool,
      (Circuit.eval L.flatten ψ).ofLp v ≠ 0 ∧
      ∀ r : Fin M, pairCoordFaulty E r = false →
        u ⟨r.val, by omega⟩ = v ⟨r.val, by omega⟩ ∧
        u ⟨M + r.val, by omega⟩ = v ⟨M + r.val, by omega⟩ := by
  have hpair : (List.finRange M).Pairwise fun r₁ r₂ => ∀ q₁ q₂, pairEmb M r₁ q₁ ≠ pairEmb M r₂ q₂ :=
    (List.nodup_finRange M).imp fun hne q₁ q₂ => pairEmb_disjoint hne q₁ q₂
  obtain ⟨C_ideal, C_body_noisy, hideal, hbody_noisy, hbody_clean⟩ :=
    pairFactor_noisyCircuitBody L hL (fun t => E t.castSucc)
  let C_noisy : Fin M → Circuit 2 := fun r =>
    C_body_noisy r ++ pairPauliCircuit (E (Fin.last (L.length + 1))) r
  have hnoisy :
      Circuit.matrix (noisyCircuit L E) =
        Circuit.matrix ((List.finRange M).flatMap fun r =>
          Circuit.mapWires (pairEmb M r) (C_noisy r)) := by
    rw [noisyCircuit, Circuit.matrix_append, pauliLayer_matrix_eq_pairFlatMap, hbody_noisy,
      Circuit.matrix_flatMap_mapWires_append _ (pairEmb M) C_body_noisy _ hpair]
  have hclean : ∀ r : Fin M, pairCoordFaulty E r = false →
      Circuit.matrix (C_noisy r) = Circuit.matrix (C_ideal r) := by
    intro r hr
    rw [pairCoordFaulty, decide_eq_false_iff_not] at hr
    push Not at hr
    have hlast := hr (Fin.last (L.length + 1))
    have hbody := hbody_clean r fun t => hr t.castSucc
    simp only [C_noisy, Circuit.matrix_append,
      pairPauliCircuit_matrix_id (E (Fin.last (L.length + 1))) r hlast.1 hlast.2, one_mul, hbody]
  let W : Fin M → Gate 2 := fun r => Circuit.matrix (C_noisy r) * (Circuit.matrix (C_ideal r))⁻¹
  let W_circ : Circuit (M + M) :=
    (List.finRange M).flatMap fun r =>
      Circuit.mapWires (pairEmb M r) [PlacedGate.mk 2 (W r) (Function.Embedding.refl _)]
  have hW_eq :
      Circuit.matrix (noisyCircuit L E) = Circuit.matrix W_circ * Circuit.matrix L.flatten := by
    rw [hnoisy, hideal]
    rw [Circuit.matrix_flatMap_mapWires_append _ (pairEmb M) C_ideal
      (fun r => [PlacedGate.mk 2 (W r) (Function.Embedding.refl _)]) hpair]
    refine Circuit.matrix_flatMap_mapWires_congr _ (pairEmb M) _ _ hpair fun r _ => ?_
    simp only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      PlacedGate.matrix, W]
    have hplace_refl : place (Function.Embedding.refl (Fin 2)) (Circuit.matrix (C_noisy r) *
        (Circuit.matrix (C_ideal r))⁻¹) =
        Circuit.matrix (C_noisy r) * (Circuit.matrix (C_ideal r))⁻¹ := by
      apply Subtype.ext
      ext y x
      rw [place_apply]
      simp only [Function.Embedding.refl_apply, exists_eq, not_true_eq_false, IsEmpty.forall_iff,
        implies_true, ↓reduceIte, Function.Embedding.coe_refl, Function.comp_id]
    rw [hplace_refl, mul_assoc, inv_mul_cancel, mul_one]
  have heval : noisyEval L ψ E = Circuit.eval W_circ (Circuit.eval L.flatten ψ) := by
    unfold noisyEval Circuit.eval
    rw [hW_eq, unitaryEquiv_mul]
  rw [heval] at hu
  simp only [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct] at hu
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hWuv :
      (Circuit.matrix W_circ : Matrix (Fin (M + M) → Bool) (Fin (M + M) → Bool) ℂ) u v ≠ 0 :=
    left_ne_zero_of_mul hv
  have hφv : (Circuit.eval L.flatten ψ).ofLp v ≠ 0 :=
    right_ne_zero_of_mul hv
  refine ⟨v, hφv, fun r hr => ?_⟩
  rw [Circuit.matrix_flatMap_mapWires_indexed _ (pairEmb M) _ hpair] at hWuv
  have htriv :
      ∀ q : Fin (M + M), (∀ r' ∈ List.finRange M, ∀ b, pairEmb M r' b ≠ q) → u q = v q := by
    intro q hq
    obtain ⟨r', b, hrb⟩ := pairEmb_surj M q
    exact absurd hrb (hq r' (List.mem_finRange r') b)
  rw [ite_eq_left htriv] at hWuv
  have hfactor :
      (Circuit.matrix [PlacedGate.mk 2 (W r) (Function.Embedding.refl _)] :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (u ∘ pairEmb M r) (v ∘ pairEmb M r) ≠ 0 := by
    intro h0
    exact hWuv (List.prod_eq_zero (List.mem_map.mpr ⟨r, List.mem_finRange r, h0⟩))
  have hWr : W r = 1 := by
    dsimp only [W]
    rw [hclean r hr, mul_inv_cancel]
  have h1 : (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (u ∘ pairEmb M r) (v ∘ pairEmb M r) ≠ 0 := by
    simpa only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply,
      Function.Embedding.refl_apply, exists_eq, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, ↓reduceIte, Function.Embedding.coe_refl, Function.comp_id, hWr,
      OneMemClass.coe_one] using hfactor
  have hpair_eq : u ∘ pairEmb M r = v ∘ pairEmb M r := by
    by_contra hne
    exact h1 (Matrix.one_apply_ne hne)
  exact ⟨congrFun hpair_eq 0, congrFun hpair_eq 1⟩

/-- **Pair-disjoint depth-2 fault-isolation theorem**: for `L = pairDisjointLayeredCircuit G₁ G₂`
on `M + M` qubits, every outcome `u` in the support of `noisyEval L ψ E` agrees on every
fault-free coordinate `r` (`pairCoordFaulty E r = false`) with some outcome `v` in the support of
the ideal state `Circuit.eval L.flatten ψ`. -/
theorem pairDisjoint_noisyEval_support_agreeOff {M : ℕ}
    (G₁ : Fin M → Gate 2) (G₂ : Fin M → Gate 1)
    (ψ : Qubits (M + M)) (E : FaultTrajectory 2 (M + M)) (u : Fin (M + M) → Bool)
    (hu : (noisyEval (pairDisjointLayeredCircuit G₁ G₂) ψ E).ofLp u ≠ 0) :
    ∃ v : Fin (M + M) → Bool,
      (Circuit.eval (pairDisjointLayeredCircuit G₁ G₂).flatten ψ).ofLp v ≠ 0 ∧
      ∀ r : Fin M, pairCoordFaulty E r = false →
        u ⟨M + r.val, by omega⟩ = v ⟨M + r.val, by omega⟩ := by
  have hfactor : ∀ layer ∈ pairDisjointLayeredCircuit G₁ G₂,
      ∃ C : Fin M → Circuit 2,
        Circuit.matrix layer =
          Circuit.matrix ((List.finRange M).flatMap fun r =>
            Circuit.mapWires (pairEmb M r) (C r)) := by
    intro layer hlayer
    simp only [pairDisjointLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hlayer
    rcases hlayer with rfl | rfl
    · refine ⟨fun r => [PlacedGate.mk 2 (G₁ r) (Function.Embedding.refl _)], ?_⟩
      congr 1
      simp only [pairDisjointLayer1, Circuit.mapWires_cons, Circuit.mapWires_nil,
        PlacedGate.mapWires, Function.Embedding.refl_trans]
      exact List.map_eq_flatMap
    · refine ⟨fun r => [PlacedGate.mk 1 (G₂ r) (wire1 1)], ?_⟩
      congr 1
      simp only [pairDisjointLayer2, Circuit.mapWires_cons, Circuit.mapWires_nil,
        PlacedGate.mapWires]
      rw [List.map_eq_flatMap]
      refine List.flatMap_congr fun r _ => ?_
      have hw : (wire1 1).trans (pairEmb M r) = pairDataWireEmb M r :=
        Function.Embedding.ext fun _ => rfl
      rw [hw]
  obtain ⟨v, hv, hagree⟩ :=
    pairFactor_noisyEval_support_agreeOff (pairDisjointLayeredCircuit G₁ G₂) hfactor ψ E u hu
  exact ⟨v, hv, fun r hr => (hagree r hr).2⟩

/-! ### Section 5: Exact Bernoulli pushforward and block factorization -/

/-- Product Bernoulli probability weight `∏_r (if f r then q else 1 - q)` on `Fin M → Bool`. -/
@[expose] noncomputable def bernoulliProb (q : ℝ) (M : ℕ) (f : Fin M → Bool) : ℝ :=
  ∏ r : Fin M, if f r then q else 1 - q

theorem bernoulliProb_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {M : ℕ} (f : Fin M → Bool) :
    0 ≤ bernoulliProb q M f :=
  Finset.prod_nonneg fun r _ => by
    cases f r <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

theorem sum_bernoulliProb_eq_one (q : ℝ) (M : ℕ) :
    ∑ f : Fin M → Bool, bernoulliProb q M f = 1 := by
  unfold bernoulliProb
  rw [← Fintype.prod_sum (fun (_ : Fin M) (b : Bool) => if b then q else 1 - q)]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

private def pairTrajEquiv (D M : ℕ) :
    FaultTrajectory D (M + M) ≃ (Fin M → Fin (D + 2) → PauliError × PauliError) where
  toFun E r t := (E t ⟨r.val, by omega⟩, E t ⟨M + r.val, by omega⟩)
  invFun F t q :=
    if hq : q.val < M then (F ⟨q.val, hq⟩ t).1 else (F ⟨q.val - M, by omega⟩ t).2
  left_inv E := by
    funext t q
    dsimp only
    split_ifs with hq
    · rfl
    · congr 1
      exact Fin.ext (by dsimp only; omega)
  right_inv F := by
    funext r t
    have hnot : ¬ (M + r.val < M) := by omega
    dsimp only
    rw [dite_eq_left r.isLt, dite_eq_right hnot]
    have hfin : (⟨M + r.val - M, by omega⟩ : Fin M) = r := Fin.ext (by dsimp only; omega)
    rw [hfin]

private def localPairFaulty {D : ℕ} (g : Fin (D + 2) → PauliError × PauliError) : Bool :=
  decide (∃ t : Fin (D + 2), (g t).1 ≠ ⟨false, false⟩ ∨ (g t).2 ≠ ⟨false, false⟩)

private noncomputable def localPairWeight {D : ℕ} (lam : ℝ)
    (g : Fin (D + 2) → PauliError × PauliError) : ℝ :=
  ∏ t : Fin (D + 2), depolWeight lam (g t).1 * depolWeight lam (g t).2

private theorem sum_localPairWeight {D : ℕ} (lam : ℝ) :
    ∑ g : Fin (D + 2) → PauliError × PauliError, localPairWeight lam g = 1 := by
  unfold localPairWeight
  rw [← Fintype.prod_sum
    (fun (_ : Fin (D + 2)) (p : PauliError × PauliError) =>
      depolWeight lam p.1 * depolWeight lam p.2)]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_depolWeight, mul_one]
  exact sum_depolWeight

private theorem sum_localPairWeight_eq_bool {D : ℕ} (lam : ℝ) (b : Bool) :
    (∑ g : Fin (D + 2) → PauliError × PauliError,
      if localPairFaulty g = b then localPairWeight lam g else 0) =
    if b then 1 - (1 - lam) ^ (2 * (D + 2)) else 1 - (1 - (1 - lam) ^ (2 * (D + 2))) := by
  let g₀ : Fin (D + 2) → PauliError × PauliError := fun _ => (⟨false, false⟩, ⟨false, false⟩)
  have hfalse :
      (∑ g : Fin (D + 2) → PauliError × PauliError,
        if localPairFaulty g = false then localPairWeight lam g else 0) =
      (1 - lam) ^ (2 * (D + 2)) := by
    rw [Finset.sum_eq_single g₀]
    · have hg₀ : localPairFaulty g₀ = false := by
        simp only [localPairFaulty, g₀, ne_eq, not_true_eq_false, or_self, exists_false,
          decide_false]
      rw [ite_eq_left hg₀]
      unfold localPairWeight
      simp only [g₀, depolWeight, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← sq, ← pow_mul]
    · intro g _ hg
      refine ite_eq_right fun h => hg ?_
      rw [localPairFaulty, decide_eq_false_iff_not] at h
      push Not at h
      funext t
      exact Prod.ext (h t).1 (h t).2
    · intro h
      exact absurd (Finset.mem_univ g₀) h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]
    exact hfalse
  · simp only [↓reduceIte]
    have hsplit :
        (∑ g : Fin (D + 2) → PauliError × PauliError,
          if localPairFaulty g = true then localPairWeight lam g else 0) +
        (∑ g : Fin (D + 2) → PauliError × PauliError,
          if localPairFaulty g = false then localPairWeight lam g else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ g : Fin (D + 2) → PauliError × PauliError,
          (if localPairFaulty g = true then localPairWeight lam g else 0) +
            (if localPairFaulty g = false then localPairWeight lam g else 0) =
          localPairWeight lam g := by
        intro g
        cases localPairFaulty g <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          zero_add, add_zero]
      simp_rw [hterm]
      exact sum_localPairWeight lam
    linarith

private theorem sum_faultTrajectoryProb_pairCoordFaulty_eq {D M : ℕ} (lam : ℝ)
    (f : Fin M → Bool) :
    ∑ E ∈ Finset.univ.filter (fun E : FaultTrajectory D (M + M) => pairCoordFaulty E = f),
      faultTrajectoryProb lam E =
      bernoulliProb (1 - (1 - lam) ^ (2 * (D + 2))) M f := by
  rw [Finset.sum_filter]
  rw [← Fintype.sum_equiv (pairTrajEquiv D M).symm _ _ fun _ => rfl]
  have hrew : ∀ F : Fin M → Fin (D + 2) → PauliError × PauliError,
      (if pairCoordFaulty ((pairTrajEquiv D M).symm F) = f then
        faultTrajectoryProb lam ((pairTrajEquiv D M).symm F)
      else 0) =
      ∏ r : Fin M, if localPairFaulty (F r) = f r then localPairWeight lam (F r) else 0 := by
    intro F
    have hfault :
        pairCoordFaulty ((pairTrajEquiv D M).symm F) = fun r => localPairFaulty (F r) := by
      funext r
      have hr : pairTrajEquiv D M ((pairTrajEquiv D M).symm F) r = F r :=
        congrFun ((pairTrajEquiv D M).apply_symm_apply F) r
      simp only [pairCoordFaulty, localPairFaulty]
      rw [decide_eq_decide]
      refine exists_congr fun t => ?_
      have hrt : pairTrajEquiv D M ((pairTrajEquiv D M).symm F) r t = F r t := congrFun hr t
      have h1 : ((pairTrajEquiv D M).symm F) t ⟨r.val, by omega⟩ = (F r t).1 :=
        congrArg Prod.fst hrt
      have h2 : ((pairTrajEquiv D M).symm F) t ⟨M + r.val, by omega⟩ = (F r t).2 :=
        congrArg Prod.snd hrt
      rw [h1, h2]
    have hprob : faultTrajectoryProb lam ((pairTrajEquiv D M).symm F) =
        ∏ r : Fin M, localPairWeight lam (F r) := by
      unfold faultTrajectoryProb localPairWeight
      have hlayer : ∀ t : Fin (D + 2),
          (∏ q : Fin (M + M), depolWeight lam (((pairTrajEquiv D M).symm F) t q)) =
            ∏ r : Fin M, depolWeight lam (F r t).1 * depolWeight lam (F r t).2 := by
        intro t
        rw [Fin.prod_univ_add, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hr : pairTrajEquiv D M ((pairTrajEquiv D M).symm F) r t = F r t :=
          congrFun (congrFun ((pairTrajEquiv D M).apply_symm_apply F) r) t
        have h1 : ((pairTrajEquiv D M).symm F) t ⟨r.val, by omega⟩ = (F r t).1 :=
          congrArg Prod.fst hr
        have h2 : ((pairTrajEquiv D M).symm F) t ⟨M + r.val, by omega⟩ = (F r t).2 :=
          congrArg Prod.snd hr
        rw [← h1, ← h2]
        rfl
      calc ∏ t : Fin (D + 2), ∏ q : Fin (M + M), depolWeight lam (((pairTrajEquiv D M).symm F) t q)
          = ∏ t : Fin (D + 2), ∏ r : Fin M, depolWeight lam (F r t).1 * depolWeight lam (F r t).2 :=
            Finset.prod_congr rfl fun t _ => hlayer t
        _ = ∏ r : Fin M, ∏ t : Fin (D + 2),
              depolWeight lam (F r t).1 * depolWeight lam (F r t).2 :=
            Finset.prod_comm
    rw [hfault, hprob]
    by_cases hEq : (fun r => localPairFaulty (F r)) = f
    · rw [ite_eq_left hEq]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [ite_eq_left (congrFun hEq r)]
    · rw [ite_eq_right hEq]
      have hne : ∃ r : Fin M, localPairFaulty (F r) ≠ f r := by
        by_contra hall
        push Not at hall
        exact hEq (funext hall)
      obtain ⟨r, hr⟩ := hne
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)
  simp_rw [hrew]
  rw [← Fintype.prod_sum
    (fun (r : Fin M) (g : Fin (D + 2) → PauliError × PauliError) =>
      if localPairFaulty g = f r then localPairWeight lam g else 0)]
  unfold bernoulliProb
  exact Finset.prod_congr rfl fun r _ => sum_localPairWeight_eq_bool lam (f r)

/-- **Exact i.i.d. Bernoulli pushforward of per-pair fault indicators**: for any depth `D`, pair
count `M`, depolarizing rate `lam`, and decidable predicate `P` on `Fin M → Bool`, the total
fault-trajectory probability of `P (pairCoordFaulty E)` equals the exact product Bernoulli
probability of `P` with per-pair fault rate `1 - (1 - lam) ^ (2 * (D + 2))`. -/
theorem sum_faultTrajectoryProb_pairCoordFaulty {D M : ℕ} (lam : ℝ)
    (P : (Fin M → Bool) → Prop) [DecidablePred P] :
    ∑ E ∈ Finset.univ.filter (fun E : FaultTrajectory D (M + M) => P (pairCoordFaulty E)),
      faultTrajectoryProb lam E =
      ∑ f ∈ Finset.univ.filter P,
        bernoulliProb (1 - (1 - lam) ^ (2 * (D + 2))) M f := by
  have hmaps : ∀ E ∈ Finset.univ.filter (fun E : FaultTrajectory D (M + M) =>
      P (pairCoordFaulty E)), pairCoordFaulty E ∈ Finset.univ.filter P := by
    intro E hE
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hE).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hfilt :
      (Finset.univ.filter (fun E : FaultTrajectory D (M + M) => P (pairCoordFaulty E))).filter
        (fun E => pairCoordFaulty E = f) =
      Finset.univ.filter (fun E : FaultTrajectory D (M + M) => pairCoordFaulty E = f) := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hEf
    rw [hEf]
    exact (Finset.mem_filter.mp hf).2
  rw [hfilt]
  exact sum_faultTrajectoryProb_pairCoordFaulty_eq lam f

/-- **Block factorization of `bernoulliProb`**: splitting `Fin (a * b) → Bool` into `a` blocks of
size `b` along `finProdFinEquiv` factors `bernoulliProb q (a * b) f` into the product of the `a`
block Bernoulli weights. -/
theorem bernoulliProb_split (q : ℝ) (a b : ℕ) (f : Fin (a * b) → Bool) :
    bernoulliProb q (a * b) f =
      ∏ i : Fin a, bernoulliProb q b (fun j : Fin b =>
        f ⟨i.val * b + j.val, by
          have h1 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.isLt
          have h2 : i.val * b + j.val < i.val * b + b := Nat.add_lt_add_left j.isLt _
          linarith⟩) := by
  unfold bernoulliProb
  rw [← Fintype.prod_equiv finProdFinEquiv
    (fun p : Fin a × Fin b => if f (finProdFinEquiv p) then q else 1 - q)
    (fun r : Fin (a * b) => if f r then q else 1 - q) (fun _ => rfl)]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  have hfin : finProdFinEquiv (i, j) =
      ⟨i.val * b + j.val, by
        have h1 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.isLt
        have h2 : i.val * b + j.val < i.val * b + b := Nat.add_lt_add_left j.isLt _
        linarith⟩ := by
    apply Fin.ext
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  rw [hfin]

end Cslib.Quantum
