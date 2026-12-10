/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazAsymptotics
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazLowerBound
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazParams
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.TriangleDAG
import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exponentially Sharp Triangle-DAG Lower Bounds on Harnik–Raz Families

Defines the fan-in-2 Harnik–Raz YES/NO set pair `(hrYesSet ℓ, hrNoSet ℓ)` and combines the
fan-in-2 pointwise advantage lower bound (`harnikRaz_pointwise_advantage_kary`), the Hrubeš–Pudlák
circuit/Triangle-DAG conversions (`circuit_to_triangleDAG`, `triangleDAG_to_circuit`), a
self-contained fan-in-2 monotone DNF circuit construction witnessing non-emptiness of the
separating circuit set, and the asymptotic exponent bound (`harnikRaz_asymptotic_kary_lb`) to prove
that every Triangle-DAG covering `hrYesSet ℓ × hrNoSet ℓ` (`ℓ = hrEll 2 N`) has size at least
`(1 - q_2(ℓ)^{-2ℓ}) · 4^ℓ`, hence `log_2(minTriangleDAGSize) ≥ (1 / (4 √3) - ε) √N / log_2 N`
eventually [HarnikRaz2000], [HrubesPudlak2017], [HrubesPudlak2018].

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.hrYesSet`,
  `Cslib.Circuits.Monotone.RealWPluck.hrNoSet`: fan-in-2 Harnik–Raz YES and NO finite set families
  on `Fin (hrN 2 ℓ)`.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.hrYesSet_nonempty`,
  `Cslib.Circuits.Monotone.RealWPluck.hrNoSet_nonempty`,
  `Cslib.Circuits.Monotone.RealWPluck.hrYesSet_not_subset_hrNoSet`: non-emptiness and monotone
  separation of `(hrYesSet ℓ, hrNoSet ℓ)`.
* `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_triangleDAG_size_lb`: non-asymptotic Triangle-DAG
  size lower bound on `(hrYesSet ℓ, hrNoSet ℓ)`.
* `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_triangleDAG_asymptotic_lb`: asymptotic
  superpolynomial lower bound on `minTriangleDAGSize (hrYesSet (hrEll 2 N)) (hrNoSet (hrEll 2 N))`.

## References

* [D. Harnik and R. Raz, *Higher lower bounds on monotone size*][HarnikRaz2000]
* [P. Hrubeš and P. Pudlák, *Random formulas, monotone circuits, and
  interpolation*][HrubesPudlak2017]
* [P. Hrubeš and P. Pudlák, *A note on monotone real circuits*][HrubesPudlak2018]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open Cslib.Combinatorics.BernoulliSubset

/-! ### Harnik–Raz YES and NO Set Families -/

/-- Fan-in-2 Harnik–Raz YES family at parameter `ℓ`: all padded polynomial graphs
`padToN (hrN 2 ℓ) (hrGraph 2 ℓ P)` [HarnikRaz2000]. -/
@[expose] noncomputable def hrYesSet (ℓ : ℕ) : Finset (Finset (Fin (hrN 2 ℓ))) :=
  Finset.univ.image (fun P : Fin (hrD 2 ℓ) → Fin (hrQ 2 ℓ) => padToN (hrN 2 ℓ) (hrGraph 2 ℓ P))

/-- Fan-in-2 Harnik–Raz NO family at parameter `ℓ`: all subsets of `Fin (hrN 2 ℓ)` containing no
padded polynomial graph `padToN (hrN 2 ℓ) (hrGraph 2 ℓ P)` [HarnikRaz2000]. -/
@[expose] noncomputable def hrNoSet (ℓ : ℕ) : Finset (Finset (Fin (hrN 2 ℓ))) :=
  open Classical in
  Finset.univ.filter (fun y : Finset (Fin (hrN 2 ℓ)) =>
    ∀ P : Fin (hrD 2 ℓ) → Fin (hrQ 2 ℓ), ¬ padToN (hrN 2 ℓ) (hrGraph 2 ℓ P) ⊆ y)

/-- `hrYesSet ℓ` is nonempty for every `ℓ`. -/
theorem hrYesSet_nonempty (ℓ : ℕ) : (hrYesSet ℓ).Nonempty := by
  let P₀ : Fin (hrD 2 ℓ) → Fin (hrQ 2 ℓ) := fun _ => ⟨0, hrQ_pos 2 ℓ⟩
  exact ⟨padToN (hrN 2 ℓ) (hrGraph 2 ℓ P₀), Finset.mem_image.mpr ⟨P₀, Finset.mem_univ P₀, rfl⟩⟩

/-- `hrNoSet ℓ` is nonempty for every `ℓ ≥ 1` (witnessed by `∅`). -/
theorem hrNoSet_nonempty {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (hrNoSet ℓ).Nonempty := by
  classical
  refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, fun P hsub => ?_⟩⟩
  have hcard_pos : 0 < (hrGraph 2 ℓ P).card := by
    rw [hrGraph_card]
    unfold hrCol hrBits
    positivity
  obtain ⟨e, he⟩ := padToN_nonempty (m := hrCol 2 ℓ) (q := hrQ 2 ℓ) (N := hrN 2 ℓ)
    le_rfl (Finset.card_pos.mp hcard_pos)
  exact Finset.notMem_empty e (hsub he)

/-- No YES input in `hrYesSet ℓ` is a subset of any NO input in `hrNoSet ℓ`. -/
theorem hrYesSet_not_subset_hrNoSet (ℓ : ℕ) {x y : Finset (Fin (hrN 2 ℓ))}
    (hx : x ∈ hrYesSet ℓ) (hy : y ∈ hrNoSet ℓ) : ¬ x ⊆ y := by
  classical
  rcases Finset.mem_image.mp hx with ⟨P, _, rfl⟩
  exact (Finset.mem_filter.mp hy).right P

/-! ### Self-Contained Fan-In-2 Monotone DNF Circuit Construction -/

private def constCircuit2 (n : ℕ) (c : ℝ) : MonotoneRealCircuit 2 n 0 where
  gateFn g := Fin.elim0 g
  gateMono g := Fin.elim0 g
  gateIn g := Fin.elim0 g
  out := Wire.const c

private theorem constCircuit2_eval (n : ℕ) (c : ℝ) (z : Finset (Fin n)) :
    (constCircuit2 n c).eval z = c := rfl

private def inputCircuit2 (n : ℕ) (i : Fin n) : MonotoneRealCircuit 2 n 0 where
  gateFn g := Fin.elim0 g
  gateMono g := Fin.elim0 g
  gateIn g := Fin.elim0 g
  out := Wire.input i

private theorem inputCircuit2_eval (n : ℕ) (i : Fin n) (z : Finset (Fin n)) :
    (inputCircuit2 n i).eval z = if i ∈ z then 1 else 0 := rfl

private def liftWireLeft {n g g' : ℕ} (h : g ≤ g') : Wire n g → Wire n g'
  | Wire.const c => Wire.const c
  | Wire.input i => Wire.input i
  | Wire.gate j => Wire.gate ⟨j.val, lt_of_lt_of_le j.isLt h⟩

private def shiftWireRight {n : ℕ} (S₁ : ℕ) {g : ℕ} : Wire n g → Wire n (S₁ + g)
  | Wire.const c => Wire.const c
  | Wire.input i => Wire.input i
  | Wire.gate j => Wire.gate ⟨S₁ + j.val, Nat.add_lt_add_left j.isLt S₁⟩

private def combineCircuits2 {n S₁ S₂ : ℕ}
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : IsMonotoneGate 2 φ)
    (C₁ : MonotoneRealCircuit 2 n S₁) (C₂ : MonotoneRealCircuit 2 n S₂) :
    MonotoneRealCircuit 2 n (S₁ + S₂ + 1) where
  gateFn g :=
    if h1 : g.val < S₁ then C₁.gateFn ⟨g.val, h1⟩
    else if h2 : g.val < S₁ + S₂ then C₂.gateFn ⟨g.val - S₁, by omega⟩
    else φ
  gateMono g := by
    split_ifs with h1 h2
    · exact C₁.gateMono ⟨g.val, h1⟩
    · exact C₂.gateMono ⟨g.val - S₁, by omega⟩
    · exact hφ
  gateIn g j :=
    if h1 : g.val < S₁ then
      C₁.gateIn ⟨g.val, h1⟩ j
    else if h2 : g.val < S₁ + S₂ then
      liftWireLeft (by omega : S₁ + (g.val - S₁) ≤ g.val)
        (shiftWireRight S₁ (C₂.gateIn ⟨g.val - S₁, by omega⟩ j))
    else
      if j.val = 0 then
        liftWireLeft (by have := g.isLt; omega : S₁ ≤ g.val) C₁.out
      else
        liftWireLeft (by have := g.isLt; omega : S₁ + S₂ ≤ g.val) (shiftWireRight S₁ C₂.out)
  out := Wire.gate ⟨S₁ + S₂, Nat.lt_succ_self (S₁ + S₂)⟩

private theorem combineCircuits2_evalPrefix_left {n S₁ S₂ : ℕ}
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : IsMonotoneGate 2 φ)
    (C₁ : MonotoneRealCircuit 2 n S₁) (C₂ : MonotoneRealCircuit 2 n S₂)
    (z : Finset (Fin n)) :
    ∀ (m : ℕ) (hm : m ≤ S₁) (i : Fin m),
      (combineCircuits2 φ hφ C₁ C₂).evalPrefix z m (by omega) i = C₁.evalPrefix z m hm i := by
  intro m
  induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro hm i
    conv_lhs => unfold MonotoneRealCircuit.evalPrefix
    conv_rhs => unfold MonotoneRealCircuit.evalPrefix
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte]
      exact ih (Nat.le_of_succ_le hm) ⟨i.val, hi⟩
    · simp only [hi, ↓reduceDIte]
      have hm1 : m < S₁ := hm
      have hfn : (combineCircuits2 φ hφ C₁ C₂).gateFn ⟨m, by omega⟩ = C₁.gateFn ⟨m, hm1⟩ := by
        simp only [combineCircuits2, hm1, ↓reduceDIte]
      rw [hfn]
      congr 1
      ext j
      have hin :
          (combineCircuits2 φ hφ C₁ C₂).gateIn ⟨m, by omega⟩ j = C₁.gateIn ⟨m, hm1⟩ j := by
        simp only [combineCircuits2, hm1, ↓reduceDIte]
      rw [hin]
      cases C₁.gateIn ⟨m, hm1⟩ j with
      | const c => rfl
      | input idx => rfl
      | gate prev => exact ih (Nat.le_of_succ_le hm) prev

private theorem lift_shift_evalWire_eq {n S₁ S₂ : ℕ}
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : IsMonotoneGate 2 φ)
    (C₁ : MonotoneRealCircuit 2 n S₁) (C₂ : MonotoneRealCircuit 2 n S₂)
    (z : Finset (Fin n)) {m : ℕ} (hm : m + 1 ≤ S₂)
    (ih : ∀ i : Fin m, (combineCircuits2 φ hφ C₁ C₂).evalPrefix z (S₁ + m) (by omega)
      ⟨S₁ + i.val, Nat.add_lt_add_left i.isLt S₁⟩ = C₂.evalPrefix z m (Nat.le_of_succ_le hm) i)
    {m' : ℕ} (hm' : m' < S₂) (heq : m' = m) (h1 : S₁ + m' ≤ S₁ + m) (j : Fin 2) :
    (combineCircuits2 φ hφ C₁ C₂).evalWire z (by omega)
      (liftWireLeft h1 (shiftWireRight S₁ (C₂.gateIn ⟨m', hm'⟩ j))) =
    C₂.evalWire z (Nat.le_of_succ_le hm) (C₂.gateIn ⟨m, hm⟩ j) := by
  subst heq
  cases C₂.gateIn ⟨m', hm⟩ j with
  | const c => rfl
  | input idx => rfl
  | gate prev =>
    simp only [shiftWireRight, liftWireLeft]
    rw [evalWire_gate_eq_evalPrefix, evalWire_gate_eq_evalPrefix]
    exact ih prev

private theorem combineCircuits2_evalPrefix_right {n S₁ S₂ : ℕ}
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : IsMonotoneGate 2 φ)
    (C₁ : MonotoneRealCircuit 2 n S₁) (C₂ : MonotoneRealCircuit 2 n S₂)
    (z : Finset (Fin n)) :
    ∀ (m : ℕ) (hm : m ≤ S₂) (i : Fin m),
      (combineCircuits2 φ hφ C₁ C₂).evalPrefix z (S₁ + m) (by omega)
        ⟨S₁ + i.val, Nat.add_lt_add_left i.isLt S₁⟩ = C₂.evalPrefix z m hm i := by
  intro m
  induction m with
  | zero => intro _ i; exact Fin.elim0 i
  | succ m ih =>
    intro hm i
    by_cases hi : i.val < m
    · have hi' : S₁ + i.val < S₁ + m := Nat.add_lt_add_left hi S₁
      have hlhs :
          (combineCircuits2 φ hφ C₁ C₂).evalPrefix z (S₁ + (m + 1)) (by omega)
            ⟨S₁ + i.val, Nat.add_lt_add_left i.isLt S₁⟩ =
          (combineCircuits2 φ hφ C₁ C₂).evalPrefix z (S₁ + m) (by omega) ⟨S₁ + i.val, hi'⟩ :=
        (evalPrefix_eq (combineCircuits2 φ hφ C₁ C₂) z (by omega) (by omega)
          ⟨S₁ + i.val, hi'⟩).symm
      rw [hlhs, ih (Nat.le_of_succ_le hm) ⟨i.val, hi⟩]
      conv_rhs => unfold MonotoneRealCircuit.evalPrefix
      simp only [hi, ↓reduceDIte]
    · have him : i.val = m := by have := i.isLt; omega
      have hlt_S1 : ¬ (S₁ + m < S₁) := by omega
      have hlt_S12 : S₁ + m < S₁ + S₂ := by omega
      have hlhs :
          (combineCircuits2 φ hφ C₁ C₂).evalPrefix z (S₁ + (m + 1)) (by omega)
            ⟨S₁ + i.val, Nat.add_lt_add_left i.isLt S₁⟩ =
          (combineCircuits2 φ hφ C₁ C₂).gateFn ⟨S₁ + m, by omega⟩ (fun j =>
            (combineCircuits2 φ hφ C₁ C₂).evalWire z (by omega : S₁ + m ≤ S₁ + S₂ + 1)
              ((combineCircuits2 φ hφ C₁ C₂).gateIn ⟨S₁ + m, by omega⟩ j)) := by
        have hstep := evalPrefix_succ_last (combineCircuits2 φ hφ C₁ C₂) z (m := S₁ + m) (by omega)
        have hidx_eq : (⟨S₁ + i.val, Nat.add_lt_add_left i.isLt S₁⟩ : Fin (S₁ + (m + 1))) =
            ⟨S₁ + m, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx_eq]
        exact hstep
      rw [hlhs]
      have hrhs :
          C₂.evalPrefix z (m + 1) hm i =
          C₂.gateFn ⟨m, hm⟩
            (fun j => C₂.evalWire z (Nat.le_of_succ_le hm) (C₂.gateIn ⟨m, hm⟩ j)) := by
        have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; exact him)
        rw [hi_eq]
        exact evalPrefix_succ_last C₂ z hm
      rw [hrhs]
      have hfn :
          (combineCircuits2 φ hφ C₁ C₂).gateFn ⟨S₁ + m, by omega⟩ = C₂.gateFn ⟨m, hm⟩ := by
        simp only [combineCircuits2, hlt_S1, hlt_S12, ↓reduceDIte]
        congr 1
        apply Fin.ext
        dsimp only
        omega
      rw [hfn]
      congr 1
      ext j
      have hin :
          (combineCircuits2 φ hφ C₁ C₂).gateIn ⟨S₁ + m, by omega⟩ j =
          liftWireLeft (by omega : S₁ + (S₁ + m - S₁) ≤ S₁ + m)
            (shiftWireRight S₁ (C₂.gateIn ⟨S₁ + m - S₁, by omega⟩ j)) := by
        simp only [combineCircuits2, hlt_S1, hlt_S12, ↓reduceDIte]
      rw [hin]
      exact lift_shift_evalWire_eq φ hφ C₁ C₂ z hm (ih (Nat.le_of_succ_le hm)) _
        (Nat.add_sub_cancel_left S₁ m) _ j

private theorem combineCircuits2_eval {n S₁ S₂ : ℕ}
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : IsMonotoneGate 2 φ)
    (C₁ : MonotoneRealCircuit 2 n S₁) (C₂ : MonotoneRealCircuit 2 n S₂)
    (z : Finset (Fin n)) :
    (combineCircuits2 φ hφ C₁ C₂).eval z =
      φ (fun j => if j.val = 0 then C₁.eval z else C₂.eval z) := by
  unfold MonotoneRealCircuit.eval
  change (combineCircuits2 φ hφ C₁ C₂).evalWire z le_rfl
    (Wire.gate ⟨S₁ + S₂, Nat.lt_succ_self (S₁ + S₂)⟩) = _
  rw [evalWire_gate_eq_evalPrefix, evalPrefix_succ_last]
  have hnot1 : ¬ (S₁ + S₂ < S₁) := by omega
  have hnot2 : ¬ (S₁ + S₂ < S₁ + S₂) := by omega
  have hfn : (combineCircuits2 φ hφ C₁ C₂).gateFn ⟨S₁ + S₂, Nat.lt_succ_self _⟩ = φ := by
    simp only [combineCircuits2, hnot1, hnot2, ↓reduceDIte]
  rw [hfn]
  congr 1
  ext j
  have hin : (combineCircuits2 φ hφ C₁ C₂).gateIn ⟨S₁ + S₂, Nat.lt_succ_self _⟩ j =
      if j.val = 0 then
        liftWireLeft (by omega : S₁ ≤ S₁ + S₂) C₁.out
      else
        liftWireLeft (by omega : S₁ + S₂ ≤ S₁ + S₂) (shiftWireRight S₁ C₂.out) := by
    simp only [combineCircuits2, hnot1, hnot2, ↓reduceDIte]
  rw [hin]
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceIte]
    cases C₁.out with
    | const c => rfl
    | input idx => rfl
    | gate prev =>
      simp only [liftWireLeft]
      rw [evalWire_gate_eq_evalPrefix, evalWire_gate_eq_evalPrefix]
      have hle := (evalPrefix_eq (combineCircuits2 φ hφ C₁ C₂) z
        (m₁ := S₁) (m₂ := S₁ + S₂) (by omega) (by omega) prev).symm
      rw [hle]
      exact combineCircuits2_evalPrefix_left φ hφ C₁ C₂ z S₁ le_rfl prev
  · simp only [hj, ↓reduceIte]
    cases C₂.out with
    | const c => rfl
    | input idx => rfl
    | gate prev =>
      simp only [shiftWireRight, liftWireLeft]
      rw [evalWire_gate_eq_evalPrefix, evalWire_gate_eq_evalPrefix]
      exact combineCircuits2_evalPrefix_right φ hφ C₁ C₂ z S₂ le_rfl prev

private theorem exists_conj_circuit (n : ℕ) (x : Finset (Fin n)) :
    ∃ (S : ℕ) (C : MonotoneRealCircuit 2 n S),
      ∀ z : Finset (Fin n), C.eval z = if x ⊆ z then (1 : ℝ) else 0 := by
  induction x using Finset.induction_on with
  | empty =>
    refine ⟨0, constCircuit2 n 1, fun z => ?_⟩
    simp only [constCircuit2_eval, Finset.empty_subset, ↓reduceIte]
  | insert i x hi ih =>
    rcases ih with ⟨S, C, hC⟩
    let φmin : (Fin 2 → ℝ) → ℝ := fun v => min (v 0) (v 1)
    have hφmin : IsMonotoneGate 2 φmin := fun a b hab => min_le_min (hab 0) (hab 1)
    refine ⟨0 + S + 1, combineCircuits2 φmin hφmin (inputCircuit2 n i) C, fun z => ?_⟩
    rw [combineCircuits2_eval]
    dsimp only [φmin]
    have h0 : ((0 : Fin 2).val = 0) := rfl
    have h1 : ¬ ((1 : Fin 2).val = 0) := by decide
    simp only [h0, h1, ↓reduceIte, inputCircuit2_eval, hC]
    by_cases hiz : i ∈ z <;> by_cases hxz : x ⊆ z <;>
      simp [hiz, hxz, Finset.insert_subset_iff]

private theorem exists_separating_circuit {n : ℕ} (U V : Finset (Finset (Fin n)))
    (hsep : ∀ x ∈ U, ∀ y ∈ V, ¬ x ⊆ y) :
    ∃ (S : ℕ) (C : MonotoneRealCircuit 2 n S), Separates C U V := by
  have hdnf : ∀ W : Finset (Finset (Fin n)),
      ∃ (S : ℕ) (C : MonotoneRealCircuit 2 n S),
        ∀ z : Finset (Fin n), C.eval z = if ∃ x ∈ W, x ⊆ z then (1 : ℝ) else 0 := by
    intro W
    induction W using Finset.induction_on with
    | empty =>
      refine ⟨0, constCircuit2 n 0, fun z => ?_⟩
      simp only [constCircuit2_eval, Finset.notMem_empty, false_and, exists_false, ↓reduceIte]
    | insert x W hx ih =>
      rcases exists_conj_circuit n x with ⟨S₁, C₁, hC₁⟩
      rcases ih with ⟨S₂, C₂, hC₂⟩
      let φmax : (Fin 2 → ℝ) → ℝ := fun v => max (v 0) (v 1)
      have hφmax : IsMonotoneGate 2 φmax := fun a b hab => max_le_max (hab 0) (hab 1)
      refine ⟨S₁ + S₂ + 1, combineCircuits2 φmax hφmax C₁ C₂, fun z => ?_⟩
      rw [combineCircuits2_eval]
      dsimp only [φmax]
      have h0 : ((0 : Fin 2).val = 0) := rfl
      have h1 : ¬ ((1 : Fin 2).val = 0) := by decide
      simp only [h0, h1, ↓reduceIte, hC₁, hC₂]
      by_cases hxz : x ⊆ z <;> by_cases hWz : ∃ w ∈ W, w ⊆ z <;>
        simp [hxz, hWz]
  rcases hdnf U with ⟨S, C, hC⟩
  refine ⟨S, C, fun x hx y hy => ?_⟩
  rw [hC y, hC x]
  have hy_not : ¬ ∃ w ∈ U, w ⊆ y := by rintro ⟨w, hw, hsub⟩; exact hsep w hw y hy hsub
  have hx_yes : ∃ w ∈ U, w ⊆ x := ⟨x, hx, Finset.Subset.rfl⟩
  simp only [hy_not, hx_yes, ↓reduceIte]
  norm_num

/-- **Non-Asymptotic Triangle-DAG Lower Bound on the Harnik–Raz Family**
[HarnikRaz2000], [HrubesPudlak2017], [HrubesPudlak2018].
For every `N ≥ hrN 2 10` (`ℓ = hrEll 2 N`), every Triangle-DAG covering
`hrYesSet ℓ × hrNoSet ℓ` has size `S ≥ (1 - q_2(ℓ)^{-2ℓ}) · 4^ℓ`. -/
theorem harnikRaz_triangleDAG_size_lb {N S : ℕ} (hN : hrN 2 10 ≤ N)
    (T : TriangleDAG (hrN 2 (hrEll 2 N)) S (hrYesSet (hrEll 2 N)) (hrNoSet (hrEll 2 N))) :
    let ℓ := hrEll 2 N
    (1 - ((hrQ 2 ℓ : ℝ) ^ (hrD 2 ℓ))⁻¹) * (4 : ℝ) ^ ℓ ≤ (S : ℝ) := by
  classical
  intro ℓ
  have hmax : max 10 2 = 10 := by decide
  have hN' : hrN 2 (max 10 2) ≤ N := by rwa [hmax]
  have hℓ_ge : max 10 2 ≤ ℓ := (hrEll_spec le_rfl hN').left
  have hYes : (hrYesSet ℓ).Nonempty := hrYesSet_nonempty ℓ
  obtain ⟨C, hC_sep⟩ := triangleDAG_to_circuit T
  let τ : ℝ := (hrYesSet ℓ).inf' hYes C.eval
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_inf' hYes C.eval
  have hN_ℓ : hrN 2 (max 10 2) ≤ hrN 2 ℓ := hrN_mono_from le_rfl le_rfl hℓ_ge
  have hEll_eq : hrEll 2 (hrN 2 ℓ) = ℓ := hrEll_hrN le_rfl hℓ_ge
  have hP1 :
      hrPolyProb 2 ℓ (fun P => τ ≤ C.eval (padToN (hrN 2 ℓ) (hrGraph 2 ℓ P))) = 1 := by
    have hev :
        (fun P => τ ≤ C.eval (padToN (hrN 2 ℓ) (hrGraph 2 ℓ P))) = (fun _ => True) := by
      ext P
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      exact Finset.inf'_le C.eval (Finset.mem_image.mpr ⟨P, Finset.mem_univ P, rfl⟩)
    rw [hev, hrPolyProb_true]
  have hY_le :
      bernProb Finset.univ ((1 : ℝ) / 4)
        (fun Y : Finset (Fin (hrCol 2 ℓ) × Fin (hrQ 2 ℓ)) =>
          τ ≤ C.eval (padToN (hrN 2 ℓ) Y)) ≤
      ((hrQ 2 ℓ : ℝ) ^ (hrD 2 ℓ))⁻¹ := by
    have himp : ∀ Y : Finset (Fin (hrCol 2 ℓ) × Fin (hrQ 2 ℓ)),
        τ ≤ C.eval (padToN (hrN 2 ℓ) Y) →
        ∃ P : Fin (hrD 2 ℓ) → Fin (hrQ 2 ℓ), hrGraph 2 ℓ P ⊆ Y := by
      intro Y hτ
      have hnotNo : padToN (hrN 2 ℓ) Y ∉ hrNoSet ℓ := by
        intro hmem
        have hlt := hC_sep x₀ hx₀ (padToN (hrN 2 ℓ) Y) hmem
        linarith only [hτ, hx₀_eq, hlt]
      unfold hrNoSet at hnotNo
      rw [Finset.mem_filter] at hnotNo
      have hex : ∃ P : Fin (hrD 2 ℓ) → Fin (hrQ 2 ℓ),
          padToN (hrN 2 ℓ) (hrGraph 2 ℓ P) ⊆ padToN (hrN 2 ℓ) Y := by
        by_contra hall
        apply hnotNo
        refine ⟨Finset.mem_univ _, fun P hsub => hall ⟨P, hsub⟩⟩
      rcases hex with ⟨P, hsub⟩
      exact ⟨P, (padToN_subset_iff (hrQ_pos 2 ℓ) le_rfl _ _).mp hsub⟩
    exact (bernProb_mono (by norm_num) (by norm_num) fun Y _ => himp Y).trans
      (hrP2_no_sound le_rfl (by omega : 10 ≤ ℓ)).left
  have hadv := harnikRaz_pointwise_advantage_kary (k := 2) (N := hrN 2 ℓ) le_rfl hN_ℓ C τ
  rw [hEll_eq] at hadv
  have hle : 1 - ((hrQ 2 ℓ : ℝ) ^ (hrD 2 ℓ))⁻¹ ≤ (S : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ := by
    linarith only [hadv, hP1, hY_le]
  have hpos : (0 : ℝ) < (4 : ℝ) ^ ℓ := by positivity
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
  rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at hmul

/-- **Asymptotic Exponentially Sharp Triangle-DAG Lower Bound on the Harnik–Raz Family**
[HarnikRaz2000], [HrubesPudlak2017], [HrubesPudlak2018].
For every `ε > 0`, eventually as `N → ∞`:
`log_2(minTriangleDAGSize (hrYesSet (hrEll 2 N)) (hrNoSet (hrEll 2 N))) ≥
  (1 / (4√3) - ε) √N / log_2 N`. -/
theorem harnikRaz_triangleDAG_asymptotic_lb {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (1 / (4 * Real.sqrt 3) - ε) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤
        Real.logb 2
          (minTriangleDAGSize (hrYesSet (hrEll 2 N)) (hrNoSet (hrEll 2 N)) : ℝ) := by
  let δ : ℝ := 1 - (2 : ℝ) ^ (-(20 : ℤ))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    norm_num
  have hasymp := harnikRaz_asymptotic_kary_lb.right δ ε hδ_pos hε
  have hN_ge : ∀ᶠ N : ℕ in Filter.atTop, hrN 2 10 ≤ N := Filter.eventually_ge_atTop _
  filter_upwards [hasymp, hN_ge] with N hNa hN
  set ℓ := hrEll 2 N
  have hmax : max 10 2 = 10 := by decide
  have hℓ_ge : max 10 2 ≤ ℓ := (hrEll_spec le_rfl (by rwa [hmax])).left
  have hYes : (hrYesSet ℓ).Nonempty := hrYesSet_nonempty ℓ
  have hNo : (hrNoSet ℓ).Nonempty := hrNoSet_nonempty (by omega)
  have hSep : ∀ x ∈ hrYesSet ℓ, ∀ y ∈ hrNoSet ℓ, ¬ x ⊆ y :=
    fun _ hx _ hy => hrYesSet_not_subset_hrNoSet ℓ hx hy
  have hnonempty :
      { S : ℕ | Nonempty (TriangleDAG (hrN 2 ℓ) S (hrYesSet ℓ) (hrNoSet ℓ)) }.Nonempty := by
    obtain ⟨S₀, C₀, hC₀⟩ := exists_separating_circuit (hrYesSet ℓ) (hrNoSet ℓ) hSep
    obtain ⟨S', _, hTD'⟩ := circuit_to_triangleDAG hYes hNo S₀ ⟨C₀, hC₀⟩
    exact ⟨S', hTD'⟩
  obtain ⟨T_min⟩ := Nat.sInf_mem hnonempty
  have hlb1 := harnikRaz_triangleDAG_size_lb hN T_min
  have h20 := (hrP2_no_sound le_rfl (by omega : 10 ≤ ℓ)).right
  have hlb2 : δ * (4 : ℝ) ^ ℓ ≤ (minTriangleDAGSize (hrYesSet ℓ) (hrNoSet ℓ) : ℝ) := by
    have h1 : δ * (4 : ℝ) ^ ℓ ≤ (1 - ((hrQ 2 ℓ : ℝ) ^ (hrD 2 ℓ))⁻¹) * (4 : ℝ) ^ ℓ :=
      mul_le_mul_of_nonneg_right (by dsimp only [δ]; linarith only [h20]) (by positivity)
    exact le_trans h1 hlb1
  have hlog_mono :
      Real.logb 2 (δ * (4 : ℝ) ^ ℓ) ≤
        Real.logb 2 (minTriangleDAGSize (hrYesSet ℓ) (hrNoSet ℓ) : ℝ) := by
    unfold Real.logb
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hlb2)
      (le_of_lt (Real.log_pos (by norm_num)))
  exact le_trans hNa.left hlog_mono

end Cslib.Circuits.Monotone.RealWPluck
