/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Complexity
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# Monotone Boolean matrix multiplication (schoolbook upper bound)

This module sets up `m × p × q` Boolean matrix multiplication over the canonical monotone Boolean
circuit basis `Cslib.Circuits.Monotone` (`const false`, `const true`, binary `∧`, binary `∨`),
together with the exact schoolbook upper bound:

* `idxA`, `idxB`, `outIdx`, `mkBoolMatMulInput`, `boolMatMulFn`: `m × p × q` Boolean matrix
  multiplication `(A ⊗ B)_{i, j} = ⋁_k (A_{i, k} ∧ B_{k, j})`.
* `boolMatMulCircuit`: explicit schoolbook circuit built via `Circuit.pi` with exactly
  `m * p * q` AND gates, `m * q * (p - 1)` OR gates, `0` constant gates, and total size
  `m * q * (2 * p - 1)` (`ecomplexity_boolMatMulFn_le`), matching the gate counts proved optimal
  in [Paterson1975] and [MehlhornGalil1976] (the matching lower bounds are not proved in this
  module).

## Main definitions

* `Cslib.Circuits.Monotone.MatrixMult.idxA`, `Cslib.Circuits.Monotone.MatrixMult.idxB`,
  `Cslib.Circuits.Monotone.MatrixMult.outIdx`,
  `Cslib.Circuits.Monotone.MatrixMult.mkBoolMatMulInput`,
  `Cslib.Circuits.Monotone.MatrixMult.boolMatMulFn`,
  `Cslib.Circuits.Monotone.MatrixMult.boolMatMulCircuit`

## Main results

* `Cslib.Circuits.Monotone.MatrixMult.boolMatMulCircuit_computes`,
  `Cslib.Circuits.Monotone.MatrixMult.boolMatMulCircuit_size`,
  `Cslib.Circuits.Monotone.MatrixMult.boolMatMulCircuit_andCost`,
  `Cslib.Circuits.Monotone.MatrixMult.boolMatMulCircuit_orCost`,
  `Cslib.Circuits.Monotone.MatrixMult.boolMatMulCircuit_binaryCost`,
  `Cslib.Circuits.Monotone.MatrixMult.ecomplexity_boolMatMulFn_le`

## References

* [M. S. Paterson, *Complexity of monotone networks for Boolean matrix product*][Paterson1975]
* [K. Mehlhorn and Z. Galil, *Monotone switching circuits and Boolean matrix
  product*][MehlhornGalil1976]
-/

public section

namespace Cslib.Circuits.Monotone

/-! ### Boolean matrix multiplication and exact schoolbook upper bound -/

namespace MatrixMult

/-- Input wire index of Boolean matrix entry `A_{i, k}` in an `m × p × q` product. -/
@[expose] def idxA (m p q : ℕ) (i : Fin m) (k : Fin p) : Fin (m * p + p * q) :=
  Fin.castAdd (p * q) (finProdFinEquiv (i, k))

/-- Input wire index of Boolean matrix entry `B_{k, j}` in an `m × p × q` product. -/
@[expose] def idxB (m p q : ℕ) (k : Fin p) (j : Fin q) : Fin (m * p + p * q) :=
  Fin.natAdd (m * p) (finProdFinEquiv (k, j))

/-- Output wire index of Boolean matrix entry `C_{i, j}` in an `m × q` product. -/
@[expose] def outIdx (m q : ℕ) (i : Fin m) (j : Fin q) : Fin (m * q) :=
  finProdFinEquiv (i, j)

theorem idxA_injective {m p q : ℕ} {i₁ i₂ : Fin m} {k₁ k₂ : Fin p}
    (h : idxA m p q i₁ k₁ = idxA m p q i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ :=
  Prod.mk.inj (finProdFinEquiv.injective (Fin.castAdd_injective (m * p) (p * q) h))

theorem idxB_injective {m p q : ℕ} {k₁ k₂ : Fin p} {j₁ j₂ : Fin q}
    (h : idxB m p q k₁ j₁ = idxB m p q k₂ j₂) : k₁ = k₂ ∧ j₁ = j₂ :=
  Prod.mk.inj (finProdFinEquiv.injective (Fin.natAdd_injective (p * q) (m * p) h))

theorem idxA_ne_idxB {m p q : ℕ} (i : Fin m) (k₁ k₂ : Fin p) (j : Fin q) :
    idxA m p q i k₁ ≠ idxB m p q k₂ j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [idxA, idxB, Fin.val_castAdd, Fin.val_natAdd] at hv
  have hlt := (finProdFinEquiv (i, k₁)).isLt
  omega

theorem outIdx_injective {m q : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin q}
    (h : outIdx m q i₁ j₁ = outIdx m q i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  Prod.mk.inj (finProdFinEquiv.injective h)

/-- Pack two Boolean matrices `A : Fin m → Fin p → Bool` and `B : Fin p → Fin q → Bool` into an
input vector `Fin (m * p + p * q) → Bool`. -/
@[expose] def mkBoolMatMulInput {m p q : ℕ} (A : Fin m → Fin p → Bool)
    (B : Fin p → Fin q → Bool) : Fin (m * p + p * q) → Bool :=
  Fin.append (fun idx => let (i, k) := finProdFinEquiv.symm idx; A i k)
    (fun idx => let (k, j) := finProdFinEquiv.symm idx; B k j)

@[simp] theorem mkBoolMatMulInput_idxA {m p q : ℕ} (A : Fin m → Fin p → Bool)
    (B : Fin p → Fin q → Bool) (i : Fin m) (k : Fin p) :
    mkBoolMatMulInput A B (idxA m p q i k) = A i k := by
  simp only [mkBoolMatMulInput, idxA, Fin.append_left, Equiv.symm_apply_apply]

@[simp] theorem mkBoolMatMulInput_idxB {m p q : ℕ} (A : Fin m → Fin p → Bool)
    (B : Fin p → Fin q → Bool) (k : Fin p) (j : Fin q) :
    mkBoolMatMulInput A B (idxB m p q k j) = B k j := by
  simp only [mkBoolMatMulInput, idxB, Fin.append_right, Equiv.symm_apply_apply]

/-- Every input wire `v : Fin (m * p + p * q)` is either `idxA m p q i k` or `idxB m p q k j`. -/
theorem eq_idxA_or_eq_idxB {m p q : ℕ} (v : Fin (m * p + p * q)) :
    (∃ i k, v = idxA m p q i k) ∨ (∃ k j, v = idxB m p q k j) := by
  refine Fin.addCases (fun a => Or.inl ?_) (fun b => Or.inr ?_) v
  · exact ⟨(finProdFinEquiv.symm a).1, (finProdFinEquiv.symm a).2, by
      simp only [idxA, Prod.mk.eta, Equiv.apply_symm_apply]⟩
  · exact ⟨(finProdFinEquiv.symm b).1, (finProdFinEquiv.symm b).2, by
      simp only [idxB, Prod.mk.eta, Equiv.apply_symm_apply]⟩

/-- The `m × p × q` Boolean matrix product
`(A ⊗ B)_{i, j} = ⋁_{k : Fin p} (A_{i, k} ∧ B_{k, j})`. -/
@[expose] def boolMatMulFn (m p q : ℕ) :
    (Fin (m * p + p * q) → Bool) → Fin (m * q) → Bool := fun x out =>
  let (i, j) := finProdFinEquiv.symm out
  decide (∃ k : Fin p, x (idxA m p q i k) = true ∧ x (idxB m p q k j) = true)

@[simp] theorem boolMatMulFn_outIdx {m p q : ℕ} (x : Fin (m * p + p * q) → Bool)
    (i : Fin m) (j : Fin q) :
    boolMatMulFn m p q x (outIdx m q i j) =
      decide (∃ k : Fin p, x (idxA m p q i k) = true ∧ x (idxB m p q k j) = true) := by
  simp [boolMatMulFn, outIdx]

theorem boolMatMulFn_outIdx_eq_true_iff {m p q : ℕ} (x : Fin (m * p + p * q) → Bool)
    (i : Fin m) (j : Fin q) :
    boolMatMulFn m p q x (outIdx m q i j) = true ↔
      ∃ k : Fin p, x (idxA m p q i k) = true ∧ x (idxB m p q k j) = true := by
  simp [boolMatMulFn_outIdx]

/-- Single-output schoolbook monotone circuit computing `⋁_{k < r + 1} (x (a k) ∧ x (b k))` using
exactly `r + 1` AND gates, `r` OR gates, and `0` constant gates (total size `2 * r + 1`). -/
private def innerProdCircuit {N : ℕ} :
    (r : ℕ) → (Fin (r + 1) → Fin N) → (Fin (r + 1) → Fin N) → Circuit signature N 1
  | 0, a, b =>
      { size := 1
        program := Program.empty.gate ⟨.and, ![.input (a 0), .input (b 0)]⟩
        outputs := fun _ => .gate ⟨0, by omega⟩ }
  | r + 1, a, b =>
      let prev := innerProdCircuit r (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
      let p1 := prev.program.gate ⟨.and, ![.input (a (Fin.last (r + 1))),
        .input (b (Fin.last (r + 1)))]⟩
      let p2 := p1.gate ⟨.or, ![(prev.outputs 0).castSucc, .gate (Fin.last prev.size)]⟩
      { size := prev.size + 2
        program := p2
        outputs := fun _ => .gate (Fin.last (prev.size + 1)) }

private theorem innerProdCircuit_size {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N) :
    (innerProdCircuit r a b).size = 2 * r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [innerProdCircuit, ih]
    omega

private theorem innerProdCircuit_andCost {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N) :
    (innerProdCircuit r a b).program.cost andCost = r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [innerProdCircuit]
    rw [Program.cost_gate, Program.cost_gate, ih]
    simp

private theorem innerProdCircuit_orCost {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N) :
    (innerProdCircuit r a b).program.cost orCost = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [innerProdCircuit]
    rw [Program.cost_gate, Program.cost_gate, ih]
    simp

private theorem innerProdCircuit_eval {N : ℕ} (r : ℕ) (a b : Fin (r + 1) → Fin N)
    (x : Fin N → Bool) :
    (innerProdCircuit r a b).eval interpretation x 0 =
      decide (∃ k : Fin (r + 1), x (a k) = true ∧ x (b k) = true) := by
  induction r with
  | zero =>
    change (Program.empty.gate _).eval interpretation x (Fin.last 0) = _
    rw [Program.eval_gate_last]
    change (x (a 0) && x (b 0)) = decide (∃ k : Fin 1, x (a k) = true ∧ x (b k) = true)
    cases ha : x (a 0) <;> cases hb : x (b 0) <;> simp [Fin.exists_fin_one, ha, hb]
  | succ r ih =>
    let prev := innerProdCircuit r (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
    have hprev : prev.eval interpretation x 0 =
        decide (∃ k : Fin (r + 1), x (a k.castSucc) = true ∧ x (b k.castSucc) = true) :=
      ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
    have hcur : (innerProdCircuit (r + 1) a b).eval interpretation x 0 =
        (prev.eval interpretation x 0 ||
          (x (a (Fin.last (r + 1))) && x (b (Fin.last (r + 1))))) := by
      change (innerProdCircuit (r + 1) a b).program.eval interpretation x
          (Fin.last (prev.size + 1)) = _
      dsimp only [innerProdCircuit]
      rw [Program.eval_gate_last]
      change
        (Wire.elim x
          ((prev.program.gate ⟨.and, ![.input (a (Fin.last (r + 1))),
            .input (b (Fin.last (r + 1)))]⟩).eval interpretation x)
          (prev.outputs 0).castSucc ||
        Wire.elim x
          ((prev.program.gate ⟨.and, ![.input (a (Fin.last (r + 1))),
            .input (b (Fin.last (r + 1)))]⟩).eval interpretation x)
          (.gate (Fin.last prev.size))) = _
      have hL : Wire.elim x
          ((prev.program.gate ⟨.and, ![.input (a (Fin.last (r + 1))),
            .input (b (Fin.last (r + 1)))]⟩).eval interpretation x)
          (prev.outputs 0).castSucc = prev.eval interpretation x 0 := by
        simpa only [Circuit.eval, Function.comp_apply, Program.trace] using
          Program.trace_gate_castSucc prev.program _ interpretation x (prev.outputs 0)
      have hR : Wire.elim x
          ((prev.program.gate ⟨.and, ![.input (a (Fin.last (r + 1))),
            .input (b (Fin.last (r + 1)))]⟩).eval interpretation x)
          (.gate (Fin.last prev.size)) =
            (x (a (Fin.last (r + 1))) && x (b (Fin.last (r + 1)))) := by
        simp only [Wire.elim_gate, Program.eval_gate_last]
        rfl
      rw [hL, hR]
    rw [hcur, hprev]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.exists_fin_succ']

/-- Explicit schoolbook monotone circuit computing `boolMatMulFn m p q` (`0 < p`) with exactly
`m * p * q` AND gates, `m * q * (p - 1)` OR gates, `0` constant gates, and total size
`m * q * (2 * p - 1)`. -/
def boolMatMulCircuit (m p q : ℕ) (hp : 0 < p) :
    Circuit signature (m * p + p * q) (m * q) :=
  Circuit.pi fun out =>
    let (i, j) := finProdFinEquiv.symm out
    innerProdCircuit (p - 1)
      (fun k => idxA m p q i (k.cast (Nat.sub_add_cancel hp)))
      (fun k => idxB m p q (k.cast (Nat.sub_add_cancel hp)) j)

theorem boolMatMulCircuit_size (m p q : ℕ) (hp : 0 < p) :
    (boolMatMulCircuit m p q hp).size = m * q * (2 * p - 1) := by
  unfold boolMatMulCircuit
  rw [Circuit.size_pi]
  have hterm : ∀ out : Fin (m * q),
      (innerProdCircuit (p - 1)
        (fun k => idxA m p q (finProdFinEquiv.symm out).1 (k.cast (Nat.sub_add_cancel hp)))
        (fun k => idxB m p q (k.cast (Nat.sub_add_cancel hp)) (finProdFinEquiv.symm out).2)).size =
        2 * p - 1 := by
    intro out
    rw [innerProdCircuit_size]
    omega
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem boolMatMulCircuit_andCost (m p q : ℕ) (hp : 0 < p) :
    (boolMatMulCircuit m p q hp).program.cost andCost = m * p * q := by
  unfold boolMatMulCircuit
  rw [Circuit.cost_program_pi]
  have hterm : ∀ out : Fin (m * q),
      (innerProdCircuit (p - 1)
        (fun k => idxA m p q (finProdFinEquiv.symm out).1 (k.cast (Nat.sub_add_cancel hp)))
        (fun k => idxB m p q (k.cast (Nat.sub_add_cancel hp))
          (finProdFinEquiv.symm out).2)).program.cost andCost = p := by
    intro out
    rw [innerProdCircuit_andCost]
    omega
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem boolMatMulCircuit_orCost (m p q : ℕ) (hp : 0 < p) :
    (boolMatMulCircuit m p q hp).program.cost orCost = m * q * (p - 1) := by
  unfold boolMatMulCircuit
  rw [Circuit.cost_program_pi]
  have hterm : ∀ out : Fin (m * q),
      (innerProdCircuit (p - 1)
        (fun k => idxA m p q (finProdFinEquiv.symm out).1 (k.cast (Nat.sub_add_cancel hp)))
        (fun k => idxB m p q (k.cast (Nat.sub_add_cancel hp))
          (finProdFinEquiv.symm out).2)).program.cost orCost = p - 1 := by
    intro out
    exact innerProdCircuit_orCost _ _ _
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem boolMatMulCircuit_binaryCost (m p q : ℕ) (hp : 0 < p) :
    (boolMatMulCircuit m p q hp).program.cost binaryCost = m * q * (2 * p - 1) := by
  rw [← Circuit.cost_andCost_add_cost_orCost, boolMatMulCircuit_andCost, boolMatMulCircuit_orCost]
  cases p with
  | zero => exact absurd hp (lt_irrefl 0)
  | succ p' =>
    simp only [Nat.add_sub_cancel]
    have h2 : 2 * (p' + 1) - 1 = (p' + 1) + p' := by omega
    rw [h2]
    ring

theorem boolMatMulCircuit_computes (m p q : ℕ) (hp : 0 < p) :
    (boolMatMulCircuit m p q hp).Computes interpretation (boolMatMulFn m p q) := by
  intro x
  funext out
  unfold boolMatMulCircuit
  rw [Circuit.eval_pi]
  dsimp only [boolMatMulFn]
  rw [innerProdCircuit_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k.cast (Nat.sub_add_cancel hp), hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k.cast (Nat.sub_add_cancel hp).symm, by simpa using hk⟩

/-- Upper bound: the monotone circuit complexity of `m × p × q` Boolean matrix multiplication
(`0 < p`) is at most `m * q * (2 * p - 1)`. -/
theorem ecomplexity_boolMatMulFn_le (m p q : ℕ) (hp : 0 < p) :
    ecomplexity interpretation (boolMatMulFn m p q) ≤ (m * q * (2 * p - 1) : ℕ) := by
  rw [← boolMatMulCircuit_size m p q hp]
  exact ecomplexity_le_of_computes
    (boolMatMulCircuit m p q hp) (boolMatMulCircuit_computes m p q hp)

end MatrixMult

end Cslib.Circuits.Monotone
