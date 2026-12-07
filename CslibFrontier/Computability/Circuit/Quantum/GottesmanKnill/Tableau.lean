/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.PauliGroup
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel

/-!
# Stabilizer–destabilizer tableau algebra (CHP formalism)

This module formalizes the `2n × (2n + 1)` binary stabilizer–destabilizer tableau of
[Gottesman1998] (§2–3) and [AaronsonGottesman2004] (§III) over `𝔽₂`
(`BooleanRing Bool`), together with exact modulo-4 Pauli phase accumulation (`rowsum`),
symplectic group invariance (`Sp(2n, 𝔽₂)`), and computable measurement updates. Lowering the
computable CHP simulator onto canonical `WordRAM` or `MultiTapeTM` for machine-checked running-time
bounds (and `⊕L` membership, [AaronsonGottesman2004], Theorem 2).

Each row `(x, z, r) : PauliRow n` encodes `(-1)^r ⊗_{j=0}^{n-1} i^{x_j z_j} X_j^{x_j} Z_j^{z_j}`
in the `Y = i X Z` convention. Two rows commute iff `sympInner p q = p.x ⬝ᵥ q.z + p.z ⬝ᵥ q.x`
vanishes. A valid tableau `T : Tableau n` stores `n` destabilizers and `n` stabilizers whose
`2n × 2n` binary check matrix lies in `Sp(2n, 𝔽₂)`:
`T.toSympMatrix * sympForm n * T.toSympMatrixᵀ = sympForm n`.

## Main definitions

* `Cslib.Quantum.GottesmanKnill.PauliRow`, `Cslib.Quantum.GottesmanKnill.sympInner`:
  signed binary Pauli rows and their `𝔽₂`-symplectic inner product.
* `Cslib.Quantum.GottesmanKnill.phaseG`, `Cslib.Quantum.GottesmanKnill.rowsumPhase`,
  `Cslib.Quantum.GottesmanKnill.rowsum`: exact modulo-4 Pauli multiplication.
* `Cslib.Quantum.GottesmanKnill.Tableau`, `Cslib.Quantum.GottesmanKnill.Tableau.IsValid`,
  `Cslib.Quantum.GottesmanKnill.sympForm`, `Cslib.Quantum.GottesmanKnill.Tableau.toSympMatrix`:
  the `2n × (2n + 1)` tableau and its `Sp(2n, 𝔽₂)` characterization.
* `Cslib.Quantum.GottesmanKnill.CliffordOp`, `Cslib.Quantum.GottesmanKnill.applyOpRow`,
  `Cslib.Quantum.GottesmanKnill.applyOp`, `Cslib.Quantum.GottesmanKnill.applyOps`:
  elementary Clifford gates and tableau evolution.
* `Cslib.Quantum.GottesmanKnill.firstAnticommutingStab`,
  `Cslib.Quantum.GottesmanKnill.rowsumSubset`, `Cslib.Quantum.GottesmanKnill.deterministicAcc`,
  `Cslib.Quantum.GottesmanKnill.deterministicSign`,
  `Cslib.Quantum.GottesmanKnill.measureUpdateRandom`:
  deterministic and random measurement update primitives.

## Main results

* `Cslib.Quantum.GottesmanKnill.phaseG_cocycle`,
  `Cslib.Quantum.GottesmanKnill.rowsumPhase_even_of_commute`,
  `Cslib.Quantum.GottesmanKnill.rowsum_assoc_of_commute`:
  modulo-4 cocycle and associativity of `rowsum` on commuting rows.
* `Cslib.Quantum.GottesmanKnill.Tableau.isValid_iff_sympMatrix`,
  `Cslib.Quantum.GottesmanKnill.Tableau.IsValid.sympMatrix_transpose_mul`,
  `Cslib.Quantum.GottesmanKnill.Tableau.IsValid.eq_zero_of_sympInner_all_false`:
  `Sp(2n, 𝔽₂)` characterization and symplectic non-degeneracy.
* `Cslib.Quantum.GottesmanKnill.sympInner_applyOpRow`,
  `Cslib.Quantum.GottesmanKnill.applyOp_isValid`,
  `Cslib.Quantum.GottesmanKnill.applyOps_isValid`:
  Clifford invariance of symplectic inner products and tableau validity.
* `Cslib.Quantum.GottesmanKnill.deterministicAcc_eq_singleZSign`,
  `Cslib.Quantum.GottesmanKnill.measureUpdateRandom_isValid`:
  deterministic Z-reconstruction and validity of random measurement updates.

## References

* [D. Gottesman, *The Heisenberg Representation of Quantum Computers*][Gottesman1998]
* [S. Aaronson and D. Gottesman, *Improved Simulation of Stabilizer Circuits*,
  Phys. Rev. A 70, 052328 (2004)][AaronsonGottesman2004]
-/

public section

open Matrix

namespace Cslib.Quantum.GottesmanKnill

variable {n : ℕ}

/-! ### Signed binary Pauli rows -/

/-- A signed `n`-qubit Pauli row `(x, z, r)` encoding the Hermitian operator
`(-1)^r ⊗_j i^{x_j z_j} X_j^{x_j} Z_j^{z_j}`. -/
@[ext]
structure PauliRow (n : ℕ) where
  /-- The `X`-part bit vector. -/
  x : Fin n → Bool
  /-- The `Z`-part bit vector. -/
  z : Fin n → Bool
  /-- The sign bit (`false` for `+1`, `true` for `-1`). -/
  r : Bool
  deriving DecidableEq

namespace PauliRow

/-- The identity Pauli row `+I`. -/
@[expose] def id : PauliRow n := ⟨0, 0, false⟩

/-- Negation of a Pauli row (`-P`). -/
@[expose] def neg (p : PauliRow n) : PauliRow n := ⟨p.x, p.z, !p.r⟩

/-- The single-qubit Pauli `+X_a`. -/
@[expose] def singleX (a : Fin n) : PauliRow n := ⟨fun j => decide (j = a), 0, false⟩

/-- The single-qubit Pauli `+Z_a`. -/
@[expose] def singleZ (a : Fin n) : PauliRow n := ⟨0, fun j => decide (j = a), false⟩

/-- The signed single-qubit Pauli `(-1)^r Z_a`. -/
@[expose] def singleZSign (a : Fin n) (r : Bool) : PauliRow n := ⟨0, fun j => decide (j = a), r⟩

/-- Forgetful map into `Cslib.Quantum.PauliGroup (Fin n)`. -/
@[expose] def toPauliGroup (p : PauliRow n) : PauliGroup (Fin n) := ⟨p.r, p.x, p.z⟩

@[simp] theorem id_x : (PauliRow.id (n := n)).x = 0 := rfl
@[simp] theorem id_z : (PauliRow.id (n := n)).z = 0 := rfl
@[simp] theorem id_r : (PauliRow.id (n := n)).r = false := rfl
@[simp] theorem neg_x (p : PauliRow n) : p.neg.x = p.x := rfl
@[simp] theorem neg_z (p : PauliRow n) : p.neg.z = p.z := rfl
@[simp] theorem neg_r (p : PauliRow n) : p.neg.r = !p.r := rfl
@[simp] theorem singleX_x (a j : Fin n) : (singleX a).x j = decide (j = a) := rfl
@[simp] theorem singleX_z (a : Fin n) : (singleX a).z = 0 := rfl
@[simp] theorem singleX_r (a : Fin n) : (singleX a).r = false := rfl
@[simp] theorem singleZ_x (a : Fin n) : (singleZ a).x = 0 := rfl
@[simp] theorem singleZ_z (a j : Fin n) : (singleZ a).z j = decide (j = a) := rfl
@[simp] theorem singleZ_r (a : Fin n) : (singleZ a).r = false := rfl
@[simp] theorem singleZSign_x (a : Fin n) (r : Bool) : (singleZSign a r).x = 0 := rfl
@[simp] theorem singleZSign_z (a : Fin n) (r : Bool) (j : Fin n) :
    (singleZSign a r).z j = decide (j = a) := rfl
@[simp] theorem singleZSign_r (a : Fin n) (r : Bool) : (singleZSign a r).r = r := rfl

end PauliRow

/-! ### Symplectic inner product over `𝔽₂` -/

/-- The symplectic inner product `p.x · q.z + p.z · q.x` over `𝔽₂` (`BooleanRing Bool`).
It equals `false` iff `p` and `q` commute, and `true` iff they anticommute. -/
@[expose] def sympInner (p q : PauliRow n) : Bool := p.x ⬝ᵥ q.z + p.z ⬝ᵥ q.x

private theorem bool_mul_true (b : Bool) : b * true = b := mul_one b
private theorem true_mul_bool (b : Bool) : true * b = b := one_mul b
private theorem bool_mul_false (b : Bool) : b * false = 0 := mul_zero b
private theorem false_mul_bool (b : Bool) : false * b = 0 := zero_mul b

private theorem dotProduct_single (v : Fin n → Bool) (a : Fin n) :
    v ⬝ᵥ (fun j => decide (j = a)) = v a := by
  unfold dotProduct
  rw [Finset.sum_eq_single a]
  · simp only [decide_true, bool_mul_true]
  · intro b _ hba; simp only [decide_eq_false hba, bool_mul_false]
  · exact fun ha => absurd (Finset.mem_univ a) ha

@[simp] theorem sympInner_self (p : PauliRow n) : sympInner p p = false := by
  unfold sympInner; rw [dotProduct_comm p.z p.x]; exact BooleanRing.add_self _

theorem sympInner_comm (p q : PauliRow n) : sympInner p q = sympInner q p := by
  unfold sympInner; rw [dotProduct_comm p.x q.z, dotProduct_comm p.z q.x, add_comm]

@[simp] theorem sympInner_id_left (p : PauliRow n) : sympInner PauliRow.id p = false := by
  simp only [sympInner, PauliRow.id_x, PauliRow.id_z, zero_dotProduct, add_zero]; rfl

@[simp] theorem sympInner_id_right (p : PauliRow n) : sympInner p PauliRow.id = false := by
  rw [sympInner_comm, sympInner_id_left]

@[simp] theorem sympInner_neg_left (p q : PauliRow n) : sympInner p.neg q = sympInner p q := rfl

@[simp] theorem sympInner_neg_right (p q : PauliRow n) : sympInner p q.neg = sympInner p q := rfl

@[simp] theorem sympInner_singleZ (p : PauliRow n) (a : Fin n) :
    sympInner p (PauliRow.singleZ a) = p.x a := by
  unfold sympInner; simp only [PauliRow.singleZ, dotProduct_zero, add_zero]
  exact dotProduct_single p.x a

@[simp] theorem sympInner_singleZSign (p : PauliRow n) (a : Fin n) (r : Bool) :
    sympInner p (PauliRow.singleZSign a r) = p.x a := by
  unfold sympInner; simp only [PauliRow.singleZSign, dotProduct_zero, add_zero]
  exact dotProduct_single p.x a

@[simp] theorem sympInner_singleX (p : PauliRow n) (a : Fin n) :
    sympInner p (PauliRow.singleX a) = p.z a := by
  unfold sympInner; simp only [PauliRow.singleX, dotProduct_zero, zero_add]
  exact dotProduct_single p.z a

/-! ### Exact modulo-4 Pauli phase `phaseG` and `rowsum` -/

/-- Exact single-qubit Aaronson–Gottesman modulo-4 phase exponent `g(x₁, z₁, x₂, z₂) ∈ ℤ/4ℤ`
such that `(i^{x₁ z₁} X^{x₁} Z^{z₁})(i^{x₂ z₂} X^{x₂} Z^{z₂}) = i^{g} (i^{x' z'} X^{x'} Z^{z'})`
with `x' = x₁ ^^ x₂` and `z' = z₁ ^^ z₂`. -/
@[expose] def phaseG (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | _, _, _, _ => 0

theorem phaseG_self (x z : Bool) : phaseG x z x z = 0 := by
  cases x <;> cases z <;> rfl

theorem phaseG_anti (x₁ z₁ x₂ z₂ : Bool) :
    phaseG x₂ z₂ x₁ z₁ = -phaseG x₁ z₁ x₂ z₂ := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;> decide

theorem phaseG_mod_two (x₁ z₁ x₂ z₂ : Bool) :
    2 * phaseG x₁ z₁ x₂ z₂ = if (x₁ && z₂) ^^ (z₁ && x₂) then 2 else 0 := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;> decide

theorem phaseG_cocycle (x₁ z₁ x₂ z₂ x₃ z₃ : Bool) :
    phaseG x₁ z₁ x₂ z₂ + phaseG (x₁ ^^ x₂) (z₁ ^^ z₂) x₃ z₃ =
      phaseG x₂ z₂ x₃ z₃ + phaseG x₁ z₁ (x₂ ^^ x₃) (z₂ ^^ z₃) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;> cases x₃ <;> cases z₃ <;> decide

/-- Total modulo-4 phase exponent for the product of two Pauli rows. -/
@[expose] def rowsumPhase (p q : PauliRow n) : ZMod 4 :=
  (if p.r then 2 else 0) + (if q.r then 2 else 0) +
    ∑ j : Fin n, phaseG (p.x j) (p.z j) (q.x j) (q.z j)

private def boolToZMod4 (b : Bool) : ZMod 4 := if b then 2 else 0

private theorem boolToZMod4_add (a b : Bool) :
    boolToZMod4 (a + b) = boolToZMod4 a + boolToZMod4 b := by
  cases a <;> cases b <;> decide

private theorem boolToZMod4_sum {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    boolToZMod4 (∑ i ∈ s, f i) = ∑ i ∈ s, boolToZMod4 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, boolToZMod4_add, ih]

private theorem two_mul_boolToZMod4 (b : Bool) : (2 : ZMod 4) * (if b then 2 else 0) = 0 := by
  cases b <;> decide

private theorem two_mul_rowsumPhase (p q : PauliRow n) :
    2 * rowsumPhase p q = if sympInner p q then 2 else 0 := by
  unfold rowsumPhase
  rw [mul_add, mul_add, two_mul_boolToZMod4, two_mul_boolToZMod4, zero_add, zero_add,
    Finset.mul_sum]
  have hterm :
      (∑ j : Fin n, (2 : ZMod 4) * phaseG (p.x j) (p.z j) (q.x j) (q.z j)) =
        ∑ j : Fin n, boolToZMod4 ((p.x j * q.z j) + (p.z j * q.x j)) :=
    Finset.sum_congr rfl fun j _ => phaseG_mod_two (p.x j) (p.z j) (q.x j) (q.z j)
  rw [hterm, ← boolToZMod4_sum]
  change boolToZMod4 (∑ j : Fin n, (p.x j * q.z j + p.z j * q.x j)) = boolToZMod4 (sympInner p q)
  rw [Finset.sum_add_distrib]
  rfl

private theorem zmod4_eq_zero_or_two_of_two_mul :
    ∀ z : ZMod 4, 2 * z = 0 → z = 0 ∨ z = 2 := by
  decide

theorem rowsumPhase_even_of_commute {p q : PauliRow n} (h : sympInner p q = false) :
    rowsumPhase p q = 0 ∨ rowsumPhase p q = 2 := by
  apply zmod4_eq_zero_or_two_of_two_mul
  rw [two_mul_rowsumPhase, h]; rfl

/-- Product of two Pauli rows via exact Aaronson–Gottesman modulo-4 phase tracking.
When `p` and `q` commute, `rowsum p q` represents the exact product `P · Q`. -/
@[expose] def rowsum (p q : PauliRow n) : PauliRow n :=
  ⟨p.x + q.x, p.z + q.z, decide (rowsumPhase p q = 2)⟩

@[simp] theorem rowsum_x (p q : PauliRow n) : (rowsum p q).x = p.x + q.x := rfl
@[simp] theorem rowsum_z (p q : PauliRow n) : (rowsum p q).z = p.z + q.z := rfl
theorem rowsum_r (p q : PauliRow n) : (rowsum p q).r = decide (rowsumPhase p q = 2) := rfl

private theorem phaseG_false_left (x z : Bool) : phaseG false false x z = 0 := by
  cases x <;> cases z <;> rfl

private theorem phaseG_false_right (x z : Bool) : phaseG x z false false = 0 := by
  cases x <;> cases z <;> rfl

theorem rowsum_id_left (p : PauliRow n) : rowsum PauliRow.id p = p := by
  ext j
  · simp only [rowsum_x, PauliRow.id_x, zero_add]
  · simp only [rowsum_z, PauliRow.id_z, zero_add]
  · have hsum : (∑ j : Fin n, phaseG false false (p.x j) (p.z j)) = 0 := by
      simp only [phaseG_false_left, Finset.sum_const_zero]
    change decide ((0 : ZMod 4) + (if p.r then 2 else 0) +
      ∑ j : Fin n, phaseG false false (p.x j) (p.z j) = 2) = p.r
    rw [hsum, zero_add, add_zero]; cases p.r <;> decide

theorem rowsum_id_right (p : PauliRow n) : rowsum p PauliRow.id = p := by
  ext j
  · simp only [rowsum_x, PauliRow.id_x, add_zero]
  · simp only [rowsum_z, PauliRow.id_z, add_zero]
  · have hsum : (∑ j : Fin n, phaseG (p.x j) (p.z j) false false) = 0 := by
      simp only [phaseG_false_right, Finset.sum_const_zero]
    change decide ((if p.r then 2 else 0) + (0 : ZMod 4) +
      ∑ j : Fin n, phaseG (p.x j) (p.z j) false false = 2) = p.r
    rw [hsum, add_zero, add_zero]; cases p.r <;> decide

theorem rowsum_self (p : PauliRow n) : rowsum p p = PauliRow.id := by
  ext j
  · simp only [rowsum_x, Cslib.BitString.add_self, PauliRow.id_x]
  · simp only [rowsum_z, Cslib.BitString.add_self, PauliRow.id_z]
  · simp only [rowsum_r, rowsumPhase, phaseG_self, Finset.sum_const_zero, add_zero, PauliRow.id_r]
    cases p.r <;> decide

theorem rowsum_comm_of_commute {p q : PauliRow n} (h : sympInner p q = false) :
    rowsum p q = rowsum q p := by
  have hphase : rowsumPhase p q = rowsumPhase q p := by
    apply sub_eq_zero.mp
    have hdiff :
        rowsumPhase p q - rowsumPhase q p =
          2 * ∑ j : Fin n, phaseG (p.x j) (p.z j) (q.x j) (q.z j) := by
      rw [Finset.mul_sum]
      calc
        rowsumPhase p q - rowsumPhase q p
          = ∑ j : Fin n, (phaseG (p.x j) (p.z j) (q.x j) (q.z j) -
              phaseG (q.x j) (q.z j) (p.x j) (p.z j)) := by
            unfold rowsumPhase; rw [Finset.sum_sub_distrib]; abel
        _ = ∑ j : Fin n, 2 * phaseG (p.x j) (p.z j) (q.x j) (q.z j) :=
            Finset.sum_congr rfl fun j _ => by
              rw [phaseG_anti (p.x j) (p.z j) (q.x j) (q.z j), sub_neg_eq_add, two_mul]
    rw [hdiff]
    have h2m := two_mul_rowsumPhase p q
    rw [h] at h2m
    unfold rowsumPhase at h2m
    rwa [mul_add, mul_add, two_mul_boolToZMod4, two_mul_boolToZMod4, zero_add, zero_add] at h2m
  ext j
  · simp only [rowsum_x, Pi.add_apply, add_comm]
  · simp only [rowsum_z, Pi.add_apply, add_comm]
  · simp only [rowsum_r, hphase]

theorem sympInner_rowsum_left (p q r : PauliRow n) :
    sympInner (rowsum p q) r = (sympInner p r ^^ sympInner q r) := by
  change (p.x + q.x) ⬝ᵥ r.z + (p.z + q.z) ⬝ᵥ r.x =
    (p.x ⬝ᵥ r.z + p.z ⬝ᵥ r.x) + (q.x ⬝ᵥ r.z + q.z ⬝ᵥ r.x)
  rw [add_dotProduct, add_dotProduct]; abel

theorem sympInner_rowsum_right (p q r : PauliRow n) :
    sympInner p (rowsum q r) = (sympInner p q ^^ sympInner p r) := by
  rw [sympInner_comm, sympInner_rowsum_left, sympInner_comm q p, sympInner_comm r p]

private theorem if_decide_eq_two_of_even {z : ZMod 4} (hz : z = 0 ∨ z = 2) :
    (if decide (z = 2) then (2 : ZMod 4) else 0) = z := by
  rcases hz with rfl | rfl <;> decide

theorem rowsum_assoc_of_commute {p q r : PauliRow n}
    (hpq : sympInner p q = false) (hqr : sympInner q r = false) :
    rowsum (rowsum p q) r = rowsum p (rowsum q r) := by
  have hL : (if (rowsum p q).r then (2 : ZMod 4) else 0) = rowsumPhase p q :=
    if_decide_eq_two_of_even (rowsumPhase_even_of_commute hpq)
  have hR : (if (rowsum q r).r then (2 : ZMod 4) else 0) = rowsumPhase q r :=
    if_decide_eq_two_of_even (rowsumPhase_even_of_commute hqr)
  have hphase : rowsumPhase (rowsum p q) r = rowsumPhase p (rowsum q r) := by
    unfold rowsumPhase; rw [hL, hR]; unfold rowsumPhase
    set g1 := ∑ j : Fin n, phaseG (p.x j) (p.z j) (q.x j) (q.z j)
    set g2 := ∑ j : Fin n, phaseG ((rowsum p q).x j) ((rowsum p q).z j) (r.x j) (r.z j)
    set g3 := ∑ j : Fin n, phaseG (q.x j) (q.z j) (r.x j) (r.z j)
    set g4 := ∑ j : Fin n, phaseG (p.x j) (p.z j) ((rowsum q r).x j) ((rowsum q r).z j)
    have hsum : g1 + g2 = g3 + g4 := by
      simp only [g1, g2, g3, g4, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ =>
        phaseG_cocycle (p.x j) (p.z j) (q.x j) (q.z j) (r.x j) (r.z j)
    calc
      (if p.r then 2 else 0) + (if q.r then 2 else 0) + g1 + (if r.r then 2 else 0) + g2
        = (if p.r then 2 else 0) + (if q.r then 2 else 0) + (if r.r then 2 else 0) + (g1 + g2) :=
          by abel
      _ = (if p.r then 2 else 0) + (if q.r then 2 else 0) + (if r.r then 2 else 0) + (g3 + g4) :=
          by rw [hsum]
      _ = (if p.r then 2 else 0) +
            ((if q.r then 2 else 0) + (if r.r then 2 else 0) + g3) + g4 := by abel
  ext j
  · simp only [rowsum_x, Pi.add_apply, add_assoc]
  · simp only [rowsum_z, Pi.add_apply, add_assoc]
  · simp only [rowsum_r, hphase]

/-! ### Aaronson–Gottesman `2n × (2n + 1)` Tableau and `Sp(2n, 𝔽₂)` -/

/-- The `2n × (2n + 1)` stabilizer–destabilizer tableau on `n` qubits. -/
@[ext]
structure Tableau (n : ℕ) where
  /-- The `n` destabilizer rows. -/
  destab : Fin n → PauliRow n
  /-- The `n` stabilizer rows. -/
  stab : Fin n → PauliRow n
  deriving DecidableEq

/-- The standard symplectic form `Ω = [[0, I], [I, 0]]` on `𝔽₂^{2n}`. -/
@[expose] def sympForm (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) Bool :=
  Matrix.of fun r c =>
    match r, c with
    | Sum.inl i, Sum.inr j => decide (i = j)
    | Sum.inr i, Sum.inl j => decide (i = j)
    | _, _ => false

@[simp] theorem sympForm_apply (n : ℕ) (r c : Fin n ⊕ Fin n) :
    sympForm n r c =
      match r, c with
      | Sum.inl i, Sum.inr j => decide (i = j)
      | Sum.inr i, Sum.inl j => decide (i = j)
      | _, _ => false :=
  rfl

namespace Tableau

/-- The initial tableau representing `|0^n⟩`: destabilizers `+X_j` and stabilizers `+Z_j`. -/
@[expose] def init (n : ℕ) : Tableau n := ⟨PauliRow.singleX, PauliRow.singleZ⟩

/-- The computational-basis tableau representing `|x⟩`: destabilizers `+X_j` and
stabilizers `(-1)^{x_j} Z_j`. -/
@[expose] def initBasis (x : Fin n → Bool) : Tableau n :=
  ⟨PauliRow.singleX, fun j => PauliRow.singleZSign j (x j)⟩

/-- Canonical commutation relations characterizing a valid stabilizer–destabilizer tableau. -/
structure IsValid (T : Tableau n) : Prop where
  /-- All destabilizers pairwise commute. -/
  destab_comm : ∀ i j, sympInner (T.destab i) (T.destab j) = false
  /-- All stabilizers pairwise commute. -/
  stab_comm : ∀ i j, sympInner (T.stab i) (T.stab j) = false
  /-- Destabilizer `i` anticommutes with stabilizer `j` iff `i = j`. -/
  destab_stab : ∀ i j, sympInner (T.destab i) (T.stab j) = decide (i = j)

theorem init_isValid (n : ℕ) : (Tableau.init n).IsValid where
  destab_comm i j := by simp only [init, sympInner_singleX, PauliRow.singleX_z, Pi.zero_apply]; rfl
  stab_comm i j := by simp only [init, sympInner_singleZ, PauliRow.singleZ_x, Pi.zero_apply]; rfl
  destab_stab i j := by simp only [init, sympInner_singleZ, PauliRow.singleX_x, eq_comm]

theorem initBasis_isValid (x : Fin n → Bool) : (Tableau.initBasis x).IsValid where
  destab_comm i j := by
    simp only [initBasis, sympInner_singleX, PauliRow.singleX_z, Pi.zero_apply]; rfl
  stab_comm i j := by
    simp only [initBasis, sympInner_singleZSign, PauliRow.singleZSign_x, Pi.zero_apply]; rfl
  destab_stab i j := by simp only [initBasis, sympInner_singleZSign, PauliRow.singleX_x, eq_comm]

/-- The `2n × 2n` binary symplectic check matrix of a tableau `T`, with destabilizers in the
top `n` rows (`Sum.inl`) and stabilizers in the bottom `n` rows (`Sum.inr`). -/
@[expose] def toSympMatrix (T : Tableau n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) Bool :=
  Matrix.of fun r c =>
    let row := match r with | Sum.inl i => T.destab i | Sum.inr i => T.stab i
    match c with | Sum.inl j => row.x j | Sum.inr j => row.z j

@[simp] theorem toSympMatrix_apply (T : Tableau n) (r c : Fin n ⊕ Fin n) :
    T.toSympMatrix r c =
      match r, c with
      | Sum.inl i, Sum.inl j => (T.destab i).x j
      | Sum.inl i, Sum.inr j => (T.destab i).z j
      | Sum.inr i, Sum.inl j => (T.stab i).x j
      | Sum.inr i, Sum.inr j => (T.stab i).z j := by
  cases r <;> cases c <;> rfl

private theorem sum_decide_mul_decide (i j : Fin n) :
    (∑ k : Fin n, decide (i = k) * decide (k = j)) = if i = j then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · simp only [decide_true, true_mul_bool]
    split_ifs with h
    · exact decide_eq_true h
    · exact decide_eq_false h
  · intro k _ hki; simp only [decide_eq_false hki.symm, false_mul_bool]
  · exact fun hi => absurd (Finset.mem_univ i) hi

private theorem sympForm_mul_sympForm (n : ℕ) : sympForm n * sympForm n = 1 := by
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  cases r <;> cases c <;>
    simp only [sympForm, Matrix.of_apply, false_mul_bool, bool_mul_false, Finset.sum_const_zero,
      zero_add, add_zero, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false,
      sum_decide_mul_decide]

private def rowAt (T : Tableau n) : Fin n ⊕ Fin n → PauliRow n
  | Sum.inl i => T.destab i
  | Sum.inr i => T.stab i

private theorem toSympMatrix_mul_sympForm (T : Tableau n) (r c : Fin n ⊕ Fin n) :
    (T.toSympMatrix * sympForm n) r c =
      match c with
      | Sum.inl k => (rowAt T r).z k
      | Sum.inr k => (rowAt T r).x k := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  cases c with
  | inl k =>
    simp only [sympForm, Matrix.of_apply, bool_mul_false, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single k]
    · simp only [decide_true, bool_mul_true, toSympMatrix, Matrix.of_apply, rowAt]
    · intro j _ hjk; simp only [decide_eq_false hjk, bool_mul_false]
    · exact fun hk => absurd (Finset.mem_univ k) hk
  | inr k =>
    simp only [sympForm, Matrix.of_apply, bool_mul_false, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single k]
    · simp only [decide_true, bool_mul_true, toSympMatrix, Matrix.of_apply, rowAt]
    · intro j _ hjk; simp only [decide_eq_false hjk, bool_mul_false]
    · exact fun hk => absurd (Finset.mem_univ k) hk

private theorem toSympMatrix_mul_sympForm_mul_transpose (T : Tableau n)
    (r₁ r₂ : Fin n ⊕ Fin n) :
    (T.toSympMatrix * sympForm n * T.toSympMatrixᵀ) r₁ r₂ =
      sympInner (rowAt T r₁) (rowAt T r₂) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hL :
      (∑ k : Fin n, (T.toSympMatrix * sympForm n) r₁ (Sum.inl k) *
          T.toSympMatrixᵀ (Sum.inl k) r₂) = (rowAt T r₁).z ⬝ᵥ (rowAt T r₂).x :=
    Finset.sum_congr rfl fun k _ => by
      rw [toSympMatrix_mul_sympForm]
      simp only [Matrix.transpose_apply, toSympMatrix, Matrix.of_apply, rowAt]
  have hR :
      (∑ k : Fin n, (T.toSympMatrix * sympForm n) r₁ (Sum.inr k) *
          T.toSympMatrixᵀ (Sum.inr k) r₂) = (rowAt T r₁).x ⬝ᵥ (rowAt T r₂).z :=
    Finset.sum_congr rfl fun k _ => by
      rw [toSympMatrix_mul_sympForm]
      simp only [Matrix.transpose_apply, toSympMatrix, Matrix.of_apply, rowAt]
  rw [hL, hR, add_comm]; rfl

/-- A tableau `T` is valid iff its `2n × 2n` binary matrix lies in `Sp(2n, 𝔽₂)`. -/
theorem isValid_iff_sympMatrix (T : Tableau n) :
    T.IsValid ↔ T.toSympMatrix * sympForm n * T.toSympMatrixᵀ = sympForm n := by
  constructor
  · intro hT
    ext r₁ r₂
    rw [toSympMatrix_mul_sympForm_mul_transpose]
    cases r₁ with
    | inl i =>
      cases r₂ with
      | inl j => exact hT.destab_comm i j
      | inr j => exact hT.destab_stab i j
    | inr i =>
      cases r₂ with
      | inl j =>
        simp only [rowAt, sympForm, Matrix.of_apply]
        rw [sympInner_comm, hT.destab_stab j i]; simp only [eq_comm]
      | inr j => exact hT.stab_comm i j
  · intro hM
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · have h := congrFun (congrFun hM (Sum.inl i)) (Sum.inl j)
      rwa [toSympMatrix_mul_sympForm_mul_transpose] at h
    · have h := congrFun (congrFun hM (Sum.inr i)) (Sum.inr j)
      rwa [toSympMatrix_mul_sympForm_mul_transpose] at h
    · have h := congrFun (congrFun hM (Sum.inl i)) (Sum.inr j)
      rwa [toSympMatrix_mul_sympForm_mul_transpose] at h

/-- Transpose invariance of `Sp(2n, 𝔽₂)`: if `M Ω Mᵀ = Ω`, then `Mᵀ Ω M = Ω`. -/
theorem IsValid.sympMatrix_transpose_mul {T : Tableau n} (hT : T.IsValid) :
    T.toSympMatrixᵀ * sympForm n * T.toSympMatrix = sympForm n := by
  have hM := (isValid_iff_sympMatrix T).mp hT
  have hΩ := sympForm_mul_sympForm n
  have hright : T.toSympMatrix * (sympForm n * T.toSympMatrixᵀ * sympForm n) = 1 := by
    calc
      T.toSympMatrix * (sympForm n * T.toSympMatrixᵀ * sympForm n)
        = (T.toSympMatrix * sympForm n * T.toSympMatrixᵀ) * sympForm n := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hM, hΩ]
  have hleft := mul_eq_one_comm.mp hright
  calc
    T.toSympMatrixᵀ * sympForm n * T.toSympMatrix
      = 1 * (T.toSympMatrixᵀ * sympForm n * T.toSympMatrix) := (Matrix.one_mul _).symm
    _ = sympForm n * ((sympForm n * T.toSympMatrixᵀ * sympForm n) * T.toSympMatrix) := by
        rw [← hΩ]; simp only [Matrix.mul_assoc]
    _ = sympForm n := by rw [hleft, Matrix.mul_one]

/-- Symplectic non-degeneracy of a valid tableau: any Pauli row commuting with all `2n`
destabilizers and stabilizers has zero `X` and `Z` bit vectors. -/
theorem IsValid.eq_zero_of_sympInner_all_false {T : Tableau n} (hT : T.IsValid)
    {v : PauliRow n}
    (hd : ∀ i, sympInner (T.destab i) v = false)
    (hs : ∀ i, sympInner (T.stab i) v = false) :
    v.x = 0 ∧ v.z = 0 := by
  let w : Fin n ⊕ Fin n → Bool := Sum.elim v.x v.z
  have hMw : (T.toSympMatrix * sympForm n) *ᵥ w = 0 := by
    ext r
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp_rw [toSympMatrix_mul_sympForm]
    change (rowAt T r).z ⬝ᵥ v.x + (rowAt T r).x ⬝ᵥ v.z = false
    rw [add_comm]
    change sympInner (rowAt T r) v = false
    cases r with
    | inl i => exact hd i
    | inr i => exact hs i
  have hinv : (T.toSympMatrixᵀ * sympForm n) * (T.toSympMatrix * sympForm n) = 1 := by
    calc
      (T.toSympMatrixᵀ * sympForm n) * (T.toSympMatrix * sympForm n)
        = (T.toSympMatrixᵀ * sympForm n * T.toSympMatrix) * sympForm n := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT.sympMatrix_transpose_mul, sympForm_mul_sympForm]
  have hw : w = 0 := by
    calc
      w = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) Bool) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = (T.toSympMatrixᵀ * sympForm n) *ᵥ ((T.toSympMatrix * sympForm n) *ᵥ w) := by
          rw [← hinv, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hMw, Matrix.mulVec_zero]
  exact ⟨funext fun j => congrFun hw (Sum.inl j), funext fun j => congrFun hw (Sum.inr j)⟩

end Tableau

/-! ### Clifford operations and symplectic invariance -/

/-- Elementary Clifford gates acting on an `n`-qubit stabilizer–destabilizer tableau. -/
inductive CliffordOp (n : ℕ) where
  /-- Hadamard gate `H` on qubit `a`. -/
  | h (a : Fin n)
  /-- Phase gate `S = diag(1, i)` on qubit `a`. -/
  | s (a : Fin n)
  /-- Controlled-NOT gate `CNOT` with control `a` and target `b ≠ a`. -/
  | cnot (a b : Fin n) (hab : a ≠ b)
  /-- Pauli `X` gate on qubit `a`. -/
  | x (a : Fin n)
  /-- Pauli `Y` gate on qubit `a`. -/
  | y (a : Fin n)
  /-- Pauli `Z` gate on qubit `a`. -/
  | z (a : Fin n)
  /-- Controlled-`Z` gate `CZ` on distinct qubits `a` and `b`. -/
  | cz (a b : Fin n) (hab : a ≠ b)
  /-- `SWAP` gate exchanging distinct qubits `a` and `b`. -/
  | swap (a b : Fin n) (hab : a ≠ b)
  deriving DecidableEq

/-- Exact Heisenberg-picture update of a Pauli row `p` under conjugation by a Clifford gate `op`. -/
@[expose] def applyOpRow (op : CliffordOp n) (p : PauliRow n) : PauliRow n :=
  match op with
  | .h a =>
    ⟨fun j => if j = a then p.z a else p.x j,
     fun j => if j = a then p.x a else p.z j,
     p.r ^^ (p.x a && p.z a)⟩
  | .s a =>
    ⟨p.x,
     fun j => if j = a then p.z a ^^ p.x a else p.z j,
     p.r ^^ (p.x a && p.z a)⟩
  | .cnot a b _ =>
    ⟨fun j => if j = b then p.x b ^^ p.x a else p.x j,
     fun j => if j = a then p.z a ^^ p.z b else p.z j,
     p.r ^^ (p.x a && p.z b && (p.x b ^^ !p.z a))⟩
  | .x a => ⟨p.x, p.z, p.r ^^ p.z a⟩
  | .y a => ⟨p.x, p.z, p.r ^^ (p.x a ^^ p.z a)⟩
  | .z a => ⟨p.x, p.z, p.r ^^ p.x a⟩
  | .cz a b _ =>
    ⟨p.x,
     fun j => if j = a then p.z a ^^ p.x b else if j = b then p.z b ^^ p.x a else p.z j,
     p.r ^^ (p.x a && p.x b && (p.z a ^^ p.z b))⟩
  | .swap a b _ =>
    ⟨fun j => if j = a then p.x b else if j = b then p.x a else p.x j,
     fun j => if j = a then p.z b else if j = b then p.z a else p.z j,
     p.r⟩

/-- Apply a single Clifford gate to every row of a tableau `T`. -/
@[expose] def applyOp (op : CliffordOp n) (T : Tableau n) : Tableau n :=
  ⟨fun i => applyOpRow op (T.destab i), fun i => applyOpRow op (T.stab i)⟩

/-- Apply a list of Clifford gates sequentially from left to right. -/
@[expose] def applyOps (ops : List (CliffordOp n)) (T : Tableau n) : Tableau n :=
  ops.foldl (fun acc op => applyOp op acc) T

@[simp] theorem applyOps_nil (T : Tableau n) : applyOps [] T = T := rfl

@[simp] theorem applyOps_cons (op : CliffordOp n) (ops : List (CliffordOp n)) (T : Tableau n) :
    applyOps (op :: ops) T = applyOps ops (applyOp op T) := rfl

theorem applyOps_append (ops₁ ops₂ : List (CliffordOp n)) (T : Tableau n) :
    applyOps (ops₁ ++ ops₂) T = applyOps ops₂ (applyOps ops₁ T) :=
  List.foldl_append

private def sympTerm (p q : PauliRow n) (j : Fin n) : Bool :=
  p.x j * q.z j + p.z j * q.x j

private theorem sympInner_eq_sum (p q : PauliRow n) :
    sympInner p q = ∑ j : Fin n, sympTerm p q j := by
  unfold sympInner sympTerm dotProduct; rw [Finset.sum_add_distrib]

private theorem sum_eq_of_eq_outside_pair {a b : Fin n} (hab : a ≠ b)
    (f g : Fin n → Bool)
    (hrest : ∀ j, j ≠ a → j ≠ b → f j = g j)
    (hpair : f a + f b = g a + g b) :
    (∑ j : Fin n, f j) = ∑ j : Fin n, g j := by
  have split (h : Fin n → Bool) :
      (∑ j : Fin n, h j) =
        h a + h b + ∑ j ∈ (Finset.univ.erase a).erase b, h j := by
    have ha : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
    have hb : b ∈ (Finset.univ : Finset (Fin n)).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ h ha, ← Finset.add_sum_erase _ h hb, add_assoc]
  rw [split f, split g, hpair]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjb : j ≠ b := (Finset.mem_erase.mp hj).left
  have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).right).left
  exact hrest j hja hjb

/-- Every elementary Clifford gate preserves the symplectic inner product on Pauli rows. -/
theorem sympInner_applyOpRow (op : CliffordOp n) (p q : PauliRow n) :
    sympInner (applyOpRow op p) (applyOpRow op q) = sympInner p q := by
  rw [sympInner_eq_sum, sympInner_eq_sum]
  cases op with
  | x _ | y _ | z _ => rfl
  | h a =>
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hja : j = a
    · subst hja; simp only [sympTerm, applyOpRow, ite_true]; exact add_comm _ _
    · simp only [sympTerm, applyOpRow, ite_eq_right hja]
  | s a =>
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hja : j = a
    · subst hja
      simp only [sympTerm, applyOpRow, ite_true]
      change p.x j * (q.z j + q.x j) + (p.z j + p.x j) * q.x j =
        p.x j * q.z j + p.z j * q.x j
      rw [mul_add, add_mul]
      calc
        _ = p.x j * q.z j + p.z j * q.x j + (p.x j * q.x j + p.x j * q.x j) := by abel
        _ = _ := by rw [BooleanRing.add_self, add_zero]
    · simp only [sympTerm, applyOpRow, ite_eq_right hja]
  | cnot a b hab =>
    refine sum_eq_of_eq_outside_pair hab _ _
      (fun j hja hjb => by simp only [sympTerm, applyOpRow, ite_eq_right hja, ite_eq_right hjb]) ?_
    simp only [sympTerm, applyOpRow, ite_true, ite_eq_right hab, ite_eq_right hab.symm]
    change p.x a * (q.z a + q.z b) + (p.z a + p.z b) * q.x a +
        ((p.x b + p.x a) * q.z b + p.z b * (q.x b + q.x a)) =
      p.x a * q.z a + p.z a * q.x a + (p.x b * q.z b + p.z b * q.x b)
    rw [mul_add, add_mul, add_mul, mul_add]
    calc
      _ = p.x a * q.z a + p.z a * q.x a + (p.x b * q.z b + p.z b * q.x b) +
            (p.x a * q.z b + p.x a * q.z b) + (p.z b * q.x a + p.z b * q.x a) := by abel
      _ = _ := by rw [BooleanRing.add_self, BooleanRing.add_self, add_zero, add_zero]
  | cz a b hab =>
    refine sum_eq_of_eq_outside_pair hab _ _
      (fun j hja hjb => by simp only [sympTerm, applyOpRow, ite_eq_right hja, ite_eq_right hjb]) ?_
    simp only [sympTerm, applyOpRow, ite_true, ite_eq_right hab, ite_eq_right hab.symm]
    change p.x a * (q.z a + q.x b) + (p.z a + p.x b) * q.x a +
        (p.x b * (q.z b + q.x a) + (p.z b + p.x a) * q.x b) =
      p.x a * q.z a + p.z a * q.x a + (p.x b * q.z b + p.z b * q.x b)
    rw [mul_add, add_mul, mul_add, add_mul]
    calc
      _ = p.x a * q.z a + p.z a * q.x a + (p.x b * q.z b + p.z b * q.x b) +
            (p.x a * q.x b + p.x a * q.x b) + (p.x b * q.x a + p.x b * q.x a) := by abel
      _ = _ := by rw [BooleanRing.add_self, BooleanRing.add_self, add_zero, add_zero]
  | swap a b hab =>
    refine sum_eq_of_eq_outside_pair hab _ _
      (fun j hja hjb => by simp only [sympTerm, applyOpRow, ite_eq_right hja, ite_eq_right hjb]) ?_
    simp only [sympTerm, applyOpRow, ite_true, ite_eq_right hab, ite_eq_right hab.symm]
    exact add_comm _ _

/-- Applying an elementary Clifford gate preserves tableau validity. -/
theorem applyOp_isValid {T : Tableau n} (op : CliffordOp n) (hT : T.IsValid) :
    (applyOp op T).IsValid where
  destab_comm i j := by simp only [applyOp, sympInner_applyOpRow]; exact hT.destab_comm i j
  stab_comm i j := by simp only [applyOp, sympInner_applyOpRow]; exact hT.stab_comm i j
  destab_stab i j := by simp only [applyOp, sympInner_applyOpRow]; exact hT.destab_stab i j

/-- Applying any sequence of elementary Clifford gates preserves tableau validity. -/
theorem applyOps_isValid {T : Tableau n} (ops : List (CliffordOp n)) (hT : T.IsValid) :
    (applyOps ops T).IsValid := by
  induction ops generalizing T with
  | nil => exact hT
  | cons op ops ih => exact ih (applyOp_isValid op hT)

/-! ### Combinatorial measurement primitives -/

/-- Find the least stabilizer index `p` anticommuting with `Z_a` (`(T.stab p).x a = true`).
Returns `none` in the deterministic measurement case and `some p` in the random case. -/
@[expose] def firstAnticommutingStab (T : Tableau n) (a : Fin n) : Option (Fin n) :=
  Fin.find? (fun p => (T.stab p).x a)

theorem firstAnticommutingStab_eq_none_iff (T : Tableau n) (a : Fin n) :
    firstAnticommutingStab T a = none ↔ ∀ p : Fin n, (T.stab p).x a = false :=
  Fin.find?_eq_none_iff

theorem firstAnticommutingStab_eq_some_x {T : Tableau n} {a p : Fin n}
    (h : firstAnticommutingStab T a = some p) : (T.stab p).x a = true :=
  (Fin.find?_eq_some_iff.mp h).left

/-- Fold `rowsum` over stabilizer rows `T.stab i` for `i < k` where `(T.destab i).x a = true`,
starting from `PauliRow.id`. In the deterministic case (`∀ p, (T.stab p).x a = false`),
taking `k = n` reconstructs `±Z_a`. -/
@[expose] def rowsumSubset (T : Tableau n) (a : Fin n) : (k : ℕ) → k ≤ n → PauliRow n
  | 0, _ => PauliRow.id
  | k + 1, hk =>
    let prev := rowsumSubset T a k (Nat.le_of_succ_le hk)
    if (T.destab ⟨k, hk⟩).x a then rowsum prev (T.stab ⟨k, hk⟩) else prev

/-- Stabilizer product reconstructed in the deterministic measurement branch on qubit `a`. -/
@[expose] def deterministicAcc (T : Tableau n) (a : Fin n) : PauliRow n :=
  rowsumSubset T a n le_rfl

/-- Deterministic measurement outcome bit on qubit `a` (`false` for `+1`, `true` for `-1`). -/
@[expose] def deterministicSign (T : Tableau n) (a : Fin n) : Bool :=
  (deterministicAcc T a).r

private theorem sympInner_stab_rowsumSubset {T : Tableau n} (hT : T.IsValid) (a : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (j : Fin n), sympInner (T.stab j) (rowsumSubset T a k hk) = false
  | 0, _, j => sympInner_id_right (T.stab j)
  | k + 1, hk, j => by
    simp only [rowsumSubset]
    split_ifs
    · rw [sympInner_rowsum_right, sympInner_stab_rowsumSubset hT a k _ j, hT.stab_comm]; rfl
    · exact sympInner_stab_rowsumSubset hT a k _ j

private theorem sympInner_destab_rowsumSubset {T : Tableau n} (hT : T.IsValid) (a : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (j : Fin n),
      sympInner (T.destab j) (rowsumSubset T a k hk) =
        if j.val < k then (T.destab j).x a else false
  | 0, _, j => by simp only [rowsumSubset, sympInner_id_right, Nat.not_lt_zero, ite_false]
  | k + 1, hk, j => by
    simp only [rowsumSubset]
    have ih := sympInner_destab_rowsumSubset hT a k (Nat.le_of_succ_le hk) j
    rcases Nat.lt_trichotomy j.val k with hjlt | hjeq | hjgt
    · have hne : j ≠ ⟨k, hk⟩ := fun h => by subst h; exact Nat.lt_irrefl k hjlt
      rw [ite_eq_left (Nat.lt_succ_of_lt hjlt)]
      split_ifs
      · rw [sympInner_rowsum_right, ih, hT.destab_stab]
        simp only [ite_eq_left hjlt, decide_eq_false hne, Bool.xor_false]
      · simp only [ih, ite_eq_left hjlt]
    · have heq : j = ⟨k, hk⟩ := Fin.ext hjeq
      subst heq
      cases hcond : (T.destab ⟨k, hk⟩).x a <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, sympInner_rowsum_right, ih,
          hT.destab_stab, Nat.lt_irrefl, Nat.lt_succ_self, decide_true, Bool.false_xor, hcond]
    · have hne : j ≠ ⟨k, hk⟩ := fun h => by subst h; exact Nat.lt_irrefl k hjgt
      have hnotlt : ¬ j.val < k := Nat.not_lt.mpr (Nat.le_of_lt hjgt)
      rw [ite_eq_right (Nat.not_lt.mpr hjgt)]
      split_ifs
      · rw [sympInner_rowsum_right, ih, hT.destab_stab]
        simp only [ite_eq_right hnotlt, decide_eq_false hne, Bool.xor_false]
      · simp only [ih, ite_eq_right hnotlt]

/-- In the deterministic measurement case (`∀ p, (T.stab p).x a = false`), the folded stabilizer
product `deterministicAcc T a` equals `PauliRow.singleZSign a (deterministicSign T a)`. -/
theorem deterministicAcc_eq_singleZSign {T : Tableau n} (hT : T.IsValid) (a : Fin n)
    (hdet : ∀ p : Fin n, (T.stab p).x a = false) :
    deterministicAcc T a = PauliRow.singleZSign a (deterministicSign T a) := by
  let v := deterministicAcc T a
  let w := rowsum v (PauliRow.singleZ a)
  have hdw : ∀ i, sympInner (T.destab i) w = false := fun i => by
    change sympInner (T.destab i) (rowsum v (PauliRow.singleZ a)) = false
    rw [sympInner_rowsum_right, sympInner_singleZ]
    have hv := sympInner_destab_rowsumSubset hT a n le_rfl i
    simp only [i.isLt, ite_true] at hv
    change (sympInner (T.destab i) (rowsumSubset T a n le_rfl) ^^ (T.destab i).x a) = false
    rw [hv, Bool.xor_self]
  have hsw : ∀ i, sympInner (T.stab i) w = false := fun i => by
    change sympInner (T.stab i) (rowsum v (PauliRow.singleZ a)) = false
    rw [sympInner_rowsum_right, sympInner_singleZ, hdet i]
    have hv := sympInner_stab_rowsumSubset hT a n le_rfl i
    change (sympInner (T.stab i) (rowsumSubset T a n le_rfl) ^^ false) = false
    rw [hv]; rfl
  obtain ⟨hwx, hwz⟩ := hT.eq_zero_of_sympInner_all_false hdw hsw
  have hvx : v.x = 0 := by
    have hx : v.x + 0 = 0 := hwx
    rwa [add_zero] at hx
  have hvz : v.z = (PauliRow.singleZ a).z := by
    have hz : v.z + (PauliRow.singleZ a).z = 0 := hwz
    calc
      v.z = v.z + (PauliRow.singleZ a).z + (PauliRow.singleZ a).z :=
        (Cslib.BitString.add_cancel_right _ _).symm
      _ = (PauliRow.singleZ a).z := by rw [hz, zero_add]
  ext j
  · exact congrFun hvx j
  · exact congrFun hvz j
  · rfl

/-- Random-branch measurement update of a tableau `T` on qubit `a` using pivot stabilizer `p`
(satisfying `(T.stab p).x a = true`) and measurement outcome `outcome : Bool`. -/
@[expose] def measureUpdateRandom (T : Tableau n) (a p : Fin n) (outcome : Bool) : Tableau n where
  destab i :=
    if i = p then T.stab p
    else if (T.destab i).x a then rowsum (T.destab i) (T.stab p)
    else T.destab i
  stab i :=
    if i = p then PauliRow.singleZSign a outcome
    else if (T.stab i).x a then rowsum (T.stab i) (T.stab p)
    else T.stab i

private theorem clearX_x_eq_false {q s : PauliRow n} {a : Fin n} (hs : s.x a = true) :
    (if q.x a then rowsum q s else q).x a = false := by
  cases hq : q.x a with
  | false => simp only [Bool.false_eq_true, ite_false, hq]
  | true =>
    simp only [ite_true, rowsum_x, Pi.add_apply]
    change (q.x a ^^ s.x a) = false
    rw [hq, hs]; rfl

private theorem sympInner_clear_left {q s r : PauliRow n} {a : Fin n}
    (hsr : sympInner s r = false) :
    sympInner (if q.x a then rowsum q s else q) r = sympInner q r := by
  split_ifs
  · rw [sympInner_rowsum_left, hsr, Bool.xor_false]
  · rfl

private theorem sympInner_clear_right {r q s : PauliRow n} {a : Fin n}
    (hrs : sympInner r s = false) :
    sympInner r (if q.x a then rowsum q s else q) = sympInner r q := by
  split_ifs
  · rw [sympInner_rowsum_right, hrs, Bool.xor_false]
  · rfl

private theorem sympInner_clear_both {q₁ q₂ s : PauliRow n} {a : Fin n}
    (h₁ : sympInner q₁ s = false) (h₂ : sympInner q₂ s = false) :
    sympInner (if q₁.x a then rowsum q₁ s else q₁) (if q₂.x a then rowsum q₂ s else q₂) =
      sympInner q₁ q₂ := by
  have hs : sympInner s (if q₂.x a then rowsum q₂ s else q₂) = false := by
    rw [sympInner_clear_right (sympInner_self _), sympInner_comm, h₂]
  rw [sympInner_clear_left hs, sympInner_clear_right h₁]

/-- The random-branch measurement update preserves tableau validity whenever
`(T.stab p).x a = true`. -/
theorem measureUpdateRandom_isValid {T : Tableau n} {a p : Fin n} (outcome : Bool)
    (hT : T.IsValid) (hp : (T.stab p).x a = true) :
    (measureUpdateRandom T a p outcome).IsValid where
  destab_comm i j := by
    simp only [measureUpdateRandom]
    by_cases hip : i = p
    · subst hip
      by_cases hjp : j = i
      · subst hjp; simp only [ite_true, sympInner_self]
      · simp only [ite_true, ite_eq_right hjp]
        rw [sympInner_clear_right (sympInner_self _), sympInner_comm, hT.destab_stab j i,
          decide_eq_false hjp]
    · by_cases hjp : j = p
      · subst hjp; simp only [ite_eq_right hip, ite_true]
        rw [sympInner_clear_left (sympInner_self _), hT.destab_stab i j, decide_eq_false hip]
      · simp only [ite_eq_right hip, ite_eq_right hjp]
        rw [sympInner_clear_both (by rw [hT.destab_stab i p, decide_eq_false hip])
          (by rw [hT.destab_stab j p, decide_eq_false hjp]), hT.destab_comm]
  stab_comm i j := by
    simp only [measureUpdateRandom]
    by_cases hip : i = p
    · subst hip
      by_cases hjp : j = i
      · subst hjp; simp only [ite_true, sympInner_self]
      · simp only [ite_true, ite_eq_right hjp]
        rw [sympInner_comm, sympInner_singleZSign]; exact clearX_x_eq_false hp
    · by_cases hjp : j = p
      · subst hjp; simp only [ite_eq_right hip, ite_true, sympInner_singleZSign]
        exact clearX_x_eq_false hp
      · simp only [ite_eq_right hip, ite_eq_right hjp]
        rw [sympInner_clear_both (hT.stab_comm i p) (hT.stab_comm j p), hT.stab_comm]
  destab_stab i j := by
    simp only [measureUpdateRandom]
    by_cases hip : i = p
    · subst hip
      by_cases hjp : j = i
      · subst hjp; simp only [ite_true, sympInner_singleZSign, decide_true, hp]
      · simp only [ite_true, ite_eq_right hjp, decide_eq_false (Ne.symm hjp)]
        rw [sympInner_clear_right (sympInner_self _), hT.stab_comm]
    · by_cases hjp : j = p
      · subst hjp; simp only [ite_eq_right hip, ite_true, sympInner_singleZSign,
          decide_eq_false hip]
        exact clearX_x_eq_false hp
      · simp only [ite_eq_right hip, ite_eq_right hjp]
        rw [sympInner_clear_both (by rw [hT.destab_stab i p, decide_eq_false hip])
          (hT.stab_comm j p), hT.destab_stab]

end Cslib.Quantum.GottesmanKnill
