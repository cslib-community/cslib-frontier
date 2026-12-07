/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic

/-!
# Fixed-depth `TC⁰` iterated addition, multiplication, and modular subset products

This module constructs explicit constant-depth, polynomial-size, polynomial-wire unweighted
threshold circuits (over `Threshold.signature`, matching both `TC0` and `TC0Wires`) for:

1. **Iterated integer addition (`iteratedAddCircuit`, `exists_iteratedAdd_circuit`)**:
   summing `m` unsigned `w`-bit numbers in fixed depth `≤ 14` and `poly(m, w, outW)` gates and
   wires, using radix `B = 2 ^ (⌊log₂ m⌋ + 1)` block reduction and exact depth-three carry
   lookahead [ChandraStockmeyerVishkin1984; Vollmer1999].
2. **Nonuniform CRT iterated integer multiplication (`iteratedMulCircuit`,
   `exists_iteratedMul_circuit`)**: multiplying `m` unsigned `w`-bit numbers in fixed depth `≤ 48`
   and `poly(m, w, outW)` gates and wires via the first `s = m w + 1` primes (`r_ν = poly(m, w)`
   by `Nat.le_card_primesLE_mul_log`), discrete logarithms modulo each small prime, exact CRT
   reconstruction via `iteratedAddCircuit`, and constant-depth quotient subtraction
   [BeameCookHoover1986; ReifTate1992].
3. **Fixed-modulus Barrett reduction (`modConstCircuit`, `exists_modConst_circuit`)**:
   computing `P % M` for a `B`-bit input `P` and fixed modulus `M ≥ 1` in fixed depth `≤ 48` and
   `poly(B, Nat.size M)` gates and wires using the precomputed reciprocal
   `I = ⌈2 ^ B / M⌉` [BeameCookHoover1986; ReifTate1992].
4. **Fixed-modulus subset products (`modSubsetProdCircuit`, `exists_modSubsetProd_circuit`)**:
   computing `x ↦ (α₀ * ∏_{i, x i} α_i) % M` in fixed constant depth `≤ 97` and
   `poly(n, Nat.size M)` gates and wires, the exact arithmetic core of the Naor–Reingold
   pseudorandom function in `TC⁰` [NaorReingold2004].
5. **Iterated multiplication language (`iteratedMulLanguage`, `iteratedMulLanguage_mem_TC0Wires`,
   `iteratedMulLanguage_mem_TC0`)**: deciding the `i`-th bit of the product of `k` `k`-bit integers
   belongs to `TC0Wires` and `TC0`.

All circuits here are nonuniform and count every gate and wire (`Circuit.size` and
`Circuit.totalFanIn`).

## Main definitions

* `Cslib.Circuits.Boolean.Threshold.iteratedAddVal`,
  `Cslib.Circuits.Boolean.Threshold.iteratedAddCircuit`: exact iterated integer addition and its
  fixed-depth threshold circuit.
* `Cslib.Circuits.Boolean.Threshold.iteratedMulVal`,
  `Cslib.Circuits.Boolean.Threshold.iteratedMulCircuit`: exact iterated integer multiplication and
  its nonuniform CRT threshold circuit.
* `Cslib.Circuits.Boolean.Threshold.modConstCircuit`: fixed-modulus Barrett reduction threshold
  circuit.
* `Cslib.Circuits.Boolean.Threshold.modSubsetProdVal`,
  `Cslib.Circuits.Boolean.Threshold.modSubsetProdCircuit`: fixed-modulus subset product and its
  fixed-depth threshold circuit.
* `Cslib.Circuits.Boolean.iteratedMulLanguage`: decision language for iterated integer
  multiplication.

## Main results

* `Cslib.Circuits.Boolean.Threshold.exists_iteratedAdd_circuit`: fixed depth `≤ 14` and
  polynomial gates and wires for iterated addition.
* `Cslib.Circuits.Boolean.Threshold.exists_iteratedMul_circuit`: fixed depth `≤ 48` and
  polynomial gates and wires for iterated multiplication.
* `Cslib.Circuits.Boolean.Threshold.exists_modConst_circuit`: fixed depth `≤ 48` and polynomial
  gates and wires for fixed-modulus reduction.
* `Cslib.Circuits.Boolean.Threshold.exists_modSubsetProd_circuit`: fixed depth `≤ 97` and
  polynomial gates and wires for fixed-modulus subset products.
* `Cslib.Circuits.Boolean.iteratedMulLanguage_mem_TC0Wires`,
  `Cslib.Circuits.Boolean.iteratedMulLanguage_mem_TC0`: iterated multiplication lies in
  `TC0Wires` and `TC0`.

## References

* [P. W. Beame, S. A. Cook, H. J. Hoover, *Log depth circuits for division and related problems*]
  [BeameCookHoover1986]
* [A. K. Chandra, L. Stockmeyer, U. Vishkin, *Constant depth reducibility*]
  [ChandraStockmeyerVishkin1984]
* [M. Naor, O. Reingold, *Number-theoretic constructions of efficient pseudo-random functions*]
  [NaorReingold2004]
* [J. H. Reif, S. R. Tate, *On threshold circuits and polynomial computation*][ReifTate1992]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Finset BitString

/-! ### Wire-count helpers and elementary `Threshold` combinators -/

private theorem totalFanIn_wiring {n m : ℕ} (f : Fin m → Fin n) :
    (Circuit.wiring signature f).totalFanIn = 0 :=
  Circuit.cost_program_wiring f signature.Arity

private theorem totalFanIn_id (n : ℕ) : (Circuit.id signature n).totalFanIn = 0 :=
  totalFanIn_wiring id

private theorem totalFanIn_oneGate {n : ℕ} (op : Op) (args : Fin op.arity → Fin n) :
    (Circuit.oneGate (σ := signature) op args).totalFanIn = op.arity :=
  Circuit.cost_program_oneGate (σ := signature) op args signature.Arity

private theorem totalFanIn_comp {n m p : ℕ} (d : Circuit signature m p)
    (c : Circuit signature n m) : (d.comp c).totalFanIn = c.totalFanIn + d.totalFanIn :=
  Circuit.cost_program_comp d c signature.Arity

private theorem totalFanIn_append {n m p : ℕ} (c : Circuit signature n m)
    (d : Circuit signature n p) : (c.append d).totalFanIn = c.totalFanIn + d.totalFanIn :=
  Circuit.cost_program_append c d signature.Arity

private theorem totalFanIn_pi {n m : ℕ} (cs : Fin m → Circuit signature n 1) :
    (Circuit.pi cs).totalFanIn = ∑ j, (cs j).totalFanIn :=
  Circuit.cost_program_pi cs signature.Arity

private theorem sum_fin_le {n c : ℕ} {f : Fin n → ℕ} (h : ∀ i, f i ≤ c) :
    ∑ i : Fin n, f i ≤ n * c := by
  simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
    Finset.sum_le_card_nsmul (s := univ) f c fun i _ => h i

private theorem sum_range_two_pow (n : ℕ) : ∑ r ∈ range n, 2 ^ r = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

private def constGate (n : ℕ) : Bool → Circuit signature n 1
  | true => Circuit.oneGate (σ := signature) (.threshold 0 0) Fin.elim0
  | false => Circuit.oneGate (σ := signature) (.threshold 0 1) Fin.elim0

private theorem eval_constGate (n : ℕ) (b : Bool) (x : BitString n) (o : Fin 1) :
    (constGate n b).eval interpretation x o = b := by
  cases b
  · change Cslib.threshold 0 1 (x ∘ Fin.elim0) = false
    exact threshold_eq_false_of_lt (by decide) _
  · change Cslib.threshold 0 0 (x ∘ Fin.elim0) = true
    exact threshold_zero_right _

private theorem size_constGate (n : ℕ) (b : Bool) : (constGate n b).size = 1 := by
  cases b <;> rfl

private theorem depth_constGate (n : ℕ) (b : Bool) : (constGate n b).depth = 1 := by
  cases b <;> exact Circuit.depth_oneGate _ _

private theorem totalFanIn_constGate (n : ℕ) (b : Bool) : (constGate n b).totalFanIn = 0 := by
  cases b <;> exact totalFanIn_oneGate _ _

private def bitWire {n : ℕ} (i : Fin n) : Circuit signature n 1 :=
  Circuit.wiring signature fun _ => i

private theorem eval_bitWire {n : ℕ} (i : Fin n) (x : BitString n) (o : Fin 1) :
    (bitWire i).eval interpretation x o = x i := rfl

private theorem size_bitWire {n : ℕ} (i : Fin n) : (bitWire i).size = 0 := rfl

private theorem depth_bitWire {n : ℕ} (i : Fin n) : (bitWire i).depth = 0 :=
  Circuit.depth_wiring _

private theorem totalFanIn_bitWire {n : ℕ} (i : Fin n) : (bitWire i).totalFanIn = 0 :=
  totalFanIn_wiring _

private def notGate {n : ℕ} (C : Circuit signature n 1) : Circuit signature n 1 :=
  (Circuit.oneGate (σ := signature) .not fun _ => (0 : Fin 1)).comp C

private theorem eval_notGate {n : ℕ} (C : Circuit signature n 1) (x : BitString n) (o : Fin 1) :
    (notGate C).eval interpretation x o = !C.eval interpretation x 0 := by
  simp only [notGate, circuit_simps, interpretation_not]

private theorem size_notGate {n : ℕ} (C : Circuit signature n 1) :
    (notGate C).size = C.size + 1 := by
  simp only [notGate, circuit_simps]

private theorem depth_notGate_le {n : ℕ} (C : Circuit signature n 1) :
    (notGate C).depth ≤ C.depth + 1 :=
  (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_oneGate]; omega)

private theorem totalFanIn_notGate {n : ℕ} (C : Circuit signature n 1) :
    (notGate C).totalFanIn = C.totalFanIn + 1 := by
  rw [notGate, totalFanIn_comp, totalFanIn_oneGate]

private def andGate {n m : ℕ} (cs : Fin m → Circuit signature n 1) : Circuit signature n 1 :=
  (Circuit.oneGate (σ := signature) (.threshold m m) id).comp (Circuit.pi cs)

private theorem eval_andGate {n m : ℕ} (cs : Fin m → Circuit signature n 1)
    (x : BitString n) (o : Fin 1) :
    (andGate cs).eval interpretation x o =
      decide (∀ j, (cs j).eval interpretation x 0 = true) := by
  simp only [andGate, circuit_simps, interpretation_threshold, id_eq, threshold_self]

private theorem size_andGate {n m : ℕ} (cs : Fin m → Circuit signature n 1) :
    (andGate cs).size = (∑ j, (cs j).size) + 1 := by
  simp only [andGate, circuit_simps]

private theorem depth_andGate_le {n m D : ℕ} (cs : Fin m → Circuit signature n 1)
    (h : ∀ j, (cs j).depth ≤ D) : (andGate cs).depth ≤ D + 1 := by
  have h1 := Circuit.depth_comp_le (Circuit.oneGate (σ := signature) (.threshold m m) id)
    (Circuit.pi cs)
  have h2 := Circuit.depth_pi_le cs h
  rw [Circuit.depth_oneGate] at h1
  dsimp only [andGate]
  omega

private theorem totalFanIn_andGate {n m : ℕ} (cs : Fin m → Circuit signature n 1) :
    (andGate cs).totalFanIn = (∑ j, (cs j).totalFanIn) + m := by
  rw [andGate, totalFanIn_comp, totalFanIn_pi, totalFanIn_oneGate]

private def orGate {n m : ℕ} (cs : Fin m → Circuit signature n 1) : Circuit signature n 1 :=
  (Circuit.oneGate (σ := signature) (.threshold m 1) id).comp (Circuit.pi cs)

private theorem eval_orGate {n m : ℕ} (cs : Fin m → Circuit signature n 1)
    (x : BitString n) (o : Fin 1) :
    (orGate cs).eval interpretation x o =
      decide (∃ j, (cs j).eval interpretation x 0 = true) := by
  simp only [orGate, circuit_simps, interpretation_threshold, id_eq, threshold_one_right]

private theorem size_orGate {n m : ℕ} (cs : Fin m → Circuit signature n 1) :
    (orGate cs).size = (∑ j, (cs j).size) + 1 := by
  simp only [orGate, circuit_simps]

private theorem depth_orGate_le {n m D : ℕ} (cs : Fin m → Circuit signature n 1)
    (h : ∀ j, (cs j).depth ≤ D) : (orGate cs).depth ≤ D + 1 := by
  have h1 := Circuit.depth_comp_le (Circuit.oneGate (σ := signature) (.threshold m 1) id)
    (Circuit.pi cs)
  have h2 := Circuit.depth_pi_le cs h
  rw [Circuit.depth_oneGate] at h1
  dsimp only [orGate]
  omega

private theorem totalFanIn_orGate {n m : ℕ} (cs : Fin m → Circuit signature n 1) :
    (orGate cs).totalFanIn = (∑ j, (cs j).totalFanIn) + m := by
  rw [orGate, totalFanIn_comp, totalFanIn_pi, totalFanIn_oneGate]

private def and2Gate {n : ℕ} (A B : Circuit signature n 1) : Circuit signature n 1 :=
  (Circuit.oneGate (σ := signature) (.threshold 2 2) id).comp (A.append B)

private theorem eval_and2Gate {n : ℕ} (A B : Circuit signature n 1)
    (x : BitString n) (o : Fin 1) :
    (and2Gate A B).eval interpretation x o =
      (A.eval interpretation x 0 && B.eval interpretation x 0) := by
  simp only [and2Gate, circuit_simps, interpretation_threshold, id_eq, threshold_self]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Fin.forall_fin_two, Bool.and_eq_true,
    show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl,
    show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl,
    Fin.append_left, Fin.append_right]

private theorem size_and2Gate {n : ℕ} (A B : Circuit signature n 1) :
    (and2Gate A B).size = A.size + B.size + 1 := by
  simp only [and2Gate, circuit_simps]

private theorem depth_and2Gate_le {n : ℕ} (A B : Circuit signature n 1) :
    (and2Gate A B).depth ≤ max A.depth B.depth + 1 := by
  have h1 := Circuit.depth_comp_le (Circuit.oneGate (σ := signature) (.threshold 2 2) id)
    (A.append B)
  have h2 := Circuit.depth_append_le A B
  rw [Circuit.depth_oneGate] at h1
  dsimp only [and2Gate]
  omega

private theorem totalFanIn_and2Gate {n : ℕ} (A B : Circuit signature n 1) :
    (and2Gate A B).totalFanIn = A.totalFanIn + B.totalFanIn + 2 := by
  rw [and2Gate, totalFanIn_comp, totalFanIn_append, totalFanIn_oneGate]

private def or2Gate {n : ℕ} (A B : Circuit signature n 1) : Circuit signature n 1 :=
  (Circuit.oneGate (σ := signature) (.threshold 2 1) id).comp (A.append B)

private theorem eval_or2Gate {n : ℕ} (A B : Circuit signature n 1)
    (x : BitString n) (o : Fin 1) :
    (or2Gate A B).eval interpretation x o =
      (A.eval interpretation x 0 || B.eval interpretation x 0) := by
  simp only [or2Gate, circuit_simps, interpretation_threshold, id_eq, threshold_one_right]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Fin.exists_fin_two, Bool.or_eq_true,
    show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl,
    show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl,
    Fin.append_left, Fin.append_right]

private theorem size_or2Gate {n : ℕ} (A B : Circuit signature n 1) :
    (or2Gate A B).size = A.size + B.size + 1 := by
  simp only [or2Gate, circuit_simps]

private theorem depth_or2Gate_le {n : ℕ} (A B : Circuit signature n 1) :
    (or2Gate A B).depth ≤ max A.depth B.depth + 1 := by
  have h1 := Circuit.depth_comp_le (Circuit.oneGate (σ := signature) (.threshold 2 1) id)
    (A.append B)
  have h2 := Circuit.depth_append_le A B
  rw [Circuit.depth_oneGate] at h1
  dsimp only [or2Gate]
  omega

private theorem totalFanIn_or2Gate {n : ℕ} (A B : Circuit signature n 1) :
    (or2Gate A B).totalFanIn = A.totalFanIn + B.totalFanIn + 2 := by
  rw [or2Gate, totalFanIn_comp, totalFanIn_append, totalFanIn_oneGate]

private def muxGate {n : ℕ} (sel a b : Circuit signature n 1) : Circuit signature n 1 :=
  or2Gate (and2Gate sel a) (and2Gate (notGate sel) b)

private theorem eval_muxGate {n : ℕ} (sel a b : Circuit signature n 1)
    (x : BitString n) (o : Fin 1) :
    (muxGate sel a b).eval interpretation x o =
      if sel.eval interpretation x 0 then a.eval interpretation x 0
      else b.eval interpretation x 0 := by
  simp only [muxGate, eval_or2Gate, eval_and2Gate, eval_notGate]
  cases sel.eval interpretation x 0 <;> simp

private theorem size_muxGate {n : ℕ} (sel a b : Circuit signature n 1) :
    (muxGate sel a b).size = 2 * sel.size + a.size + b.size + 4 := by
  simp only [muxGate, size_or2Gate, size_and2Gate, size_notGate]
  omega

private theorem depth_muxGate_le {n : ℕ} (sel a b : Circuit signature n 1) :
    (muxGate sel a b).depth ≤ max sel.depth (max a.depth b.depth) + 3 := by
  dsimp only [muxGate]
  have h1 := depth_or2Gate_le (and2Gate sel a) (and2Gate (notGate sel) b)
  have h2 := depth_and2Gate_le sel a
  have h3 := depth_and2Gate_le (notGate sel) b
  have h4 := depth_notGate_le sel
  omega

private theorem totalFanIn_muxGate {n : ℕ} (sel a b : Circuit signature n 1) :
    (muxGate sel a b).totalFanIn = 2 * sel.totalFanIn + a.totalFanIn + b.totalFanIn + 7 := by
  simp only [muxGate, totalFanIn_or2Gate, totalFanIn_and2Gate, totalFanIn_notGate]
  omega

/-! ### Weighted threshold and symmetric-function circuits -/

private def weightedGeGate {n : ℕ} (w : Fin n → ℕ) (t : ℕ) : Circuit signature n 1 :=
  Circuit.oneGate (σ := signature) (.threshold (∑ i, w i) t) (Unbounded.expandIndex w)

private theorem eval_weightedGeGate {n : ℕ} (w : Fin n → ℕ) (t : ℕ)
    (x : BitString n) (o : Fin 1) :
    (weightedGeGate w t).eval interpretation x o =
      decide (t ≤ ∑ i : Fin n, w i * (x i).toNat) := by
  change Cslib.threshold (∑ i, w i) t (x ∘ Unbounded.expandIndex w) = _
  rw [threshold_apply, Unbounded.weight_comp_expandIndex]
  rfl

private theorem size_weightedGeGate {n : ℕ} (w : Fin n → ℕ) (t : ℕ) :
    (weightedGeGate w t).size = 1 := rfl

private theorem depth_weightedGeGate {n : ℕ} (w : Fin n → ℕ) (t : ℕ) :
    (weightedGeGate w t).depth = 1 :=
  Circuit.depth_oneGate _ _

private theorem totalFanIn_weightedGeGate {n : ℕ} (w : Fin n → ℕ) (t : ℕ) :
    (weightedGeGate w t).totalFanIn = ∑ i, w i :=
  totalFanIn_oneGate _ _

private def weightedEqCircuit {n : ℕ} (w : Fin n → ℕ) (v : ℕ) : Circuit signature n 1 :=
  and2Gate (weightedGeGate w v) (notGate (weightedGeGate w (v + 1)))

private theorem eval_weightedEqCircuit {n : ℕ} (w : Fin n → ℕ) (v : ℕ)
    (x : BitString n) (o : Fin 1) :
    (weightedEqCircuit w v).eval interpretation x o =
      decide ((∑ i : Fin n, w i * (x i).toNat) = v) := by
  simp only [weightedEqCircuit, eval_and2Gate, eval_notGate, eval_weightedGeGate]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem size_weightedEqCircuit {n : ℕ} (w : Fin n → ℕ) (v : ℕ) :
    (weightedEqCircuit w v).size = 4 := by
  simp only [weightedEqCircuit, size_and2Gate, size_notGate, size_weightedGeGate]

private theorem depth_weightedEqCircuit_le {n : ℕ} (w : Fin n → ℕ) (v : ℕ) :
    (weightedEqCircuit w v).depth ≤ 3 := by
  dsimp only [weightedEqCircuit]
  have h1 := depth_and2Gate_le (weightedGeGate w v) (notGate (weightedGeGate w (v + 1)))
  have h2 := depth_notGate_le (weightedGeGate w (v + 1))
  rw [depth_weightedGeGate] at h1 h2
  omega

private theorem totalFanIn_weightedEqCircuit {n : ℕ} (w : Fin n → ℕ) (v : ℕ) :
    (weightedEqCircuit w v).totalFanIn = 2 * (∑ i, w i) + 3 := by
  simp only [weightedEqCircuit, totalFanIn_and2Gate, totalFanIn_notGate,
    totalFanIn_weightedGeGate]
  omega

private def weightedSymCircuit {n : ℕ} (w : Fin n → ℕ) (f : ℕ → Bool) :
    Circuit signature n 1 :=
  orGate fun v : Fin ((∑ i, w i) + 1) =>
    if f v.val then weightedEqCircuit w v.val else constGate n false

private theorem weightedSum_le {n : ℕ} (w : Fin n → ℕ) (x : BitString n) :
    ∑ i : Fin n, w i * (x i).toNat ≤ ∑ i : Fin n, w i :=
  sum_le_sum fun i _ => by cases x i <;> simp

private theorem eval_weightedSymCircuit {n : ℕ} (w : Fin n → ℕ) (f : ℕ → Bool)
    (x : BitString n) (o : Fin 1) :
    (weightedSymCircuit w f).eval interpretation x o =
      f (∑ i : Fin n, w i * (x i).toNat) := by
  rw [weightedSymCircuit, eval_orGate, Bool.eq_iff_iff, decide_eq_true_iff]
  set S := ∑ i : Fin n, w i * (x i).toNat
  constructor
  · rintro ⟨v, hv⟩
    split_ifs at hv with hfv
    · rw [eval_weightedEqCircuit, decide_eq_true_eq] at hv
      have hSv : S = v.val := hv
      exact hSv ▸ hfv
    · rw [eval_constGate] at hv
      cases hv
  · intro hfS
    refine ⟨⟨S, Nat.lt_succ_of_le (weightedSum_le w x)⟩, ?_⟩
    simp only [hfS, ↓reduceIte, eval_weightedEqCircuit, decide_eq_true_eq]
    rfl

private theorem depth_weightedSymCircuit_le {n : ℕ} (w : Fin n → ℕ) (f : ℕ → Bool) :
    (weightedSymCircuit w f).depth ≤ 4 :=
  depth_orGate_le _ fun v => by
    split_ifs
    · exact depth_weightedEqCircuit_le w v.val
    · rw [depth_constGate]; omega

private theorem size_weightedSymCircuit_le {n : ℕ} (w : Fin n → ℕ) (f : ℕ → Bool) :
    (weightedSymCircuit w f).size ≤ 4 * ((∑ i, w i) + 1) + 1 := by
  rw [weightedSymCircuit, size_orGate]
  have hsum : (∑ v : Fin ((∑ i, w i) + 1),
      (if f v.val then weightedEqCircuit w v.val else constGate n false).size) ≤
      4 * ((∑ i, w i) + 1) := by
    refine (sum_le_sum (g := fun _ => 4) fun v _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])
    split_ifs
    · rw [size_weightedEqCircuit]
    · rw [size_constGate]; omega
  omega

private theorem totalFanIn_weightedSymCircuit_le {n : ℕ} (w : Fin n → ℕ) (f : ℕ → Bool) :
    (weightedSymCircuit w f).totalFanIn ≤ 2 * ((∑ i, w i) + 1) * ((∑ i, w i) + 2) := by
  set M := ∑ i, w i with hMdef
  rw [weightedSymCircuit, totalFanIn_orGate]
  have hsum : (∑ v : Fin (M + 1),
      (if f v.val then weightedEqCircuit w v.val else constGate n false).totalFanIn) ≤
      (M + 1) * (2 * M + 3) := by
    refine (sum_le_sum (g := fun _ => 2 * M + 3) fun v _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
    split_ifs
    · rw [totalFanIn_weightedEqCircuit, ← hMdef]
    · rw [totalFanIn_constGate]; exact Nat.zero_le _
  change (∑ v : Fin (M + 1),
      (if f v.val then weightedEqCircuit w v.val else constGate n false).totalFanIn) +
      (M + 1) ≤ 2 * (M + 1) * (M + 2)
  nlinarith

/-! ### Constant comparison circuit `C ≤ X` in depth 4 -/

private theorem nat_lt_iff_exists_bit {w C X : ℕ} (hC : C < 2 ^ w) (hX : X < 2 ^ w) :
    C < X ↔ ∃ j : Fin w, C.testBit j.val = false ∧ X.testBit j.val = true ∧
      ∀ k : Fin w, j.val < k.val → X.testBit k.val = C.testBit k.val := by
  induction w generalizing C X with
  | zero =>
    have : C = 0 := by omega
    have : X = 0 := by omega
    subst_vars
    simp
  | succ w ih =>
    obtain ⟨qC, hqC⟩ : ∃ q, C / 2 ^ w = q := ⟨_, rfl⟩
    obtain ⟨qX, hqX⟩ : ∃ q, X / 2 ^ w = q := ⟨_, rfl⟩
    have hCq : qC < 2 := hqC ▸ Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hC)
    have hXq : qX < 2 := hqX ▸ Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hX)
    have hCtop : C.testBit w = decide (qC = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hqC, Nat.mod_eq_of_lt hCq]
    have hXtop : X.testBit w = decide (qX = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hqX, Nat.mod_eq_of_lt hXq]
    have hCmod : C % 2 ^ w < 2 ^ w := Nat.mod_lt C (Nat.two_pow_pos w)
    have hXmod : X % 2 ^ w < 2 ^ w := Nat.mod_lt X (Nat.two_pow_pos w)
    have hCeq : C = C % 2 ^ w + 2 ^ w * qC := hqC ▸ (Nat.mod_add_div C (2 ^ w)).symm
    have hXeq : X = X % 2 ^ w + 2 ^ w * qX := hqX ▸ (Nat.mod_add_div X (2 ^ w)).symm
    constructor
    · intro hlt
      by_cases htop : qC = qX
      · have hlt_mod : C % 2 ^ w < X % 2 ^ w := by
          rw [htop] at hCeq
          omega
        obtain ⟨j, hjC, hjX, hjhi⟩ := (ih hCmod hXmod).1 hlt_mod
        refine ⟨j.castSucc, ?_, ?_, fun k hk => ?_⟩
        · simpa only [Fin.val_castSucc, Nat.testBit_mod_two_pow, j.isLt, decide_true,
            Bool.true_and] using hjC
        · simpa only [Fin.val_castSucc, Nat.testBit_mod_two_pow, j.isLt, decide_true,
            Bool.true_and] using hjX
        · by_cases hkw : k.val < w
          · simpa only [Nat.testBit_mod_two_pow, hkw, decide_true, Bool.true_and] using
              hjhi ⟨k.val, hkw⟩ hk
          · rw [show k.val = w by omega, hXtop, hCtop, htop]
      · have hq : qC = 0 ∧ qX = 1 := by
          have : qC ≤ qX := hqC ▸ hqX ▸ Nat.div_le_div_right hlt.le
          omega
        refine ⟨Fin.last w, ?_, ?_, fun k hk => ?_⟩
        · rw [Fin.val_last, hCtop, hq.1]
          rfl
        · rw [Fin.val_last, hXtop, hq.2]
          rfl
        · have := k.isLt
          rw [Fin.val_last] at hk
          omega
    · rintro ⟨j, hjC, hjX, hjhi⟩
      by_cases hjw : j.val < w
      · have htop_eq : decide (qX = 1) = decide (qC = 1) := by
          simpa only [Fin.val_last, hXtop, hCtop] using hjhi (Fin.last w) hjw
        have hqeq : qC = qX := by
          have : qX = 1 ↔ qC = 1 := by
            simpa only [decide_eq_true_eq] using iff_of_eq (congrArg (· = true) htop_eq)
          omega
        have hmodlt : C % 2 ^ w < X % 2 ^ w := (ih hCmod hXmod).2
          ⟨⟨j.val, hjw⟩, by simpa [Nat.testBit_mod_two_pow, hjw] using hjC,
           by simpa [Nat.testBit_mod_two_pow, hjw] using hjX, fun k hk => by
            simpa [Nat.testBit_mod_two_pow, k.isLt] using hjhi k.castSucc hk⟩
        rw [hCeq, hXeq, hqeq]
        omega
      · have hjeq : j.val = w := by omega
        rw [hjeq, hCtop, decide_eq_false_iff_not] at hjC
        rw [hjeq, hXtop, decide_eq_true_eq] at hjX
        have hC0 : qC = 0 := by omega
        rw [hCeq, hXeq, hC0, hjX, mul_zero, mul_one]
        omega

private def litBit {w : ℕ} (k : Fin w) (b : Bool) : Circuit signature w 1 :=
  if b then bitWire k else notGate (bitWire k)

private theorem eval_litBit {w : ℕ} (k : Fin w) (b : Bool) (x : BitString w) (o : Fin 1) :
    (litBit k b).eval interpretation x o = decide (x k = b) := by
  cases b <;> simp [litBit, eval_bitWire, eval_notGate]

private theorem size_litBit_le {w : ℕ} (k : Fin w) (b : Bool) : (litBit k b).size ≤ 1 := by
  cases b <;> simp [litBit, size_bitWire, size_notGate]

private theorem depth_litBit_le {w : ℕ} (k : Fin w) (b : Bool) : (litBit k b).depth ≤ 1 := by
  cases b
  · exact (depth_notGate_le (bitWire k)).trans (by rw [depth_bitWire])
  · simp only [litBit, ↓reduceIte, depth_bitWire, Nat.zero_le]

private theorem totalFanIn_litBit_le {w : ℕ} (k : Fin w) (b : Bool) :
    (litBit k b).totalFanIn ≤ 1 := by
  cases b <;> simp [litBit, totalFanIn_bitWire, totalFanIn_notGate]

private def constLeCircuit (w C : ℕ) : Circuit signature w 1 :=
  if C < 2 ^ w then
    let eqC := andGate fun k : Fin w => litBit k (C.testBit k.val)
    let gtAt (j : Fin w) :=
      if C.testBit j.val then constGate w false
      else andGate fun k : Fin w =>
        if j.val < k.val then litBit k (C.testBit k.val)
        else if k = j then bitWire j
        else constGate w true
    or2Gate eqC (orGate gtAt)
  else
    constGate w false

private theorem eval_constLeCircuit (w C : ℕ) (x : BitString w) (o : Fin 1) :
    (constLeCircuit w C).eval interpretation x o =
      decide (C ≤ (BitString.equivFin w x : ℕ)) := by
  set X : ℕ := (BitString.equivFin w x : ℕ)
  have hXlt : X < 2 ^ w := (BitString.equivFin w x).isLt
  unfold constLeCircuit
  split_ifs with hC
  · rw [eval_or2Gate, eval_andGate, eval_orGate, Bool.eq_iff_iff, Bool.or_eq_true,
      decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
    have heq_iff : (∀ k : Fin w, (litBit k (C.testBit k.val)).eval interpretation x 0 = true) ↔
        C = X := by
      simp only [eval_litBit, decide_eq_true_eq]
      constructor
      · intro h
        refine Nat.eq_of_testBit_eq fun i => ?_
        by_cases hi : i < w
        · have hx := h ⟨i, hi⟩
          rw [← BitString.testBit_equivFin x ⟨i, hi⟩] at hx
          exact hx.symm
        · rw [Nat.testBit_lt_two_pow (hC.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
            Nat.testBit_lt_two_pow (hXlt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
      · intro h k
        have htb := BitString.testBit_equivFin x k
        change X.testBit k.val = x k at htb
        rw [← htb, ← h]
    have hlt_iff : (∃ j : Fin w, (if C.testBit j.val then constGate w false
        else andGate fun k : Fin w => if j.val < k.val then litBit k (C.testBit k.val)
          else if k = j then bitWire j else constGate w true).eval interpretation x 0 = true) ↔
        C < X := by
      rw [nat_lt_iff_exists_bit hC hXlt]
      refine exists_congr fun j => ?_
      cases hCj : C.testBit j.val
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_andGate, decide_eq_true_eq, true_and]
        constructor
        · intro hall
          refine ⟨?_, fun k hk => ?_⟩
          · have := hall j
            simp only [lt_self_iff_false, ↓reduceIte, eval_bitWire] at this
            rwa [BitString.testBit_equivFin]
          · have := hall k
            simp only [hk, ↓reduceIte, eval_litBit, decide_eq_true_eq] at this
            rwa [BitString.testBit_equivFin]
        · rintro ⟨hjX, hhi⟩ k
          split_ifs with hjk hkj
          · rw [eval_litBit, decide_eq_true_eq]
            have htb : X.testBit k.val = x k := BitString.testBit_equivFin x k
            rw [← htb]
            exact hhi k hjk
          · subst hkj
            rw [eval_bitWire]
            have htb : X.testBit k.val = x k := BitString.testBit_equivFin x k
            rw [← htb]
            exact hjX
          · exact eval_constGate w true x 0
      · simp only [↓reduceIte, eval_constGate, Bool.false_eq_true, Bool.true_eq_false, false_and]
    rw [heq_iff, hlt_iff, le_iff_eq_or_lt]
  · rw [eval_constGate, Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun h => Bool.false_ne_true h |>.elim, fun h => by omega⟩

private theorem depth_constLeCircuit_le (w C : ℕ) : (constLeCircuit w C).depth ≤ 4 := by
  unfold constLeCircuit
  split_ifs
  · refine (depth_or2Gate_le _ _).trans ?_
    have h1 : (andGate fun k : Fin w => litBit k (C.testBit k.val)).depth ≤ 2 :=
      depth_andGate_le _ fun k => depth_litBit_le k _
    have h2 : (orGate fun j : Fin w => if C.testBit j.val then constGate w false
        else andGate fun k : Fin w => if j.val < k.val then litBit k (C.testBit k.val)
          else if k = j then bitWire j else constGate w true).depth ≤ 3 :=
      depth_orGate_le _ fun j => by
        split_ifs
        · rw [depth_constGate]; omega
        · exact depth_andGate_le _ fun k => by
            split_ifs
            · exact depth_litBit_le k _
            · rw [depth_bitWire]; omega
            · rw [depth_constGate]
    omega
  · rw [depth_constGate]; omega

private theorem size_constLeCircuit_le (w C : ℕ) :
    (constLeCircuit w C).size ≤ (w + 1) ^ 2 + 2 := by
  unfold constLeCircuit
  split_ifs
  · rw [size_or2Gate, size_andGate, size_orGate]
    have h1 : ∑ k : Fin w, (litBit k (C.testBit k.val)).size ≤ w * 1 :=
      sum_fin_le fun k => size_litBit_le k _
    have h2 : ∑ j : Fin w, (if C.testBit j.val then constGate w false
        else andGate fun k : Fin w => if j.val < k.val then litBit k (C.testBit k.val)
          else if k = j then bitWire j else constGate w true).size ≤ w * (w + 1) :=
      sum_fin_le fun j => by
        split_ifs
        · rw [size_constGate]; omega
        · rw [size_andGate]
          have hk := sum_fin_le (c := 1) fun k : Fin w => show (if j.val < k.val then
              litBit k (C.testBit k.val) else if k = j then bitWire j else constGate w true).size
              ≤ 1 by
            split_ifs
            · exact size_litBit_le k _
            · rw [size_bitWire]; omega
            · rw [size_constGate]
          omega
    nlinarith
  · rw [size_constGate]; nlinarith

private theorem totalFanIn_constLeCircuit_le (w C : ℕ) :
    (constLeCircuit w C).totalFanIn ≤ 2 * w ^ 2 + 3 * w + 2 := by
  unfold constLeCircuit
  split_ifs
  · rw [totalFanIn_or2Gate, totalFanIn_andGate, totalFanIn_orGate]
    have h1 : ∑ k : Fin w, (litBit k (C.testBit k.val)).totalFanIn ≤ w * 1 :=
      sum_fin_le fun k => totalFanIn_litBit_le k _
    have h2 : ∑ j : Fin w, (if C.testBit j.val then constGate w false
        else andGate fun k : Fin w => if j.val < k.val then litBit k (C.testBit k.val)
          else if k = j then bitWire j else constGate w true).totalFanIn ≤ w * (2 * w) :=
      sum_fin_le fun j => by
        split_ifs
        · rw [totalFanIn_constGate]; exact Nat.zero_le _
        · rw [totalFanIn_andGate]
          have hk := sum_fin_le (c := 1) fun k : Fin w => show (if j.val < k.val then
              litBit k (C.testBit k.val) else if k = j then bitWire j
              else constGate w true).totalFanIn ≤ 1 by
            split_ifs
            · exact totalFanIn_litBit_le k _
            · rw [totalFanIn_bitWire]; omega
            · rw [totalFanIn_constGate]; omega
          omega
    nlinarith
  · rw [totalFanIn_constGate]; omega

/-! ### 1. Iterated integer addition in fixed depth `≤ 14` -/

/-- Exact unsigned integer sum of `m` `w`-bit words packed into `BitString (m * w)`. -/
@[expose] def iteratedAddVal (m w : ℕ) (x : BitString (m * w)) : ℕ :=
  ∑ a : Fin m, (BitString.equivFin w (BitString.block x a) : ℕ)

/-- Radix-`B` carry chain `c_0 = 0`, `c_{q + 1} = (A q + c_q) / B`. -/
private def blockCarry (B : ℕ) (A : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => (A q + blockCarry B A q) / B

private theorem blockCarry_le_one {B : ℕ} (hB : 2 ≤ B) (A : ℕ → ℕ) (K : ℕ)
    (hA : ∀ q < K, A q ≤ 2 * B - 2) :
    ∀ q ≤ K, blockCarry B A q ≤ 1 := by
  intro q hq
  induction q with
  | zero => exact Nat.zero_le 1
  | succ q ih =>
    rw [blockCarry]
    have hq' := ih (Nat.le_of_succ_le hq)
    have hAq := hA q hq
    have hlt : A q + blockCarry B A q < B * 2 := by omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)

private theorem blockCarry_eq_one_iff {B : ℕ} (hB : 2 ≤ B) (A : ℕ → ℕ) (K : ℕ)
    (hA : ∀ q < K, A q ≤ 2 * B - 2) :
    ∀ q ≤ K, blockCarry B A q = 1 ↔
      ∃ q' < q, B ≤ A q' ∧ ∀ j, q' < j → j < q → A j = B - 1 := by
  intro q hq
  induction q with
  | zero => simp [blockCarry]
  | succ q ih =>
    have hcle := blockCarry_le_one hB A K hA q (Nat.le_of_succ_le hq)
    have hAq := hA q hq
    have hih := ih (Nat.le_of_succ_le hq)
    rw [blockCarry]
    have hdiv1 : (A q + blockCarry B A q) / B = 1 ↔ B ≤ A q + blockCarry B A q := by
      have hlt2B : A q + blockCarry B A q < 2 * B := by omega
      constructor
      · intro h
        by_contra hlt
        rw [Nat.div_eq_of_lt (by omega)] at h
        omega
      · intro hge
        have hltB2 : A q + blockCarry B A q < B * 2 := by rw [Nat.mul_comm]; exact hlt2B
        have hle : (A q + blockCarry B A q) / B ≤ 1 :=
          Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hltB2)
        have h1 : 1 ≤ (A q + blockCarry B A q) / B := (Nat.one_le_div_iff (by omega)).2 hge
        omega
    rw [hdiv1]
    constructor
    · intro hge
      by_cases hBq : B ≤ A q
      · exact ⟨q, Nat.lt_succ_self q, hBq, fun j hj1 hj2 => by omega⟩
      · have hc1 : blockCarry B A q = 1 := by omega
        have hAqeq : A q = B - 1 := by omega
        obtain ⟨q', hq'q, hBq', hprop⟩ := hih.1 hc1
        refine ⟨q', Nat.lt_succ_of_lt hq'q, hBq', fun j hj1 hj2 => ?_⟩
        by_cases hjq : j < q
        · exact hprop j hj1 hjq
        · have : j = q := by omega
          exact this ▸ hAqeq
    · rintro ⟨q', hq'lt, hBq', hprop⟩
      by_cases hq'q : q' < q
      · have hAqeq : A q = B - 1 := hprop q hq'q (Nat.lt_succ_self q)
        have hc1 : blockCarry B A q = 1 :=
          hih.2 ⟨q', hq'q, hBq', fun j hj1 hj2 => hprop j hj1 (Nat.lt_succ_of_lt hj2)⟩
        omega
      · have : q' = q := by omega
        subst this
        omega

private theorem sum_blockCarry_eq (B : ℕ) (A : ℕ → ℕ) (K : ℕ) :
    (∑ q ∈ range K, ((A q + blockCarry B A q) % B) * B ^ q) + blockCarry B A K * B ^ K =
      ∑ q ∈ range K, A q * B ^ q := by
  induction K with
  | zero => simp [blockCarry]
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ]
    have hdm : (A K + blockCarry B A K) % B + B * blockCarry B A (K + 1) =
        A K + blockCarry B A K := by
      rw [blockCarry, Nat.mod_add_div]
    have hmul : ((A K + blockCarry B A K) % B) * B ^ K + blockCarry B A (K + 1) * B ^ (K + 1) =
        A K * B ^ K + blockCarry B A K * B ^ K := by
      calc ((A K + blockCarry B A K) % B) * B ^ K + blockCarry B A (K + 1) * B ^ (K + 1)
          = ((A K + blockCarry B A K) % B + B * blockCarry B A (K + 1)) * B ^ K := by
            rw [pow_succ']; ring
        _ = (A K + blockCarry B A K) * B ^ K := by rw [hdm]
        _ = A K * B ^ K + blockCarry B A K * B ^ K := by ring
    linarith

private theorem testBit_sum_radix {b K : ℕ} (hb : 1 ≤ b) (d : ℕ → ℕ)
    (hd : ∀ q < K, d q < 2 ^ b) (j : ℕ) :
    (∑ q ∈ range K, d q * (2 ^ b) ^ q).testBit j =
      if j < K * b then (d (j / b)).testBit (j % b) else false := by
  have hlt : ∑ q ∈ range K, d q * (2 ^ b) ^ q < (2 ^ b) ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, pow_succ]
      have h1 := ih (fun q hq => hd q (Nat.lt_succ_of_lt hq))
      have h2 := hd K (Nat.lt_succ_self K)
      have h3 : (d K + 1) * (2 ^ b) ^ K ≤ 2 ^ b * (2 ^ b) ^ K :=
        Nat.mul_le_mul_right _ h2
      have h4 : (d K + 1) * (2 ^ b) ^ K = d K * (2 ^ b) ^ K + (2 ^ b) ^ K := by ring
      have h5 : (2 ^ b) ^ K * 2 ^ b = 2 ^ b * (2 ^ b) ^ K := Nat.mul_comm _ _
      omega
  split_ifs with hj
  · set q₀ := j / b
    set r₀ := j % b
    have hq₀ : q₀ < K := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr₀ : r₀ < b := Nat.mod_lt j (by omega)
    have hjeq : j = q₀ * b + r₀ := by
      have h := Nat.div_add_mod j b
      rw [Nat.mul_comm] at h
      exact h.symm
    have hsplit : ∑ q ∈ range K, d q * (2 ^ b) ^ q =
        (∑ q ∈ range q₀, d q * (2 ^ b) ^ q) +
        d q₀ * 2 ^ (q₀ * b) +
        (∑ q ∈ range (K - (q₀ + 1)), d (q + (q₀ + 1)) * (2 ^ b) ^ q) * 2 ^ ((q₀ + 1) * b) := by
      have hK : K = (q₀ + 1) + (K - (q₀ + 1)) := by omega
      conv_lhs => rw [hK, sum_range_add, sum_range_succ]
      have hpow1 : (2 ^ b) ^ q₀ = 2 ^ (q₀ * b) := by rw [← pow_mul, Nat.mul_comm]
      rw [hpow1]
      congr 1
      rw [sum_mul]
      refine sum_congr rfl fun q _ => ?_
      rw [show q₀ + 1 + q = q + (q₀ + 1) by omega, pow_add, ← pow_mul, ← pow_mul,
        Nat.mul_comm b (q₀ + 1)]
      ring
    have hlow : ∑ q ∈ range q₀, d q * (2 ^ b) ^ q < 2 ^ (q₀ * b) := by
      have hlt' : ∀ m ≤ K, ∑ q ∈ range m, d q * (2 ^ b) ^ q < (2 ^ b) ^ m := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [sum_range_succ, pow_succ]
          have h1 := ihm (Nat.le_of_succ_le hm)
          have h2 := hd m hm
          have h3 : (d m + 1) * (2 ^ b) ^ m ≤ 2 ^ b * (2 ^ b) ^ m :=
            Nat.mul_le_mul_right _ h2
          nlinarith
      have := hlt' q₀ hq₀.le
      rwa [← pow_mul, Nat.mul_comm] at this
    rw [hsplit, hjeq, Nat.testBit, Nat.shiftRight_eq_div_pow]
    set L := ∑ q ∈ range q₀, d q * (2 ^ b) ^ q
    set H := ∑ q ∈ range (K - (q₀ + 1)), d (q + (q₀ + 1)) * (2 ^ b) ^ q
    have hpow_hi : 2 ^ ((q₀ + 1) * b) = 2 ^ (b - r₀) * 2 ^ (q₀ * b + r₀) := by
      rw [← pow_add]
      congr 1
      rw [Nat.add_mul, one_mul]
      omega
    have hdiv_step : (L + d q₀ * 2 ^ (q₀ * b) + H * 2 ^ ((q₀ + 1) * b)) / 2 ^ (q₀ * b + r₀) =
        d q₀ / 2 ^ r₀ + H * 2 ^ (b - r₀) := by
      rw [hpow_hi, ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
      congr 1
      rw [pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, zero_add]
    rw [hdiv_step, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have heven : 2 ∣ H * 2 ^ (b - r₀) := by
      have hpos : 1 ≤ b - r₀ := by omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hpos
      rw [ht, pow_succ]
      exact ⟨H * 2 ^ t, by ring⟩
    obtain ⟨t, ht⟩ := heven
    rw [ht]
    simp
  · rw [← pow_mul, Nat.mul_comm] at hlt
    exact Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))

/-- Block bit-width `b = ⌊log₂ m⌋ + 1` for iterated addition of `m` words. -/
private def addBlockBits (m : ℕ) : ℕ := Nat.log 2 m + 1

/-- Number of blocks `K = w / b + 2` for iterated addition of `m` `w`-bit words. -/
private def addNumBlocks (m w : ℕ) : ℕ := w / addBlockBits m + 2

private def addBlockWeight (m w : ℕ) (q : Fin (addNumBlocks m w)) (p : Fin (m * w)) : ℕ :=
  let b := addBlockBits m
  let j := (finProdFinEquiv.symm p).2.val
  if q.val * b ≤ j ∧ j < (q.val + 1) * b then 2 ^ (j - q.val * b) else 0

private theorem sum_addBlockWeight_le (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    ∑ p : Fin (m * w), addBlockWeight m w q p ≤ m * (2 ^ addBlockBits m - 1) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine (sum_le_sum (g := fun _ => 2 ^ addBlockBits m - 1) fun a _ => ?_).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
  have hstep : ∑ j : Fin w, addBlockWeight m w q (finProdFinEquiv (a, j)) ≤
      ∑ r ∈ range (addBlockBits m), 2 ^ r := by
    let b := addBlockBits m
    let f : Fin w → ℕ := fun j =>
      if q.val * b ≤ j.val ∧ j.val < (q.val + 1) * b then 2 ^ (j.val - q.val * b) else 0
    have heq_f : ∀ j : Fin w, addBlockWeight m w q (finProdFinEquiv (a, j)) = f j := fun j => by
      simp only [addBlockWeight, Equiv.symm_apply_apply, f, b]
    simp_rw [heq_f]
    rw [← sum_filter_ne_zero]
    have hlo : ∀ j ∈ (univ.filter fun j : Fin w => f j ≠ 0), q.val * b ≤ j.val := fun j hj => by
      have hne := (mem_filter.1 hj).2
      dsimp only [f] at hne
      split_ifs at hne with h
      · exact h.1
      · exact absurd rfl hne
    have hinj : ∀ j₁ ∈ (univ.filter fun j : Fin w => f j ≠ 0),
        ∀ j₂ ∈ (univ.filter fun j : Fin w => f j ≠ 0),
        j₁.val - q.val * b = j₂.val - q.val * b → j₁ = j₂ := by
      intro j₁ h₁ j₂ h₂ heq
      have := hlo j₁ h₁
      have := hlo j₂ h₂
      exact Fin.ext (by omega)
    calc ∑ j ∈ univ.filter (fun j : Fin w => f j ≠ 0), f j
        = ∑ j ∈ univ.filter (fun j : Fin w => f j ≠ 0), 2 ^ (j.val - q.val * b) := by
          refine sum_congr rfl fun j hj => ?_
          have := (mem_filter.1 hj).2
          dsimp only [f] at this ⊢
          split_ifs at this ⊢
          · rfl
          · exact absurd rfl this
      _ = ∑ r ∈ (univ.filter (fun j : Fin w => f j ≠ 0)).image (fun j : Fin w => j.val - q.val * b),
            2 ^ r := (sum_image hinj).symm
      _ ≤ ∑ r ∈ range b, 2 ^ r := by
          refine sum_le_sum_of_subset fun r hr => ?_
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
          have := (mem_filter.1 hj).2
          dsimp only [f] at this
          split_ifs at this with h
          · exact mem_range.2 (by rw [Nat.add_mul, one_mul] at h; omega)
          · exact absurd rfl this
  exact hstep.trans_eq (sum_range_two_pow (addBlockBits m))

private theorem addBlockWeight_last (m w : ℕ) (p : Fin (m * w)) :
    addBlockWeight m w (Fin.last (w / addBlockBits m + 1)) p = 0 := by
  dsimp only [addBlockWeight]
  have hb : 0 < addBlockBits m := Nat.succ_pos _
  have hlt : (finProdFinEquiv.symm p).2.val < w := (finProdFinEquiv.symm p).2.isLt
  have hge : w < (w / addBlockBits m + 1) * addBlockBits m := by
    have h1 := Nat.div_add_mod w (addBlockBits m)
    have h2 := Nat.mod_lt w hb
    rw [Nat.mul_comm] at h1
    rw [Nat.add_mul, one_mul]
    omega
  exact ite_eq_right fun h => by rw [Fin.val_last] at h; omega

private theorem sum_addBlockVal_eq (m w : ℕ) (x : BitString (m * w)) :
    ∑ q : Fin (addNumBlocks m w),
        (∑ p : Fin (m * w), addBlockWeight m w q p * (x p).toNat) *
          (2 ^ addBlockBits m) ^ q.val =
      iteratedAddVal m w x := by
  have hb : 0 < addBlockBits m := Nat.succ_pos _
  simp_rw [sum_mul]
  rw [sum_comm, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  unfold iteratedAddVal
  refine sum_congr rfl fun a _ => ?_
  rw [BitString.val_equivFin_eq_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [BitString.block_apply]
  have hq₀ : j.val / addBlockBits m < addNumBlocks m w := by
    have hdiv : j.val / addBlockBits m ≤ w / addBlockBits m := Nat.div_le_div_right j.isLt.le
    dsimp only [addNumBlocks]; omega
  rw [Finset.sum_eq_single ⟨j.val / addBlockBits m, hq₀⟩]
  · simp only [addBlockWeight, Equiv.symm_apply_apply]
    have hmod : j.val = (j.val / addBlockBits m) * addBlockBits m + j.val % addBlockBits m := by
      have h := Nat.div_add_mod j.val (addBlockBits m); rw [Nat.mul_comm] at h; exact h.symm
    have hmlt : j.val % addBlockBits m < addBlockBits m := Nat.mod_lt j.val hb
    have hcond : j.val / addBlockBits m * addBlockBits m ≤ j.val ∧
        j.val < (j.val / addBlockBits m + 1) * addBlockBits m := by
      rw [Nat.add_mul, one_mul]; omega
    rw [ite_eq_left hcond]
    have hpow : 2 ^ (j.val - j.val / addBlockBits m * addBlockBits m) *
        (2 ^ addBlockBits m) ^ (j.val / addBlockBits m) = 2 ^ j.val := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have hcomm : addBlockBits m * (j.val / addBlockBits m) =
          (j.val / addBlockBits m) * addBlockBits m := Nat.mul_comm _ _
      omega
    calc 2 ^ (j.val - j.val / addBlockBits m * addBlockBits m) *
            (x (finProdFinEquiv (a, j))).toNat *
            (2 ^ addBlockBits m) ^ (j.val / addBlockBits m)
        = (x (finProdFinEquiv (a, j))).toNat *
            (2 ^ (j.val - j.val / addBlockBits m * addBlockBits m) *
              (2 ^ addBlockBits m) ^ (j.val / addBlockBits m)) := by ring
      _ = (x (finProdFinEquiv (a, j))).toNat * 2 ^ j.val := by rw [hpow]
  · intro q _ hqne
    simp only [addBlockWeight, Equiv.symm_apply_apply]
    have hnot : ¬ (q.val * addBlockBits m ≤ j.val ∧ j.val < (q.val + 1) * addBlockBits m) := by
      rintro ⟨h1, h2⟩
      apply hqne
      ext
      have h2' : j.val < addBlockBits m * (q.val + 1) := by rw [Nat.mul_comm]; exact h2
      have hle1 : j.val / addBlockBits m ≤ q.val :=
        Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul h2')
      have hge1 : q.val ≤ j.val / addBlockBits m := (Nat.le_div_iff_mul_le hb).2 h1
      exact (le_antisymm hle1 hge1).symm
    rw [ite_eq_right hnot, zero_mul, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- Stage 1 of `iteratedAddCircuit`: compute the low and high radix-`B` digits `ℓ_q, h_q` of each
block sum `D_q` in depth `≤ 4`. -/
private def addStage1 (m w : ℕ) :
    Circuit signature (m * w)
      (addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) :=
  let b := addBlockBits m
  let B := 2 ^ b
  let K := addNumBlocks m w
  (Circuit.pi fun idx : Fin (K * b) =>
    let p := finProdFinEquiv.symm idx
    weightedSymCircuit (addBlockWeight m w p.1) fun v => (v % B).testBit p.2.val).append
  (Circuit.pi fun idx : Fin (K * b) =>
    let p := finProdFinEquiv.symm idx
    weightedSymCircuit (addBlockWeight m w p.1) fun v => (v / B).testBit p.2.val)

private def addPairWeight (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    Fin (addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) → ℕ :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | .inl i =>
      let p := finProdFinEquiv.symm i
      if p.1 = q then 2 ^ p.2.val else 0
    | .inr i =>
      let p := finProdFinEquiv.symm i
      if p.1.val + 1 = q.val then 2 ^ p.2.val else 0

private theorem sum_addPairWeight_le (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    ∑ idx, addPairWeight m w q idx ≤ 2 * (2 ^ addBlockBits m - 1) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have hgeom : ∑ r : Fin (addBlockBits m), 2 ^ r.val = 2 ^ addBlockBits m - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun r => 2 ^ r)]
    have haux : ∀ n : ℕ, ∑ r ∈ range n, 2 ^ r = 2 ^ n - 1 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [sum_range_succ, ih, pow_succ]
        have := Nat.one_le_two_pow (n := n)
        omega
    exact haux (addBlockBits m)
  have hleft : ∑ i : Fin (addNumBlocks m w * addBlockBits m),
      addPairWeight m w q (finSumFinEquiv (.inl i)) = 2 ^ addBlockBits m - 1 := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [addPairWeight, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single q]
    · simpa using hgeom
    · intro q' _ hne; simp [hne]
    · intro h; exact absurd (mem_univ q) h
  have hright : ∑ i : Fin (addNumBlocks m w * addBlockBits m),
      addPairWeight m w q (finSumFinEquiv (.inr i)) ≤ 2 ^ addBlockBits m - 1 := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [addPairWeight, Equiv.symm_apply_apply]
    by_cases hq0 : q.val = 0
    · have : ∀ q' : Fin (addNumBlocks m w), q'.val + 1 ≠ q.val := fun q' => by omega
      simp [this]
    · have hprev : q.val - 1 < addNumBlocks m w := by omega
      rw [Finset.sum_eq_single ⟨q.val - 1, hprev⟩]
      · have heq : (⟨q.val - 1, hprev⟩ : Fin (addNumBlocks m w)).val + 1 = q.val := by
          simp only; omega
        simpa [heq] using hgeom.le
      · intro q' _ hne
        have hne' : q'.val + 1 ≠ q.val := fun h => hne (Fin.ext (by simp only; omega))
        simp [hne']
      · intro h; exact absurd (mem_univ _) h
  omega

/-- Stage 2 of `iteratedAddCircuit`: pass `(ℓ, h)` through while computing block generate and
propagate bits `g_q = (A_q ≥ B)` and `p_q = (A_q = B - 1)` in depth `≤ 3`. -/
private def addStage2 (m w : ℕ) :
    Circuit signature
      (addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m)
      ((addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) +
        (addNumBlocks m w + addNumBlocks m w)) :=
  let B := 2 ^ addBlockBits m
  let K := addNumBlocks m w
  (Circuit.id signature _).append
    ((Circuit.pi fun q : Fin K => weightedGeGate (addPairWeight m w q) B).append
     (Circuit.pi fun q : Fin K => weightedEqCircuit (addPairWeight m w q) (B - 1)))

/-- Carry-in subcircuit for block `q` in Stage 3 of `iteratedAddCircuit`. -/
private def addStage3Carry (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    Circuit signature
      ((addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) +
        (addNumBlocks m w + addNumBlocks m w)) 1 :=
  let N := addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m
  let K := addNumBlocks m w
  orGate fun q' : Fin K =>
    if q'.val < q.val then
      andGate fun j : Fin K =>
        if j = q' then bitWire (Fin.natAdd N (Fin.castAdd K q'))
        else if q'.val < j.val ∧ j.val < q.val then
          bitWire (Fin.natAdd N (Fin.natAdd K j))
        else constGate (N + (K + K)) true
    else constGate (N + (K + K)) false

private theorem size_addStage3Carry_le (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    (addStage3Carry m w q).size ≤ addNumBlocks m w * (addNumBlocks m w + 1) + 1 := by
  unfold addStage3Carry
  rw [size_orGate]
  refine Nat.add_le_add_right ?_ 1
  refine (sum_le_sum (g := fun _ => addNumBlocks m w + 1) fun q' _ => ?_).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
  split_ifs
  · rw [size_andGate]
    refine Nat.add_le_add_right ?_ 1
    exact (sum_le_sum (g := fun _ => 1) fun j _ => by
      split_ifs <;> simp [size_bitWire, size_constGate]).trans_eq (by simp)
  · rw [size_constGate]; omega

private theorem totalFanIn_addStage3Carry_le (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    (addStage3Carry m w q).totalFanIn ≤ addNumBlocks m w * addNumBlocks m w + addNumBlocks m w := by
  unfold addStage3Carry
  rw [totalFanIn_orGate]
  refine Nat.add_le_add_right ?_ (addNumBlocks m w)
  refine (sum_le_sum (g := fun _ => addNumBlocks m w) fun q' _ => ?_).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
  split_ifs
  · rw [totalFanIn_andGate]
    have hk : ∑ j : Fin (addNumBlocks m w),
        (if j = q' then
          bitWire (Fin.natAdd
            (addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m)
            (Fin.castAdd (addNumBlocks m w) q'))
         else if q'.val < j.val ∧ j.val < q.val then
          bitWire (Fin.natAdd
            (addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m)
            (Fin.natAdd (addNumBlocks m w) j))
         else constGate _ true).totalFanIn = 0 :=
      sum_eq_zero fun j _ => by split_ifs <;> simp [totalFanIn_bitWire, totalFanIn_constGate]
    omega
  · rw [totalFanIn_constGate]; exact Nat.zero_le _

/-- Stage 3 of `iteratedAddCircuit`: pass `(ℓ, h)` through while computing exact block carry-ins
`c_q = ⋁_{q' < q} (g_{q'} ∧ ⋀_{q' < j < q} p_j)` in depth `≤ 3`. -/
private def addStage3 (m w : ℕ) :
    Circuit signature
      ((addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) +
        (addNumBlocks m w + addNumBlocks m w))
      ((addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) +
        addNumBlocks m w) :=
  let K := addNumBlocks m w
  (Circuit.wiring signature (Fin.castAdd (K + K))).append (Circuit.pi (addStage3Carry m w))

private def addFinalWeight (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    Fin ((addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) +
      addNumBlocks m w) → ℕ :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | .inl i => addPairWeight m w q i
    | .inr q' => if q' = q then 1 else 0

private theorem sum_addFinalWeight_le (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    ∑ idx, addFinalWeight m w q idx ≤ 2 * (2 ^ addBlockBits m - 1) + 1 := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have h1 := sum_addPairWeight_le m w q
  have h2 : ∑ q' : Fin (addNumBlocks m w),
      addFinalWeight m w q (finSumFinEquiv (.inr q')) = 1 := by
    simp only [addFinalWeight, Equiv.symm_apply_apply, sum_ite_eq', mem_univ, ↓reduceIte]
  have h1' : ∑ i, addFinalWeight m w q (finSumFinEquiv (.inl i)) =
      ∑ i, addPairWeight m w q i := by
    refine sum_congr rfl fun i _ => ?_
    simp [addFinalWeight]
  omega

/-- Stage 4 of `iteratedAddCircuit`: compute all `outW` output bits `(A_q + c_q) % B` (and `false`
for positions `≥ K * b`) in depth `≤ 4`. -/
private def addStage4 (m w outW : ℕ) :
    Circuit signature
      ((addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m) +
        addNumBlocks m w)
      outW :=
  let b := addBlockBits m
  let B := 2 ^ b
  let K := addNumBlocks m w
  Circuit.pi fun j : Fin outW =>
    if hj : j.val < K * b then
      have hq : j.val / b < K := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      weightedSymCircuit (addFinalWeight m w ⟨j.val / b, hq⟩) fun v => (v % B).testBit (j.val % b)
    else
      constGate _ false

/-- **Fixed-depth threshold circuit for iterated integer addition** [ChandraStockmeyerVishkin1984;
Vollmer1999]: sums `m` unsigned `w`-bit numbers and outputs the low `outW` bits of their sum in
depth `≤ 14` and polynomial gate and wire count. -/
def iteratedAddCircuit (m w outW : ℕ) : Circuit signature (m * w) outW :=
  (addStage4 m w outW).comp ((addStage3 m w).comp ((addStage2 m w).comp (addStage1 m w)))

/-- Raw weighted block sum `D_q = ∑ p, addBlockWeight m w q p * x_p`. -/
private def addBlockSum (m w : ℕ) (x : BitString (m * w)) (q : ℕ) : ℕ :=
  if hq : q < addNumBlocks m w then
    ∑ p : Fin (m * w), addBlockWeight m w ⟨q, hq⟩ p * (x p).toNat
  else 0

/-- Paired radix-`B` block digit `A_q = (D_q % B) + (D_{q - 1} / B)`. -/
private def addBlockPair (m w : ℕ) (x : BitString (m * w)) (q : ℕ) : ℕ :=
  let B := 2 ^ addBlockBits m
  addBlockSum m w x q % B + if q = 0 then 0 else addBlockSum m w x (q - 1) / B

private theorem addBlockSum_div_le (m w : ℕ) (x : BitString (m * w)) (q : ℕ) :
    addBlockSum m w x q / 2 ^ addBlockBits m ≤ 2 ^ addBlockBits m - 2 := by
  set B := 2 ^ addBlockBits m
  have hB2 : 2 ≤ B := by
    simpa only [B, addBlockBits, pow_one] using
      Nat.pow_le_pow_right two_pos (Nat.succ_pos (Nat.log 2 m))
  unfold addBlockSum
  split_ifs with hq
  · have h1 := (weightedSum_le (addBlockWeight m w ⟨q, hq⟩) x).trans
      (sum_addBlockWeight_le m w ⟨q, hq⟩)
    have hm : m ≤ B - 1 := Nat.le_pred_of_lt (Nat.lt_pow_succ_log_self one_lt_two m)
    have hsq := h1.trans (Nat.mul_le_mul_right _ hm)
    have hlt : (∑ p : Fin (m * w), addBlockWeight m w ⟨q, hq⟩ p * (x p).toNat) < B * (B - 1) := by
      have hmul : (B - 1) * (B - 1) < (B - 1) * B :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      rw [Nat.mul_comm (B - 1) B] at hmul
      exact hsq.trans_lt hmul
    have := Nat.div_lt_of_lt_mul hlt
    omega
  · simp

private theorem addBlockPair_le (m w : ℕ) (x : BitString (m * w)) (q : ℕ) :
    addBlockPair m w x q ≤ 2 * 2 ^ addBlockBits m - 2 := by
  set B := 2 ^ addBlockBits m
  have hB2 : 2 ≤ B := by
    simpa only [B, addBlockBits, pow_one] using
      Nat.pow_le_pow_right two_pos (Nat.succ_pos (Nat.log 2 m))
  have h1 : addBlockSum m w x q % B ≤ B - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ (by omega))
  dsimp only [addBlockPair]
  split_ifs
  · omega
  · have h2 := addBlockSum_div_le m w x (q - 1)
    omega

private theorem eval_addStage1_pair (m w : ℕ) (x : BitString (m * w))
    (q : Fin (addNumBlocks m w)) :
    ∑ idx, addPairWeight m w q idx * ((addStage1 m w).eval interpretation x idx).toNat =
      addBlockPair m w x q.val := by
  let b := addBlockBits m
  let B := 2 ^ b
  let K := addNumBlocks m w
  have hB2 : 2 ≤ B := by
    simpa only [B, b, addBlockBits, pow_one] using Nat.pow_le_pow_right two_pos (Nat.succ_pos _)
  set y1 := (addStage1 m w).eval interpretation x
  have hD (q' : Fin K) : addBlockSum m w x q'.val =
      ∑ p : Fin (m * w), addBlockWeight m w q' p * (x p).toNat := by
    dsimp only [addBlockSum]
    rw [dite_eq_left q'.isLt]
  have hy1_left (q' : Fin K) (r : Fin b) :
      y1 (finSumFinEquiv (.inl (finProdFinEquiv (q', r)))) =
        (addBlockSum m w x q'.val % B).testBit r.val := by
    simp only [y1, addStage1, circuit_simps, finSumFinEquiv_apply_left, Fin.append_left,
      Equiv.symm_apply_apply, eval_weightedSymCircuit, hD, B, b]
  have hy1_right (q' : Fin K) (r : Fin b) :
      y1 (finSumFinEquiv (.inr (finProdFinEquiv (q', r)))) =
        (addBlockSum m w x q'.val / B).testBit r.val := by
    simp only [y1, addStage1, circuit_simps, finSumFinEquiv_apply_right, Fin.append_right,
      Equiv.symm_apply_apply, eval_weightedSymCircuit, hD, B, b]
  have hbit_sum (v : ℕ) (hv : v < B) : ∑ r : Fin b, 2 ^ r.val * (v.testBit r.val).toNat = v := by
    have h := BitString.val_equivFin_eq_sum ((BitString.equivFin b).symm ⟨v, hv⟩)
    simp only [Equiv.apply_symm_apply, BitString.equivFin_symm_apply] at h
    simpa only [mul_comm] using h.symm
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have hL : ∑ i : Fin (K * b),
      addPairWeight m w q (finSumFinEquiv (.inl i)) * (y1 (finSumFinEquiv (.inl i))).toNat =
        addBlockSum m w x q.val % B := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [addPairWeight, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single q]
    · simp only [↓reduceIte, hy1_left]
      exact hbit_sum _ (Nat.mod_lt _ (by omega))
    · intro q' _ hne; simp [hne]
    · intro h; exact absurd (mem_univ q) h
  have hR : ∑ i : Fin (K * b),
      addPairWeight m w q (finSumFinEquiv (.inr i)) * (y1 (finSumFinEquiv (.inr i))).toNat =
        if q.val = 0 then 0 else addBlockSum m w x (q.val - 1) / B := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [addPairWeight, Equiv.symm_apply_apply]
    split_ifs with hq0
    · exact sum_eq_zero fun q' _ => sum_eq_zero fun r _ => by rw [ite_eq_right (by omega), zero_mul]
    · have hprev : q.val - 1 < K := by omega
      rw [Finset.sum_eq_single ⟨q.val - 1, hprev⟩]
      · simp only [show q.val - 1 + 1 = q.val by omega, ↓reduceIte]
        have hlt : addBlockSum m w x (q.val - 1) / B < B := by
          have := addBlockSum_div_le m w x (q.val - 1)
          dsimp only [B, b] at hB2 ⊢
          omega
        simpa only [hy1_right] using hbit_sum _ hlt
      · intro q' _ hne
        exact sum_eq_zero fun r _ => by
          have hne' : q'.val + 1 ≠ q.val := fun h => hne (Fin.ext (by dsimp; omega))
          rw [ite_eq_right hne', zero_mul]
      · intro h; exact absurd (mem_univ _) h
  rw [hL, hR]
  rfl

private theorem eval_addStage3_carry (m w : ℕ) (x : BitString (m * w))
    (q : Fin (addNumBlocks m w)) :
    ((addStage3 m w).comp ((addStage2 m w).comp (addStage1 m w))).eval interpretation x
        (finSumFinEquiv (.inr q)) =
      decide (blockCarry (2 ^ addBlockBits m) (addBlockPair m w x) q.val = 1) := by
  let B := 2 ^ addBlockBits m
  let K := addNumBlocks m w
  have hB2 : 2 ≤ B := by
    simpa only [B, addBlockBits, pow_one] using Nat.pow_le_pow_right two_pos (Nat.succ_pos _)
  rw [Circuit.eval_comp, Circuit.eval_comp, Bool.eq_iff_iff, decide_eq_true_iff,
    blockCarry_eq_one_iff hB2 _ K (fun q' _ => addBlockPair_le m w x q') q.val q.isLt.le]
  set y1 := (addStage1 m w).eval interpretation x
  set y2 := (addStage2 m w).eval interpretation y1
  simp only [addStage3, addStage3Carry, circuit_simps, finSumFinEquiv_apply_right,
    Fin.append_right, eval_orGate, decide_eq_true_eq]
  have hgen (q' : Fin (addNumBlocks m w)) :
      y2 (Fin.natAdd (addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m)
          (Fin.castAdd (addNumBlocks m w) q')) =
        decide (B ≤ addBlockPair m w x q'.val) := by
    dsimp only [y2, addStage2, B]
    rw [Circuit.eval_append, Fin.append_right, Circuit.eval_append, Fin.append_left,
      Circuit.eval_pi]
    dsimp only
    rw [eval_weightedGeGate, eval_addStage1_pair]
  have hprop (k : Fin (addNumBlocks m w)) :
      y2 (Fin.natAdd (addNumBlocks m w * addBlockBits m + addNumBlocks m w * addBlockBits m)
          (Fin.natAdd (addNumBlocks m w) k)) =
        decide (addBlockPair m w x k.val = B - 1) := by
    dsimp only [y2, addStage2, B]
    rw [Circuit.eval_append, Fin.append_right, Circuit.eval_append, Fin.append_right,
      Circuit.eval_pi]
    dsimp only
    rw [eval_weightedEqCircuit, eval_addStage1_pair]
  constructor
  · rintro ⟨q', hq'⟩
    split_ifs at hq' with hlt
    · rw [eval_andGate, decide_eq_true_eq] at hq'
      refine ⟨q'.val, hlt, ?_, fun k hk1 hk2 => ?_⟩
      · have hg := hq' q'
        simpa only [↓reduceIte, eval_bitWire, hgen, decide_eq_true_eq] using hg
      · have hklt : k < K := hk2.trans q.isLt
        have hp := hq' ⟨k, hklt⟩
        have hne : (⟨k, hklt⟩ : Fin K) ≠ q' := fun h => by
          have : k = q'.val := by simpa using congrArg Fin.val h
          omega
        simpa only [hne, ↓reduceIte, hk1, hk2, and_self, eval_bitWire, hprop,
          decide_eq_true_eq] using hp
    · rw [eval_constGate] at hq'
      cases hq'
  · rintro ⟨q', hq'q, hBq', hmid⟩
    refine ⟨⟨q', hq'q.trans q.isLt⟩, ?_⟩
    simp only [hq'q, ↓reduceIte, eval_andGate, decide_eq_true_eq]
    intro k
    split_ifs with hkq hbtw
    · subst hkq
      simpa only [eval_bitWire, hgen, decide_eq_true_eq] using hBq'
    · simpa only [eval_bitWire, hprop, decide_eq_true_eq] using hmid k.val hbtw.1 hbtw.2
    · exact eval_constGate _ true y2 0

private theorem sum_addBlockPair_carry_eq (m w : ℕ) (x : BitString (m * w)) :
    let B := 2 ^ addBlockBits m
    ∑ q ∈ range (addNumBlocks m w),
        ((addBlockPair m w x q + blockCarry B (addBlockPair m w x) q) % B) * B ^ q =
      iteratedAddVal m w x := by
  let b := addBlockBits m
  let B := 2 ^ b
  let K := addNumBlocks m w
  have hB2 : 2 ≤ B := by
    simpa only [B, b, addBlockBits, pow_one] using Nat.pow_le_pow_right two_pos (Nat.succ_pos _)
  have hDlast : addBlockSum m w x (w / b + 1) = 0 := by
    have hlt : w / b + 1 < K := by dsimp only [K, addNumBlocks, b]; omega
    dsimp only [addBlockSum]
    rw [dite_eq_left hlt]
    exact sum_eq_zero fun p _ => by
      have : (⟨w / b + 1, hlt⟩ : Fin K) = Fin.last (w / b + 1) := rfl
      rw [this, addBlockWeight_last, zero_mul]
  have hcarryK : blockCarry B (addBlockPair m w x) K = 0 := by
    have hKeq : K = (w / b + 1) + 1 := rfl
    rw [hKeq, blockCarry]
    have hcl := blockCarry_le_one hB2 _ K (fun q _ => addBlockPair_le m w x q) (w / b + 1)
      (by dsimp only [K, addNumBlocks, b]; omega)
    have hAlast : addBlockPair m w x (w / b + 1) ≤ B - 2 := by
      dsimp only [addBlockPair]
      rw [hDlast, Nat.zero_mod, zero_add, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
      exact addBlockSum_div_le m w x (w / b)
    exact Nat.div_eq_of_lt (by omega)
  have hsum_A : ∑ q ∈ range K, addBlockPair m w x q * B ^ q = iteratedAddVal m w x := by
    rw [← sum_addBlockVal_eq m w x]
    have hDsum : ∑ q ∈ range K, addBlockSum m w x q * B ^ q =
        (∑ q ∈ range K, (addBlockSum m w x q % B) * B ^ q) +
        ∑ q ∈ range K, (addBlockSum m w x q / B) * B ^ (q + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      have hdm := Nat.mod_add_div (addBlockSum m w x q) B
      calc addBlockSum m w x q * B ^ q
          = (addBlockSum m w x q % B + B * (addBlockSum m w x q / B)) * B ^ q := by rw [hdm]
        _ = (addBlockSum m w x q % B) * B ^ q + (addBlockSum m w x q / B) * B ^ (q + 1) := by
          rw [pow_succ']; ring
    have hshift : ∑ q ∈ range K, (addBlockSum m w x q / B) * B ^ (q + 1) =
        ∑ q ∈ range K, (if q = 0 then 0 else addBlockSum m w x (q - 1) / B) * B ^ q := by
      have hKsucc : K = (w / b + 1) + 1 := rfl
      conv_lhs => rw [hKsucc, sum_range_succ]
      conv_rhs => rw [hKsucc, sum_range_succ']
      simp only [hDlast, Nat.zero_div, zero_mul, add_zero, ↓reduceIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    have hfin : ∑ q : Fin K, (∑ p : Fin (m * w), addBlockWeight m w q p * (x p).toNat) * B ^ q.val =
        ∑ q ∈ range K, addBlockSum m w x q * B ^ q := by
      rw [← Fin.sum_univ_eq_sum_range (fun q => addBlockSum m w x q * B ^ q)]
      refine sum_congr rfl fun q _ => ?_
      dsimp only [addBlockSum]
      rw [dite_eq_left q.isLt]
    rw [hfin, hDsum, hshift, ← sum_add_distrib]
    exact sum_congr rfl fun q _ => by simp only [addBlockPair, add_mul, B, b]
  have h := sum_blockCarry_eq B (addBlockPair m w x) K
  rw [hcarryK, zero_mul, add_zero, hsum_A] at h
  exact h

theorem eval_iteratedAddCircuit (m w outW : ℕ) (x : BitString (m * w)) (j : Fin outW) :
    (iteratedAddCircuit m w outW).eval interpretation x j =
      (iteratedAddVal m w x).testBit j.val := by
  let b := addBlockBits m
  let B := 2 ^ b
  let K := addNumBlocks m w
  have hb1 : 1 ≤ b := Nat.succ_pos _
  have hB2 : 2 ≤ B := by
    simpa only [B, b, addBlockBits, pow_one] using Nat.pow_le_pow_right two_pos hb1
  set y1 := (addStage1 m w).eval interpretation x
  set y3 := ((addStage3 m w).comp ((addStage2 m w).comp (addStage1 m w))).eval interpretation x
  have hy3_left (idx : Fin (K * b + K * b)) : y3 (finSumFinEquiv (.inl idx)) = y1 idx := by
    simp only [y3, y1, addStage3, addStage2, circuit_simps, finSumFinEquiv_apply_left,
      Fin.append_left]
    rfl
  rw [← sum_addBlockPair_carry_eq m w x,
    testBit_sum_radix hb1 _ (fun q _ => Nat.mod_lt _ (by omega))]
  simp only [iteratedAddCircuit, Circuit.eval_comp, addStage4, Circuit.eval_pi]
  split_ifs with hj
  · rw [eval_weightedSymCircuit]
    have hq : j.val / b < K := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hfinW : ∑ idx, addFinalWeight m w ⟨j.val / b, hq⟩ idx * (y3 idx).toNat =
        addBlockPair m w x (j.val / b) + blockCarry B (addBlockPair m w x) (j.val / b) := by
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      have hL : ∑ i, addFinalWeight m w ⟨j.val / b, hq⟩ (finSumFinEquiv (.inl i)) *
          (y3 (finSumFinEquiv (.inl i))).toNat = addBlockPair m w x (j.val / b) := by
        simpa only [addFinalWeight, Equiv.symm_apply_apply, hy3_left] using
          eval_addStage1_pair m w x ⟨j.val / b, hq⟩
      have hR : ∑ q' : Fin K, addFinalWeight m w ⟨j.val / b, hq⟩ (finSumFinEquiv (.inr q')) *
          (y3 (finSumFinEquiv (.inr q'))).toNat =
          blockCarry B (addBlockPair m w x) (j.val / b) := by
        simp only [addFinalWeight, Equiv.symm_apply_apply, y3, eval_addStage3_carry]
        rw [Finset.sum_eq_single ⟨j.val / b, hq⟩]
        · simp only [↓reduceIte, one_mul]
          have hle := blockCarry_le_one hB2 _ K (fun q' _ => addBlockPair_le m w x q')
            (j.val / b) hq.le
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with hc | hc <;> simp [B, b, hc]
        · intro q' _ hne; simp [hne]
        · intro h; exact absurd (mem_univ _) h
      rw [hL, hR]
    simp only [y3, Circuit.eval_comp] at hfinW
    rw [hfinW]
  · exact eval_constGate _ false y3 0

theorem depth_iteratedAddCircuit_le (m w outW : ℕ) :
    (iteratedAddCircuit m w outW).depth ≤ 14 := by
  have hd1 : (addStage1 m w).depth ≤ 4 := by
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_) <;>
      exact Circuit.depth_pi_le _ fun _ => depth_weightedSymCircuit_le _ _
  have hd2 : (addStage2 m w).depth ≤ 3 := by
    refine (Circuit.depth_append_le _ _).trans
      (max_le (by rw [Circuit.id, Circuit.depth_wiring]; omega) ?_)
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · exact Circuit.depth_pi_le _ fun q => by rw [depth_weightedGeGate]; omega
    · exact Circuit.depth_pi_le _ fun q => depth_weightedEqCircuit_le _ _
  have hd3 : (addStage3 m w).depth ≤ 3 := by
    refine (Circuit.depth_append_le _ _).trans (max_le (by rw [Circuit.depth_wiring]; omega) ?_)
    refine Circuit.depth_pi_le _ fun q => depth_orGate_le _ fun q' => ?_
    split_ifs
    · exact depth_andGate_le _ fun j => by
        split_ifs
        · rw [depth_bitWire]; omega
        · rw [depth_bitWire]; omega
        · rw [depth_constGate]
    · rw [depth_constGate]; omega
  have hd4 : (addStage4 m w outW).depth ≤ 4 :=
    Circuit.depth_pi_le _ fun j => by
      split_ifs
      · exact depth_weightedSymCircuit_le _ _
      · rw [depth_constGate]; omega
  have hc1 := Circuit.depth_comp_le (addStage2 m w) (addStage1 m w)
  have hc2 := Circuit.depth_comp_le (addStage3 m w) ((addStage2 m w).comp (addStage1 m w))
  have hc3 := Circuit.depth_comp_le (addStage4 m w outW)
    ((addStage3 m w).comp ((addStage2 m w).comp (addStage1 m w)))
  dsimp only [iteratedAddCircuit]
  omega

private theorem two_pow_addBlockBits_le (m : ℕ) : 2 ^ addBlockBits m ≤ 2 * (m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · decide
  · rw [addBlockBits, pow_succ']
    have := Nat.pow_log_le_self 2 hm.ne'
    omega

private theorem addBlockBits_le (m : ℕ) : addBlockBits m ≤ m + 1 := by
  have := Nat.log_le_self 2 m
  dsimp only [addBlockBits]; omega

private theorem addNumBlocks_le (m w : ℕ) : addNumBlocks m w ≤ w + 2 := by
  have := Nat.div_le_self w (addBlockBits m)
  dsimp only [addNumBlocks]; omega

private theorem addNumBlocks_mul_addBlockBits_le (m w : ℕ) :
    addNumBlocks m w * addBlockBits m ≤ w + 2 * (m + 1) := by
  dsimp only [addNumBlocks]
  rw [Nat.add_mul]
  have h1 : w / addBlockBits m * addBlockBits m ≤ w := Nat.div_mul_le_self w (addBlockBits m)
  have h2 := addBlockBits_le m
  omega

private theorem sum_addBlockWeight_le_sq (m w : ℕ) (q : Fin (addNumBlocks m w)) :
    ∑ p : Fin (m * w), addBlockWeight m w q p ≤ 2 * (m + 1) ^ 2 := by
  have hB := two_pow_addBlockBits_le m
  calc ∑ p, addBlockWeight m w q p ≤ m * (2 ^ addBlockBits m - 1) := sum_addBlockWeight_le m w q
    _ ≤ (m + 1) * (2 * (m + 1)) := Nat.mul_le_mul (Nat.le_succ m) (by omega)
    _ = 2 * (m + 1) ^ 2 := by ring

theorem size_iteratedAddCircuit_le (m w outW : ℕ) :
    (iteratedAddCircuit m w outW).size ≤
      30 * (w + 2 * m + 2) * (m + 1) ^ 2 + 20 * (w + 2) ^ 3 + 30 * outW * (m + 1) + 20 := by
  have hB := two_pow_addBlockBits_le m
  have hK := addNumBlocks_le m w
  have hKb : addNumBlocks m w * addBlockBits m ≤ w + 2 * m + 2 := by
    have := addNumBlocks_mul_addBlockBits_le m w; omega
  have hs1 : (addStage1 m w).size ≤
      2 * (addNumBlocks m w * addBlockBits m) * (8 * (m + 1) ^ 2 + 5) := by
    simp only [addStage1, circuit_simps]
    have hhalf (f : ℕ → Fin (addBlockBits m) → Bool) :
        ∑ idx : Fin (addNumBlocks m w * addBlockBits m),
            (weightedSymCircuit (addBlockWeight m w (finProdFinEquiv.symm idx).1)
              (fun v => f v (finProdFinEquiv.symm idx).2)).size ≤
          (addNumBlocks m w * addBlockBits m) * (8 * (m + 1) ^ 2 + 5) :=
      sum_fin_le fun idx => by
        have := size_weightedSymCircuit_le (addBlockWeight m w (finProdFinEquiv.symm idx).1)
          (fun v => f v (finProdFinEquiv.symm idx).2)
        have := sum_addBlockWeight_le_sq m w (finProdFinEquiv.symm idx).1
        omega
    have hA := hhalf (fun v r => (v % 2 ^ addBlockBits m).testBit r.val)
    have hB' := hhalf (fun v r => (v / 2 ^ addBlockBits m).testBit r.val)
    nlinarith
  have hs2 : (addStage2 m w).size ≤ 5 * addNumBlocks m w := by
    simp only [addStage2, circuit_simps, size_weightedGeGate, size_weightedEqCircuit,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hs3 : (addStage3 m w).size ≤
      addNumBlocks m w * (addNumBlocks m w * (addNumBlocks m w + 1) + 1) := by
    simp only [addStage3, circuit_simps, zero_add]
    exact sum_fin_le fun q => size_addStage3Carry_le m w q
  have hs4 : (addStage4 m w outW).size ≤ outW * (16 * (m + 1) + 9) := by
    simp only [addStage4, circuit_simps]
    exact sum_fin_le fun j => by
      split_ifs with hj
      · have hq : j.val / addBlockBits m < addNumBlocks m w :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have := size_weightedSymCircuit_le (addFinalWeight m w ⟨j.val / addBlockBits m, hq⟩)
          (fun v => (v % 2 ^ addBlockBits m).testBit (j.val % addBlockBits m))
        have := sum_addFinalWeight_le m w ⟨j.val / addBlockBits m, hq⟩
        omega
      · rw [size_constGate]; omega
  have h1le : 2 * (addNumBlocks m w * addBlockBits m) * (8 * (m + 1) ^ 2 + 5) ≤
      30 * (w + 2 * m + 2) * (m + 1) ^ 2 := by
    have hm2 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
    have hfac : 2 * (8 * (m + 1) ^ 2 + 5) ≤ 30 * (m + 1) ^ 2 := by omega
    calc _ = (addNumBlocks m w * addBlockBits m) * (2 * (8 * (m + 1) ^ 2 + 5)) := by ring
      _ ≤ (w + 2 * m + 2) * (30 * (m + 1) ^ 2) := Nat.mul_le_mul hKb hfac
      _ = 30 * (w + 2 * m + 2) * (m + 1) ^ 2 := by ring
  have h23le : 5 * addNumBlocks m w +
      addNumBlocks m w * (addNumBlocks m w * (addNumBlocks m w + 1) + 1) ≤ 20 * (w + 2) ^ 3 := by
    have := Nat.pow_le_pow_left hK 2; have := Nat.pow_le_pow_left hK 3; nlinarith
  have h4le : outW * (16 * (m + 1) + 9) ≤ 30 * outW * (m + 1) := by nlinarith
  simp only [iteratedAddCircuit, circuit_simps]
  omega

theorem totalFanIn_iteratedAddCircuit_le (m w outW : ℕ) :
    (iteratedAddCircuit m w outW).totalFanIn ≤
      60 * (w + 2 * m + 2) * (m + 1) ^ 4 + 20 * (w + 2) ^ 3 +
        100 * outW * (m + 1) ^ 2 + 20 * (w + 2) * (m + 1) + 20 := by
  have hB := two_pow_addBlockBits_le m
  have hK := addNumBlocks_le m w
  have hKb : addNumBlocks m w * addBlockBits m ≤ w + 2 * m + 2 := by
    have := addNumBlocks_mul_addBlockBits_le m w; omega
  have hw1 : (addStage1 m w).totalFanIn ≤
      2 * (addNumBlocks m w * addBlockBits m) *
        (2 * (2 * (m + 1) ^ 2 + 1) * (2 * (m + 1) ^ 2 + 2)) := by
    rw [addStage1, totalFanIn_append, totalFanIn_pi, totalFanIn_pi]
    have hhalf (f : ℕ → Fin (addBlockBits m) → Bool) :
        ∑ idx : Fin (addNumBlocks m w * addBlockBits m),
            (weightedSymCircuit (addBlockWeight m w (finProdFinEquiv.symm idx).1)
              (fun v => f v (finProdFinEquiv.symm idx).2)).totalFanIn ≤
          (addNumBlocks m w * addBlockBits m) *
            (2 * (2 * (m + 1) ^ 2 + 1) * (2 * (m + 1) ^ 2 + 2)) :=
      sum_fin_le fun idx => (totalFanIn_weightedSymCircuit_le _ _).trans <|
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
          (sum_addBlockWeight_le_sq m w _) 1))
          (Nat.add_le_add_right (sum_addBlockWeight_le_sq m w _) 2)
    have hA := hhalf (fun v r => (v % 2 ^ addBlockBits m).testBit r.val)
    have hB' := hhalf (fun v r => (v / 2 ^ addBlockBits m).testBit r.val)
    nlinarith
  have hw2 : (addStage2 m w).totalFanIn ≤ addNumBlocks m w * (12 * (m + 1) + 3) := by
    rw [addStage2, totalFanIn_append, totalFanIn_id, zero_add, totalFanIn_append, totalFanIn_pi,
      totalFanIn_pi]
    have hL : ∑ q : Fin (addNumBlocks m w),
        (weightedGeGate (addPairWeight m w q) (2 ^ addBlockBits m)).totalFanIn ≤
        addNumBlocks m w * (4 * (m + 1)) := sum_fin_le fun q => by
      rw [totalFanIn_weightedGeGate]
      have := sum_addPairWeight_le m w q
      omega
    have hR : ∑ q : Fin (addNumBlocks m w),
        (weightedEqCircuit (addPairWeight m w q) (2 ^ addBlockBits m - 1)).totalFanIn ≤
        addNumBlocks m w * (8 * (m + 1) + 3) := sum_fin_le fun q => by
      rw [totalFanIn_weightedEqCircuit]
      have := sum_addPairWeight_le m w q
      omega
    nlinarith
  have hw3 : (addStage3 m w).totalFanIn ≤
      addNumBlocks m w * (addNumBlocks m w * addNumBlocks m w + addNumBlocks m w) := by
    rw [addStage3, totalFanIn_append, totalFanIn_wiring, zero_add, totalFanIn_pi]
    exact sum_fin_le fun q => totalFanIn_addStage3Carry_le m w q
  have hw4 : (addStage4 m w outW).totalFanIn ≤
      outW * (2 * (4 * (m + 1) + 2) * (4 * (m + 1) + 3)) := by
    rw [addStage4, totalFanIn_pi]
    exact sum_fin_le fun j => by
      split_ifs with hj
      · have hq : j.val / addBlockBits m < addNumBlocks m w :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hM4 : ∑ idx, addFinalWeight m w ⟨j.val / addBlockBits m, hq⟩ idx ≤
            4 * (m + 1) + 1 := by
          have := sum_addFinalWeight_le m w ⟨j.val / addBlockBits m, hq⟩
          omega
        exact (totalFanIn_weightedSymCircuit_le _ _).trans
          (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hM4 1))
            (Nat.add_le_add_right hM4 2))
      · rw [totalFanIn_constGate]
        exact Nat.zero_le _
  have h1le : 2 * (addNumBlocks m w * addBlockBits m) *
      (2 * (2 * (m + 1) ^ 2 + 1) * (2 * (m + 1) ^ 2 + 2)) ≤
      60 * (w + 2 * m + 2) * (m + 1) ^ 4 := by
    have hm2 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
    have hfac : 2 * (2 * (2 * (m + 1) ^ 2 + 1) * (2 * (m + 1) ^ 2 + 2)) ≤ 60 * (m + 1) ^ 4 := by
      have : (m + 1) ^ 4 = ((m + 1) ^ 2) ^ 2 := by ring
      nlinarith
    calc _ = (addNumBlocks m w * addBlockBits m) *
            (2 * (2 * (2 * (m + 1) ^ 2 + 1) * (2 * (m + 1) ^ 2 + 2))) := by ring
      _ ≤ (w + 2 * m + 2) * (60 * (m + 1) ^ 4) := Nat.mul_le_mul hKb hfac
      _ = 60 * (w + 2 * m + 2) * (m + 1) ^ 4 := by ring
  have h2le : addNumBlocks m w * (12 * (m + 1) + 3) ≤ 20 * (w + 2) * (m + 1) := by nlinarith
  have h3le : addNumBlocks m w * (addNumBlocks m w * addNumBlocks m w + addNumBlocks m w) ≤
      20 * (w + 2) ^ 3 := by
    have hK2 := Nat.pow_le_pow_left hK 2
    have hK3 := Nat.pow_le_pow_left hK 3
    nlinarith
  have h4le : outW * (2 * (4 * (m + 1) + 2) * (4 * (m + 1) + 3)) ≤ 100 * outW * (m + 1) ^ 2 := by
    have : 2 * (4 * (m + 1) + 2) * (4 * (m + 1) + 3) ≤ 100 * (m + 1) ^ 2 := by nlinarith
    exact (Nat.mul_le_mul_left outW this).trans_eq (by ring)
  rw [iteratedAddCircuit, totalFanIn_comp, totalFanIn_comp, totalFanIn_comp]
  omega

/-- **Iterated integer addition in fixed-depth `TC⁰`** [ChandraStockmeyerVishkin1984;
Vollmer1999]: `m` unsigned `w`-bit numbers are summed in depth `≤ 14` with polynomial gate and
wire counts. -/
theorem exists_iteratedAdd_circuit (m w outW : ℕ) :
    ∃ C : Circuit signature (m * w) outW,
      (∀ x j, C.eval interpretation x j = (iteratedAddVal m w x).testBit j.val) ∧
      C.depth ≤ 14 ∧
      C.size ≤ 30 * (w + 2 * m + 2) * (m + 1) ^ 2 + 20 * (w + 2) ^ 3 +
        30 * outW * (m + 1) + 20 ∧
      C.totalFanIn ≤ 60 * (w + 2 * m + 2) * (m + 1) ^ 4 + 20 * (w + 2) ^ 3 +
        100 * outW * (m + 1) ^ 2 + 20 * (w + 2) * (m + 1) + 20 :=
  ⟨iteratedAddCircuit m w outW, eval_iteratedAddCircuit m w outW,
    depth_iteratedAddCircuit_le m w outW, size_iteratedAddCircuit_le m w outW,
    totalFanIn_iteratedAddCircuit_le m w outW⟩

/-! ### 2. Nonuniform CRT iterated integer multiplication in fixed depth `≤ 48` -/

/-- Exact unsigned integer product of `m` `w`-bit words packed into `BitString (m * w)`. -/
@[expose] def iteratedMulVal (m w : ℕ) (x : BitString (m * w)) : ℕ :=
  ∏ a : Fin m, (BitString.equivFin w (BitString.block x a) : ℕ)

/-- Explicit upper bound on the `s`-th prime from `Nat.le_card_primesLE_mul_log`. -/
private def crtPrimeBound (s : ℕ) : ℕ :=
  (s + 1) * (2 * Nat.log 2 (s + 1) + 4)

private theorem crtPrimeBound_le (s : ℕ) : crtPrimeBound s ≤ 6 * (s + 1) ^ 2 := by
  dsimp only [crtPrimeBound]
  have hlog : Nat.log 2 (s + 1) ≤ s + 1 := Nat.log_le_self 2 (s + 1)
  nlinarith

private theorem crtPrimeBound_pos (s : ℕ) : 0 < crtPrimeBound s := by
  dsimp only [crtPrimeBound]; positivity

/-- The `ν`-th small prime (`ν < s`) chosen from `Nat.primesLE (crtPrimeBound s)`. -/
private noncomputable def crtPrime (s : ℕ) (ν : Fin s) : ℕ :=
  ((Nat.primesLE (crtPrimeBound s)).orderEmbOfFin rfl)
    ⟨ν.val, lt_of_lt_of_le ν.isLt (Nat.le_card_primesLE_mul_log s)⟩

private theorem crtPrime_mem (s : ℕ) (ν : Fin s) :
    crtPrime s ν ∈ Nat.primesLE (crtPrimeBound s) :=
  Finset.orderEmbOfFin_mem _ rfl _

private theorem crtPrime_prime (s : ℕ) (ν : Fin s) : (crtPrime s ν).Prime := by
  have h := crtPrime_mem s ν
  rw [Nat.primesLE_eq_filter_Icc_one, mem_filter] at h
  exact h.2

private theorem crtPrime_le (s : ℕ) (ν : Fin s) : crtPrime s ν ≤ crtPrimeBound s := by
  have h := crtPrime_mem s ν
  rw [Nat.primesLE_eq_filter_Icc_one, mem_filter, mem_Icc] at h
  exact h.1.2

private theorem crtPrime_injective (s : ℕ) : Function.Injective (crtPrime s) := by
  intro ν₁ ν₂ h
  have hinj := ((Nat.primesLE (crtPrimeBound s)).orderEmbOfFin rfl).injective h
  exact Fin.ext (Fin.mk.inj hinj)

private theorem crtPrime_coprime (s : ℕ) {ν μ : Fin s} (h : ν ≠ μ) :
    (crtPrime s ν).Coprime (crtPrime s μ) :=
  (Nat.coprime_primes (crtPrime_prime s ν) (crtPrime_prime s μ)).2
    fun heq => h (crtPrime_injective s heq)

/-- Product `R = ∏_{ν < s} r_ν` of the first `s` primes. -/
private noncomputable def crtMod (s : ℕ) : ℕ :=
  ∏ ν : Fin s, crtPrime s ν

private theorem two_pow_le_crtMod (s : ℕ) : 2 ^ s ≤ crtMod s := by
  calc 2 ^ s = ∏ _ν : Fin s, (2 : ℕ) := by rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ ∏ ν : Fin s, crtPrime s ν :=
        Finset.prod_le_prod fun ν _ => (crtPrime_prime s ν).two_le

private theorem crtMod_pos (s : ℕ) : 0 < crtMod s :=
  lt_of_lt_of_le (Nat.two_pow_pos s) (two_pow_le_crtMod s)

private theorem iteratedMulVal_lt_crtMod (m w : ℕ) (x : BitString (m * w)) :
    iteratedMulVal m w x < crtMod (m * w + 1) := by
  have hprod : iteratedMulVal m w x ≤ 2 ^ (m * w) := by
    calc iteratedMulVal m w x
        ≤ ∏ _a : Fin m, 2 ^ w :=
          Finset.prod_le_prod fun a _ =>
            (BitString.equivFin w (BitString.block x a)).isLt.le
      _ = (2 ^ w) ^ m := by rw [prod_const, card_univ, Fintype.card_fin]
      _ = 2 ^ (m * w) := by rw [← pow_mul, Nat.mul_comm]
  have hlt : 2 ^ (m * w) < 2 ^ (m * w + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
  exact lt_of_le_of_lt hprod (hlt.trans_le (two_pow_le_crtMod (m * w + 1)))

private theorem size_crtMod_le {s : ℕ} (hs : 1 ≤ s) :
    Nat.size (crtMod s) ≤ s * crtPrimeBound s := by
  rw [Nat.size_le]
  have h1 : crtMod s ≤ crtPrimeBound s ^ s := by
    calc crtMod s = ∏ ν : Fin s, crtPrime s ν := rfl
      _ ≤ ∏ _ν : Fin s, crtPrimeBound s := Finset.prod_le_prod fun ν _ => crtPrime_le s ν
      _ = crtPrimeBound s ^ s := by rw [prod_const, card_univ, Fintype.card_fin]
  have h2 : crtPrimeBound s ^ s < (2 ^ crtPrimeBound s) ^ s :=
    Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have h3 : crtMod s < (2 ^ crtPrimeBound s) ^ s := lt_of_le_of_lt h1 h2
  rwa [← pow_mul, Nat.mul_comm] at h3

/-- Generator of `(ZMod p)ˣ` for a prime `p`. -/
private noncomputable def primeGen (p : ℕ) (hp : p.Prime) : (ZMod p)ˣ :=
  letI : Fact p.Prime := ⟨hp⟩
  (IsCyclic.exists_generator (α := (ZMod p)ˣ)).choose

private theorem exists_pow_primeGen_eq (p : ℕ) (hp : p.Prime) {a : ℕ} (ha : a % p ≠ 0) :
    ∃ r : ℕ, r < p - 1 ∧ (((primeGen p hp ^ r : (ZMod p)ˣ) : ZMod p)) = (a : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact ha (Nat.mod_eq_zero_of_dvd h0)
  let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) hne
  have hgen := (IsCyclic.exists_generator (α := (ZMod p)ˣ)).choose_spec u
  rw [Subgroup.mem_zpowers_iff] at hgen
  obtain ⟨k, hk⟩ := hgen
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpow1 : primeGen p hp ^ (p - 1) = 1 := by
    rw [← hcard]; exact pow_card_eq_one
  let r : ℕ := (k % (p - 1 : ℕ)).toNat
  have hr_nonneg : 0 ≤ k % (p - 1 : ℕ) := Int.emod_nonneg k (by exact_mod_cast hp1.ne')
  have hr_lt : r < p - 1 := by
    have hlt : k % (p - 1 : ℕ) < (p - 1 : ℕ) := Int.emod_lt_of_pos k (by exact_mod_cast hp1)
    omega
  have hr_eq : (r : ℤ) = k % (p - 1 : ℕ) := Int.toNat_of_nonneg hr_nonneg
  have hpow_eq : primeGen p hp ^ r = u := by
    have hdiv : k = (p - 1 : ℕ) * (k / (p - 1 : ℕ)) + (r : ℤ) := by
      rw [hr_eq]; exact (Int.mul_ediv_add_emod k (p - 1 : ℕ)).symm
    have hz : primeGen p hp ^ k = primeGen p hp ^ r := by
      conv_lhs => rw [hdiv]
      rw [zpow_add, zpow_mul, zpow_natCast, hpow1, one_zpow, one_mul, zpow_natCast]
    exact hz.symm.trans hk
  refine ⟨r, hr_lt, ?_⟩
  rw [hpow_eq]
  rfl

/-- Discrete logarithm of `a % p` base `primeGen p hp` (`0` when `p ∣ a`), depending only on
`a % p`. -/
private noncomputable def primeDlog (p : ℕ) (hp : p.Prime) (a : ℕ) : ℕ :=
  if h : (a % p) % p ≠ 0 then (exists_pow_primeGen_eq p hp h).choose else 0

private theorem primeDlog_mod (p : ℕ) (hp : p.Prime) (a : ℕ) :
    primeDlog p hp (a % p) = primeDlog p hp a := by
  simp only [primeDlog, Nat.mod_mod]

private theorem primeDlog_lt (p : ℕ) (hp : p.Prime) (a : ℕ) : primeDlog p hp a < p := by
  unfold primeDlog
  split_ifs with h
  · exact (exists_pow_primeGen_eq p hp h).choose_spec.1.trans (Nat.pred_lt hp.ne_zero)
  · exact hp.pos

private theorem primeGen_pow_sum_dlog_val {m : ℕ} (p : ℕ) (hp : p.Prime) (u : Fin m → ℕ)
    (hu : ∀ a : Fin m, u a % p ≠ 0) :
    (((primeGen p hp ^ (∑ a : Fin m, primeDlog p hp (u a)) : (ZMod p)ˣ) : ZMod p)).val =
      (∏ a : Fin m, u a) % p := by
  have : Fact p.Prime := ⟨hp⟩
  have heq : (((primeGen p hp ^ (∑ a : Fin m, primeDlog p hp (u a)) : (ZMod p)ˣ) : ZMod p)) =
      ((∏ a : Fin m, u a : ℕ) : ZMod p) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Units.coeHom_apply, map_prod, Nat.cast_prod]
    refine prod_congr rfl fun a _ => ?_
    have ha' : (u a % p) % p ≠ 0 := by rw [Nat.mod_mod]; exact hu a
    rw [Units.coeHom_apply]
    unfold primeDlog
    rw [dite_eq_left ha']
    exact (exists_pow_primeGen_eq p hp ha').choose_spec.2.trans (ZMod.natCast_mod (u a) p)
  rw [heq, ZMod.val_natCast]

/-- CRT idempotent `M_ν < R` satisfying `M_ν ≡ 1 (mod r_ν)` and `M_ν ≡ 0 (mod r_μ)` (`μ ≠ ν`). -/
private noncomputable def crtIdemp (s : ℕ) (ν : Fin s) : ℕ :=
  let Rν := ∏ μ ∈ univ.erase ν, crtPrime s μ
  have : Fact (crtPrime s ν).Prime := ⟨crtPrime_prime s ν⟩
  (Rν * ((Rν : ZMod (crtPrime s ν))⁻¹).val) % crtMod s

private theorem crtIdemp_mod_self (s : ℕ) (ν : Fin s) :
    crtIdemp s ν % crtPrime s ν = 1 := by
  have : Fact (crtPrime s ν).Prime := ⟨crtPrime_prime s ν⟩
  set Rν := ∏ μ ∈ univ.erase ν, crtPrime s μ
  have hdvd : crtPrime s ν ∣ crtMod s := Finset.dvd_prod_of_mem _ (mem_univ ν)
  have hcop : Nat.Coprime Rν (crtPrime s ν) :=
    Nat.Coprime.prod_left fun μ hμ => crtPrime_coprime s (ne_of_mem_erase hμ)
  have hne : (Rν : ZMod (crtPrime s ν)) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hd : crtPrime s ν ∣ Nat.gcd Rν (crtPrime s ν) := Nat.dvd_gcd h0 dvd_rfl
    rw [hcop.gcd_eq_one] at hd
    exact (crtPrime_prime s ν).not_dvd_one hd
  dsimp only [crtIdemp]
  rw [Nat.mod_mod_of_dvd _ hdvd, ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val,
    mul_inv_cancel₀ hne, ZMod.val_one]

private theorem crtIdemp_mod_ne (s : ℕ) {ν μ : Fin s} (h : μ ≠ ν) :
    crtIdemp s ν % crtPrime s μ = 0 := by
  have hdvd : crtPrime s μ ∣ crtMod s := Finset.dvd_prod_of_mem _ (mem_univ μ)
  have hdvdR : crtPrime s μ ∣ ∏ κ ∈ univ.erase ν, crtPrime s κ :=
    Finset.dvd_prod_of_mem _ (mem_erase.2 ⟨h, mem_univ μ⟩)
  dsimp only [crtIdemp]
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvdR _)

private theorem modEq_prod_of_pairwise_coprime {s S P : ℕ} (T : Finset (Fin s))
    (h : ∀ μ ∈ T, S ≡ P [MOD crtPrime s μ]) :
    S ≡ P [MOD ∏ μ ∈ T, crtPrime s μ] := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : (crtPrime s a).Coprime (∏ μ ∈ T, crtPrime s μ) :=
      Nat.Coprime.prod_right fun μ hμ => crtPrime_coprime s fun heq => ha (heq ▸ hμ)
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1
      ⟨h a (mem_insert_self a T), ih fun μ hμ => h μ (mem_insert_of_mem hμ)⟩

private theorem crt_reconstruct_mod {s P : ℕ} (hP : P < crtMod s) :
    (∑ ν : Fin s, ((P % crtPrime s ν) * crtIdemp s ν) % crtMod s) % crtMod s = P := by
  set S := ∑ ν : Fin s, ((P % crtPrime s ν) * crtIdemp s ν) % crtMod s
  have hmod (μ : Fin s) : S ≡ P [MOD crtPrime s μ] := by
    rw [Nat.ModEq, Finset.sum_nat_mod]
    have hdvd (ν : Fin s) : crtPrime s μ ∣ crtMod s := Finset.dvd_prod_of_mem _ (mem_univ μ)
    have hterm : ∀ ν : Fin s,
        (((P % crtPrime s ν) * crtIdemp s ν) % crtMod s) % crtPrime s μ =
        if ν = μ then P % crtPrime s μ else 0 := fun ν => by
      rw [Nat.mod_mod_of_dvd _ (hdvd ν)]
      by_cases hνμ : ν = μ
      · subst hνμ
        rw [ite_eq_left rfl, Nat.mul_mod, crtIdemp_mod_self, mul_one, Nat.mod_mod, Nat.mod_mod]
      · rw [ite_eq_right hνμ, Nat.mul_mod, crtIdemp_mod_ne s (Ne.symm hνμ), mul_zero, Nat.zero_mod]
    simp_rw [hterm]
    rw [sum_ite_eq' univ μ (fun _ => P % crtPrime s μ), ite_eq_left (mem_univ μ), Nat.mod_mod]
  have hmodR : S ≡ P [MOD crtMod s] := modEq_prod_of_pairwise_coprime univ fun μ _ => hmod μ
  exact Eq.trans hmodR (Nat.mod_eq_of_lt hP)

/-- Weight map for `u_a % r_ν`: bit `j` of operand `a` gets weight `2 ^ j % r_ν`. -/
private noncomputable def mulModWeight (m w s : ℕ) (ν : Fin s) (a : Fin m) : Fin (m * w) → ℕ :=
  fun p =>
    let pair := finProdFinEquiv.symm p
    if pair.1 = a then 2 ^ pair.2.val % crtPrime s ν else 0

private theorem sum_mulModWeight_le (m w s : ℕ) (ν : Fin s) (a : Fin m) :
    ∑ p : Fin (m * w), mulModWeight m w s ν a p ≤ w * crtPrimeBound s := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [mulModWeight, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]
    refine (sum_le_sum (g := fun _ => crtPrimeBound s) fun j _ =>
      (Nat.mod_lt _ (crtPrime_prime s ν).pos).le.trans (crtPrime_le s ν)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  · intro a' _ hne; simp [hne]
  · intro h; exact absurd (mem_univ a) h

private theorem weightedSum_mulModWeight_mod (m w s : ℕ) (ν : Fin s) (a : Fin m)
    (x : BitString (m * w)) :
    (∑ p : Fin (m * w), mulModWeight m w s ν a p * (x p).toNat) % crtPrime s ν =
      (BitString.equivFin w (BitString.block x a) : ℕ) % crtPrime s ν := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [mulModWeight, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]
    rw [BitString.val_equivFin_eq_sum, Finset.sum_nat_mod,
      Finset.sum_nat_mod (f := fun j : Fin w =>
        (BitString.block x a j).toNat * 2 ^ j.val)]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [BitString.block_apply]
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mul_comm, ← Nat.mul_mod]
  · intro a' _ hne; simp [hne]
  · intro h; exact absurd (mem_univ a) h

/-- Uniform discrete-log bit width `dW = Nat.size (crtPrimeBound s)`. -/
private def crtDlogBits (s : ℕ) : ℕ := Nat.size (crtPrimeBound s)

private theorem two_pow_crtDlogBits_le (s : ℕ) :
    2 ^ crtDlogBits s ≤ 2 * crtPrimeBound s := by
  have hpos := crtPrimeBound_pos s
  dsimp only [crtDlogBits]
  have hne : Nat.size (crtPrimeBound s) ≠ 0 := by
    intro h0
    have := Nat.size_eq_zero.1 h0
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  rw [hk, pow_succ']
  have hle : 2 ^ k ≤ crtPrimeBound s := by
    have hlt := Nat.size_le.1 (show Nat.size (crtPrimeBound s) ≤ k + 1 by omega)
    by_contra hgt
    push Not at hgt
    have := Nat.size_le.2 hgt
    omega
  omega

/-- Stage 1 of `iteratedMulCircuit`: compute zero-flags `z_{ν,a}` and binary discrete logs
`d_{ν,a,k}` for every prime `r_ν` and operand `a` in depth `≤ 4`. -/
private noncomputable def mulStage1 (m w : ℕ) :
    Circuit signature (m * w)
      ((m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1))) :=
  let s := m * w + 1
  let dW := crtDlogBits s
  (Circuit.pi fun idx : Fin (s * m) =>
    let p := finProdFinEquiv.symm idx
    weightedSymCircuit (mulModWeight m w s p.1 p.2) fun v => decide (v % crtPrime s p.1 = 0)).append
  (Circuit.pi fun idx : Fin (s * (m * dW)) =>
    let p := finProdFinEquiv.symm idx
    let q := finProdFinEquiv.symm p.2
    weightedSymCircuit (mulModWeight m w s p.1 q.1) fun v =>
      (primeDlog (crtPrime s p.1) (crtPrime_prime s p.1) v).testBit q.2.val)

private noncomputable def mulDlogWeight (m w : ℕ) (ν : Fin (m * w + 1)) :
    Fin ((m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1))) → ℕ :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | .inl _ => 0
    | .inr i =>
      let p := finProdFinEquiv.symm i
      let q := finProdFinEquiv.symm p.2
      if p.1 = ν then 2 ^ q.2.val else 0

private theorem sum_mulDlogWeight_le (m w : ℕ) (ν : Fin (m * w + 1)) :
    ∑ idx, mulDlogWeight m w ν idx ≤ 2 * m * crtPrimeBound (m * w + 1) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have hL : ∑ i : Fin ((m * w + 1) * m), mulDlogWeight m w ν (finSumFinEquiv (.inl i)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    simp [mulDlogWeight]
  rw [hL, zero_add, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [mulDlogWeight, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single ν]
  · simp only [↓reduceIte]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hrow : ∀ a : Fin m,
        ∑ k : Fin (crtDlogBits (m * w + 1)), 2 ^ k.val ≤ 2 * crtPrimeBound (m * w + 1) :=
      fun _ => by
        rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k), sum_range_two_pow]
        exact (Nat.sub_le _ 1).trans (two_pow_crtDlogBits_le (m * w + 1))
    refine (sum_le_sum (g := fun _ => 2 * crtPrimeBound (m * w + 1)) fun a _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring)
    simpa only [Equiv.symm_apply_apply] using hrow a
  · intro ν' _ hne; simp [hne]
  · intro h; exact absurd (mem_univ ν) h

/-- Single output bit `(ν, c)` of Stage 2 of `iteratedMulCircuit`. -/
private noncomputable def mulStage2Bit (m w : ℕ) (ν : Fin (m * w + 1))
    (c : Fin (crtPrimeBound (m * w + 1))) :
    Circuit signature
      ((m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1))) 1 :=
  let s := m * w + 1
  let zeroProd := orGate fun a : Fin m =>
    bitWire (finSumFinEquiv (.inl (finProdFinEquiv (ν, a))))
  if c.val = 0 then
    zeroProd
  else if c.val < crtPrime s ν then
    and2Gate (notGate zeroProd)
      (weightedSymCircuit (mulDlogWeight m w ν) fun E =>
        decide ((((primeGen (crtPrime s ν) (crtPrime_prime s ν) ^ E :
          (ZMod (crtPrime s ν))ˣ) : ZMod (crtPrime s ν))).val = c.val))
  else
    constGate _ false

/-- Stage 2 of `iteratedMulCircuit`: compute one-hot residue indicators `oneHot_{ν, c}`
(`c < crtPrimeBound s`) in depth `≤ 5`. -/
private noncomputable def mulStage2 (m w : ℕ) :
    Circuit signature
      ((m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1)))
      ((m * w + 1) * crtPrimeBound (m * w + 1)) :=
  Circuit.pi fun idx : Fin ((m * w + 1) * crtPrimeBound (m * w + 1)) =>
    mulStage2Bit m w (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Stage 3 of `iteratedMulCircuit`: emit the `s` CRT summands `(y_ν * M_ν) % R` in `W_R` bits
each, in depth `≤ 2`. -/
private noncomputable def mulStage3 (m w : ℕ) :
    Circuit signature
      ((m * w + 1) * crtPrimeBound (m * w + 1))
      ((m * w + 1) * Nat.size (crtMod (m * w + 1))) :=
  let s := m * w + 1
  let Pmax := crtPrimeBound s
  let R := crtMod s
  let WR := Nat.size R
  Circuit.pi fun idx : Fin (s * WR) =>
    let p := finProdFinEquiv.symm idx
    orGate fun c : Fin Pmax =>
      if ((c.val * crtIdemp s p.1) % R).testBit p.2.val then
        bitWire (finProdFinEquiv (p.1, c))
      else
        constGate _ false

/-- CRT sum bit-width `W_S = Nat.size R + Nat.log 2 s + 1`. -/
private noncomputable def crtSumBits (s : ℕ) : ℕ :=
  Nat.size (crtMod s) + Nat.log 2 s + 1

/-- Stage 5a of `iteratedMulCircuit`: pass `S_CRT` through alongside one-hot quotient indicators
`eqQ_t = (t * R ≤ S_CRT ∧ ¬((t + 1) * R ≤ S_CRT))` in depth `≤ 6`. -/
private noncomputable def mulStage5a (m w : ℕ) :
    Circuit signature (crtSumBits (m * w + 1))
      (crtSumBits (m * w + 1) + (m * w + 1)) :=
  let s := m * w + 1
  let R := crtMod s
  let WS := crtSumBits s
  (Circuit.id signature WS).append
    (Circuit.pi fun t : Fin s =>
      and2Gate (constLeCircuit WS (t.val * R))
        (notGate (constLeCircuit WS ((t.val + 1) * R))))

/-- Stage 5b of `iteratedMulCircuit`: pass `S_CRT` through alongside two's-complement adjustment
`(2 ^ W_S - Q * R) % 2 ^ W_S` in depth `≤ 2`. -/
private noncomputable def mulStage5b (m w : ℕ) :
    Circuit signature (crtSumBits (m * w + 1) + (m * w + 1))
      (2 * crtSumBits (m * w + 1)) :=
  let s := m * w + 1
  let R := crtMod s
  let WS := crtSumBits s
  let raw : Circuit signature (WS + s) (WS + WS) :=
    (Circuit.wiring signature (Fin.castAdd s)).append
      (Circuit.pi fun j : Fin WS =>
        orGate fun t : Fin s =>
          if ((2 ^ WS - t.val * R) % 2 ^ WS).testBit j.val then
            bitWire (Fin.natAdd WS t)
          else
            constGate _ false)
  (Circuit.wiring signature fun p : Fin (2 * WS) =>
    let pair := finProdFinEquiv.symm p
    if pair.1.val = 0 then Fin.castAdd WS pair.2 else Fin.natAdd WS pair.2).comp raw

/-- Stage 6b of `iteratedMulCircuit`: truncate or zero-pad `W_S` bits to `outW` bits in
depth `≤ 1`. -/
private noncomputable def mulPadOut (WS outW : ℕ) : Circuit signature WS outW :=
  Circuit.pi fun j : Fin outW =>
    if hj : j.val < WS then bitWire ⟨j.val, hj⟩ else constGate WS false

/-- **Nonuniform CRT fixed-depth threshold circuit for iterated integer multiplication**
[BeameCookHoover1986; ReifTate1992]: multiplies `m` unsigned `w`-bit numbers and outputs the low
`outW` bits of their exact product in depth `≤ 48` and polynomial gate and wire count. -/
noncomputable def iteratedMulCircuit (m w outW : ℕ) : Circuit signature (m * w) outW :=
  let s := m * w + 1
  let WR := Nat.size (crtMod s)
  let WS := crtSumBits s
  (mulPadOut WS outW).comp
    ((iteratedAddCircuit 2 WS WS).comp
      ((mulStage5b m w).comp
        ((mulStage5a m w).comp
          ((iteratedAddCircuit s WR WS).comp
            ((mulStage3 m w).comp
              ((mulStage2 m w).comp (mulStage1 m w)))))))

private theorem prime_dvd_finset_prod_iff {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

private theorem eval_mulStage1_stage2 (m w : ℕ) (x : BitString (m * w))
    (ν : Fin (m * w + 1)) (c : Fin (crtPrimeBound (m * w + 1))) :
    ((mulStage2 m w).comp (mulStage1 m w)).eval interpretation x (finProdFinEquiv (ν, c)) =
      decide (iteratedMulVal m w x % crtPrime (m * w + 1) ν = c.val) := by
  let u : Fin m → ℕ := fun a => (BitString.equivFin w (BitString.block x a) : ℕ)
  set y1 := (mulStage1 m w).eval interpretation x
  have hy1_z (a : Fin m) :
      y1 (finSumFinEquiv (.inl (finProdFinEquiv (ν, a)))) =
        decide (u a % crtPrime (m * w + 1) ν = 0) := by
    simp only [y1, mulStage1, circuit_simps, finSumFinEquiv_apply_left, Fin.append_left,
      Equiv.symm_apply_apply, eval_weightedSymCircuit]
    rw [weightedSum_mulModWeight_mod]
  have hy1_d (a : Fin m) (k : Fin (crtDlogBits (m * w + 1))) :
      y1 (finSumFinEquiv (.inr (finProdFinEquiv (ν, finProdFinEquiv (a, k))))) =
        (primeDlog (crtPrime (m * w + 1) ν) (crtPrime_prime (m * w + 1) ν) (u a)).testBit
          k.val := by
    simp only [y1, mulStage1, circuit_simps, finSumFinEquiv_apply_right, Fin.append_right,
      Equiv.symm_apply_apply, eval_weightedSymCircuit]
    rw [← primeDlog_mod, weightedSum_mulModWeight_mod, primeDlog_mod]
  have hzero_iff :
      (orGate fun a : Fin m =>
          bitWire (finSumFinEquiv (.inl (finProdFinEquiv (ν, a))))).eval interpretation y1 0 =
          true ↔
        iteratedMulVal m w x % crtPrime (m * w + 1) ν = 0 := by
    rw [eval_orGate, decide_eq_true_iff]
    simp only [eval_bitWire, hy1_z, decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero]
    change (∃ a : Fin m, crtPrime (m * w + 1) ν ∣ u a) ↔ crtPrime (m * w + 1) ν ∣ ∏ a : Fin m, u a
    rw [prime_dvd_finset_prod_iff (crtPrime_prime (m * w + 1) ν) univ u]
    simp only [mem_univ, true_and]
  have hdlog_sum :
      ∑ idx, mulDlogWeight m w ν idx * (y1 idx).toNat =
        ∑ a : Fin m, primeDlog (crtPrime (m * w + 1) ν) (crtPrime_prime (m * w + 1) ν) (u a) := by
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    have hL : ∑ i : Fin ((m * w + 1) * m), mulDlogWeight m w ν (finSumFinEquiv (.inl i)) *
        (y1 (finSumFinEquiv (.inl i))).toNat = 0 :=
      sum_eq_zero fun i _ => by simp [mulDlogWeight]
    rw [hL, zero_add, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [mulDlogWeight, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single ν]
    · simp only [↓reduceIte]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      have hlt : primeDlog (crtPrime (m * w + 1) ν) (crtPrime_prime (m * w + 1) ν) (u a) <
          2 ^ crtDlogBits (m * w + 1) :=
        ((primeDlog_lt _ _ _).trans_le (crtPrime_le _ ν)).trans
          (Nat.lt_size_self (crtPrimeBound (m * w + 1)))
      have hbit := BitString.val_equivFin_eq_sum
        ((BitString.equivFin (crtDlogBits (m * w + 1))).symm ⟨_, hlt⟩)
      simp only [Equiv.apply_symm_apply, BitString.equivFin_symm_apply] at hbit
      rw [hbit]
      exact sum_congr rfl fun k _ => by simp only [Equiv.symm_apply_apply, hy1_d, mul_comm]
    · intro ν' _ hne; simp [hne]
    · intro h; exact absurd (mem_univ ν) h
  rw [Circuit.eval_comp]
  dsimp only [mulStage2]
  rw [Circuit.eval_pi]
  dsimp only
  rw [Equiv.symm_apply_apply]
  dsimp only [mulStage2Bit]
  split_ifs with hc0 hclt
  · rw [hc0, Bool.eq_iff_iff, decide_eq_true_iff]
    exact hzero_iff
  · rw [eval_and2Gate, eval_notGate, eval_weightedSymCircuit, hdlog_sum,
      Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      decide_eq_true_iff, decide_eq_true_iff, ne_eq]
    dsimp only [y1] at hzero_iff
    rw [not_congr hzero_iff]
    have hall_of_nz : iteratedMulVal m w x % crtPrime (m * w + 1) ν ≠ 0 →
        ∀ a : Fin m, u a % crtPrime (m * w + 1) ν ≠ 0 := fun hnz a ha =>
      hnz (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero ha)
        (Finset.dvd_prod_of_mem u (mem_univ a))))
    constructor
    · rintro ⟨hnz, hval⟩
      exact (primeGen_pow_sum_dlog_val _ (crtPrime_prime _ ν) u (hall_of_nz hnz)).symm.trans hval
    · intro heq
      have hnz : iteratedMulVal m w x % crtPrime (m * w + 1) ν ≠ 0 := by omega
      exact ⟨hnz, (primeGen_pow_sum_dlog_val _ (crtPrime_prime _ ν) u (hall_of_nz hnz)).trans heq⟩
  · rw [eval_constGate, Bool.eq_iff_iff, decide_eq_true_iff]
    have hmodlt := Nat.mod_lt (iteratedMulVal m w x) (crtPrime_prime (m * w + 1) ν).pos
    exact ⟨fun h => Bool.false_ne_true h |>.elim, fun h => by omega⟩

private noncomputable def crtSumVal (m w : ℕ) (x : BitString (m * w)) : ℕ :=
  ∑ ν : Fin (m * w + 1),
    ((iteratedMulVal m w x % crtPrime (m * w + 1) ν) * crtIdemp (m * w + 1) ν) %
      crtMod (m * w + 1)

private theorem crtSumVal_lt_mul (m w : ℕ) (x : BitString (m * w)) :
    crtSumVal m w x < (m * w + 1) * crtMod (m * w + 1) := by
  have hne : (univ : Finset (Fin (m * w + 1))).Nonempty := ⟨⟨0, Nat.succ_pos _⟩, mem_univ _⟩
  calc crtSumVal m w x < ∑ _ν : Fin (m * w + 1), crtMod (m * w + 1) :=
        sum_lt_sum_of_nonempty hne fun ν _ => Nat.mod_lt _ (crtMod_pos (m * w + 1))
    _ = (m * w + 1) * crtMod (m * w + 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private theorem mul_crtMod_lt_two_pow_crtSumBits (s : ℕ) :
    s * crtMod s < 2 ^ crtSumBits s := by
  calc s * crtMod s
      < 2 ^ (Nat.log 2 s + 1) * 2 ^ Nat.size (crtMod s) :=
        Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self one_lt_two s) (Nat.lt_size_self (crtMod s))
    _ = 2 ^ crtSumBits s := by
        rw [← pow_add]
        dsimp only [crtSumBits]
        congr 1
        omega

private theorem eval_mulStage3_stage4 (m w : ℕ) (x : BitString (m * w)) :
    (BitString.equivFin (crtSumBits (m * w + 1))
      (((iteratedAddCircuit (m * w + 1) (Nat.size (crtMod (m * w + 1)))
          (crtSumBits (m * w + 1))).comp
        ((mulStage3 m w).comp ((mulStage2 m w).comp (mulStage1 m w)))).eval interpretation x) : ℕ) =
      crtSumVal m w x := by
  set y2 := ((mulStage2 m w).comp (mulStage1 m w)).eval interpretation x
  set y3 := (mulStage3 m w).eval interpretation y2
  have hy3 (ν : Fin (m * w + 1)) (k : Fin (Nat.size (crtMod (m * w + 1)))) :
      y3 (finProdFinEquiv (ν, k)) =
        (((iteratedMulVal m w x % crtPrime (m * w + 1) ν) * crtIdemp (m * w + 1) ν) %
          crtMod (m * w + 1)).testBit k.val := by
    simp only [y3, mulStage3, circuit_simps, Equiv.symm_apply_apply, eval_orGate]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨c, hc⟩
      split_ifs at hc with hbit
      · rw [eval_bitWire, show y2 (finProdFinEquiv (ν, c)) = _ from
          eval_mulStage1_stage2 m w x ν c, decide_eq_true_eq] at hc
        exact hc ▸ hbit
      · rw [eval_constGate] at hc
        cases hc
    · intro hbit
      have hclt : iteratedMulVal m w x % crtPrime (m * w + 1) ν < crtPrimeBound (m * w + 1) :=
        (Nat.mod_lt _ (crtPrime_prime (m * w + 1) ν).pos).trans_le (crtPrime_le _ ν)
      refine ⟨⟨_, hclt⟩, ?_⟩
      rw [ite_eq_left hbit, eval_bitWire, show y2 (finProdFinEquiv (ν, _)) = _ from
        eval_mulStage1_stage2 m w x ν _, decide_eq_true_eq]
  have hSCRT_eq : iteratedAddVal (m * w + 1) (Nat.size (crtMod (m * w + 1))) y3 =
      crtSumVal m w x := by
    unfold iteratedAddVal crtSumVal
    refine sum_congr rfl fun ν _ => ?_
    have hlt := (Nat.mod_lt
      ((iteratedMulVal m w x % crtPrime (m * w + 1) ν) * crtIdemp (m * w + 1) ν)
      (crtMod_pos (m * w + 1))).trans (Nat.lt_size_self (crtMod (m * w + 1)))
    have hblock : BitString.block y3 ν =
        (BitString.equivFin (Nat.size (crtMod (m * w + 1)))).symm ⟨_, hlt⟩ := by
      funext k
      rw [BitString.block_apply, hy3, BitString.equivFin_symm_apply]
    rw [hblock, Equiv.apply_symm_apply]
  have hlt : crtSumVal m w x < 2 ^ crtSumBits (m * w + 1) :=
    (crtSumVal_lt_mul m w x).trans (mul_crtMod_lt_two_pow_crtSumBits (m * w + 1))
  have heq : ((iteratedAddCircuit (m * w + 1) (Nat.size (crtMod (m * w + 1)))
        (crtSumBits (m * w + 1))).comp
        ((mulStage3 m w).comp ((mulStage2 m w).comp (mulStage1 m w)))).eval interpretation x =
      (BitString.equivFin (crtSumBits (m * w + 1))).symm ⟨crtSumVal m w x, hlt⟩ := by
    funext k
    rw [BitString.equivFin_symm_apply, Circuit.eval_comp, Circuit.eval_comp]
    simpa only [y3, y2, hSCRT_eq] using eval_iteratedAddCircuit (m * w + 1)
      (Nat.size (crtMod (m * w + 1))) (crtSumBits (m * w + 1)) y3 k
  rw [heq, Equiv.apply_symm_apply]

private theorem eval_mulStage5_stage6 (m w : ℕ) (y4 : BitString (crtSumBits (m * w + 1)))
    {SCRT : ℕ} (hy4_val : (BitString.equivFin (crtSumBits (m * w + 1)) y4 : ℕ) = SCRT)
    (hSCRT_lt_sR : SCRT < (m * w + 1) * crtMod (m * w + 1)) :
    iteratedAddVal 2 (crtSumBits (m * w + 1))
        (((mulStage5b m w).comp (mulStage5a m w)).eval interpretation y4) %
        2 ^ crtSumBits (m * w + 1) =
      SCRT % crtMod (m * w + 1) := by
  set y5a := (mulStage5a m w).eval interpretation y4
  set y5b := (mulStage5b m w).eval interpretation y5a
  let Q : ℕ := SCRT / crtMod (m * w + 1)
  have hRpos := crtMod_pos (m * w + 1)
  have hQlt : Q < m * w + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hSCRT_lt_sR)
  have hsR_lt := mul_crtMod_lt_two_pow_crtSumBits (m * w + 1)
  have hSCRT_lt : SCRT < 2 ^ crtSumBits (m * w + 1) := hSCRT_lt_sR.trans hsR_lt
  have hR_lt_WS : crtMod (m * w + 1) < 2 ^ crtSumBits (m * w + 1) :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right two_pos (by dsimp only [crtSumBits]; omega))
  have hy5a_right (t : Fin (m * w + 1)) :
      y5a (Fin.natAdd (crtSumBits (m * w + 1)) t) = decide (Q = t.val) := by
    dsimp only [y5a, mulStage5a]
    rw [Circuit.eval_append, Fin.append_right, Circuit.eval_pi]
    dsimp only
    rw [eval_and2Gate, eval_notGate, eval_constLeCircuit, eval_constLeCircuit, hy4_val,
      Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨hge, hlt⟩
      push Not at hlt
      have h1 : t.val ≤ Q := (Nat.le_div_iff_mul_le hRpos).2 hge
      have h2 : Q < t.val + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
      omega
    · intro hQt
      rw [← hQt]
      refine ⟨Nat.div_mul_le_self SCRT (crtMod (m * w + 1)), ?_⟩
      push Not
      have := Nat.lt_div_mul_add (a := SCRT) (b := crtMod (m * w + 1)) hRpos
      rw [Nat.add_mul, one_mul]
      omega
  have hy5b_block0 : BitString.block y5b 0 = y4 := by
    funext k
    simp only [BitString.block, y5b, mulStage5b, y5a, mulStage5a, Circuit.eval_comp,
      Circuit.eval_wiring, Function.comp_apply, Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte,
      Circuit.eval_append, Fin.append_left]
    rfl
  have hy5b_block1 (k : Fin (crtSumBits (m * w + 1))) :
      BitString.block y5b 1 k =
        ((2 ^ crtSumBits (m * w + 1) - Q * crtMod (m * w + 1)) %
          2 ^ crtSumBits (m * w + 1)).testBit k.val := by
    dsimp only [BitString.block, y5b, mulStage5b]
    rw [Circuit.eval_comp, Circuit.eval_wiring]
    dsimp only [Function.comp_apply]
    rw [Equiv.symm_apply_apply]
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte, Circuit.eval_append, Fin.append_right,
      Circuit.eval_pi, eval_orGate]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨t, ht⟩
      split_ifs at ht with hbit
      · rw [eval_bitWire, hy5a_right, decide_eq_true_eq] at ht
        exact ht ▸ hbit
      · rw [eval_constGate] at ht
        cases ht
    · intro hbit
      refine ⟨⟨Q, hQlt⟩, ?_⟩
      rw [ite_eq_left hbit, eval_bitWire, hy5a_right, decide_eq_true_eq]
  have hval1 : (BitString.equivFin (crtSumBits (m * w + 1)) (BitString.block y5b 1) : ℕ) =
      (2 ^ crtSumBits (m * w + 1) - Q * crtMod (m * w + 1)) % 2 ^ crtSumBits (m * w + 1) := by
    have hlt := Nat.mod_lt (2 ^ crtSumBits (m * w + 1) - Q * crtMod (m * w + 1))
      (Nat.two_pow_pos (crtSumBits (m * w + 1)))
    have heq : BitString.block y5b 1 =
        (BitString.equivFin (crtSumBits (m * w + 1))).symm ⟨_, hlt⟩ := by
      funext k
      rw [hy5b_block1, BitString.equivFin_symm_apply]
    rw [heq, Equiv.apply_symm_apply]
  have hsum2 : iteratedAddVal 2 (crtSumBits (m * w + 1)) y5b =
      SCRT + (2 ^ crtSumBits (m * w + 1) - Q * crtMod (m * w + 1)) %
        2 ^ crtSumBits (m * w + 1) := by
    unfold iteratedAddVal
    rw [Fin.sum_univ_two, hy5b_block0, hy4_val, hval1]
  rw [Circuit.eval_comp, show (mulStage5b m w).eval interpretation y5a = y5b from rfl, hsum2]
  have hQR_le : Q * crtMod (m * w + 1) ≤ SCRT := Nat.div_mul_le_self SCRT (crtMod (m * w + 1))
  have hdm : SCRT = Q * crtMod (m * w + 1) + SCRT % crtMod (m * w + 1) := by
    have := (Nat.div_add_mod SCRT (crtMod (m * w + 1))).symm
    rwa [Nat.mul_comm] at this
  have hrem_lt : SCRT % crtMod (m * w + 1) < 2 ^ crtSumBits (m * w + 1) :=
    (Nat.mod_lt _ hRpos).trans hR_lt_WS
  rcases Nat.eq_zero_or_pos Q with hQ0 | hQpos
  · rw [hQ0, zero_mul, Nat.sub_zero, Nat.mod_self, add_zero]
    rw [hQ0, zero_mul, zero_add] at hdm
    rw [← hdm, Nat.mod_eq_of_lt (hdm ▸ hrem_lt)]
  · have hQR_pos : 0 < Q * crtMod (m * w + 1) := Nat.mul_pos hQpos hRpos
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ crtSumBits (m * w + 1) - Q * crtMod (m * w + 1) < _)]
    have htot : SCRT + (2 ^ crtSumBits (m * w + 1) - Q * crtMod (m * w + 1)) =
        SCRT % crtMod (m * w + 1) + 2 ^ crtSumBits (m * w + 1) := by omega
    rw [htot, Nat.add_mod_right, Nat.mod_eq_of_lt hrem_lt]

theorem eval_iteratedMulCircuit (m w outW : ℕ) (x : BitString (m * w)) (j : Fin outW) :
    (iteratedMulCircuit m w outW).eval interpretation x j =
      (iteratedMulVal m w x).testBit j.val := by
  have hP_lt := iteratedMulVal_lt_crtMod m w x
  have hR_lt_WS : crtMod (m * w + 1) < 2 ^ crtSumBits (m * w + 1) :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right two_pos (by dsimp only [crtSumBits]; omega))
  set y4 := ((iteratedAddCircuit (m * w + 1) (Nat.size (crtMod (m * w + 1)))
    (crtSumBits (m * w + 1))).comp
    ((mulStage3 m w).comp ((mulStage2 m w).comp (mulStage1 m w)))).eval interpretation x
  have hadd6_mod :
      iteratedAddVal 2 (crtSumBits (m * w + 1))
          (((mulStage5b m w).comp (mulStage5a m w)).eval interpretation y4) %
          2 ^ crtSumBits (m * w + 1) =
        iteratedMulVal m w x :=
    (eval_mulStage5_stage6 m w y4 (eval_mulStage3_stage4 m w x) (crtSumVal_lt_mul m w x)).trans
      (crt_reconstruct_mod hP_lt)
  simp only [iteratedMulCircuit, Circuit.eval_comp, mulPadOut, Circuit.eval_pi]
  split_ifs with hj
  · rw [eval_bitWire, eval_iteratedAddCircuit]
    have htb := Nat.testBit_mod_two_pow
      (iteratedAddVal 2 (crtSumBits (m * w + 1))
        (((mulStage5b m w).comp (mulStage5a m w)).eval interpretation y4))
      (crtSumBits (m * w + 1)) j.val
    rw [hadd6_mod, decide_eq_true hj, Bool.true_and] at htb
    simpa only [y4, Circuit.eval_comp] using htb.symm
  · rw [eval_constGate]
    exact (Nat.testBit_lt_two_pow ((hP_lt.trans hR_lt_WS).trans_le
      (Nat.pow_le_pow_right two_pos (by omega)))).symm

theorem depth_iteratedMulCircuit_le (m w outW : ℕ) :
    (iteratedMulCircuit m w outW).depth ≤ 48 := by
  have hd1 : (mulStage1 m w).depth ≤ 4 :=
    (Circuit.depth_append_le _ _).trans
      (max_le (Circuit.depth_pi_le _ fun _ => depth_weightedSymCircuit_le _ _)
        (Circuit.depth_pi_le _ fun _ => depth_weightedSymCircuit_le _ _))
  have hd2 : (mulStage2 m w).depth ≤ 5 := by
    refine Circuit.depth_pi_le _ fun idx => ?_
    dsimp only [mulStage2Bit]
    have hz : (orGate fun a : Fin m =>
        bitWire (n := (m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1)))
          (finSumFinEquiv (.inl (finProdFinEquiv ((finProdFinEquiv.symm idx).1, a))))).depth ≤ 1 :=
      depth_orGate_le _ fun _ => by rw [depth_bitWire]
    split_ifs
    · omega
    · refine (depth_and2Gate_le _ _).trans ?_
      have h2 := depth_notGate_le (orGate fun a : Fin m =>
        bitWire (n := (m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1)))
          (finSumFinEquiv (.inl (finProdFinEquiv ((finProdFinEquiv.symm idx).1, a)))))
      have h3 := depth_weightedSymCircuit_le (mulDlogWeight m w (finProdFinEquiv.symm idx).1)
        (fun E => decide ((((primeGen (crtPrime (m * w + 1) (finProdFinEquiv.symm idx).1)
          (crtPrime_prime (m * w + 1) (finProdFinEquiv.symm idx).1) ^ E :
          (ZMod (crtPrime (m * w + 1) (finProdFinEquiv.symm idx).1))ˣ) :
          ZMod (crtPrime (m * w + 1) (finProdFinEquiv.symm idx).1))).val =
          (finProdFinEquiv.symm idx).2.val))
      omega
    · rw [depth_constGate]
      omega
  have hd3 : (mulStage3 m w).depth ≤ 2 :=
    Circuit.depth_pi_le _ fun _ => depth_orGate_le _ fun _ => by
      split_ifs
      · rw [depth_bitWire]
        omega
      · rw [depth_constGate]
  have hd4 : (iteratedAddCircuit (m * w + 1) (Nat.size (crtMod (m * w + 1)))
      (crtSumBits (m * w + 1))).depth ≤ 14 := depth_iteratedAddCircuit_le _ _ _
  have hd5a : (mulStage5a m w).depth ≤ 6 := by
    refine (Circuit.depth_append_le _ _).trans
      (max_le (by rw [Circuit.id, Circuit.depth_wiring]; omega) ?_)
    refine Circuit.depth_pi_le _ fun t => ?_
    have h1 := depth_and2Gate_le
      (constLeCircuit (crtSumBits (m * w + 1)) (t.val * crtMod (m * w + 1)))
      (notGate (constLeCircuit (crtSumBits (m * w + 1)) ((t.val + 1) * crtMod (m * w + 1))))
    have h2 := depth_constLeCircuit_le (crtSumBits (m * w + 1)) (t.val * crtMod (m * w + 1))
    have h3 := depth_notGate_le
      (constLeCircuit (crtSumBits (m * w + 1)) ((t.val + 1) * crtMod (m * w + 1)))
    have h4 := depth_constLeCircuit_le (crtSumBits (m * w + 1)) ((t.val + 1) * crtMod (m * w + 1))
    omega
  have hd5b : (mulStage5b m w).depth ≤ 2 := by
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, zero_add]
    refine (Circuit.depth_append_le _ _).trans
      (max_le (by rw [Circuit.depth_wiring]; omega) ?_)
    exact Circuit.depth_pi_le _ fun _ => depth_orGate_le _ fun _ => by
      split_ifs
      · rw [depth_bitWire]
        omega
      · rw [depth_constGate]
  have hd6a : (iteratedAddCircuit 2 (crtSumBits (m * w + 1)) (crtSumBits (m * w + 1))).depth ≤ 14 :=
    depth_iteratedAddCircuit_le _ _ _
  have hd6b : (mulPadOut (crtSumBits (m * w + 1)) outW).depth ≤ 1 :=
    Circuit.depth_pi_le _ fun _ => by
      split_ifs
      · rw [depth_bitWire]
        omega
      · rw [depth_constGate]
  dsimp only [iteratedMulCircuit]
  refine (Circuit.depth_comp_le _ _).trans ((Nat.add_le_add hd6b ?_).trans (by decide :
    1 + (14 + (2 + (6 + (14 + (2 + (5 + 4)))))) ≤ 48))
  refine (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hd6a ?_)
  refine (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hd5b ?_)
  refine (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hd5a ?_)
  refine (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hd4 ?_)
  refine (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hd3 ?_)
  exact (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hd2 hd1)

/-- Coarse polynomial bound `poly(m, w, outW)` covering both gate count and wire count of
`iteratedMulCircuit m w outW`. -/
@[expose] def iteratedMulWireBound (m w outW : ℕ) : ℕ :=
  let s := m * w + 1
  200000 * (m + 1) ^ 4 * (w + 1) ^ 4 * (s + 1) ^ 10 + outW + 20000

private theorem crtSumBits_le (s : ℕ) (hs : 1 ≤ s) :
    crtSumBits s ≤ 8 * (s + 1) ^ 3 := by
  dsimp only [crtSumBits]
  have h1 := size_crtMod_le hs
  have h2 := crtPrimeBound_le s
  have h3 : Nat.log 2 s ≤ s := Nat.log_le_self 2 s
  have h4 : s * crtPrimeBound s ≤ 6 * (s + 1) ^ 3 := by
    calc s * crtPrimeBound s ≤ (s + 1) * (6 * (s + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ s) h2
      _ = 6 * (s + 1) ^ 3 := by ring
  have hs1 : 1 ≤ (s + 1) ^ 3 := Nat.one_le_pow 3 (s + 1) (Nat.succ_pos s)
  have hs2 : s + 1 ≤ (s + 1) ^ 3 := by
    calc s + 1 = (s + 1) ^ 1 := (pow_one _).symm
      _ ≤ (s + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos s) (by decide)
  omega

private theorem crtDlogBits_le (s : ℕ) : crtDlogBits s ≤ 6 * (s + 1) ^ 2 := by
  have h1 : Nat.size (crtPrimeBound s) ≤ crtPrimeBound s :=
    Nat.size_le.2 Nat.lt_two_pow_self
  exact h1.trans (crtPrimeBound_le s)

private def mulUnitBudget (m w : ℕ) : ℕ :=
  (m + 1) ^ 4 * (w + 1) ^ 4 * ((m * w + 1) + 1) ^ 10

private theorem mulUnitBudget_ge (m w a b c : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 10) :
    (m + 1) ^ a * (w + 1) ^ b * ((m * w + 1) + 1) ^ c ≤ mulUnitBudget m w :=
  Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos m) ha)
      (Nat.pow_le_pow_right (Nat.succ_pos w) hb))
    (Nat.pow_le_pow_right (Nat.succ_pos _) hc)

private theorem size_crtMod_le_cube (s : ℕ) (hs : 1 ≤ s) :
    Nat.size (crtMod s) ≤ 6 * (s + 1) ^ 3 :=
  calc Nat.size (crtMod s) ≤ s * crtPrimeBound s := size_crtMod_le hs
    _ ≤ (s + 1) * (6 * (s + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ _) (crtPrimeBound_le s)
    _ = 6 * (s + 1) ^ 3 := by ring

private theorem two_mul_add_le_sq {M B : ℕ} (hM : M ≤ B) (hB : 1 ≤ B) :
    2 * (M + 1) * (M + 2) ≤ 18 * B ^ 2 := by
  have h1 : M + 1 ≤ 3 * B := by omega
  have h2 : M + 2 ≤ 3 * B := by omega
  calc 2 * (M + 1) * (M + 2) ≤ 2 * (3 * B) * (3 * B) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
    _ = 18 * B ^ 2 := by ring

private theorem mulStage1_bounds (m w : ℕ) :
    (mulStage1 m w).size ≤ 1000 * mulUnitBudget m w ∧
    (mulStage1 m w).totalFanIn ≤ 5000 * mulUnitBudget m w := by
  have hM1 (ν : Fin (m * w + 1)) (a : Fin m) :
      ∑ p : Fin (m * w), mulModWeight m w (m * w + 1) ν a p ≤
        6 * (w + 1) * ((m * w + 1) + 1) ^ 2 :=
    (sum_mulModWeight_le m w (m * w + 1) ν a).trans <|
      (Nat.mul_le_mul (Nat.le_add_right w 1) (crtPrimeBound_le _)).trans_eq (by ring)
  have hcount : (m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1)) ≤
      7 * (m + 1) * ((m * w + 1) + 1) ^ 3 := by
    have h1 : (m * w + 1) * m ≤ (m + 1) * ((m * w + 1) + 1) ^ 3 := by
      have hp : ((m * w + 1) + 1) ^ 1 ≤ ((m * w + 1) + 1) ^ 3 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      calc (m * w + 1) * m ≤ ((m * w + 1) + 1) * (m + 1) :=
            Nat.mul_le_mul (Nat.le_add_right _ 1) (Nat.le_add_right m 1)
        _ = (m + 1) * ((m * w + 1) + 1) ^ 1 := by ring
        _ ≤ (m + 1) * ((m * w + 1) + 1) ^ 3 := Nat.mul_le_mul_left _ hp
    have h2 : (m * w + 1) * (m * crtDlogBits (m * w + 1)) ≤
        6 * (m + 1) * ((m * w + 1) + 1) ^ 3 :=
      (Nat.mul_le_mul (Nat.le_add_right _ 1)
        (Nat.mul_le_mul (Nat.le_add_right m 1) (crtDlogBits_le _))).trans_eq (by ring)
    exact (Nat.add_le_add h1 h2).trans_eq (by ring)
  have hpos : 1 ≤ (w + 1) * ((m * w + 1) + 1) ^ 2 :=
    Nat.mul_pos (Nat.succ_pos w) (pow_pos (Nat.succ_pos _) 2)
  have hws_s (ν : Fin (m * w + 1)) (a : Fin m) (f : ℕ → Bool) :
      (weightedSymCircuit (mulModWeight m w (m * w + 1) ν a) f).size ≤
        32 * (w + 1) * ((m * w + 1) + 1) ^ 2 := by
    have := size_weightedSymCircuit_le (mulModWeight m w (m * w + 1) ν a) f
    have := hM1 ν a; nlinarith
  have hws_w (ν : Fin (m * w + 1)) (a : Fin m) (f : ℕ → Bool) :
      (weightedSymCircuit (mulModWeight m w (m * w + 1) ν a) f).totalFanIn ≤
        648 * (w + 1) ^ 2 * ((m * w + 1) + 1) ^ 4 :=
    (totalFanIn_weightedSymCircuit_le _ _).trans <|
      (two_mul_add_le_sq (hM1 ν a) (by
        have := Nat.mul_pos (show 0 < 6 by decide) hpos; linarith)).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · simp only [mulStage1, circuit_simps]
    calc _ ≤ ((m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1))) *
            (32 * (w + 1) * ((m * w + 1) + 1) ^ 2) :=
          (Nat.add_le_add (sum_fin_le fun _ => hws_s _ _ _)
            (sum_fin_le fun _ => hws_s _ _ _)).trans_eq (add_mul _ _ _).symm
      _ ≤ (7 * (m + 1) * ((m * w + 1) + 1) ^ 3) * (32 * (w + 1) * ((m * w + 1) + 1) ^ 2) :=
          Nat.mul_le_mul_right _ hcount
      _ = 224 * ((m + 1) ^ 1 * (w + 1) ^ 1 * ((m * w + 1) + 1) ^ 5) := by ring
      _ ≤ 1000 * mulUnitBudget m w :=
          Nat.mul_le_mul (by decide)
            (mulUnitBudget_ge m w 1 1 5 (by decide) (by decide) (by decide))
  · rw [mulStage1, totalFanIn_append, totalFanIn_pi, totalFanIn_pi]
    calc _ ≤ ((m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1))) *
            (648 * (w + 1) ^ 2 * ((m * w + 1) + 1) ^ 4) :=
          (Nat.add_le_add (sum_fin_le fun _ => hws_w _ _ _)
            (sum_fin_le fun _ => hws_w _ _ _)).trans_eq (add_mul _ _ _).symm
      _ ≤ (7 * (m + 1) * ((m * w + 1) + 1) ^ 3) * (648 * (w + 1) ^ 2 * ((m * w + 1) + 1) ^ 4) :=
          Nat.mul_le_mul_right _ hcount
      _ = 4536 * ((m + 1) ^ 1 * (w + 1) ^ 2 * ((m * w + 1) + 1) ^ 7) := by ring
      _ ≤ 5000 * mulUnitBudget m w :=
          Nat.mul_le_mul (by decide)
            (mulUnitBudget_ge m w 1 2 7 (by decide) (by decide) (by decide))

private theorem mulStage2_bounds (m w : ℕ) :
    (mulStage2 m w).size ≤ 20000 * mulUnitBudget m w ∧
    (mulStage2 m w).totalFanIn ≤ 20000 * mulUnitBudget m w := by
  have hcount : (m * w + 1) * crtPrimeBound (m * w + 1) ≤ 6 * ((m * w + 1) + 1) ^ 3 :=
    (Nat.mul_le_mul (Nat.le_add_right _ 1) (crtPrimeBound_le _)).trans_eq (by ring)
  have hM2 (ν : Fin (m * w + 1)) :
      ∑ idx, mulDlogWeight m w ν idx ≤ 12 * (m + 1) * ((m * w + 1) + 1) ^ 2 :=
    (sum_mulDlogWeight_le m w ν).trans <|
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_add_right m 1)) (crtPrimeBound_le _)).trans_eq
        (by ring)
  have hpos : 1 ≤ (m + 1) * ((m * w + 1) + 1) ^ 2 :=
    Nat.mul_pos (Nat.succ_pos m) (pow_pos (Nat.succ_pos _) 2)
  refine ⟨?_, ?_⟩
  · unfold mulStage2; rw [Circuit.size_pi]
    have hper : ∀ idx : Fin ((m * w + 1) * crtPrimeBound (m * w + 1)),
        (mulStage2Bit m w (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).size ≤
          60 * (m + 1) * ((m * w + 1) + 1) ^ 2 := fun idx => by
      dsimp only [mulStage2Bit]
      have hz : (orGate fun a : Fin m =>
          bitWire (n := (m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1)))
            (finSumFinEquiv (.inl (finProdFinEquiv ((finProdFinEquiv.symm idx).1, a))))).size =
            1 := by
        rw [size_orGate, sum_eq_zero fun _ _ => size_bitWire _]
      split_ifs
      · nlinarith
      · rw [size_and2Gate, size_notGate, hz]
        have := size_weightedSymCircuit_le (mulDlogWeight m w (finProdFinEquiv.symm idx).1)
          (fun E => decide ((((primeGen (crtPrime (m * w + 1) (finProdFinEquiv.symm idx).1)
            (crtPrime_prime (m * w + 1) (finProdFinEquiv.symm idx).1) ^ E :
            (ZMod (crtPrime (m * w + 1) (finProdFinEquiv.symm idx).1))ˣ) :
            ZMod (crtPrime (m * w + 1) (finProdFinEquiv.symm idx).1))).val =
            (finProdFinEquiv.symm idx).2.val))
        have := hM2 (finProdFinEquiv.symm idx).1
        nlinarith
      · rw [size_constGate]; nlinarith
    calc _ ≤ ((m * w + 1) * crtPrimeBound (m * w + 1)) * (60 * (m + 1) * ((m * w + 1) + 1) ^ 2) :=
          sum_fin_le hper
      _ ≤ (6 * ((m * w + 1) + 1) ^ 3) * (60 * (m + 1) * ((m * w + 1) + 1) ^ 2) :=
          Nat.mul_le_mul_right _ hcount
      _ = 360 * ((m + 1) ^ 1 * (w + 1) ^ 0 * ((m * w + 1) + 1) ^ 5) := by ring
      _ ≤ 20000 * mulUnitBudget m w :=
          Nat.mul_le_mul (by decide)
            (mulUnitBudget_ge m w 1 0 5 (by decide) (by decide) (by decide))
  · unfold mulStage2; rw [totalFanIn_pi]
    have hper : ∀ idx : Fin ((m * w + 1) * crtPrimeBound (m * w + 1)),
        (mulStage2Bit m w (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).totalFanIn ≤
          2600 * (m + 1) ^ 2 * ((m * w + 1) + 1) ^ 4 := fun idx => by
      dsimp only [mulStage2Bit]
      have hz : (orGate fun a : Fin m =>
          bitWire (n := (m * w + 1) * m + (m * w + 1) * (m * crtDlogBits (m * w + 1)))
            (finSumFinEquiv (.inl (finProdFinEquiv
              ((finProdFinEquiv.symm idx).1, a))))).totalFanIn = m := by
        rw [totalFanIn_orGate, sum_eq_zero fun _ _ => totalFanIn_bitWire _, zero_add]
      have hm_le : m + 3 ≤ 4 * (m + 1) ^ 2 * ((m * w + 1) + 1) ^ 4 := by
        have : 1 ≤ ((m * w + 1) + 1) ^ 4 := Nat.one_le_pow 4 _ (Nat.succ_pos _)
        have : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by decide) (m + 1)
        nlinarith
      split_ifs
      · nlinarith
      · rw [totalFanIn_and2Gate, totalFanIn_notGate, hz]
        have hws : (weightedSymCircuit (mulDlogWeight m w (finProdFinEquiv.symm idx).1)
            (fun E => decide ((((primeGen (crtPrime (m * w + 1) (finProdFinEquiv.symm idx).1)
              (crtPrime_prime (m * w + 1) (finProdFinEquiv.symm idx).1) ^ E :
              (ZMod (crtPrime (m * w + 1) (finProdFinEquiv.symm idx).1))ˣ) :
              ZMod (crtPrime (m * w + 1) (finProdFinEquiv.symm idx).1))).val =
              (finProdFinEquiv.symm idx).2.val))).totalFanIn ≤
            2592 * (m + 1) ^ 2 * ((m * w + 1) + 1) ^ 4 :=
          (totalFanIn_weightedSymCircuit_le _ _).trans <|
            (two_mul_add_le_sq (hM2 _) (by
              have := Nat.mul_pos (show 0 < 12 by decide) hpos; linarith)).trans_eq (by ring)
        nlinarith
      · rw [totalFanIn_constGate]; exact Nat.zero_le _
    calc _ ≤ ((m * w + 1) * crtPrimeBound (m * w + 1)) *
            (2600 * (m + 1) ^ 2 * ((m * w + 1) + 1) ^ 4) := sum_fin_le hper
      _ ≤ (6 * ((m * w + 1) + 1) ^ 3) * (2600 * (m + 1) ^ 2 * ((m * w + 1) + 1) ^ 4) :=
          Nat.mul_le_mul_right _ hcount
      _ = 15600 * ((m + 1) ^ 2 * (w + 1) ^ 0 * ((m * w + 1) + 1) ^ 7) := by ring
      _ ≤ 20000 * mulUnitBudget m w :=
          Nat.mul_le_mul (by decide)
            (mulUnitBudget_ge m w 2 0 7 (by decide) (by decide) (by decide))

private theorem mulStage3_bounds (m w : ℕ) :
    (mulStage3 m w).size ≤ 100 * ((m * w + 1) + 1) ^ 10 ∧
    (mulStage3 m w).totalFanIn ≤ 100 * ((m * w + 1) + 1) ^ 10 := by
  have hPmax := crtPrimeBound_le (m * w + 1)
  have hWR := size_crtMod_le_cube (m * w + 1) (Nat.succ_pos _)
  have h1 : (m * w + 1) * Nat.size (crtMod (m * w + 1)) ≤ 6 * ((m * w + 1) + 1) ^ 4 :=
    (Nat.mul_le_mul (Nat.le_add_right _ 1) hWR).trans_eq (by ring)
  have hpow6 : ((m * w + 1) + 1) ^ 6 ≤ ((m * w + 1) + 1) ^ 10 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  refine ⟨?_, ?_⟩
  · unfold mulStage3; rw [Circuit.size_pi]
    have h2 : crtPrimeBound (m * w + 1) + 1 ≤ 7 * ((m * w + 1) + 1) ^ 2 := by
      have : 1 ≤ ((m * w + 1) + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _); omega
    calc _ ≤ ((m * w + 1) * Nat.size (crtMod (m * w + 1))) * (crtPrimeBound (m * w + 1) + 1) :=
          sum_fin_le fun _ => by
            rw [size_orGate]
            exact Nat.add_le_add_right ((sum_fin_le (c := 1) fun _ => by
              split_ifs <;> simp [size_bitWire, size_constGate]).trans_eq (mul_one _)) 1
      _ ≤ (6 * ((m * w + 1) + 1) ^ 4) * (7 * ((m * w + 1) + 1) ^ 2) := Nat.mul_le_mul h1 h2
      _ = 42 * ((m * w + 1) + 1) ^ 6 := by ring
      _ ≤ 100 * ((m * w + 1) + 1) ^ 10 := Nat.mul_le_mul (by decide) hpow6
  · unfold mulStage3; rw [totalFanIn_pi]
    calc _ ≤ ((m * w + 1) * Nat.size (crtMod (m * w + 1))) * crtPrimeBound (m * w + 1) :=
          sum_fin_le fun _ => by
            rw [totalFanIn_orGate, sum_eq_zero fun _ _ => by
              split_ifs <;> simp [totalFanIn_bitWire, totalFanIn_constGate], zero_add]
      _ ≤ (6 * ((m * w + 1) + 1) ^ 4) * (6 * ((m * w + 1) + 1) ^ 2) := Nat.mul_le_mul h1 hPmax
      _ = 36 * ((m * w + 1) + 1) ^ 6 := by ring
      _ ≤ 100 * ((m * w + 1) + 1) ^ 10 := Nat.mul_le_mul (by decide) hpow6

private theorem mulStage5_bounds (m w : ℕ) :
    (mulStage5a m w).size + (mulStage5b m w).size ≤ 210 * ((m * w + 1) + 1) ^ 10 ∧
    (mulStage5a m w).totalFanIn + (mulStage5b m w).totalFanIn ≤ 410 * ((m * w + 1) + 1) ^ 10 := by
  have hWS := crtSumBits_le (m * w + 1) (Nat.succ_pos _)
  have hpow {a b : ℕ} (h : a ≤ b) : ((m * w + 1) + 1) ^ a ≤ ((m * w + 1) + 1) ^ b :=
    Nat.pow_le_pow_right (Nat.succ_pos _) h
  have h1_3 : 1 ≤ ((m * w + 1) + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
  have h1_6 : 1 ≤ ((m * w + 1) + 1) ^ 6 := Nat.one_le_pow 6 _ (Nat.succ_pos _)
  have hWS1_sq : (crtSumBits (m * w + 1) + 1) ^ 2 ≤ 81 * ((m * w + 1) + 1) ^ 6 :=
    (Nat.pow_le_pow_left
      (show crtSumBits (m * w + 1) + 1 ≤ 9 * ((m * w + 1) + 1) ^ 3 by omega) 2).trans_eq (by ring)
  have hWS_sq : crtSumBits (m * w + 1) ^ 2 ≤ 64 * ((m * w + 1) + 1) ^ 6 :=
    (Nat.pow_le_pow_left hWS 2).trans_eq (by ring)
  have h5a_wrap (M C : ℕ) (hM : M ≤ (m * w + 1) * (C * ((m * w + 1) + 1) ^ 6)) :
      M ≤ C * ((m * w + 1) + 1) ^ 10 :=
    calc M ≤ ((m * w + 1) + 1) * (C * ((m * w + 1) + 1) ^ 6) :=
          hM.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      _ = C * ((m * w + 1) + 1) ^ 7 := by ring
      _ ≤ C * ((m * w + 1) + 1) ^ 10 := Nat.mul_le_mul_left C (hpow (by decide))
  have hs5a : (mulStage5a m w).size ≤ 200 * ((m * w + 1) + 1) ^ 10 :=
    (h5a_wrap _ 168 <| by
      simp only [mulStage5a, circuit_simps, zero_add]
      exact sum_fin_le fun t => by
        have h1 := size_constLeCircuit_le (crtSumBits (m * w + 1)) (t.val * crtMod (m * w + 1))
        have h2 := size_constLeCircuit_le (crtSumBits (m * w + 1))
          ((t.val + 1) * crtMod (m * w + 1))
        simp only [size_and2Gate, size_notGate]
        omega).trans (Nat.mul_le_mul_right _ (by decide))
  have hw5a : (mulStage5a m w).totalFanIn ≤ 400 * ((m * w + 1) + 1) ^ 10 :=
    (h5a_wrap _ 320 <| by
      rw [mulStage5a, totalFanIn_append, totalFanIn_id, zero_add, totalFanIn_pi]
      exact sum_fin_le fun t => by
        rw [totalFanIn_and2Gate, totalFanIn_notGate]
        have h1 := totalFanIn_constLeCircuit_le (crtSumBits (m * w + 1))
          (t.val * crtMod (m * w + 1))
        have h2 := totalFanIn_constLeCircuit_le (crtSumBits (m * w + 1))
          ((t.val + 1) * crtMod (m * w + 1))
        have h36 := hpow (show 3 ≤ 6 by decide)
        omega).trans (Nat.mul_le_mul_right _ (by decide))
  have h5b_wrap (M : ℕ) (hM : M ≤ crtSumBits (m * w + 1) * ((m * w + 1) + 1)) :
      M ≤ 10 * ((m * w + 1) + 1) ^ 10 :=
    calc M ≤ (8 * ((m * w + 1) + 1) ^ 3) * ((m * w + 1) + 1) :=
          hM.trans (Nat.mul_le_mul_right _ hWS)
      _ = 8 * ((m * w + 1) + 1) ^ 4 := by ring
      _ ≤ 10 * ((m * w + 1) + 1) ^ 10 := Nat.mul_le_mul (by decide) (hpow (by decide))
  have hs5b : (mulStage5b m w).size ≤ 10 * ((m * w + 1) + 1) ^ 10 := h5b_wrap _ <| by
    simp only [mulStage5b, circuit_simps, zero_add, add_zero]
    exact sum_fin_le fun _ => by
      rw [size_orGate]
      exact Nat.add_le_add_right ((sum_fin_le (c := 1) fun _ => by
        split_ifs <;> simp [size_bitWire, size_constGate]).trans_eq (mul_one _)) 1
  have hw5b : (mulStage5b m w).totalFanIn ≤ 10 * ((m * w + 1) + 1) ^ 10 := h5b_wrap _ <| by
    rw [mulStage5b, totalFanIn_comp, totalFanIn_wiring, add_zero, totalFanIn_append,
      totalFanIn_wiring, zero_add, totalFanIn_pi]
    exact (sum_fin_le fun _ => by
      rw [totalFanIn_orGate, sum_eq_zero fun _ _ => by
        split_ifs <;> simp [totalFanIn_bitWire, totalFanIn_constGate], zero_add]).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact ⟨by omega, by omega⟩

private theorem mulStage4_6_bounds (m w outW : ℕ) :
    (iteratedAddCircuit (m * w + 1) (Nat.size (crtMod (m * w + 1))) (crtSumBits (m * w + 1))).size +
      (iteratedAddCircuit 2 (crtSumBits (m * w + 1)) (crtSumBits (m * w + 1))).size +
      (mulPadOut (crtSumBits (m * w + 1)) outW).size ≤ 150000 * mulUnitBudget m w + outW + 200 ∧
    (iteratedAddCircuit (m * w + 1) (Nat.size (crtMod (m * w + 1)))
        (crtSumBits (m * w + 1))).totalFanIn +
      (iteratedAddCircuit 2 (crtSumBits (m * w + 1)) (crtSumBits (m * w + 1))).totalFanIn +
      (mulPadOut (crtSumBits (m * w + 1)) outW).totalFanIn ≤
        150000 * mulUnitBudget m w + 200 := by
  have hWR := size_crtMod_le_cube (m * w + 1) (Nat.succ_pos _)
  have hWS := crtSumBits_le (m * w + 1) (Nat.succ_pos _)
  have hS10 : ((m * w + 1) + 1) ^ 10 ≤ mulUnitBudget m w := by
    simpa only [pow_zero, one_mul] using
      mulUnitBudget_ge m w 0 0 10 (by decide) (by decide) (by decide)
  have hpow {a b : ℕ} (h : a ≤ b) : ((m * w + 1) + 1) ^ a ≤ ((m * w + 1) + 1) ^ b :=
    Nat.pow_le_pow_right (Nat.succ_pos _) h
  have h1_3 : 1 ≤ ((m * w + 1) + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
  have hWR_add : Nat.size (crtMod (m * w + 1)) + 2 * (m * w + 1) + 2 ≤
      10 * ((m * w + 1) + 1) ^ 3 := by
    have : (m * w + 1) + 1 ≤ ((m * w + 1) + 1) ^ 3 := (pow_one _).symm.trans_le (hpow (by decide))
    omega
  have hWR2 : Nat.size (crtMod (m * w + 1)) + 2 ≤ 8 * ((m * w + 1) + 1) ^ 3 := by omega
  have hWS2 : crtSumBits (m * w + 1) + 2 ≤ 10 * ((m * w + 1) + 1) ^ 3 := by omega
  have h310 := hpow (show 3 ≤ 10 by decide)
  have hscale (c a b k : ℕ) (ha : a ≤ k * ((m * w + 1) + 1) ^ 3) (hb : b ≤ 7) :
      c * a * ((m * w + 1) + 1) ^ b ≤ c * k * ((m * w + 1) + 1) ^ 10 :=
    calc c * a * ((m * w + 1) + 1) ^ b
        ≤ c * (k * ((m * w + 1) + 1) ^ 3) * ((m * w + 1) + 1) ^ b :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c ha)
      _ = c * k * ((m * w + 1) + 1) ^ (3 + b) := by rw [pow_add]; ring
      _ ≤ c * k * ((m * w + 1) + 1) ^ 10 := Nat.mul_le_mul_left _ (hpow (by omega))
  have hWR2_cube :
      20 * (Nat.size (crtMod (m * w + 1)) + 2) ^ 3 ≤ 10240 * ((m * w + 1) + 1) ^ 10 :=
    (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hWR2 3)).trans <|
      (show 20 * (8 * ((m * w + 1) + 1) ^ 3) ^ 3 = 10240 * ((m * w + 1) + 1) ^ 9 by ring).trans_le
        (Nat.mul_le_mul_left 10240 (hpow (by decide)))
  have hWS2_cube :
      20 * (crtSumBits (m * w + 1) + 2) ^ 3 ≤ 20000 * ((m * w + 1) + 1) ^ 10 :=
    (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hWS2 3)).trans <|
      (show 20 * (10 * ((m * w + 1) + 1) ^ 3) ^ 3 = 20000 * ((m * w + 1) + 1) ^ 9 by ring).trans_le
        (Nat.mul_le_mul_left 20000 (hpow (by decide)))
  have hs4 : (iteratedAddCircuit (m * w + 1) (Nat.size (crtMod (m * w + 1)))
      (crtSumBits (m * w + 1))).size ≤ 20000 * ((m * w + 1) + 1) ^ 10 + 20 := by
    have := size_iteratedAddCircuit_le (m * w + 1) (Nat.size (crtMod (m * w + 1)))
      (crtSumBits (m * w + 1))
    have := hscale 30 _ 2 10 hWR_add (by decide)
    have h2 := hscale 30 _ 1 8 hWS (by decide)
    rw [pow_one] at h2
    linarith
  have hw4 : (iteratedAddCircuit (m * w + 1) (Nat.size (crtMod (m * w + 1)))
      (crtSumBits (m * w + 1))).totalFanIn ≤ 20000 * ((m * w + 1) + 1) ^ 10 + 20 := by
    have h1 := hscale 60 _ 4 10 hWR_add (by decide)
    have h2 := hscale 100 _ 2 8 hWS (by decide)
    have h3 := (hscale 20 _ 1 8 hWR2 (by decide))
    rw [pow_one] at h3
    have := totalFanIn_iteratedAddCircuit_le (m * w + 1) (Nat.size (crtMod (m * w + 1)))
      (crtSumBits (m * w + 1))
    linarith
  have hs6a := (size_iteratedAddCircuit_le 2 (crtSumBits (m * w + 1))
    (crtSumBits (m * w + 1))).trans (show _ ≤ 30000 * ((m * w + 1) + 1) ^ 10 + 20 by omega)
  have hw6a := (totalFanIn_iteratedAddCircuit_le 2 (crtSumBits (m * w + 1))
    (crtSumBits (m * w + 1))).trans (show _ ≤ 100000 * ((m * w + 1) + 1) ^ 10 + 20 by omega)
  have hs6b : (mulPadOut (crtSumBits (m * w + 1)) outW).size ≤ outW := by
    simp only [mulPadOut, circuit_simps]
    exact (sum_fin_le (c := 1) fun _ => by
      split_ifs <;> simp [size_bitWire, size_constGate]).trans_eq (mul_one _)
  have hw6b : (mulPadOut (crtSumBits (m * w + 1)) outW).totalFanIn = 0 := by
    rw [mulPadOut, totalFanIn_pi]
    exact sum_eq_zero fun _ _ => by split_ifs <;> simp [totalFanIn_bitWire, totalFanIn_constGate]
  exact ⟨by omega, by omega⟩

theorem size_and_totalFanIn_iteratedMulCircuit_le (m w outW : ℕ) :
    (iteratedMulCircuit m w outW).size ≤ iteratedMulWireBound m w outW ∧
    (iteratedMulCircuit m w outW).totalFanIn ≤ iteratedMulWireBound m w outW := by
  have ⟨hs1, hw1⟩ := mulStage1_bounds m w
  have ⟨hs2, hw2⟩ := mulStage2_bounds m w
  have ⟨hs3, hw3⟩ := mulStage3_bounds m w
  have ⟨hs5, hw5⟩ := mulStage5_bounds m w
  have ⟨hs46, hw46⟩ := mulStage4_6_bounds m w outW
  have hS10 : ((m * w + 1) + 1) ^ 10 ≤ mulUnitBudget m w := by
    simpa only [pow_zero, one_mul] using
      mulUnitBudget_ge m w 0 0 10 (by decide) (by decide) (by decide)
  have hbd : 200000 * mulUnitBudget m w + outW + 20000 = iteratedMulWireBound m w outW := by
    dsimp only [mulUnitBudget, iteratedMulWireBound]; ring
  constructor
  · simp only [iteratedMulCircuit, circuit_simps]
    omega
  · rw [iteratedMulCircuit, totalFanIn_comp, totalFanIn_comp, totalFanIn_comp, totalFanIn_comp,
      totalFanIn_comp, totalFanIn_comp, totalFanIn_comp]
    omega

/-- **Nonuniform CRT iterated integer multiplication in fixed-depth `TC⁰`**
[BeameCookHoover1986; ReifTate1992]: `m` unsigned `w`-bit numbers are multiplied in fixed depth
`≤ 48` with gate and wire counts bounded by `iteratedMulWireBound m w outW = poly(m, w, outW)`. -/
theorem exists_iteratedMul_circuit (m w outW : ℕ) :
    ∃ C : Circuit signature (m * w) outW,
      (∀ x j, C.eval interpretation x j = (iteratedMulVal m w x).testBit j.val) ∧
      C.depth ≤ 48 ∧
      C.size ≤ iteratedMulWireBound m w outW ∧
      C.totalFanIn ≤ iteratedMulWireBound m w outW :=
  ⟨iteratedMulCircuit m w outW, eval_iteratedMulCircuit m w outW,
    depth_iteratedMulCircuit_le m w outW,
    (size_and_totalFanIn_iteratedMulCircuit_le m w outW).1,
    (size_and_totalFanIn_iteratedMulCircuit_le m w outW).2⟩

/-! ### 3. Fixed-modulus Barrett reduction in fixed depth `≤ 48` -/

/-- Partial products of an `inW`-bit unsigned input multiplied by a fixed constant `C`, truncated
to `outW` bits (depth `≤ 1`, zero wires). -/
private def constMulPartials (inW C outW : ℕ) : Circuit signature inW (inW * outW) :=
  Circuit.pi fun idx : Fin (inW * outW) =>
    let p := finProdFinEquiv.symm idx
    if ((C * 2 ^ p.1.val) % 2 ^ outW).testBit p.2.val then bitWire p.1 else constGate inW false

/-- Constant-depth threshold circuit multiplying an `inW`-bit unsigned input by a fixed constant
`C`, outputting the low `outW` bits of `X * C` in depth `≤ 15`. -/
private def constMulCircuit (inW C outW : ℕ) : Circuit signature inW outW :=
  (iteratedAddCircuit inW outW outW).comp (constMulPartials inW C outW)

private theorem eval_constMulCircuit (inW C outW : ℕ) (x : BitString inW) (k : Fin outW) :
    (constMulCircuit inW C outW).eval interpretation x k =
      ((BitString.equivFin inW x : ℕ) * C).testBit k.val := by
  dsimp only [constMulCircuit]
  rw [Circuit.eval_comp, eval_iteratedAddCircuit]
  set y := (constMulPartials inW C outW).eval interpretation x
  have hval : iteratedAddVal inW outW y =
      ∑ a : Fin inW, (x a).toNat * ((C * 2 ^ a.val) % 2 ^ outW) := by
    unfold iteratedAddVal
    refine sum_congr rfl fun a _ => ?_
    cases hxa : x a
    · have hzero : BitString.block y a = fun _ => false := by
        funext r
        simp only [BitString.block_apply, y, constMulPartials, Circuit.eval_pi,
          Equiv.symm_apply_apply]
        split_ifs
        · rw [eval_bitWire, hxa]
        · exact eval_constGate _ false x 0
      rw [hzero, BitString.val_equivFin_false, Bool.toNat_false, zero_mul]
    · have hlt : (C * 2 ^ a.val) % 2 ^ outW < 2 ^ outW := Nat.mod_lt _ (Nat.two_pow_pos outW)
      have hblk : BitString.block y a =
          (BitString.equivFin outW).symm ⟨(C * 2 ^ a.val) % 2 ^ outW, hlt⟩ := by
        funext r
        simp only [BitString.block_apply, y, constMulPartials, Circuit.eval_pi,
          Equiv.symm_apply_apply, BitString.equivFin_symm_apply]
        split_ifs with hbit
        · rw [eval_bitWire, hxa, hbit]
        · rw [eval_constGate]; exact (Bool.eq_false_iff.2 hbit).symm
      rw [hblk, Equiv.apply_symm_apply, Bool.toNat_true, one_mul]
  have hmod : iteratedAddVal inW outW y % 2 ^ outW =
      ((BitString.equivFin inW x : ℕ) * C) % 2 ^ outW := by
    rw [hval, BitString.val_equivFin_eq_sum, sum_mul, Finset.sum_nat_mod,
      Finset.sum_nat_mod (f := fun a : Fin inW => (x a).toNat * 2 ^ a.val * C)]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    congr 1
    ring
  have h1 := Nat.testBit_mod_two_pow (iteratedAddVal inW outW y) outW k.val
  have h2 := Nat.testBit_mod_two_pow ((BitString.equivFin inW x : ℕ) * C) outW k.val
  rw [decide_eq_true k.isLt, Bool.true_and] at h1 h2
  rw [← h1, hmod, h2]

private theorem depth_constMulCircuit_le (inW C outW : ℕ) :
    (constMulCircuit inW C outW).depth ≤ 15 := by
  have hd1 : (constMulPartials inW C outW).depth ≤ 1 :=
    Circuit.depth_pi_le _ fun _ => by
      dsimp only
      split_ifs
      · rw [depth_bitWire]; omega
      · rw [depth_constGate]
  have hd2 := depth_iteratedAddCircuit_le inW outW outW
  have hc := Circuit.depth_comp_le (iteratedAddCircuit inW outW outW) (constMulPartials inW C outW)
  dsimp only [constMulCircuit]
  omega

private theorem size_constMulCircuit_le (inW C outW : ℕ) :
    (constMulCircuit inW C outW).size ≤
      inW * outW + 30 * (outW + 2 * inW + 2) * (inW + 1) ^ 2 + 20 * (outW + 2) ^ 3 +
        30 * outW * (inW + 1) + 20 := by
  have hs1 : (constMulPartials inW C outW).size ≤ inW * outW := by
    simp only [constMulPartials, circuit_simps]
    exact (sum_le_sum (g := fun _ => 1) fun _ _ => by
      split_ifs <;> simp [size_bitWire, size_constGate]).trans_eq (by simp)
  have hs2 := size_iteratedAddCircuit_le inW outW outW
  simp only [constMulCircuit, circuit_simps]
  omega

private theorem totalFanIn_constMulCircuit_le (inW C outW : ℕ) :
    (constMulCircuit inW C outW).totalFanIn ≤
      60 * (outW + 2 * inW + 2) * (inW + 1) ^ 4 + 20 * (outW + 2) ^ 3 +
        100 * outW * (inW + 1) ^ 2 + 20 * (outW + 2) * (inW + 1) + 20 := by
  have hw1 : (constMulPartials inW C outW).totalFanIn = 0 := by
    rw [constMulPartials, totalFanIn_pi]
    exact sum_eq_zero fun _ _ => by
      dsimp only
      split_ifs <;> simp [totalFanIn_bitWire, totalFanIn_constGate]
  have hw2 := totalFanIn_iteratedAddCircuit_le inW outW outW
  rw [constMulCircuit, totalFanIn_comp, hw1, zero_add]
  exact hw2

/-- Barrett arithmetic lemma: for `1 ≤ M` and `P < 2 ^ B`, the precomputed reciprocal
`I = (2 ^ B + M - 1) / M` satisfies `P * I < 2 ^ (2 * B)` and
`Q' = (P * I) / 2 ^ B ∈ {P / M, P / M + 1}` with `Q' * M < P + M`. -/
private theorem barrett_quotient_spec {B M P : ℕ} (hM : 1 ≤ M) (hP : P < 2 ^ B) :
    let I := (2 ^ B + M - 1) / M
    let Q' := (P * I) / 2 ^ B
    P * I < 2 ^ (2 * B) ∧ Q' < 2 ^ B ∧ Q' * M < P + M ∧
      (Q' * M ≤ P → P - Q' * M = P % M) ∧
      (P < Q' * M → P + M - Q' * M = P % M) := by
  dsimp only
  set I := (2 ^ B + M - 1) / M with hIdef
  set Q' := (P * I) / 2 ^ B with hQdef
  have h2Bpos : 0 < 2 ^ B := Nat.two_pow_pos B
  have hIM_ge : 2 ^ B ≤ I * M := by
    have hdm := Nat.div_add_mod (2 ^ B + M - 1) M
    have hmlt := Nat.mod_lt (2 ^ B + M - 1) hM
    rw [Nat.mul_comm, ← hIdef] at hdm
    omega
  have hIM_le : I * M ≤ 2 ^ B + M - 1 := Nat.div_mul_le_self (2 ^ B + M - 1) M
  have hI_le : I ≤ 2 ^ B := by
    have hlt : 2 ^ B + M - 1 < M * (2 ^ B + 1) := by
      have : 2 ^ B ≤ M * 2 ^ B := Nat.le_mul_of_pos_left _ hM
      rw [Nat.mul_add, mul_one]; omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)
  have hPI_lt : P * I < 2 ^ (2 * B) := by
    have h1 : P * I ≤ (2 ^ B - 1) * 2 ^ B := Nat.mul_le_mul (Nat.le_pred_of_lt hP) hI_le
    have h2 : (2 ^ B - 1) * 2 ^ B < 2 ^ B * 2 ^ B :=
      Nat.mul_lt_mul_of_pos_right (by omega) h2Bpos
    have h3 : 2 ^ B * 2 ^ B = 2 ^ (2 * B) := by rw [← pow_add, two_mul]
    omega
  have hQ'_lt : Q' < 2 ^ B :=
    Nat.div_lt_of_lt_mul (by rwa [← pow_add, ← two_mul])
  have hQ'M_lt : Q' * M < P + M := by
    rcases Nat.eq_zero_or_pos P with rfl | hPpos
    · simp only [Q', zero_mul, Nat.zero_div, zero_add]; exact hM
    · have h1 : Q' * M * 2 ^ B ≤ P * (I * M) := by
        calc Q' * M * 2 ^ B = (Q' * 2 ^ B) * M := by ring
          _ ≤ (P * I) * M := Nat.mul_le_mul_right M (Nat.div_mul_le_self (P * I) (2 ^ B))
          _ = P * (I * M) := by ring
      have h2 : P * (I * M) < (P + M) * 2 ^ B := by
        calc P * (I * M) ≤ P * (2 ^ B + M - 1) := Nat.mul_le_mul_left P hIM_le
          _ < P * (2 ^ B + M) := Nat.mul_lt_mul_of_pos_left (by omega) hPpos
          _ = P * 2 ^ B + P * M := by ring
          _ < P * 2 ^ B + 2 ^ B * M :=
              Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hP hM) _
          _ = (P + M) * 2 ^ B := by ring
      exact Nat.lt_of_mul_lt_mul_right (h1.trans_lt h2)
  have hP_lt_succ : P < (Q' + 1) * M := by
    have h1 : P * 2 ^ B < (Q' + 1) * M * 2 ^ B := by
      calc P * 2 ^ B ≤ P * (I * M) := Nat.mul_le_mul_left P hIM_ge
        _ = (P * I) * M := by ring
        _ < ((Q' + 1) * 2 ^ B) * M := by
            have hlt1 := Nat.lt_div_mul_add (a := P * I) (b := 2 ^ B) h2Bpos
            rw [← hQdef] at hlt1
            have hlt : P * I < (Q' + 1) * 2 ^ B := by rw [Nat.add_mul, one_mul]; omega
            exact Nat.mul_lt_mul_of_pos_right hlt hM
        _ = (Q' + 1) * M * 2 ^ B := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  refine ⟨hPI_lt, hQ'_lt, hQ'M_lt, ?_, ?_⟩
  · intro hle
    have hq : P / M = Q' := by
      have h1 : Q' ≤ P / M := (Nat.le_div_iff_mul_le hM).2 hle
      have h2 : P / M < Q' + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hP_lt_succ)
      omega
    have hdm := Nat.div_add_mod P M
    rw [hq, Nat.mul_comm] at hdm
    omega
  · intro hlt
    have hQpos : 1 ≤ Q' := by
      by_contra h0
      have hQ0 : Q' = 0 := by
        have : ¬ 1 ≤ Q' := h0
        exact Nat.eq_zero_of_not_pos (fun hp => this hp)
      rw [hQ0, zero_mul] at hlt
      exact Nat.not_lt_zero P hlt
    have hmul : (Q' - 1) * M + M = Q' * M := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hQpos]
    have hq : P / M = Q' - 1 := by
      have h1 : (Q' - 1) * M ≤ P := by omega
      have h2 : Q' - 1 ≤ P / M := (Nat.le_div_iff_mul_le hM).2 h1
      have h3 : P / M < Q' := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
      omega
    have hdm := Nat.div_add_mod P M
    rw [hq, Nat.mul_comm] at hdm
    omega

private def modConstWorkBits (B M : ℕ) : ℕ := max B (Nat.size M) + 2

/-- Stage 1 of `modConstCircuit`: pass `P` (`B` bits) alongside `Q' = (P * I) / 2 ^ B` (`B` bits)
in depth `≤ 15`. -/
private def modConstStep1 (B M : ℕ) : Circuit signature B (B + B) :=
  let I := (2 ^ B + M - 1) / M
  (Circuit.id signature B).append
    ((Circuit.wiring signature fun j : Fin B => ⟨B + j.val, by omega⟩).comp
      (constMulCircuit B I (2 * B)))

/-- Stage 2 of `modConstCircuit`: pass `P` (`B` bits) alongside `Q' * M` (`W` bits) in depth
`≤ 15`. -/
private def modConstStep2 (B M : ℕ) : Circuit signature (B + B) (B + modConstWorkBits B M) :=
  (Circuit.wiring signature (Fin.castAdd B)).append
    ((constMulCircuit B M (modConstWorkBits B M)).comp
      (Circuit.wiring signature (Fin.natAdd B)))

/-- Feed 3 `W`-bit operands `(P, ~QM, 1)` for `S₁ = P + (2 ^ W - 1 - QM) + 1`. -/
private def modConstFeed1 (B M : ℕ) :
    Circuit signature (B + modConstWorkBits B M) (3 * modConstWorkBits B M) :=
  let W := modConstWorkBits B M
  Circuit.pi fun idx : Fin (3 * W) =>
    let p := finProdFinEquiv.symm idx
    if p.1.val = 0 then
      if h : p.2.val < B then bitWire (Fin.castAdd W ⟨p.2.val, h⟩) else constGate (B + W) false
    else if p.1.val = 1 then
      notGate (bitWire (Fin.natAdd B p.2))
    else
      constGate (B + W) (decide (p.2.val = 0))

/-- Feed 4 `W`-bit operands `(P, M, ~QM, 1)` for `S₂ = P + M + (2 ^ W - 1 - QM) + 1`. -/
private def modConstFeed2 (B M : ℕ) :
    Circuit signature (B + modConstWorkBits B M) (4 * modConstWorkBits B M) :=
  let W := modConstWorkBits B M
  Circuit.pi fun idx : Fin (4 * W) =>
    let p := finProdFinEquiv.symm idx
    if p.1.val = 0 then
      if h : p.2.val < B then bitWire (Fin.castAdd W ⟨p.2.val, h⟩) else constGate (B + W) false
    else if p.1.val = 1 then
      constGate (B + W) (M.testBit p.2.val)
    else if p.1.val = 2 then
      notGate (bitWire (Fin.natAdd B p.2))
    else
      constGate (B + W) (decide (p.2.val = 0))

/-- Stage 3 of `modConstCircuit`: compute `S₁` and `S₂` in parallel in depth `≤ 15`. -/
private def modConstStep3 (B M : ℕ) :
    Circuit signature (B + modConstWorkBits B M)
      ((modConstWorkBits B M + 1) + (modConstWorkBits B M + 1)) :=
  let W := modConstWorkBits B M
  ((iteratedAddCircuit 3 W (W + 1)).comp (modConstFeed1 B M)).append
    ((iteratedAddCircuit 4 W (W + 1)).comp (modConstFeed2 B M))

/-- Stage 4 of `modConstCircuit`: select `S₁` (when bit `W` of `S₁` is true, i.e., `Q' * M ≤ P`)
or `S₂` (otherwise) on the low `Nat.size M` bits in depth `≤ 3`. -/
private def modConstStep4 (B M : ℕ) :
    Circuit signature ((modConstWorkBits B M + 1) + (modConstWorkBits B M + 1)) (Nat.size M) :=
  let W := modConstWorkBits B M
  Circuit.pi fun j : Fin (Nat.size M) =>
    have hj : j.val < W + 1 := by
      have : j.val < Nat.size M := j.isLt
      have : Nat.size M ≤ max B (Nat.size M) := le_max_right _ _
      dsimp only [W, modConstWorkBits]; omega
    muxGate
      (bitWire (Fin.castAdd (W + 1) (Fin.last W)))
      (bitWire (Fin.castAdd (W + 1) ⟨j.val, hj⟩))
      (bitWire (Fin.natAdd (W + 1) ⟨j.val, hj⟩))

/-- **Fixed-modulus Barrett reduction in fixed-depth `TC⁰`** [BeameCookHoover1986; ReifTate1992]:
computes `P % M` (in `Nat.size M` bits) from a `B`-bit unsigned input `P` in depth `≤ 48`. -/
def modConstCircuit (B M : ℕ) : Circuit signature B (Nat.size M) :=
  (modConstStep4 B M).comp ((modConstStep3 B M).comp ((modConstStep2 B M).comp (modConstStep1 B M)))

private theorem equivFin_not_val (W : ℕ) (v : BitString W) :
    (BitString.equivFin W (fun k => !v k) : ℕ) = 2 ^ W - 1 - (BitString.equivFin W v : ℕ) := by
  have hsum : (BitString.equivFin W (fun k => !v k) : ℕ) + (BitString.equivFin W v : ℕ) =
      2 ^ W - 1 := by
    rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum, ← sum_add_distrib]
    have hterm : ∀ k : Fin W, (!v k).toNat * 2 ^ k.val + (v k).toNat * 2 ^ k.val = 2 ^ k.val :=
      fun k => by cases v k <;> simp
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k), sum_range_two_pow]
  omega

private theorem modConstWorkBits_bound {B M P : ℕ} (hP : P < 2 ^ B) :
    P + M < 2 ^ modConstWorkBits B M := by
  have hM_lt : M < 2 ^ Nat.size M := Nat.lt_size_self M
  have h1 : 2 ^ B ≤ 2 ^ max B (Nat.size M) := Nat.pow_le_pow_right two_pos (le_max_left _ _)
  have h2 : 2 ^ Nat.size M ≤ 2 ^ max B (Nat.size M) :=
    Nat.pow_le_pow_right two_pos (le_max_right _ _)
  have h3 : 2 * 2 ^ max B (Nat.size M) < 2 ^ (max B (Nat.size M) + 2) := by
    rw [pow_add]
    have := Nat.two_pow_pos (max B (Nat.size M))
    omega
  dsimp only [modConstWorkBits]
  omega

private theorem eval_modConstStep1_2 {B M : ℕ} (hM : 1 ≤ M) (x : BitString B) :
    let P := (BitString.equivFin B x : ℕ)
    let Q' := (P * ((2 ^ B + M - 1) / M)) / 2 ^ B
    let y2 := ((modConstStep2 B M).comp (modConstStep1 B M)).eval interpretation x
    (∀ k : Fin B, y2 (Fin.castAdd (modConstWorkBits B M) k) = x k) ∧
    (BitString.equivFin (modConstWorkBits B M) (fun k => y2 (Fin.natAdd B k)) : ℕ) = Q' * M := by
  set P : ℕ := (BitString.equivFin B x : ℕ)
  have hP : P < 2 ^ B := (BitString.equivFin B x).isLt
  have ⟨_, hQ'_lt, hQ'M_lt, _, _⟩ := barrett_quotient_spec hM hP
  set I := (2 ^ B + M - 1) / M
  set Q' := (P * I) / 2 ^ B
  have hQM_lt : Q' * M < 2 ^ modConstWorkBits B M := hQ'M_lt.trans (modConstWorkBits_bound hP)
  set y1 := (modConstStep1 B M).eval interpretation x
  have hy1_left (k : Fin B) : y1 (Fin.castAdd B k) = x k := by
    dsimp only [y1, modConstStep1]; rw [Circuit.eval_append, Fin.append_left]; rfl
  have hy1_right : (fun k : Fin B => y1 (Fin.natAdd B k)) =
      (BitString.equivFin B).symm ⟨Q', hQ'_lt⟩ := by
    funext k
    dsimp only [y1, modConstStep1]
    rw [Circuit.eval_append, Fin.append_right, Circuit.eval_comp, Circuit.eval_wiring]
    dsimp only [Function.comp_apply]
    rw [eval_constMulCircuit, BitString.equivFin_symm_apply]
    change (P * I).testBit (B + k.val) = Q'.testBit k.val
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      pow_add, ← Nat.div_div_eq_div_mul]
  refine ⟨fun k => ?_, ?_⟩
  · rw [Circuit.eval_comp]
    dsimp only [modConstStep2]
    rw [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring]
    exact hy1_left k
  · have hy2_right : (fun k : Fin (modConstWorkBits B M) =>
        ((modConstStep2 B M).comp (modConstStep1 B M)).eval interpretation x (Fin.natAdd B k)) =
        (BitString.equivFin (modConstWorkBits B M)).symm ⟨Q' * M, hQM_lt⟩ := by
      funext k
      rw [Circuit.eval_comp]
      dsimp only [modConstStep2]
      rw [Circuit.eval_append, Fin.append_right, Circuit.eval_comp, eval_constMulCircuit,
        BitString.equivFin_symm_apply]
      have hwire : (Circuit.wiring signature (Fin.natAdd B)).eval interpretation y1 =
          (BitString.equivFin B).symm ⟨Q', hQ'_lt⟩ := by
        rw [Circuit.eval_wiring]
        exact hy1_right
      rw [hwire, Equiv.apply_symm_apply]
    rw [hy2_right, Equiv.apply_symm_apply]

private theorem eval_modConstFeeds {B M : ℕ} (hM : 1 ≤ M) (x : BitString B) :
    let P := (BitString.equivFin B x : ℕ)
    let Q' := (P * ((2 ^ B + M - 1) / M)) / 2 ^ B
    let y2 := ((modConstStep2 B M).comp (modConstStep1 B M)).eval interpretation x
    iteratedAddVal 3 (modConstWorkBits B M) ((modConstFeed1 B M).eval interpretation y2) =
      P + (2 ^ modConstWorkBits B M - 1 - Q' * M) + 1 ∧
    iteratedAddVal 4 (modConstWorkBits B M) ((modConstFeed2 B M).eval interpretation y2) =
      P + M + (2 ^ modConstWorkBits B M - 1 - Q' * M) + 1 := by
  set P : ℕ := (BitString.equivFin B x : ℕ)
  have hP : P < 2 ^ B := (BitString.equivFin B x).isLt
  have hPM_lt := modConstWorkBits_bound (M := M) hP
  have hW_geB : B + 2 ≤ modConstWorkBits B M := by
    have := le_max_left B (Nat.size M)
    dsimp only [modConstWorkBits]
    omega
  set y2 := ((modConstStep2 B M).comp (modConstStep1 B M)).eval interpretation x
  obtain ⟨hy2_left, hy2_right⟩ := eval_modConstStep1_2 hM x
  have hword_of_testBit (v : ℕ) (hv : v < 2 ^ modConstWorkBits B M)
      (f : BitString (modConstWorkBits B M)) (hf : ∀ k, f k = v.testBit k.val) :
      (BitString.equivFin (modConstWorkBits B M) f : ℕ) = v := by
    rw [show f = (BitString.equivFin (modConstWorkBits B M)).symm ⟨v, hv⟩ from
        funext fun k => (hf k).trans (BitString.equivFin_symm_apply (n := modConstWorkBits B M)
          ⟨v, hv⟩ k).symm,
      Equiv.apply_symm_apply]
  let fP : BitString (modConstWorkBits B M) :=
    fun k => if h : k.val < B then x ⟨k.val, h⟩ else false
  let fN : BitString (modConstWorkBits B M) := fun k => !y2 (Fin.natAdd B k)
  let f1 : BitString (modConstWorkBits B M) := fun k => decide (k.val = 0)
  let fM : BitString (modConstWorkBits B M) := fun k => M.testBit k.val
  have hnot_val : (BitString.equivFin (modConstWorkBits B M) fN : ℕ) =
      2 ^ modConstWorkBits B M - 1 - ((P * ((2 ^ B + M - 1) / M)) / 2 ^ B) * M := by
    rw [equivFin_not_val, hy2_right]
  have hP_word : (BitString.equivFin (modConstWorkBits B M) fP : ℕ) = P :=
    hword_of_testBit P (lt_of_le_of_lt (Nat.le_add_right P M) hPM_lt) fP fun k => by
      dsimp only [fP]
      split_ifs with hk
      · exact (BitString.testBit_equivFin x ⟨k.val, hk⟩).symm
      · exact (Nat.testBit_lt_two_pow
          (hP.trans_le (Nat.pow_le_pow_right two_pos (by omega)))).symm
  have hone_word : (BitString.equivFin (modConstWorkBits B M) f1 : ℕ) = 1 :=
    hword_of_testBit 1 (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right two_pos (by omega))) f1 fun k => by
      dsimp only [f1]
      rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
      · simp [hk0]
      · simp only [hkpos.ne', decide_false]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide)
          (Nat.pow_le_pow_right two_pos hkpos))).symm
  have hM_word : (BitString.equivFin (modConstWorkBits B M) fM : ℕ) = M :=
    hword_of_testBit M (lt_of_le_of_lt (Nat.le_add_left M P) hPM_lt) fM fun _ => rfl
  have hpad : ∀ k : Fin (modConstWorkBits B M),
      (if h : k.val < B then bitWire (Fin.castAdd (modConstWorkBits B M) ⟨k.val, h⟩)
        else constGate _ false).eval interpretation y2 0 = fP k := fun k => by
    dsimp only [fP]
    split_ifs with hk
    · rw [eval_bitWire]
      exact hy2_left ⟨k.val, hk⟩
    · exact eval_constGate _ false y2 0
  let F1 := (modConstFeed1 B M).eval interpretation y2
  let F2 := (modConstFeed2 B M).eval interpretation y2
  constructor
  · unfold iteratedAddVal
    rw [Fin.sum_univ_three,
      show BitString.block F1 0 = fP from funext fun k => by
        simp only [F1, BitString.block_apply, modConstFeed1, Circuit.eval_pi,
          Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte, hpad],
      show BitString.block F1 1 = fN from funext fun k => by
        simp only [F1, BitString.block_apply, modConstFeed1, Circuit.eval_pi,
          Equiv.symm_apply_apply, Fin.val_one, one_ne_zero, ↓reduceIte, eval_notGate,
          eval_bitWire, fN],
      show BitString.block F1 2 = f1 from funext fun k => by
        simp only [F1, BitString.block_apply, modConstFeed1, Circuit.eval_pi,
          Equiv.symm_apply_apply, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          ↓reduceIte, eval_constGate, f1],
      hP_word, hnot_val, hone_word]
  · unfold iteratedAddVal
    rw [Fin.sum_univ_four,
      show BitString.block F2 0 = fP from funext fun k => by
        simp only [F2, BitString.block_apply, modConstFeed2, Circuit.eval_pi,
          Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte, hpad],
      show BitString.block F2 1 = fM from funext fun k => by
        simp only [F2, BitString.block_apply, modConstFeed2, Circuit.eval_pi,
          Equiv.symm_apply_apply, Fin.val_one, one_ne_zero, ↓reduceIte, eval_constGate, fM],
      show BitString.block F2 2 = fN from funext fun k => by
        simp only [F2, BitString.block_apply, modConstFeed2, Circuit.eval_pi,
          Equiv.symm_apply_apply, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          ↓reduceIte, eval_notGate, eval_bitWire, fN],
      show BitString.block F2 3 = f1 from funext fun k => by
        simp only [F2, BitString.block_apply, modConstFeed2, Circuit.eval_pi,
          Equiv.symm_apply_apply, show ((3 : Fin 4) : ℕ) ≠ 0 by decide,
          show ((3 : Fin 4) : ℕ) ≠ 1 by decide, show ((3 : Fin 4) : ℕ) ≠ 2 by decide,
          ↓reduceIte, eval_constGate, f1],
      hP_word, hM_word, hnot_val, hone_word]

theorem eval_modConstCircuit {B M : ℕ} (hM : 1 ≤ M) (x : BitString B) (j : Fin (Nat.size M)) :
    (modConstCircuit B M).eval interpretation x j =
      ((BitString.equivFin B x : ℕ) % M).testBit j.val := by
  set P : ℕ := (BitString.equivFin B x : ℕ)
  have hP : P < 2 ^ B := (BitString.equivFin B x).isLt
  have ⟨_, _, hQ'M_lt, hcase_le, hcase_lt⟩ := barrett_quotient_spec hM hP
  set Q' := (P * ((2 ^ B + M - 1) / M)) / 2 ^ B
  have hPM_lt := modConstWorkBits_bound (M := M) hP
  have hQM_lt : Q' * M < 2 ^ modConstWorkBits B M := hQ'M_lt.trans hPM_lt
  have hM_ltW : M < 2 ^ modConstWorkBits B M := lt_of_le_of_lt (Nat.le_add_left M P) hPM_lt
  have hPM_ltW : P % M < 2 ^ modConstWorkBits B M := (Nat.mod_lt P hM).trans hM_ltW
  have hjW : j.val < modConstWorkBits B M :=
    j.isLt.trans_le ((le_max_right B (Nat.size M)).trans (Nat.le_add_right _ 2))
  obtain ⟨hS1_val, hS2_val⟩ := eval_modConstFeeds hM x
  set y2 := ((modConstStep2 B M).comp (modConstStep1 B M)).eval interpretation x
  have htb_mod : ((P % M) + 2 ^ modConstWorkBits B M).testBit j.val = (P % M).testBit j.val := by
    have htb := Nat.testBit_mod_two_pow ((P % M) + 2 ^ modConstWorkBits B M)
      (modConstWorkBits B M) j.val
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hPM_ltW, decide_eq_true hjW, Bool.true_and] at htb
    exact htb.symm
  dsimp only [modConstCircuit]
  rw [Circuit.eval_comp, Circuit.eval_comp]
  change (modConstStep4 B M).eval interpretation ((modConstStep3 B M).eval interpretation y2) j = _
  dsimp only [modConstStep4]
  rw [Circuit.eval_pi]
  dsimp only
  rw [eval_muxGate, eval_bitWire, eval_bitWire, eval_bitWire]
  have hs3_sel : ((modConstStep3 B M).eval interpretation y2)
      (Fin.castAdd (modConstWorkBits B M + 1) (Fin.last (modConstWorkBits B M))) =
      (P + (2 ^ modConstWorkBits B M - 1 - Q' * M) + 1).testBit (modConstWorkBits B M) := by
    simp only [modConstStep3, Circuit.eval_append, Fin.append_left, Circuit.eval_comp,
      eval_iteratedAddCircuit, Fin.val_last, hS1_val]
    rfl
  have hs3_left : ((modConstStep3 B M).eval interpretation y2)
      (Fin.castAdd (modConstWorkBits B M + 1) ⟨j.val, by omega⟩) =
      (P + (2 ^ modConstWorkBits B M - 1 - Q' * M) + 1).testBit j.val := by
    simp only [modConstStep3, Circuit.eval_append, Fin.append_left, Circuit.eval_comp,
      eval_iteratedAddCircuit, hS1_val]
    rfl
  have hs3_right : ((modConstStep3 B M).eval interpretation y2)
      (Fin.natAdd (modConstWorkBits B M + 1) ⟨j.val, by omega⟩) =
      (P + M + (2 ^ modConstWorkBits B M - 1 - Q' * M) + 1).testBit j.val := by
    simp only [modConstStep3, Circuit.eval_append, Fin.append_right, Circuit.eval_comp,
      eval_iteratedAddCircuit, hS2_val]
    rfl
  simp only [hs3_sel, hs3_left, hs3_right]
  by_cases hle : Q' * M ≤ P
  · have hS1_eq : P + (2 ^ modConstWorkBits B M - 1 - Q' * M) + 1 =
        (P % M) + 2 ^ modConstWorkBits B M := by rw [← hcase_le hle]; omega
    have hsel : ((P % M) + 2 ^ modConstWorkBits B M).testBit (modConstWorkBits B M) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hPM_ltW, zero_add]
      rfl
    rw [hS1_eq, hsel, ite_eq_left rfl, htb_mod]
  · push Not at hle
    have hsel : (P + (2 ^ modConstWorkBits B M - 1 - Q' * M) + 1).testBit (modConstWorkBits B M) =
        false := Nat.testBit_lt_two_pow (by omega)
    have hS2_eq : P + M + (2 ^ modConstWorkBits B M - 1 - Q' * M) + 1 =
        (P % M) + 2 ^ modConstWorkBits B M := by rw [← hcase_lt hle]; omega
    rw [hsel, ite_eq_right Bool.false_ne_true, hS2_eq, htb_mod]

theorem depth_modConstCircuit_le (B M : ℕ) : (modConstCircuit B M).depth ≤ 48 := by
  have hd1 : (modConstStep1 B M).depth ≤ 15 := by
    unfold modConstStep1
    refine (Circuit.depth_append_le _ _).trans
      (max_le (by rw [Circuit.id, Circuit.depth_wiring]; omega) ?_)
    exact (Circuit.depth_comp_le _ _).trans (by
      rw [Circuit.depth_wiring, zero_add]; exact depth_constMulCircuit_le _ _ _)
  have hd2 : (modConstStep2 B M).depth ≤ 15 := by
    unfold modConstStep2
    refine (Circuit.depth_append_le _ _).trans
      (max_le (by rw [Circuit.depth_wiring]; omega) ?_)
    exact (Circuit.depth_comp_le _ _).trans (by
      rw [Circuit.depth_wiring, add_zero]; exact depth_constMulCircuit_le _ _ _)
  have hdf1 : (modConstFeed1 B M).depth ≤ 1 := by
    unfold modConstFeed1
    refine Circuit.depth_pi_le _ fun _ => ?_
    dsimp only
    split_ifs
    · rw [depth_bitWire]; omega
    · rw [depth_constGate]
    · exact (depth_notGate_le _).trans (by rw [depth_bitWire])
    · rw [depth_constGate]
  have hdf2 : (modConstFeed2 B M).depth ≤ 1 := by
    unfold modConstFeed2
    refine Circuit.depth_pi_le _ fun _ => ?_
    dsimp only
    split_ifs
    · rw [depth_bitWire]; omega
    · rw [depth_constGate]
    · rw [depth_constGate]
    · exact (depth_notGate_le _).trans (by rw [depth_bitWire])
    · rw [depth_constGate]
  have hd3 : (modConstStep3 B M).depth ≤ 15 := by
    unfold modConstStep3
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · exact (Circuit.depth_comp_le _ _).trans
        (Nat.add_le_add (depth_iteratedAddCircuit_le _ _ _) hdf1)
    · exact (Circuit.depth_comp_le _ _).trans
        (Nat.add_le_add (depth_iteratedAddCircuit_le _ _ _) hdf2)
  have hd4 : (modConstStep4 B M).depth ≤ 3 := by
    unfold modConstStep4
    refine Circuit.depth_pi_le _ fun _ => ?_
    dsimp only
    exact (depth_muxGate_le _ _ _).trans (by simp [depth_bitWire])
  unfold modConstCircuit
  calc ((modConstStep4 B M).comp ((modConstStep3 B M).comp
        ((modConstStep2 B M).comp (modConstStep1 B M)))).depth
      ≤ (modConstStep4 B M).depth + ((modConstStep3 B M).comp
        ((modConstStep2 B M).comp (modConstStep1 B M))).depth := Circuit.depth_comp_le _ _
    _ ≤ 3 + (15 + (15 + 15)) := by
        refine Nat.add_le_add hd4 ?_
        refine (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hd3 ?_)
        exact (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hd2 hd1)
    _ = 48 := by decide

/-- Coarse polynomial bound `poly(B, ℓ)` covering both gate count and wire count of
`modConstCircuit B M` (`ℓ = Nat.size M`). -/
@[expose] def modConstWireBound (B ℓ : ℕ) : ℕ :=
  200000 * (B + ℓ + 2) ^ 5 + 20000

private theorem size_modConstFeed1_le (B M : ℕ) :
    (modConstFeed1 B M).size ≤ 3 * modConstWorkBits B M := by
  unfold modConstFeed1
  rw [Circuit.size_pi]
  exact (sum_le_sum (g := fun _ => 1) fun _ _ => by
    dsimp only
    split_ifs <;> simp [size_bitWire, size_constGate, size_notGate]).trans_eq (by simp)

private theorem totalFanIn_modConstFeed1_le (B M : ℕ) :
    (modConstFeed1 B M).totalFanIn ≤ 3 * modConstWorkBits B M := by
  unfold modConstFeed1
  rw [totalFanIn_pi]
  exact (sum_le_sum (g := fun _ => 1) fun _ _ => by
    dsimp only
    split_ifs <;> simp [totalFanIn_bitWire, totalFanIn_constGate, totalFanIn_notGate]).trans_eq
    (by simp)

private theorem size_modConstFeed2_le (B M : ℕ) :
    (modConstFeed2 B M).size ≤ 4 * modConstWorkBits B M := by
  unfold modConstFeed2
  rw [Circuit.size_pi]
  exact (sum_le_sum (g := fun _ => 1) fun _ _ => by
    dsimp only
    split_ifs <;> simp [size_bitWire, size_constGate, size_notGate]).trans_eq (by simp)

private theorem totalFanIn_modConstFeed2_le (B M : ℕ) :
    (modConstFeed2 B M).totalFanIn ≤ 4 * modConstWorkBits B M := by
  unfold modConstFeed2
  rw [totalFanIn_pi]
  exact (sum_le_sum (g := fun _ => 1) fun _ _ => by
    dsimp only
    split_ifs <;> simp [totalFanIn_bitWire, totalFanIn_constGate, totalFanIn_notGate]).trans_eq
    (by simp)

private theorem size_modConstStep4_le (B M : ℕ) :
    (modConstStep4 B M).size ≤ 4 * Nat.size M := by
  unfold modConstStep4
  rw [Circuit.size_pi]
  exact (sum_le_sum (g := fun _ => 4) fun _ _ => by
    dsimp only; rw [size_muxGate, size_bitWire, size_bitWire, size_bitWire]).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])

private theorem totalFanIn_modConstStep4_le (B M : ℕ) :
    (modConstStep4 B M).totalFanIn ≤ 7 * Nat.size M := by
  unfold modConstStep4
  rw [totalFanIn_pi]
  exact (sum_le_sum (g := fun _ => 7) fun _ _ => by
    dsimp only
    rw [totalFanIn_muxGate, totalFanIn_bitWire, totalFanIn_bitWire, totalFanIn_bitWire]).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])

theorem size_and_totalFanIn_modConstCircuit_le (B M : ℕ) :
    (modConstCircuit B M).size ≤ modConstWireBound B (Nat.size M) ∧
    (modConstCircuit B M).totalFanIn ≤ modConstWireBound B (Nat.size M) := by
  set U := B + Nat.size M + 2
  have hU1 : 1 ≤ U := by dsimp only [U]; omega
  have hW : modConstWorkBits B M ≤ U := by
    dsimp only [modConstWorkBits, U]
    have := max_le (show B ≤ B + Nat.size M by omega) (show Nat.size M ≤ B + Nat.size M by omega)
    omega
  have hB1 : B + 1 ≤ U := by dsimp only [U]; omega
  have hL : Nat.size M ≤ U := by dsimp only [U]; omega
  have hpow {a b : ℕ} (h : a ≤ b) : U ^ a ≤ U ^ b := Nat.pow_le_pow_right hU1 h
  have hcm (C outW : ℕ) (ho : outW ≤ 2 * U) :
      (constMulCircuit B C outW).size ≤ 2000 * U ^ 5 + 20 ∧
      (constMulCircuit B C outW).totalFanIn ≤ 2000 * U ^ 5 + 20 := by
    have h1 : outW + 2 * B + 2 ≤ 5 * U := by dsimp only [U]; omega
    have h2 : outW + 2 ≤ 3 * U := by dsimp only [U]; omega
    have hU2 : U ^ 2 ≤ U ^ 5 := hpow (by decide)
    have hU3 : U ^ 3 ≤ U ^ 5 := hpow (by decide)
    have hU4 : U ^ 4 ≤ U ^ 5 := hpow (by decide)
    have hB2 : (B + 1) ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left hB1 2
    have hB4 : (B + 1) ^ 4 ≤ U ^ 4 := Nat.pow_le_pow_left hB1 4
    have hc : 20 * (outW + 2) ^ 3 ≤ 540 * U ^ 5 :=
      ((Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left h2 3)).trans_eq (by ring)).trans
        (Nat.mul_le_mul_left 540 hU3)
    have hmulU (c k d a : ℕ) (ha : a ≤ k * U) (hd : d ≤ 4) :
        c * a * (B + 1) ^ d ≤ c * k * U ^ 5 :=
      calc c * a * (B + 1) ^ d
          ≤ c * (k * U) * U ^ d :=
            Nat.mul_le_mul (Nat.mul_le_mul_left c ha) (Nat.pow_le_pow_left hB1 d)
        _ = c * k * U ^ (d + 1) := by rw [pow_succ]; ring
        _ ≤ c * k * U ^ 5 := Nat.mul_le_mul_left (c * k) (hpow (by omega))
    constructor
    · refine (size_constMulCircuit_le B C outW).trans ?_
      have ha : B * outW ≤ 2 * U ^ 5 :=
        ((Nat.mul_le_mul (show B ≤ U by dsimp only [U]; omega) ho).trans_eq (by ring)).trans
          (Nat.mul_le_mul_left 2 hU2)
      have hb : 30 * (outW + 2 * B + 2) * (B + 1) ^ 2 ≤ 150 * U ^ 5 := hmulU 30 5 2 _ h1 (by decide)
      have hd : 30 * outW * (B + 1) ^ 1 ≤ 60 * U ^ 5 := hmulU 30 2 1 _ ho (by decide)
      rw [pow_one] at hd
      omega
    · refine (totalFanIn_constMulCircuit_le B C outW).trans ?_
      have hb : 60 * (outW + 2 * B + 2) * (B + 1) ^ 4 ≤ 300 * U ^ 5 := hmulU 60 5 4 _ h1 (by decide)
      have hd : 100 * outW * (B + 1) ^ 2 ≤ 200 * U ^ 5 := hmulU 100 2 2 _ ho (by decide)
      have he : 20 * (outW + 2) * (B + 1) ^ 1 ≤ 60 * U ^ 5 := hmulU 20 3 1 _ h2 (by decide)
      rw [pow_one] at he
      omega
  have ⟨hs1, hw1⟩ := hcm ((2 ^ B + M - 1) / M) (2 * B) (by dsimp only [U]; omega)
  have ⟨hs2, hw2⟩ := hcm M (modConstWorkBits B M) (by omega)
  have hU15 : U ≤ U ^ 5 := (pow_one U).symm.trans_le (hpow (by decide))
  have hU35 : U ^ 3 ≤ U ^ 5 := hpow (by decide)
  have hU32 : 32 ≤ U ^ 5 := by
    have h2 : 2 ≤ U := by dsimp only [U]; omega
    calc 32 = 2 ^ 5 := by decide
      _ ≤ U ^ 5 := Nat.pow_le_pow_left h2 5
  have hf1_s : (modConstFeed1 B M).size ≤ 3 * U :=
    (size_modConstFeed1_le B M).trans (by omega)
  have hf1_w : (modConstFeed1 B M).totalFanIn ≤ 3 * U :=
    (totalFanIn_modConstFeed1_le B M).trans (by omega)
  have hf2_s : (modConstFeed2 B M).size ≤ 4 * U :=
    (size_modConstFeed2_le B M).trans (by omega)
  have hf2_w : (modConstFeed2 B M).totalFanIn ≤ 4 * U :=
    (totalFanIn_modConstFeed2_le B M).trans (by omega)
  have hs4 : (modConstStep4 B M).size ≤ 4 * U :=
    (size_modConstStep4_le B M).trans (by omega)
  have hw4 : (modConstStep4 B M).totalFanIn ≤ 7 * U :=
    (totalFanIn_modConstStep4_le B M).trans (by omega)
  have hW2 : modConstWorkBits B M + 2 ≤ 2 * U := by omega
  have hW2_cube : 20 * (modConstWorkBits B M + 2) ^ 3 ≤ 160 * U ^ 3 := by
    calc _ ≤ 20 * (2 * U) ^ 3 := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hW2 3)
      _ = 160 * U ^ 3 := by ring
  have ha3_s : (iteratedAddCircuit 3 (modConstWorkBits B M) (modConstWorkBits B M + 1)).size ≤
      50000 * U ^ 5 + 200 := (size_iteratedAddCircuit_le 3 _ _).trans (by omega)
  have ha3_w : (iteratedAddCircuit 3 (modConstWorkBits B M) (modConstWorkBits B M + 1)).totalFanIn ≤
      50000 * U ^ 5 + 200 := (totalFanIn_iteratedAddCircuit_le 3 _ _).trans (by omega)
  have ha4_s : (iteratedAddCircuit 4 (modConstWorkBits B M) (modConstWorkBits B M + 1)).size ≤
      80000 * U ^ 5 + 200 := (size_iteratedAddCircuit_le 4 _ _).trans (by omega)
  have ha4_w : (iteratedAddCircuit 4 (modConstWorkBits B M) (modConstWorkBits B M + 1)).totalFanIn ≤
      80000 * U ^ 5 + 200 := (totalFanIn_iteratedAddCircuit_le 4 _ _).trans (by omega)
  constructor
  · simp only [modConstCircuit, modConstStep1, modConstStep2, modConstStep3, circuit_simps,
      modConstWireBound]
    dsimp only [U] at hs1 hs2 hf1_s hf2_s ha3_s ha4_s hs4 hU15 ⊢
    omega
  · rw [modConstCircuit, totalFanIn_comp, totalFanIn_comp, totalFanIn_comp,
      modConstStep1, totalFanIn_append, totalFanIn_id, zero_add, totalFanIn_comp, totalFanIn_wiring,
      add_zero, modConstStep2, totalFanIn_append, totalFanIn_wiring, zero_add, totalFanIn_comp,
      totalFanIn_wiring, zero_add, modConstStep3, totalFanIn_append, totalFanIn_comp,
      totalFanIn_comp]
    dsimp only [modConstWireBound, U] at hw1 hw2 hf1_w hf2_w ha3_w ha4_w hw4 hU15 ⊢
    omega

/-- **Fixed-modulus Barrett reduction in fixed-depth `TC⁰`** [BeameCookHoover1986; ReifTate1992]:
for any `M ≥ 1` and bit-width `B`, computing `P % M` (in `Nat.size M` bits) from a `B`-bit input
`P` has a threshold circuit of fixed depth `≤ 48` and gate/wire count at most
`modConstWireBound B (Nat.size M) = poly(B, Nat.size M)`. -/
theorem exists_modConst_circuit {B M : ℕ} (hM : 1 ≤ M) :
    ∃ C : Circuit signature B (Nat.size M),
      (∀ x j, C.eval interpretation x j = ((BitString.equivFin B x : ℕ) % M).testBit j.val) ∧
      C.depth ≤ 48 ∧
      C.size ≤ modConstWireBound B (Nat.size M) ∧
      C.totalFanIn ≤ modConstWireBound B (Nat.size M) :=
  ⟨modConstCircuit B M, eval_modConstCircuit hM, depth_modConstCircuit_le B M,
    (size_and_totalFanIn_modConstCircuit_le B M).1,
    (size_and_totalFanIn_modConstCircuit_le B M).2⟩

/-! ### 4. Fixed-modulus subset products in fixed depth `≤ 97` -/

/-- Exact fixed-modulus subset product `(α₀ * ∏ i, if x i then α i else 1) % M`. -/
@[expose] def modSubsetProdVal (M : ℕ) {n : ℕ} (α₀ : ℕ) (α : Fin n → ℕ)
    (x : BitString n) : ℕ :=
  (α₀ * ∏ i : Fin n, if x i then α i else 1) % M

/-- Input preparation layer for `modSubsetProdCircuit`: maps `x : BitString n` to `n + 1` words of
width `Nat.size M` representing `α₀ % M` and `if x i then α i % M else 1 % M` in depth `≤ 1`. -/
private def subsetProdInputs (n M : ℕ) (α₀ : ℕ) (α : Fin n → ℕ) :
    Circuit signature n ((n + 1) * Nat.size M) :=
  Circuit.pi fun idx : Fin ((n + 1) * Nat.size M) =>
    let p := finProdFinEquiv.symm idx
    if h0 : p.1.val = 0 then
      constGate n ((α₀ % M).testBit p.2.val)
    else
      let i : Fin n := ⟨p.1.val - 1, by omega⟩
      let aBit := (α i % M).testBit p.2.val
      let oneBit := (1 % M).testBit p.2.val
      if aBit = oneBit then constGate n aBit
      else if aBit then bitWire i
      else notGate (bitWire i)

/-- **Fixed-depth `TC⁰` circuit for fixed-modulus subset products** [NaorReingold2004]: computes
`(α₀ * ∏_{i, x i} α_i) % M` (in `Nat.size M` bits) in fixed depth `≤ 97` and polynomial gate and
wire counts. -/
noncomputable def modSubsetProdCircuit (n M : ℕ) (α₀ : ℕ) (α : Fin n → ℕ) :
    Circuit signature n (Nat.size M) :=
  let ℓ := Nat.size M
  (modConstCircuit ((n + 1) * ℓ) M).comp
    ((iteratedMulCircuit (n + 1) ℓ ((n + 1) * ℓ)).comp (subsetProdInputs n M α₀ α))

/-- Coarse polynomial bound `poly(n, ℓ)` covering both gate count and wire count of
`modSubsetProdCircuit n M α₀ α` (`ℓ = Nat.size M`). -/
@[expose] def modSubsetProdWireBound (n ℓ : ℕ) : ℕ :=
  (n + 1) * ℓ + iteratedMulWireBound (n + 1) ℓ ((n + 1) * ℓ) +
    modConstWireBound ((n + 1) * ℓ) ℓ

theorem eval_modSubsetProdCircuit {n M : ℕ} (hM : 1 ≤ M) (α₀ : ℕ) (α : Fin n → ℕ)
    (x : BitString n) (j : Fin (Nat.size M)) :
    (modSubsetProdCircuit n M α₀ α).eval interpretation x j =
      (modSubsetProdVal M α₀ α x).testBit j.val := by
  set y1 := (subsetProdInputs n M α₀ α).eval interpretation x
  have hMlt : M < 2 ^ Nat.size M := Nat.lt_size_self M
  have hblk0 : (BitString.equivFin (Nat.size M) (BitString.block y1 0) : ℕ) = α₀ % M := by
    have hlt : α₀ % M < 2 ^ Nat.size M := (Nat.mod_lt α₀ hM).trans hMlt
    have heq : BitString.block y1 0 = (BitString.equivFin (Nat.size M)).symm ⟨α₀ % M, hlt⟩ := by
      funext k
      simp only [BitString.block_apply, y1, subsetProdInputs, Circuit.eval_pi,
        Equiv.symm_apply_apply, Fin.val_zero, ↓reduceDIte, eval_constGate,
        BitString.equivFin_symm_apply]
    rw [heq, Equiv.apply_symm_apply]
  have hblks (i : Fin n) :
      (BitString.equivFin (Nat.size M) (BitString.block y1 i.succ) : ℕ) =
        if x i then α i % M else 1 % M := by
    have hlt : (if x i then α i % M else 1 % M) < 2 ^ Nat.size M := by
      split_ifs <;> exact (Nat.mod_lt _ hM).trans hMlt
    have heq : BitString.block y1 i.succ =
        (BitString.equivFin (Nat.size M)).symm ⟨if x i then α i % M else 1 % M, hlt⟩ := by
      funext k
      simp only [BitString.block_apply, y1, subsetProdInputs, Circuit.eval_pi,
        Equiv.symm_apply_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, BitString.equivFin_symm_apply]
      cases ha : (α i % M).testBit k.val <;> cases ho : (1 % M).testBit k.val <;>
        cases hxi : x i <;>
        simp [eval_constGate, eval_bitWire, eval_notGate, ha, ho, hxi]
    rw [heq, Equiv.apply_symm_apply]
  have hprod : iteratedMulVal (n + 1) (Nat.size M) y1 =
      (α₀ % M) * ∏ i : Fin n, if x i then α i % M else 1 % M := by
    unfold iteratedMulVal
    rw [Fin.prod_univ_succ, hblk0]
    congr 1
    exact prod_congr rfl fun i _ => hblks i
  have hprod_lt : iteratedMulVal (n + 1) (Nat.size M) y1 < 2 ^ ((n + 1) * Nat.size M) := by
    have h1 : iteratedMulVal (n + 1) (Nat.size M) y1 <
        ∏ _a : Fin (n + 1), 2 ^ Nat.size M := by
      have hne : (univ : Finset (Fin (n + 1))).Nonempty := ⟨0, mem_univ 0⟩
      -- Every factor is strictly less than `2 ^ Nat.size M`
      have hstep : ∀ a : Fin (n + 1),
          (BitString.equivFin (Nat.size M) (BitString.block y1 a) : ℕ) < 2 ^ Nat.size M :=
        fun a => (BitString.equivFin (Nat.size M) (BitString.block y1 a)).isLt
      have hprod_lt_aux : ∀ {k : ℕ} (f : Fin (k + 1) → ℕ) (B : ℕ), (∀ a, f a < B) →
          ∏ a : Fin (k + 1), f a < B ^ (k + 1) := by
        intro k f B hf
        induction k with
        | zero => simp [hf 0]
        | succ k ih =>
          rw [Fin.prod_univ_succ, pow_succ']
          have h1 := ih (fun a => f a.succ) (fun a => hf a.succ)
          have h2 := hf 0
          have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) h2
          rcases Nat.eq_zero_or_pos (∏ a : Fin (k + 1), f a.succ) with hz | hpos
          · rw [hz, mul_zero]; exact mul_pos hBpos (pow_pos hBpos (k + 1))
          · exact Nat.mul_lt_mul'' h2 h1
      unfold iteratedMulVal
      simpa only [prod_const, card_univ, Fintype.card_fin] using hprod_lt_aux _ _ hstep
    simpa only [prod_const, card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm] using h1
  have hprod_mod : iteratedMulVal (n + 1) (Nat.size M) y1 % M = modSubsetProdVal M α₀ α x := by
    rw [hprod, modSubsetProdVal, Nat.mul_mod, Nat.mul_mod α₀, Nat.mod_mod]
    congr 2
    rw [Finset.prod_nat_mod, Finset.prod_nat_mod (f := fun i : Fin n => if x i then α i else 1)]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    cases x i <;> simp
  dsimp only [modSubsetProdCircuit]
  rw [Circuit.eval_comp, Circuit.eval_comp, eval_modConstCircuit hM]
  set y2 := (iteratedMulCircuit (n + 1) (Nat.size M) ((n + 1) * Nat.size M)).eval interpretation y1
  have hy2_val : (BitString.equivFin ((n + 1) * Nat.size M) y2 : ℕ) =
      iteratedMulVal (n + 1) (Nat.size M) y1 := by
    have heq : y2 = (BitString.equivFin ((n + 1) * Nat.size M)).symm ⟨_, hprod_lt⟩ := by
      funext k
      rw [BitString.equivFin_symm_apply]
      exact eval_iteratedMulCircuit (n + 1) (Nat.size M) ((n + 1) * Nat.size M) y1 k
    rw [heq, Equiv.apply_symm_apply]
  rw [hy2_val, hprod_mod]

theorem depth_modSubsetProdCircuit_le (n M : ℕ) (α₀ : ℕ) (α : Fin n → ℕ) :
    (modSubsetProdCircuit n M α₀ α).depth ≤ 97 := by
  have hd1 : (subsetProdInputs n M α₀ α).depth ≤ 1 :=
    Circuit.depth_pi_le _ fun _ => by
      dsimp only
      split_ifs
      · rw [depth_constGate]
      · rw [depth_constGate]
      · rw [depth_bitWire]; omega
      · exact (depth_notGate_le _).trans (by rw [depth_bitWire])
  have hd2 := depth_iteratedMulCircuit_le (n + 1) (Nat.size M) ((n + 1) * Nat.size M)
  have hd3 := depth_modConstCircuit_le ((n + 1) * Nat.size M) M
  unfold modSubsetProdCircuit
  calc ((modConstCircuit ((n + 1) * Nat.size M) M).comp
        ((iteratedMulCircuit (n + 1) (Nat.size M) ((n + 1) * Nat.size M)).comp
          (subsetProdInputs n M α₀ α))).depth
      ≤ (modConstCircuit ((n + 1) * Nat.size M) M).depth +
        ((iteratedMulCircuit (n + 1) (Nat.size M) ((n + 1) * Nat.size M)).comp
          (subsetProdInputs n M α₀ α)).depth := Circuit.depth_comp_le _ _
    _ ≤ 48 + (48 + 1) :=
        Nat.add_le_add hd3 ((Circuit.depth_comp_le _ _).trans (Nat.add_le_add hd2 hd1))
    _ = 97 := by decide

theorem size_and_totalFanIn_modSubsetProdCircuit_le (n M : ℕ) (α₀ : ℕ) (α : Fin n → ℕ) :
    (modSubsetProdCircuit n M α₀ α).size ≤ modSubsetProdWireBound n (Nat.size M) ∧
    (modSubsetProdCircuit n M α₀ α).totalFanIn ≤ modSubsetProdWireBound n (Nat.size M) := by
  have hs1 : (subsetProdInputs n M α₀ α).size ≤ (n + 1) * Nat.size M := by
    simp only [subsetProdInputs, circuit_simps]
    exact (sum_le_sum (g := fun _ => 1) fun _ _ => by
      split_ifs <;> simp [size_constGate, size_bitWire, size_notGate]).trans_eq (by simp)
  have hw1 : (subsetProdInputs n M α₀ α).totalFanIn ≤ (n + 1) * Nat.size M := by
    rw [subsetProdInputs, totalFanIn_pi]
    exact (sum_le_sum (g := fun _ => 1) fun _ _ => by
      dsimp only
      split_ifs <;> simp [totalFanIn_constGate, totalFanIn_bitWire, totalFanIn_notGate]).trans_eq
      (by simp)
  have ⟨hs2, hw2⟩ := size_and_totalFanIn_iteratedMulCircuit_le (n + 1) (Nat.size M)
    ((n + 1) * Nat.size M)
  have ⟨hs3, hw3⟩ := size_and_totalFanIn_modConstCircuit_le ((n + 1) * Nat.size M) M
  constructor
  · simp only [modSubsetProdCircuit, circuit_simps, modSubsetProdWireBound]; omega
  · rw [modSubsetProdCircuit, totalFanIn_comp, totalFanIn_comp, modSubsetProdWireBound]; omega

/-- **Fixed-modulus subset products in fixed-depth `TC⁰`** [NaorReingold2004]:
`x ↦ (α₀ * ∏_{i, x i} α_i) % M` has a threshold circuit of fixed depth `≤ 97` (independent of
`n`, `M`, `α₀`, `α`) and gate and wire counts bounded by
`modSubsetProdWireBound n (Nat.size M) = poly(n, Nat.size M)`. -/
theorem exists_modSubsetProd_circuit {n M : ℕ} (hM : 1 ≤ M) (α₀ : ℕ) (α : Fin n → ℕ) :
    ∃ C : Circuit signature n (Nat.size M),
      (∀ x j, C.eval interpretation x j = (modSubsetProdVal M α₀ α x).testBit j.val) ∧
      C.depth ≤ 97 ∧
      C.size ≤ modSubsetProdWireBound n (Nat.size M) ∧
      C.totalFanIn ≤ modSubsetProdWireBound n (Nat.size M) :=
  ⟨modSubsetProdCircuit n M α₀ α, eval_modSubsetProdCircuit hM α₀ α,
    depth_modSubsetProdCircuit_le n M α₀ α,
    (size_and_totalFanIn_modSubsetProdCircuit_le n M α₀ α).1,
    (size_and_totalFanIn_modSubsetProdCircuit_le n M α₀ α).2⟩

end Cslib.Circuits.Boolean.Threshold

/-! ### 5. Iterated integer multiplication language in `TC0Wires` and `TC0` -/

namespace Cslib.Circuits.Boolean

open Finset BitString Threshold

/-- Layout bound ensuring `k` `k`-bit operands plus a `Nat.size (k²)`-bit index fit in `N` bits. -/
theorem mulLang_layout_le (N : ℕ) :
    Nat.sqrt (N / 2) * Nat.sqrt (N / 2) + Nat.size (Nat.sqrt (N / 2) * Nat.sqrt (N / 2)) ≤ N := by
  have h1 : Nat.sqrt (N / 2) * Nat.sqrt (N / 2) ≤ N / 2 := Nat.sqrt_le (N / 2)
  have h2 : Nat.size (Nat.sqrt (N / 2) * Nat.sqrt (N / 2)) ≤
      Nat.sqrt (N / 2) * Nat.sqrt (N / 2) := Nat.size_le.2 Nat.lt_two_pow_self
  omega

/-- **Iterated integer multiplication decision language** [BeameCookHoover1986; ReifTate1992]:
on an input word of length `N`, let `k = ⌊√(N / 2)⌋`; read `k` unsigned `k`-bit integers from the
first `k²` bits and a bit index `i` from the next `Nat.size (k²)` bits, and accept iff `i < k²`
and bit `i` of their product is `true`. -/
@[expose] def iteratedMulLanguage : Language Bool :=
  Language.ofSlices fun N x =>
    let k := Nat.sqrt (N / 2)
    let idxW := Nat.size (k * k)
    have hlay : k * k + idxW ≤ N := mulLang_layout_le N
    let words : BitString (k * k) := fun p => x ⟨p.val, by omega⟩
    let idxBits : BitString idxW := fun r => x ⟨k * k + r.val, by omega⟩
    let idxVal : ℕ := (BitString.equivFin idxW idxBits : ℕ)
    decide (idxVal < k * k) && (iteratedMulVal k k words).testBit idxVal

/-- Depth-4 threshold multiplexer selecting bit `idx` out of `M` data bits (outputting `false`
when `idx ≥ M`), where `idx` is given in `idxW` little-endian bits with `M ≤ 2 ^ idxW`. -/
private def bitSelectCircuit (M idxW : ℕ) : Circuit Threshold.signature (M + idxW) 1 :=
  Threshold.orGate fun t : Fin M =>
    Threshold.and2Gate (Threshold.bitWire (Fin.castAdd idxW t))
      (Threshold.andGate fun r : Fin idxW =>
        Threshold.litBit (Fin.natAdd M r) (t.val.testBit r.val))

private theorem eval_bitSelectCircuit {M idxW : ℕ} (hM : M ≤ 2 ^ idxW)
    (y : BitString (M + idxW)) (o : Fin 1) :
    let idxVal := (BitString.equivFin idxW (fun r => y (Fin.natAdd M r)) : ℕ)
    (bitSelectCircuit M idxW).eval Threshold.interpretation y o =
      if h : idxVal < M then y (Fin.castAdd idxW ⟨idxVal, h⟩) else false := by
  set idxBits : BitString idxW := fun r => y (Fin.natAdd M r)
  set idxVal : ℕ := (BitString.equivFin idxW idxBits : ℕ)
  have hidx_lt : idxVal < 2 ^ idxW := (BitString.equivFin idxW idxBits).isLt
  have hidx_eq : ∀ t : Fin M,
      (∀ r : Fin idxW,
        (Threshold.litBit (Fin.natAdd M r) (t.val.testBit r.val)).eval
          Threshold.interpretation y 0 = true) →
      t.val = idxVal := fun t hall => Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < idxW
    · have hri := hall ⟨i, hi⟩
      rw [Threshold.eval_litBit, decide_eq_true_eq] at hri
      have htb : idxVal.testBit i = idxBits ⟨i, hi⟩ := BitString.testBit_equivFin idxBits ⟨i, hi⟩
      rw [htb]
      exact hri.symm
    · rw [Nat.testBit_lt_two_pow ((t.isLt.trans_le hM).trans_le
          (Nat.pow_le_pow_right two_pos (by omega))),
        Nat.testBit_lt_two_pow (hidx_lt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
  rw [bitSelectCircuit, Threshold.eval_orGate, Bool.eq_iff_iff, decide_eq_true_iff]
  split_ifs with hlt
  · constructor
    · rintro ⟨t, ht⟩
      rw [Threshold.eval_and2Gate, Threshold.eval_bitWire, Threshold.eval_andGate,
        Bool.and_eq_true, decide_eq_true_eq] at ht
      have heq : t = ⟨idxVal, hlt⟩ := Fin.ext (hidx_eq t ht.2)
      exact heq ▸ ht.1
    · intro hbit
      refine ⟨⟨idxVal, hlt⟩, ?_⟩
      rw [Threshold.eval_and2Gate, Threshold.eval_bitWire, Threshold.eval_andGate,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hbit, fun r => ?_⟩
      rw [Threshold.eval_litBit, decide_eq_true_eq]
      exact (BitString.testBit_equivFin idxBits r).symm
  · constructor
    · rintro ⟨t, ht⟩
      rw [Threshold.eval_and2Gate, Threshold.eval_bitWire, Threshold.eval_andGate,
        Bool.and_eq_true, decide_eq_true_eq] at ht
      exact absurd (hidx_eq t ht.2 ▸ t.isLt) hlt
    · exact False.elim

private theorem bitSelectCircuit_bounds (M idxW : ℕ) :
    (bitSelectCircuit M idxW).depth ≤ 4 ∧
    (bitSelectCircuit M idxW).size ≤ M * (idxW + 2) + 1 ∧
    (bitSelectCircuit M idxW).totalFanIn ≤ M * (2 * idxW + 3) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Threshold.depth_orGate_le _ fun t => ?_
    have h1 := Threshold.depth_and2Gate_le
      (Threshold.bitWire (n := M + idxW) (Fin.castAdd idxW t))
      (Threshold.andGate fun r : Fin idxW =>
        Threshold.litBit (w := M + idxW) (Fin.natAdd M r) (t.val.testBit r.val))
    have h2 : (Threshold.andGate fun r : Fin idxW =>
        Threshold.litBit (w := M + idxW) (Fin.natAdd M r) (t.val.testBit r.val)).depth ≤ 2 :=
      Threshold.depth_andGate_le _ fun r => Threshold.depth_litBit_le _ _
    rw [Threshold.depth_bitWire] at h1
    omega
  · rw [bitSelectCircuit, Threshold.size_orGate]
    exact Nat.add_le_add_right (Threshold.sum_fin_le fun t => by
      rw [Threshold.size_and2Gate, Threshold.size_bitWire, zero_add, Threshold.size_andGate]
      have := (Threshold.sum_fin_le (c := 1) fun r : Fin idxW =>
        Threshold.size_litBit_le (Fin.natAdd M r) (t.val.testBit r.val)).trans_eq (mul_one _)
      omega) 1
  · rw [bitSelectCircuit, Threshold.totalFanIn_orGate]
    have hsum : ∑ t : Fin M, (Threshold.and2Gate
        (Threshold.bitWire (n := M + idxW) (Fin.castAdd idxW t))
        (Threshold.andGate fun r : Fin idxW =>
          Threshold.litBit (w := M + idxW) (Fin.natAdd M r) (t.val.testBit r.val))).totalFanIn ≤
        M * (2 * idxW + 2) := Threshold.sum_fin_le fun t => by
      rw [Threshold.totalFanIn_and2Gate, Threshold.totalFanIn_bitWire, zero_add,
        Threshold.totalFanIn_andGate]
      have := (Threshold.sum_fin_le (c := 1) fun r : Fin idxW =>
        Threshold.totalFanIn_litBit_le (Fin.natAdd M r) (t.val.testBit r.val)).trans_eq (mul_one _)
      omega
    nlinarith

/-- **Iterated integer multiplication lies in `TC0Wires`** [BeameCookHoover1986; ReifTate1992]. -/
theorem iteratedMulLanguage_mem_TC0Wires : iteratedMulLanguage ∈ TC0Wires := by
  rw [TC0Wires_eq_constDepthWires_threshold]
  refine ⟨52, fun N =>
      iteratedMulWireBound N N (N * N) + (N * N) * (4 * N + 10) + 10,
    by change PolynomiallyBounded fun N : ℕ =>
        (200000 * (N + 1) ^ 4 * (N + 1) ^ 4 * ((N * N + 1) + 1) ^ 10 + N * N + 20000) +
          (N * N) * (4 * N + 10) + 10
       fun_prop, fun N => ?_⟩
  set k := Nat.sqrt (N / 2)
  set idxW := Nat.size (k * k)
  have hlay : k * k + idxW ≤ N := mulLang_layout_le N
  have hkN : k ≤ N := (Nat.sqrt_le_self (N / 2)).trans (Nat.div_le_self N 2)
  have hkk : k * k ≤ N * N := Nat.mul_le_mul hkN hkN
  have hidxN : idxW ≤ N := by omega
  let prodPart : Circuit Threshold.signature N (k * k + idxW) :=
    ((iteratedMulCircuit k k (k * k)).comp
      (Circuit.wiring Threshold.signature fun p : Fin (k * k) => ⟨p.val, by omega⟩)).append
    (Circuit.wiring Threshold.signature fun r : Fin idxW => ⟨k * k + r.val, by omega⟩)
  let C : Circuit Threshold.signature N 1 := (bitSelectCircuit (k * k) idxW).comp prodPart
  have hmono : iteratedMulWireBound k k (k * k) ≤ iteratedMulWireBound N N (N * N) := by
    dsimp only [iteratedMulWireBound]
    have h1 : (k + 1) ^ 4 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (k * k + 1 + 1) ^ 10 ≤ (N * N + 1 + 1) ^ 10 := Nat.pow_le_pow_left (by omega) 10
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 200000 h1) h1) h2
    omega
  have ⟨hds, hss, hws⟩ := bitSelectCircuit_bounds (k * k) idxW
  have ⟨hsm, hwm⟩ := size_and_totalFanIn_iteratedMulCircuit_le k k (k * k)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro x
    funext o
    rw [Subsingleton.elim o 0, single_apply, iteratedMulLanguage, Language.slice_ofSlices]
    dsimp only [C]
    rw [Circuit.eval_comp, eval_bitSelectCircuit (Nat.lt_size_self (k * k)).le]
    have hyL (t : Fin (k * k)) :
        prodPart.eval Threshold.interpretation x (Fin.castAdd idxW t) =
          (iteratedMulVal k k fun p => x ⟨p.val, by omega⟩).testBit t.val := by
      dsimp only [prodPart]
      rw [Circuit.eval_append, Fin.append_left, Circuit.eval_comp, eval_iteratedMulCircuit]
      rfl
    have hyR : (fun r : Fin idxW =>
          prodPart.eval Threshold.interpretation x (Fin.natAdd (k * k) r)) =
        (fun r : Fin idxW => x ⟨k * k + r.val, by omega⟩) :=
      funext fun r => by dsimp only [prodPart]; rw [Circuit.eval_append, Fin.append_right]; rfl
    rw [hyR]
    split_ifs with hlt
    · rw [hyL, decide_eq_true hlt, Bool.true_and]
    · rw [decide_eq_false hlt, Bool.false_and]
  · have hdp : prodPart.depth ≤ 48 :=
      (Circuit.depth_append_le _ _).trans (max_le
        ((Circuit.depth_comp_le _ _).trans
          (by rw [Circuit.depth_wiring, add_zero]; exact depth_iteratedMulCircuit_le k k (k * k)))
        (by rw [Circuit.depth_wiring]; omega))
    have := Circuit.depth_comp_le (bitSelectCircuit (k * k) idxW) prodPart
    dsimp only [C]; omega
  · have hsp : prodPart.size ≤ iteratedMulWireBound N N (N * N) := by
      simp only [prodPart, circuit_simps, add_zero, zero_add]; exact hsm.trans hmono
    have hsel_bd : (k * k) * (idxW + 2) + 1 ≤ (N * N) * (4 * N + 10) + 10 :=
      Nat.add_le_add (Nat.mul_le_mul hkk (by omega)) (by decide)
    simp only [C, circuit_simps]; omega
  · have hwp : prodPart.totalFanIn ≤ iteratedMulWireBound N N (N * N) := by
      dsimp only [prodPart]
      rw [Threshold.totalFanIn_append, Threshold.totalFanIn_comp, Threshold.totalFanIn_wiring,
        Threshold.totalFanIn_wiring, zero_add, add_zero]
      exact hwm.trans hmono
    have hsel_bd : (k * k) * (2 * idxW + 3) ≤ (N * N) * (4 * N + 10) + 10 :=
      (Nat.mul_le_mul hkk (by omega)).trans (Nat.le_add_right _ _)
    dsimp only [C]; rw [Threshold.totalFanIn_comp]; omega

/-- **Iterated integer multiplication lies in `TC0`** [BeameCookHoover1986; ReifTate1992]. -/
theorem iteratedMulLanguage_mem_TC0 : iteratedMulLanguage ∈ TC0 :=
  TC0Wires_subset_TC0 iteratedMulLanguage_mem_TC0Wires

end Cslib.Circuits.Boolean
