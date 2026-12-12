/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.QAC0Depth2Parity.Basic
import CslibFrontier.Computability.Circuit.Quantum.QAC0Depth2Parity.BlockUnification
import CslibFrontier.Computability.Circuit.Quantum.QAC0Depth2Parity.VariationalBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Depth-2 `QAC⁰` impossibility for `Parity_n` and `Fanout_n`

This module formalizes the exact depth-2 `QAC⁰` lower bound of Padé–Fenner–Grier–Thierauf (2020)
directly on `Cslib.Quantum` unitaries and `Cslib.parity` (see [deWolf2019] for the standard
quantum circuit model and [Shi2003] for controlled-gate primitives):

1. **Multi-qubit `CZ` gates, disjoint `QAC` layers, and depth-2 `QAC⁰` circuits**
   (`CslibFrontier/Computability/Circuit/Quantum/QAC0Depth2Parity/Basic.lean`):
   `multiCZ k : Gate k` and `czOn S : unitaryGroup (Fin N → Bool) ℂ` implement unbounded-fanin
   controlled-`Z` gates (`place_multiCZ_eq_czOn`), `singleLayer W` applies arbitrary single-qubit
   unitaries across all wires as a `Cslib.Quantum.Circuit N`, and `Depth2QAC N` represents
   `W₃ · L₂ · W₂ · L₁ · W₁` with two disjoint-`CZ` layers and arbitrary finite clean ancillas `a`.
2. **Moore's `Parity_n ↔ Fanout_n` equivalence (`cleanlyComputesParity_iff_fanout`):**
   Conjugating the `n + 1` active qubits by `Gate.hadamard` converts unitary clean `Parity_n` into
   unitary clean `Fanout_n` at depth `2` with the same ancilla count `a`.
3. **Exact sharpness at `n = 2` (`exists_depth2QAC_clean_parity_two`):**
   A `0`-ancilla depth-2 `QAC⁰` circuit `H_t · CZ_{1,t} · CZ_{0,t} · H_t` cleanly implements
   `Parity_2` (3 active qubits).
4. **Impossibility for all `n ≥ 3` and arbitrary finite clean ancillas `a`
   (`no_depth2QAC_clean_fanout`, `no_depth2QAC_clean_parity`):**
   No depth-2 `QAC⁰` circuit with arbitrary finite clean ancillas cleanly implements `Parity_n` or
   `Fanout_n` for `n ≥ 3` (`n + 1 ≥ 4` active qubits). The proof uses the rank-2 factorization
   dichotomy for `czOn`, proves at most one target lies outside the control's `L₁`-block, rules out
   split `L₂`-blocks via reduced-state overlap, and rules out the unified `T ∪ {c} ⊆ S₁ ∩ D_c`
   case via an elementary `2 × 2` variational projector bound
   `1 - 2^(1-n) - 2·4^(-n) > 2·√(2^(-n)·(1 - 2^(-n)))` for all `n ≥ 3`.

Its scope is exact unitary clean depth-2 `QAC⁰` computation of `Parity_n` and `Fanout_n`, and it
does not formalize depth `d ≥ 3` Pauli-spectrum truncation or approximate `QAC⁰` circuits.

## Main definitions

* `Cslib.Quantum.multiCZ`, `Cslib.Quantum.czOn`: multi-qubit `CZ` gates.
* `Cslib.Quantum.QACLayer`, `Cslib.Quantum.Depth2QAC`: disjoint multi-qubit `CZ` layers and
  depth-2 `QAC⁰` circuits.
* `Cslib.Quantum.parityInput`, `Cslib.Quantum.CleanlyComputesParity`,
  `Cslib.Quantum.CleanlyComputesFanout`: clean unitary `Parity_n` and `Fanout_n` specifications.

## Main results

* `Cslib.Quantum.place_multiCZ_eq_czOn`: placing `multiCZ k` along an embedding `e` equals
  `czOn (Finset.univ.image e)`.
* `Cslib.Quantum.cleanlyComputesParity_iff_fanout`: Moore's exact equivalence at depth 2.
* `Cslib.Quantum.exists_depth2QAC_clean_parity_two`: `Parity_2` is cleanly computable in depth-2
  `QAC⁰` with `0` ancillas.
* `Cslib.Quantum.no_depth2QAC_clean_fanout`, `Cslib.Quantum.no_depth2QAC_clean_parity`:
  impossibility of clean depth-2 `QAC⁰` for `Fanout_n` and `Parity_n` for all `n ≥ 3` and all
  finite ancilla counts `a`.

## Implementation notes

The development is factored into four submodules under `QAC0Depth2Parity/`:
`Basic.lean` exports the public circuit model and specifications; `MiddleState.lean` provides the
shared middle-state factorization and control-wire decomposition; `BlockUnification.lean` proves
that every target wire must share the control wire's blocks in both `L₁` and `L₂` for `n ≥ 3`; and
`VariationalBound.lean` derives the `2 × 2` variational projector contradiction in that unified
case. Only `Basic.lean` is `public import`ed here so that internal proof machinery stays private.

## References

* [C. Moore, *Quantum Circuits: Fanout, Parity, and Counting*][Moore1999]
* [D. Padé, S. Fenner, D. Grier, T. Thierauf, *Depth-2 QAC circuits cannot simulate quantum
  parity*][PadeFennerGrierThierauf2020]
* [Y. Shi, *Both Toffoli and Controlled-NOT need little help to do universal quantum
  computation*][Shi2003]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Quantum

open Matrix Finset QAC0Depth2Parity

/-! ### 1. Moore's `Parity_n ↔ Fanout_n` equivalence at depth 2 -/

section MooreEquivalence

variable {n a : ℕ}

private noncomputable def activeHadamards (n a : ℕ) : Fin (n + 1 + a) → Gate 1 :=
  fun k => if k.val ≤ n then Gate.hadamard else 1

private lemma activeHadamards_mul_self (n a : ℕ) :
    singleLayer (activeHadamards n a) * singleLayer (activeHadamards n a) = 1 := by
  rw [singleLayer_mul]
  convert singleLayer_one with q
  unfold activeHadamards
  split_ifs
  · exact Gate.hadamard_mul_self
  · exact mul_one 1

private lemma prod_bool_xor_phase (x : Fin n → Bool) (b : Bool) :
    (∏ i : Fin n, if x i && b then (-1 : ℂ) else 1) =
      if Cslib.parity n x && b then (-1 : ℂ) else 1 := by
  cases b
  · simp
  · simp only [Bool.and_true]
    have haux : ∀ s : Finset (Fin n),
        (∏ i ∈ s, if x i = true then (-1 : ℂ) else 1) =
          if Cslib.parityOn s x = true then (-1 : ℂ) else 1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [Cslib.parityOn]
      | insert a s ha ih =>
        have hp : Cslib.parityOn (insert a s) x = (x a ^^ Cslib.parityOn s x) := by
          rw [Cslib.parityOn_eq_sum, Finset.sum_insert ha, ← Cslib.parityOn_eq_sum, Bool.add_eq_xor]
        rw [Finset.prod_insert ha, ih, hp]
        cases x a <;> cases Cslib.parityOn s x <;> simp
    exact haux Finset.univ

private lemma singleLayer_activeHadamards_ket (n a : ℕ) (y : Fin n → Bool) (b : Bool) :
    unitaryEquiv (singleLayer (activeHadamards n a)) (ket (parityInput n a y b)) =
      ∑ x : Fin n → Bool, ∑ c : Bool,
        ((∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) *
          (if c && b then (-1 : ℂ) else 1) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) • ket (parityInput n a x c) := by
  ext z
  rw [unitaryEquiv_ket_apply, singleLayer_apply_gate1Entry]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hanc : ∀ k : Fin (n + 1 + a), n < k.val → z k = false
  · -- Clean ancillas match `0^a`: collapse the RHS sum onto `(xz, cz)` and split the LHS product.
    let xz : Fin n → Bool := fun i => z (inWire i)
    let cz : Bool := z (ctrlWire n a)
    have hsum : (∑ x : Fin n → Bool, ∑ c : Bool,
        ((∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) *
          (if c && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) *
          (if z = parityInput n a x c then 1 else 0)) =
        (∏ i : Fin n, if xz i && y i then (-1 : ℂ) else 1) *
          (if cz && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) := by
      simp only [parityInput_eq_iff, eq_true hanc, true_and, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single xz]
      · rw [Finset.sum_eq_single cz]
        · simp [xz, cz]
        · intro c _ hcz
          simp [cz, Ne.symm hcz]
        · intro h
          exact absurd (mem_univ _) h
      · intro x _ hxz
        exact Finset.sum_eq_zero fun c _ => by simp [xz, Ne.symm hxz]
      · intro h
        exact absurd (mem_univ _) h
    rw [hsum, ← Finset.prod_mul_prod_compl (targetSet n a),
      ← Finset.mul_prod_erase (targetSet n a)ᶜ _
        (Finset.mem_compl.mpr (ctrlWire_notMem_targetSet n a))]
    -- Ancilla wires act as the identity and evaluate to `1`; target and control wires apply `H`.
    have hanc_prod : (∏ k ∈ (targetSet n a)ᶜ.erase (ctrlWire n a),
        gate1Entry (activeHadamards n a k) (z k) (parityInput n a y b k)) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hne := (Finset.mem_erase.mp hk).1
        have hnotlt : ¬ k.val < n := fun h =>
          Finset.mem_compl.mp (Finset.mem_of_mem_erase hk) (mem_targetSet_iff.mpr h)
        have hgt : n < k.val := by
          have : k.val ≠ n := fun h => hne (Fin.ext h)
          omega
        simp [activeHadamards, show ¬ k.val ≤ n by omega, gate1Entry_one, hanc k hgt,
          parityInput_anc n a y b hgt]
    rw [hanc_prod, mul_one, targetSet, Finset.prod_image (fun _ _ _ _ h => inWire_injective h)]
    have hin_term : ∀ i : Fin n,
        gate1Entry (activeHadamards n a (inWire i)) (z (inWire i))
          (parityInput n a y b (inWire i)) =
        (if xz i && y i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := fun i => by
      simp [activeHadamards, show (inWire (a := a) i).val ≤ n from Nat.le_of_lt i.isLt,
        gate1Entry_hadamard, xz]
    simp_rw [hin_term]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hctrl : gate1Entry (activeHadamards n a (ctrlWire n a))
        (z (ctrlWire n a)) (parityInput n a y b (ctrlWire n a)) =
        (if cz && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [parityInput_ctrlWire]
      simp [activeHadamards, show (ctrlWire n a).val ≤ n from le_rfl, gate1Entry_hadamard, cz]
    rw [hctrl, pow_succ]
    ring
  · -- Some ancilla wire is nonzero, so both sides vanish identically.
    push Not at hanc
    obtain ⟨k, hgt, hzk⟩ := hanc
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by
      rw [activeHadamards, ite_eq_right (by omega), gate1Entry_one,
        parityInput_anc n a y b hgt, ite_eq_right hzk])]
    symm
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun c _ => ?_
    have hne : z ≠ parityInput n a x c := fun heq =>
      hzk (by simpa [parityInput_anc n a x c hgt] using congrFun heq k)
    simp [hne]

private noncomputable def conjActiveHadamards (n a : ℕ) (C : Depth2QAC (n + 1 + a)) :
    Depth2QAC (n + 1 + a) where
  w1 q := C.w1 q * activeHadamards n a q
  l1 := C.l1
  w2 := C.w2
  l2 := C.l2
  w3 q := activeHadamards n a q * C.w3 q

private lemma conjActiveHadamards_eval (C : Depth2QAC (n + 1 + a))
    (out : (Fin n → Bool) → Bool → Fin (n + 1 + a) → Bool)
    (hC : ∀ x c, C.eval (ket (parityInput n a x c)) = ket (out x c))
    (y : Fin n → Bool) (b : Bool) :
    (conjActiveHadamards n a C).eval (ket (parityInput n a y b)) =
      unitaryEquiv (singleLayer (activeHadamards n a))
        (∑ x : Fin n → Bool, ∑ c : Bool,
          ((∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) *
            (if c && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) •
            ket (out x c)) := by
  have hu : (conjActiveHadamards n a C).unitary =
      singleLayer (activeHadamards n a) * C.unitary * singleLayer (activeHadamards n a) := by
    simp only [conjActiveHadamards, Depth2QAC.unitary, ← singleLayer_mul, mul_assoc]
  rw [Depth2QAC.eval, hu, unitaryEquiv_mul, unitaryEquiv_mul, singleLayer_activeHadamards_ket]
  congr 1
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => congrArg _ (hC x c)

private lemma hadamard_parity_phase_eq (x y : Fin n → Bool) (b c : Bool) :
    (∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) *
      (if (c ^^ Cslib.parity n x) && b then (-1 : ℂ) else 1) =
    (∏ i : Fin n, if x i && (y i ^^ b) then (-1 : ℂ) else 1) *
      (if c && b then (-1 : ℂ) else 1) := by
  have hxor : (if (c ^^ Cslib.parity n x) && b then (-1 : ℂ) else 1) =
      (if c && b then (-1 : ℂ) else 1) * (if Cslib.parity n x && b then (-1 : ℂ) else 1) := by
    cases c <;> cases Cslib.parity n x <;> cases b <;> norm_num
  rw [hxor, ← prod_bool_xor_phase x b, ← mul_assoc, mul_comm _ (if c && b then _ else _),
    mul_assoc, mul_comm (if c && b then _ else _)]
  congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by cases x i <;> cases y i <;> cases b <;> norm_num

private lemma cleanlyComputesFanout_of_parity {C : Depth2QAC (n + 1 + a)}
    (hC : CleanlyComputesParity n a C) :
    CleanlyComputesFanout n a (conjActiveHadamards n a C) := by
  intro y b
  rw [conjActiveHadamards_eval C _ hC y b]
  have hreindex :
      (∑ x : Fin n → Bool, ∑ c : Bool,
        ((∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) *
          (if c && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) •
          ket (parityInput n a x (c ^^ Cslib.parity n x))) =
      unitaryEquiv (singleLayer (activeHadamards n a))
        (ket (parityInput n a (fun i => y i ^^ b) b)) := by
    rw [singleLayer_activeHadamards_ket]
    refine Finset.sum_congr rfl fun x _ => ?_
    let e : Bool ≃ Bool := Equiv.mk (fun c => c ^^ Cslib.parity n x)
      (fun c => c ^^ Cslib.parity n x) (fun c => by cases c <;> cases Cslib.parity n x <;> rfl)
      (fun c => by cases c <;> cases Cslib.parity n x <;> rfl)
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    have he : (e.symm c ^^ Cslib.parity n x) = c := e.apply_symm_apply c
    rw [he]
    congr 1
    change (∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) *
      (if (c ^^ Cslib.parity n x) && b then (-1 : ℂ) else 1) * _ = _
    rw [hadamard_parity_phase_eq]
  rw [hreindex, ← unitaryEquiv_mul, activeHadamards_mul_self, unitaryEquiv_one]

private lemma cleanlyComputesParity_of_fanout {C : Depth2QAC (n + 1 + a)}
    (hC : CleanlyComputesFanout n a C) :
    CleanlyComputesParity n a (conjActiveHadamards n a C) := by
  intro x b
  rw [conjActiveHadamards_eval C _ hC x b]
  have hreindex :
      (∑ y : Fin n → Bool, ∑ c : Bool,
        ((∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1) *
          (if c && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1)) •
          ket (parityInput n a (fun i => y i ^^ c) c)) =
      unitaryEquiv (singleLayer (activeHadamards n a))
        (ket (parityInput n a x (b ^^ Cslib.parity n x))) := by
    rw [singleLayer_activeHadamards_ket, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      Equiv.mk (fun y i => y i ^^ c) (fun y i => y i ^^ c)
        (fun y => funext fun i => by
          dsimp only
          cases y i <;> cases c <;> rfl)
        (fun y => funext fun i => by
          dsimp only
          cases y i <;> cases c <;> rfl)
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    have he : (fun i => e.symm y i ^^ c) = y := e.apply_symm_apply y
    rw [he]
    congr 1
    have hcomm : (∏ i : Fin n, if (y i ^^ c) && x i then (-1 : ℂ) else 1) =
        (∏ i : Fin n, if x i && (y i ^^ c) then (-1 : ℂ) else 1) :=
      Finset.prod_congr rfl fun i _ => by rw [Bool.and_comm]
    have hcomm2 : (∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1) =
        (∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1) :=
      Finset.prod_congr rfl fun i _ => by rw [Bool.and_comm]
    have h1 : (∏ i : Fin n, if (y i ^^ c) && x i then (-1 : ℂ) else 1) *
          (if c && b then (-1 : ℂ) else 1) =
        (∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1) *
          (if c && (b ^^ Cslib.parity n x) then (-1 : ℂ) else 1) := by
      have h := hadamard_parity_phase_eq x y c b
      rw [← hcomm, ← hcomm2] at h
      have hbc : (if (b ^^ Cslib.parity n x) && c then (-1 : ℂ) else 1) =
          if c && (b ^^ Cslib.parity n x) then (-1 : ℂ) else 1 := by rw [Bool.and_comm]
      have hcb : (if b && c then (-1 : ℂ) else 1) = if c && b then (-1 : ℂ) else 1 := by
        rw [Bool.and_comm]
      rw [hbc, hcb] at h
      exact h.symm
    change (∏ i : Fin n, if (y i ^^ c) && x i then (-1 : ℂ) else 1) * _ * _ = _
    rw [h1]
  rw [hreindex, ← unitaryEquiv_mul, activeHadamards_mul_self, unitaryEquiv_one]

/-- **Moore's (1999) exact equivalence at depth 2:** cleanly computing unitary `Parity_n` in
depth-2 `QAC⁰` with `a` clean ancillas is equivalent to cleanly computing unitary `Fanout_n` in
depth-2 `QAC⁰` with `a` clean ancillas. -/
theorem cleanlyComputesParity_iff_fanout (n a : ℕ) :
    (∃ C : Depth2QAC (n + 1 + a), CleanlyComputesParity n a C) ↔
      (∃ C : Depth2QAC (n + 1 + a), CleanlyComputesFanout n a C) :=
  ⟨fun ⟨C, hC⟩ => ⟨conjActiveHadamards n a C, cleanlyComputesFanout_of_parity hC⟩,
   fun ⟨C, hC⟩ => ⟨conjActiveHadamards n a C, cleanlyComputesParity_of_fanout hC⟩⟩

end MooreEquivalence

/-! ### 2. Exact sharpness at `n = 2` -/

section SharpnessTwo

private def parityTwoS0 : Finset (Fin 3) := {0, 2}

private def parityTwoS1 : Finset (Fin 3) := {1, 2}

private noncomputable def parityTwoHt : Fin 3 → Gate 1 :=
  fun k => if k = 2 then Gate.hadamard else 1

private lemma singleLayer_parityTwoHt_apply (u v : Fin 3 → Bool) :
    (singleLayer parityTwoHt : Matrix _ _ ℂ) u v =
      if u 0 = v 0 ∧ u 1 = v 1 then
        (if u 2 && v 2 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [singleLayer_apply_gate1Entry, Fin.prod_univ_three]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [parityTwoHt, h02, h12, ↓reduceIte, gate1Entry_one, gate1Entry_hadamard]
  split_ifs <;> simp_all

private lemma parityTwo_eval_match (x : Fin 2 → Bool) (b : Bool) (z : Fin 3 → Bool)
    (hz0 : z 0 = x 0) (hz1 : z 1 = x 1) :
    (∑ v : Fin 3 → Bool,
      (if z 0 = v 0 ∧ z 1 = v 1 then
          (if z 2 && v 2 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
        (czSign parityTwoS1 v * czSign parityTwoS0 v) *
        (if v 0 = parityInput 2 0 x b 0 ∧ v 1 = parityInput 2 0 x b 1 then
          (if v 2 && parityInput 2 0 x b 2 then (-1 : ℂ) else 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)) =
      if z 0 = x 0 ∧ z 1 = x 1 ∧ z 2 = (b ^^ (x 0 ^^ x 1)) then 1 else 0 := by
  let w := parityInput 2 0 x b
  have hw0 : w 0 = x 0 := rfl
  have hw1 : w 1 = x 1 := rfl
  have hw2 : w 2 = b := rfl
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  -- Only the two intermediate strings agreeing with `w` on wires `0, 1` contribute to the sum.
  have hsupp : ∀ v : Fin 3 → Bool,
      v ≠ Function.update w 2 false → v ≠ Function.update w 2 true →
      (if z 0 = v 0 ∧ z 1 = v 1 then
          (if z 2 && v 2 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
        (czSign parityTwoS1 v * czSign parityTwoS0 v) *
        (if v 0 = w 0 ∧ v 1 = w 1 then
          (if v 2 && w 2 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) = 0 := by
    intro v hvF hvT
    by_cases h1 : z 0 = v 0 ∧ z 1 = v 1
    · by_cases h2 : v 0 = w 0 ∧ v 1 = w 1
      · exfalso
        cases hv2 : v 2
        · apply hvF
          funext k
          fin_cases k <;> simp [Function.update, h2.1, h2.2, hv2]
        · apply hvT
          funext k
          fin_cases k <;> simp [Function.update, h2.1, h2.2, hv2]
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul, zero_mul]
  have hneFT : Function.update w 2 false ≠ Function.update w 2 true := fun h => by
    have h2 := congrFun h 2
    simp at h2
  rw [Finset.sum_eq_add (Function.update w 2 false) (Function.update w 2 true) hneFT
    (fun v _ h1 => hsupp v h1.1 h1.2) (fun h => absurd (mem_univ _) h)
    (fun h => absurd (mem_univ _) h)]
  -- Evaluate the two surviving terms by case split on `(x 0, x 1, b, z 2)`.
  have hcz0F : czSign parityTwoS0 (Function.update w 2 false) = 1 := by
    simp [czSign, parityTwoS0]
  have hcz1F : czSign parityTwoS1 (Function.update w 2 false) = 1 := by
    simp [czSign, parityTwoS1]
  have hcz0T : czSign parityTwoS0 (Function.update w 2 true) = if x 0 then -1 else 1 := by
    simp [czSign, parityTwoS0, hw0]
  have hcz1T : czSign parityTwoS1 (Function.update w 2 true) = if x 1 then -1 else 1 := by
    simp [czSign, parityTwoS1, hw1]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [hcz0F, hcz1F, hcz0T, hcz1T]
  simp only [Function.update_self, Function.update_of_ne h02, Function.update_of_ne h12]
  simp only [hz0, hz1, hw0, hw1, hw2, true_and, and_self, ↓reduceIte]
  cases x 0 <;> cases x 1 <;> cases b <;> cases z 2
  all_goals
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true]
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  all_goals ring_nf
  all_goals
    rw [hsq2]
    norm_num

/-- **Sharpness at `n = 2`:** `Parity_2` (3 active qubits) is cleanly computable by a depth-2
`QAC⁰` circuit with `0` ancillas (`H_t · CZ_{1,t} · CZ_{0,t} · H_t`). -/
theorem exists_depth2QAC_clean_parity_two :
    ∃ C : Depth2QAC (2 + 1 + 0), CleanlyComputesParity 2 0 C := by
  let L0 : QACLayer 3 := ⟨{parityTwoS0},
    fun _ h => by
      rw [mem_singleton.mp h]
      exact ⟨0, by simp [parityTwoS0]⟩,
    by simp [Set.PairwiseDisjoint]⟩
  let L1 : QACLayer 3 := ⟨{parityTwoS1},
    fun _ h => by
      rw [mem_singleton.mp h]
      exact ⟨1, by simp [parityTwoS1]⟩,
    by simp [Set.PairwiseDisjoint]⟩
  refine ⟨⟨parityTwoHt, L0, fun _ => 1, L1, parityTwoHt⟩, fun x b => ?_⟩
  ext z
  rw [Depth2QAC.eval, unitaryEquiv_ket_apply, Depth2QAC.unitary, singleLayer_one, mul_one,
    Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, ket_apply]
  have hdiag : ∀ u v : Fin 3 → Bool,
      ((singleLayer parityTwoHt : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
        (L1.unitary : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
        (L0.unitary : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) u v =
      (singleLayer parityTwoHt : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) u v *
        (czSign parityTwoS1 v * czSign parityTwoS0 v) := fun u v => by
    simp only [Matrix.mul_apply, layerUnitary_apply, L0, L1, Finset.prod_singleton]
    simp [mul_assoc]
  simp_rw [hdiag, singleLayer_parityTwoHt_apply]
  let w := parityInput 2 0 x b
  let wOut := parityInput 2 0 x (b ^^ Cslib.parity 2 x)
  have hpar2 : Cslib.parity 2 x = (x 0 ^^ x 1) := by
    rw [Cslib.parity, Cslib.parityOn_eq_sum, Fin.sum_univ_two, Bool.add_eq_xor]
  have hzOut : (z = wOut) ↔ (z 0 = x 0 ∧ z 1 = x 1 ∧ z 2 = (b ^^ (x 0 ^^ x 1))) := by
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
    simp [wOut, parityInput, hpar2]
  rw [if_congr hzOut rfl rfl]
  by_cases hxy : z 0 = x 0 ∧ z 1 = x 1
  · exact parityTwo_eval_match x b z hxy.1 hxy.2
  · rw [ite_eq_right (fun ⟨h0, h1, _⟩ => hxy ⟨h0, h1⟩)]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases h1 : z 0 = v 0 ∧ z 1 = v 1
    · by_cases h2 : v 0 = w 0 ∧ v 1 = w 1
      · exact absurd ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩ hxy
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul, zero_mul]

end SharpnessTwo

/-! ### 3. Impossibility for `Fanout_n` and `Parity_n` (`n ≥ 3`) -/

/-- **Depth-2 `QAC⁰` impossibility for `Fanout_n` (Padé–Fenner–Grier–Thierauf 2020):**
for every `n ≥ 3` (`n + 1 ≥ 4` active qubits) and every finite clean ancilla count `a`, no
depth-2 `QAC⁰` circuit cleanly computes unitary `Fanout_n`. -/
theorem no_depth2QAC_clean_fanout {n a : ℕ} (hn : 3 ≤ n) (C : Depth2QAC (n + 1 + a)) :
    ¬ CleanlyComputesFanout n a C := fun hC =>
  fanout_case2_contradiction C hn hC (fanout_all_targets_in_ctrlBlocks C hn hC)

/-- **Depth-2 `QAC⁰` impossibility for `Parity_n` (Padé–Fenner–Grier–Thierauf 2020):**
for every `n ≥ 3` (`n + 1 ≥ 4` active qubits) and every finite clean ancilla count `a`, no
depth-2 `QAC⁰` circuit cleanly computes unitary `Parity_n`. -/
theorem no_depth2QAC_clean_parity {n a : ℕ} (hn : 3 ≤ n) (C : Depth2QAC (n + 1 + a)) :
    ¬ CleanlyComputesParity n a C := by
  intro hC
  obtain ⟨C', hC'⟩ := (cleanlyComputesParity_iff_fanout n a).mp ⟨C, hC⟩
  exact no_depth2QAC_clean_fanout hn C' hC'

end Cslib.Quantum
