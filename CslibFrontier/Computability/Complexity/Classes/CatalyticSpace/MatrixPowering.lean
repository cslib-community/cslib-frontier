/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepModel
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepMachine
public import CslibFrontier.Foundations.Data.List.TwoBitTable
public import CslibFrontier.Foundations.Data.List.UnaryCode
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Catalytic.TransparentProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic `ZMod (2 ^ m)` matrix powering and threshold extraction

This module generalizes the prime-free `ZMod (2 ^ m)` catalytic matrix-powering stack machine from
`CslibFrontier.Computability.Catalytic.TransparentProgram` and
`CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.STCON` to arbitrary `{0, 1, 2}`
nonnegative integer matrices and exact power-of-two threshold testing:

* **`Cslib.Complexity.MatPowThresholdInstance`**: an `n × n` matrix with entries in `{0, 1, 2}`,
  source `s`, target `t`, positive step parameter `steps` (power `2 ^ Nat.clog 2 steps`), and
  threshold exponent `thr`.
* **`Cslib.Complexity.MatPowThreshold`**: the threshold language
  `2 ^ I.thr < (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) I.s I.t`.
* **`Cslib.Complexity.matPowThresholdCatProgram`**: a 117-instruction, 28-register
  `CatalyticCounterProgram` computing `(I.toMatrix (ZMod (2 ^ m)) ^ (2 ^ d)) s t` via transparent
  commutator squaring, streaming the exact bits of the result from LSB to MSB using one clean carry
  register (`Cslib.Catalytic.extractBit_zmod_add`), deciding the strict threshold `2 ^ thr < val`,
  and restoring the entire catalytic tape bit-for-bit identically to its arbitrary initial content
  `τ`.
* **`Cslib.Complexity.MatPowThreshold_mem_CL`**: **`MatPowThreshold ∈ CL encMatPowThreshold`**,
  following Buhrman, Cleve, Koucký, Loff, and Speelman [BuhrmanCleveKouckyLoffSpeelman2014].

## Main definitions

* `Cslib.Complexity.MatPowThresholdInstance`: matrix-power threshold instance.
* `Cslib.Complexity.encMatPowThreshold`: unary-header plus row-major two-bit matrix encoding.
* `Cslib.Complexity.MatPowThreshold`: threshold language `2 ^ thr < (A ^ (2 ^ ⌈log₂ steps⌉)) s t`.
* `Cslib.Complexity.matPowThresholdCatProgram`: 117-instruction catalytic counter decider.

## Main results

* `Cslib.Complexity.matPowThresholdCatProgram_reaches`: catalytic execution with exact tape
  restoration and exact threshold verdict.
* `Cslib.Complexity.MatPowThreshold_mem_CL`: **`MatPowThreshold ∈ CL encMatPowThreshold`**.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Complexity

open Cslib.Complexity.CatalyticStep

open _root_.Turing _root_.Turing.CounterProgram _root_.Turing.CounterProgram.Expr
open Cslib.Catalytic

/-! ### Matrix-power threshold instances, encoding, and `ZMod (2 ^ m)` bounds -/

/-- An instance of the catalytic matrix-power threshold problem: an `n × n` matrix with entries in
`{0, 1, 2}`, source `s`, target `t`, positive step parameter `steps` (power `2 ^ Nat.clog 2 steps`),
and threshold exponent `thr` testing `2 ^ thr < (A ^ (2 ^ Nat.clog 2 steps)) s t`. -/
structure MatPowThresholdInstance where
  /-- Matrix dimension. -/
  n : ℕ
  /-- Matrix entries in `{0, 1, 2}`. -/
  entry : Fin n → Fin n → Fin 3
  /-- Source row index. -/
  s : Fin n
  /-- Target column index. -/
  t : Fin n
  /-- Step parameter (the matrix is raised to `2 ^ Nat.clog 2 steps`). -/
  steps : ℕ
  /-- Positivity of `steps`. -/
  stepsPos : 0 < steps
  /-- Threshold exponent testing `2 ^ thr < (A ^ (2 ^ Nat.clog 2 steps)) s t`. -/
  thr : ℕ

namespace MatPowThresholdInstance

variable (I : MatPowThresholdInstance)

/-- Every instance has positive matrix dimension `0 < I.n`. -/
theorem n_pos : 0 < I.n := Fin.pos I.s

/-- The `n × n` matrix of `I` over an arbitrary semiring `R`. -/
@[expose] def toMatrix (R : Type*) [Semiring R] : Matrix (Fin I.n) (Fin I.n) R :=
  Matrix.of fun u v => (I.entry u v).val

/-- Bit width `2 ^ ⌈log₂ steps⌉ * (⌈log₂ n⌉ + 1) + thr + 2`, strictly exceeding both `I.thr + 1`
and the bit length of every entry of `I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)`. -/
@[expose] def bitWidth : ℕ :=
  2 ^ Nat.clog 2 I.steps * (Nat.clog 2 I.n + 1) + I.thr + 2

/-- Header length `n + s + t + steps + thr + 5` preceding the two-bit matrix body. -/
@[expose] def headerLen : ℕ :=
  I.n + I.s + I.t + I.steps + I.thr + 5

/-- Total `{0, 1, 2}` entry lookup on natural indices (returning `0` out of range). -/
@[expose] def entryNat (u v : ℕ) : ℕ :=
  if h : u < I.n ∧ v < I.n then (I.entry ⟨u, h.1⟩ ⟨v, h.2⟩).val else 0

/-- Row-major two-bit encoding of the matrix body of `I`. -/
@[expose] def matrixBits : List Bool :=
  List.twoBitTable I.n I.entryNat

/-- Unary header `1^n 0 1^s 0 1^t 0 1^steps 0 1^thr 0` followed by `I.matrixBits`. -/
@[expose] def encode : List Bool :=
  List.unaryCode I.n ++ List.unaryCode I.s ++ List.unaryCode I.t ++
    List.unaryCode I.steps ++ List.unaryCode I.thr ++ I.matrixBits

theorem length_encode : I.encode.length = I.headerLen + 2 * I.n ^ 2 := by
  simp only [encode, headerLen, matrixBits, List.unaryCode, List.length_append,
    List.length_replicate, List.length_singleton, List.length_twoBitTable]
  omega

theorem encode_injective : Function.Injective MatPowThresholdInstance.encode := by
  intro I₁ I₂ h
  simp only [encode, List.unaryCode, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hn, h1⟩ := List.replicate_true_append_false_inj h
  obtain ⟨hs, h2⟩ := List.replicate_true_append_false_inj h1
  obtain ⟨ht, h3⟩ := List.replicate_true_append_false_inj h2
  obtain ⟨hsteps, h4⟩ := List.replicate_true_append_false_inj h3
  obtain ⟨hthr, hmat⟩ := List.replicate_true_append_false_inj h4
  cases I₁ with
  | mk n₁ e₁ s₁ t₁ st₁ hst₁ thr₁ =>
    cases I₂ with
    | mk n₂ e₂ s₂ t₂ st₂ hst₂ thr₂ =>
      dsimp only at hn hs ht hsteps hthr hmat
      subst hn hsteps hthr
      have hs' : s₁ = s₂ := Fin.ext hs
      have ht' : t₁ = t₂ := Fin.ext ht
      subst hs' ht'
      have he : e₁ = e₂ := by
        funext u v
        have h1' := List.count_twoBitTable n₁
          (fun a b => if h : a < n₁ ∧ b < n₁ then (e₁ ⟨a, h.1⟩ ⟨b, h.2⟩).val else 0) u v
          (by simp only [u.isLt, v.isLt, and_self, ↓reduceDIte]; omega)
        have h2' := List.count_twoBitTable n₁
          (fun a b => if h : a < n₁ ∧ b < n₁ then (e₂ ⟨a, h.1⟩ ⟨b, h.2⟩).val else 0) u v
          (by simp only [u.isLt, v.isLt, and_self, ↓reduceDIte]; omega)
        change List.twoBitTable n₁
            (fun a b => if h : a < n₁ ∧ b < n₁ then (e₁ ⟨a, h.1⟩ ⟨b, h.2⟩).val else 0) =
          List.twoBitTable n₁
            (fun a b => if h : a < n₁ ∧ b < n₁ then (e₂ ⟨a, h.1⟩ ⟨b, h.2⟩).val else 0) at hmat
        rw [hmat] at h1'
        have hval : (e₁ u v).val = (e₂ u v).val := by
          simpa [u.isLt, v.isLt] using h1'.symm.trans h2'
        exact Fin.ext hval
      subst he
      rfl

private theorem getElem?_unary_prefix {k : ℕ} (rest : List Bool) {j : ℕ} (hj : j ≤ k) :
    (List.unaryCode k ++ rest)[j]? = some (decide (j < k)) := by
  have hlt : j < (List.unaryCode k ++ rest).length := by
    simp only [List.unaryCode, List.length_append, List.length_replicate, List.length_singleton]
    omega
  rw [List.getElem?_eq_getElem hlt]
  congr 1
  have hgetD := List.getD_replicate_true_append_false_of_le rest hj
  simp only [List.unaryCode, List.append_assoc, List.singleton_append] at hlt ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hgetD
  simpa using hgetD

private theorem getElem?_unary_skip {k : ℕ} (rest : List Bool) (j : ℕ) :
    (List.unaryCode k ++ rest)[k + 1 + j]? = rest[j]? := by
  have hlen : (List.unaryCode k).length = k + 1 := by simp [List.unaryCode]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]

theorem getElem?_encode_n {j : ℕ} (hj : j ≤ I.n) :
    I.encode[j]? = some (decide (j < I.n)) := by
  simpa only [encode, List.append_assoc] using getElem?_unary_prefix _ hj

theorem getElem?_encode_s {j : ℕ} (hj : j ≤ I.s) :
    I.encode[I.n + 1 + j]? = some (decide (j < I.s)) := by
  simp only [encode, List.append_assoc]
  rw [getElem?_unary_skip]
  exact getElem?_unary_prefix _ hj

theorem getElem?_encode_t {j : ℕ} (hj : j ≤ I.t) :
    I.encode[I.n + I.s + 2 + j]? = some (decide (j < I.t)) := by
  simp only [encode, List.append_assoc]
  rw [show I.n + I.s + 2 + j = I.n + 1 + (I.s + 1 + j) by omega,
    getElem?_unary_skip, getElem?_unary_skip]
  exact getElem?_unary_prefix _ hj

theorem getElem?_encode_steps {j : ℕ} (hj : j ≤ I.steps) :
    I.encode[I.n + I.s + I.t + 3 + j]? = some (decide (j < I.steps)) := by
  simp only [encode, List.append_assoc]
  rw [show I.n + I.s + I.t + 3 + j = I.n + 1 + (I.s + 1 + (I.t + 1 + j)) by omega,
    getElem?_unary_skip, getElem?_unary_skip, getElem?_unary_skip]
  exact getElem?_unary_prefix _ hj

theorem getElem?_encode_thr {j : ℕ} (hj : j ≤ I.thr) :
    I.encode[I.n + I.s + I.t + I.steps + 4 + j]? = some (decide (j < I.thr)) := by
  simp only [encode, List.append_assoc]
  rw [show I.n + I.s + I.t + I.steps + 4 + j =
      I.n + 1 + (I.s + 1 + (I.t + 1 + (I.steps + 1 + j))) by omega,
    getElem?_unary_skip, getElem?_unary_skip, getElem?_unary_skip, getElem?_unary_skip]
  exact getElem?_unary_prefix _ hj

theorem getElem?_encode_entry (u v : Fin I.n) (b : Fin 2) :
    I.encode[I.headerLen + (2 * (u.val * I.n + v.val) + b.val)]? =
      some (decide (b.val < (I.entry u v).val)) := by
  simp only [encode, headerLen, List.append_assoc]
  rw [show I.n + I.s + I.t + I.steps + I.thr + 5 + (2 * (u.val * I.n + v.val) + b.val) =
      I.n + 1 + (I.s + 1 + (I.t + 1 + (I.steps + 1 + (I.thr + 1 +
        (2 * (u.val * I.n + v.val) + b.val))))) by omega,
    getElem?_unary_skip, getElem?_unary_skip, getElem?_unary_skip, getElem?_unary_skip,
    getElem?_unary_skip]
  have hlt : 2 * (u.val * I.n + v.val) + b.val < I.matrixBits.length := by
    simp only [matrixBits, List.length_twoBitTable]
    have h1 : u.val * I.n + v.val < I.n * I.n := by
      have := u.isLt; have := v.isLt; nlinarith
    have := b.isLt
    nlinarith
  rw [List.getElem?_eq_getElem hlt]
  congr 1
  have hget := List.getD_twoBitTable I.n I.entryNat u v b
  have hlt' : 2 * (u.val * I.n + v.val) + b.val < (List.twoBitTable I.n I.entryNat).length := hlt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt'] at hget
  simpa [matrixBits, entryNat, u.isLt, v.isLt] using hget

theorem toMatrix_pow_le :
    ∀ (L : ℕ) (_ : 1 ≤ L) (u v : Fin I.n),
      (I.toMatrix ℕ ^ L) u v ≤ 2 ^ L * I.n ^ (L - 1)
  | 0, hL, _, _ => absurd hL (by decide)
  | 1, _, u, v => by
    simp only [pow_one, toMatrix, Matrix.of_apply, Nat.sub_self, pow_zero, mul_one]
    exact Nat.le_of_lt_succ (I.entry u v).isLt
  | L + 2, _, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    calc ∑ w : Fin I.n, (I.toMatrix ℕ ^ (L + 1)) u w * I.toMatrix ℕ w v
        ≤ ∑ _w : Fin I.n, (2 ^ (L + 1) * I.n ^ L) * 2 := by
          refine Finset.sum_le_sum fun w _ => Nat.mul_le_mul
            (toMatrix_pow_le (L + 1) (by omega) u w) ?_
          simp only [toMatrix, Matrix.of_apply]
          exact Nat.le_of_lt_succ (I.entry w v).isLt
      _ = 2 ^ (L + 2) * I.n ^ (L + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ,
            pow_succ]
          ring

theorem toMatrix_pow_lt_two_pow_bitWidth (u v : Fin I.n) :
    (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) u v < 2 ^ I.bitWidth := by
  let L := 2 ^ Nat.clog 2 I.steps
  have hLpos : 1 ≤ L := Nat.one_le_pow _ _ (by decide)
  have hnle : I.n ≤ 2 ^ Nat.clog 2 I.n := Nat.le_pow_clog (by decide) I.n
  calc (I.toMatrix ℕ ^ L) u v
      ≤ 2 ^ L * I.n ^ (L - 1) := I.toMatrix_pow_le L hLpos u v
    _ ≤ 2 ^ L * I.n ^ L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right I.n_pos (by omega))
    _ ≤ 2 ^ L * (2 ^ Nat.clog 2 I.n) ^ L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnle L)
    _ = 2 ^ (L * (Nat.clog 2 I.n + 1)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
    _ < 2 ^ I.bitWidth := by
        exact Nat.pow_lt_pow_right (by decide) (by dsimp only [bitWidth, L]; omega)

theorem map_toMatrix_pow (m : ℕ) :
    ∀ (L : ℕ) (u v : Fin I.n),
      (I.toMatrix (ZMod m) ^ L) u v = ((I.toMatrix ℕ ^ L) u v : ZMod m)
  | 0, u, v => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | L + 1, u, v => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_toMatrix_pow m L u w, Nat.cast_mul]
    rfl

theorem zmod_toMatrix_pow_val (u v : Fin I.n) :
    ((I.toMatrix (ZMod (2 ^ I.bitWidth)) ^ (2 ^ Nat.clog 2 I.steps)) u v).val =
      (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) u v := by
  have : NeZero (2 ^ I.bitWidth) := ⟨(Nat.two_pow_pos _).ne'⟩
  rw [I.map_toMatrix_pow, ZMod.val_natCast,
    Nat.mod_eq_of_lt (I.toMatrix_pow_lt_two_pow_bitWidth u v)]

end MatPowThresholdInstance

/-- Encoding of `MatPowThresholdInstance` as a Boolean word. -/
@[expose] def encMatPowThreshold : MatPowThresholdInstance ↪ List Bool where
  toFun := MatPowThresholdInstance.encode
  inj' := MatPowThresholdInstance.encode_injective

@[simp] theorem encMatPowThreshold_apply (I : MatPowThresholdInstance) :
    encMatPowThreshold I = I.encode := rfl

/-- **Matrix-power threshold language**: instances where
`2 ^ I.thr < (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) I.s I.t`. -/
@[expose] def MatPowThreshold : Set MatPowThresholdInstance :=
  {I | 2 ^ I.thr < (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) I.s I.t}

@[simp] theorem mem_MatPowThreshold (I : MatPowThresholdInstance) :
    I ∈ MatPowThreshold ↔ 2 ^ I.thr < (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) I.s I.t :=
  Iff.rfl

/-! ### Bit-level threshold criterion and arithmetic helpers -/

/-- Exact binary threshold characterization for any `x < 2 ^ m` and `thr < m`:
`2 ^ thr < x` iff either some bit `j > thr` is set, or bit `thr` is set and some bit `j < thr` is
set. -/
theorem two_pow_lt_iff_testBit {m thr x : ℕ} (hx : x < 2 ^ m) (hthr : thr < m) :
    2 ^ thr < x ↔
      (∃ j : Fin m, thr < j.val ∧ x.testBit j.val = true) ∨
      (x.testBit thr = true ∧ ∃ j : Fin m, j.val < thr ∧ x.testBit j.val = true) := by
  have hgt_iff : (∃ j : Fin m, thr < j.val ∧ x.testBit j.val = true) ↔ 2 ^ (thr + 1) ≤ x := by
    constructor
    · rintro ⟨j, hj, htb⟩
      have hle := Nat.ge_two_pow_of_testBit htb
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hle
    · intro hle
      have hdiv_pos : 0 < x / 2 ^ (thr + 1) := Nat.div_pos hle (Nat.two_pow_pos _)
      have hdiv_ne : x / 2 ^ (thr + 1) ≠ 0 := Nat.pos_iff_ne_zero.mp hdiv_pos
      let k := Nat.log2 (x / 2 ^ (thr + 1))
      have hk_tb : (x / 2 ^ (thr + 1)).testBit k = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hlo : 2 ^ k ≤ x / 2 ^ (thr + 1) := Nat.log2_self_le hdiv_ne
        have hhi : x / 2 ^ (thr + 1) < 2 ^ (k + 1) := Nat.lt_log2_self
        have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        have hq : (x / 2 ^ (thr + 1)) / 2 ^ k = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        simp [hq]
      have hlt_m : thr + 1 + k < m := by
        have h2k : 2 ^ k ≤ x / 2 ^ (thr + 1) := Nat.log2_self_le hdiv_ne
        have hpow_le : 2 ^ (thr + 1 + k) ≤ x := by
          rw [pow_add]
          exact (Nat.mul_le_mul_left _ h2k).trans (Nat.mul_div_le x (2 ^ (thr + 1)))
        have hpow_lt : 2 ^ (thr + 1 + k) < 2 ^ m := lt_of_le_of_lt hpow_le hx
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
      refine ⟨⟨thr + 1 + k, hlt_m⟩,
        Nat.lt_of_lt_of_le (Nat.lt_succ_self thr) (Nat.le_add_right _ _), ?_⟩
      rwa [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
        ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
  have hlo_iff : (∃ j : Fin m, j.val < thr ∧ x.testBit j.val = true) ↔ 0 < x % 2 ^ thr := by
    constructor
    · rintro ⟨j, hj, htb⟩
      have hmod_tb : (x % 2 ^ thr).testBit j.val = true := by
        rwa [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hmod_tb
    · intro hpos
      have hne : x % 2 ^ thr ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
      let k := Nat.log2 (x % 2 ^ thr)
      have hk_le : 2 ^ k ≤ x % 2 ^ thr := Nat.log2_self_le hne
      have hk_lt_thr : k < thr := by
        have hlt : 2 ^ k < 2 ^ thr := lt_of_le_of_lt hk_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      have hk_tb : (x % 2 ^ thr).testBit k = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hhi : x % 2 ^ thr < 2 ^ (k + 1) := Nat.lt_log2_self
        have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        have hq : (x % 2 ^ thr) / 2 ^ k = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        simp [hq]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hk_lt_thr, Bool.true_and] at hk_tb
      exact ⟨⟨k, by omega⟩, hk_lt_thr, hk_tb⟩
  rw [hgt_iff, hlo_iff]
  have hdiv : x = 2 ^ thr * (x / 2 ^ thr) + x % 2 ^ thr := (Nat.div_add_mod x (2 ^ thr)).symm
  have hrem : x % 2 ^ thr < 2 ^ thr := Nat.mod_lt x (Nat.two_pow_pos thr)
  have htb_thr : x.testBit thr = true ↔ (x / 2 ^ thr) % 2 = 1 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ thr) with h | h <;> simp [h]
  rw [htb_thr, pow_succ]
  constructor
  · intro hlt
    by_cases hge : 2 ^ thr * 2 ≤ x
    · exact Or.inl hge
    · right
      have hq : x / 2 ^ thr = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      refine ⟨by simp [hq], ?_⟩
      rw [hq, mul_one] at hdiv
      omega
  · rintro (hge | ⟨hq, hmod⟩)
    · have := Nat.two_pow_pos thr; omega
    · have hqpos : 1 ≤ x / 2 ^ thr := by
        rcases eq_or_ne (x / 2 ^ thr) 0 with h0 | hne
        · rw [h0] at hq; simp at hq
        · exact Nat.pos_of_ne_zero hne
      nlinarith

/-! ### Bit-level layout of `2 * d + 1` catalytic `n × n` matrices over `ZMod (2 ^ m)` -/

/-- Flat bit offset `((r * n + u) * n + v) * m + b` on the catalytic tape. -/
private def flatAddr (n m r u v b : ℕ) : ℕ :=
  ((r * n + u) * n + v) * m + b

private def addrExpr (r u v b : Expr) : Expr :=
  add (mul (add (mul (add (mul r (reg 0)) u) (reg 0)) v) (reg 8)) b

private theorem flatAddr_lt {n d m r u v b : ℕ}
    (hr : r < 2 * d + 1) (hu : u < n) (hv : v < n) (hb : b < m) :
    flatAddr n m r u v b < (2 * d + 1) * n * n * m := by
  unfold flatAddr
  have h1 : r * n + u < (2 * d + 1) * n := by nlinarith
  have h2 : (r * n + u) * n + v < (2 * d + 1) * n * n := by nlinarith
  nlinarith

private theorem flatAddr_inj {n m r₁ u₁ v₁ b₁ r₂ u₂ v₂ b₂ : ℕ}
    (hu₁ : u₁ < n) (hv₁ : v₁ < n) (hb₁ : b₁ < m)
    (hu₂ : u₂ < n) (hv₂ : v₂ < n) (hb₂ : b₂ < m)
    (h : flatAddr n m r₁ u₁ v₁ b₁ = flatAddr n m r₂ u₂ v₂ b₂) :
    r₁ = r₂ ∧ u₁ = u₂ ∧ v₁ = v₂ ∧ b₁ = b₂ := by
  unfold flatAddr at h
  have hq : (r₁ * n + u₁) * n + v₁ = (r₂ * n + u₂) * n + v₂ := by
    have := congrArg (· / m) h
    have hm : 0 < m := by omega
    rw [Nat.mul_comm ((r₁ * n + u₁) * n + v₁) m, Nat.mul_comm ((r₂ * n + u₂) * n + v₂) m,
      Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂] at this
    omega
  have hb : b₁ = b₂ := by rw [hq] at h; omega
  have hq2 : r₁ * n + u₁ = r₂ * n + u₂ := by
    have := congrArg (· / n) hq
    have hn : 0 < n := by omega
    rw [Nat.mul_comm (r₁ * n + u₁) n, Nat.mul_comm (r₂ * n + u₂) n,
      Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt hv₁, Nat.div_eq_of_lt hv₂] at this
    omega
  have hv : v₁ = v₂ := by rw [hq2] at hq; omega
  have hr : r₁ = r₂ := by
    have := congrArg (· / n) hq2
    have hn : 0 < n := by omega
    rw [Nat.mul_comm r₁ n, Nat.mul_comm r₂ n,
      Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt hu₁, Nat.div_eq_of_lt hu₂] at this
    omega
  exact ⟨hr, by rw [hr] at hq2; omega, hv, hb⟩

private def entryBits (n m : ℕ) (cat : List Bool) (r u v : ℕ) : Fin m → Bool :=
  fun b => cat.getD (flatAddr n m r u v b.val) false

private def decodeMats (n d m : ℕ) (cat : List Bool) :
    Fin (2 * d + 1) → Matrix (Fin n) (Fin n) (ZMod (2 ^ m)) :=
  fun r => Matrix.of fun u v => ofBits (entryBits n m cat r.val u.val v.val)

private theorem cat_eq_of_decodeMats_eq {n d m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {cat₁ cat₂ : List Bool} (hlen : cat₁.length = cat₂.length)
    (hmat : decodeMats n d m cat₁ = decodeMats n d m cat₂)
    (htail : ∀ idx, (2 * d + 1) * n * n * m ≤ idx → cat₁.getD idx false = cat₂.getD idx false) :
    cat₁ = cat₂ := by
  refine List.ext_getElem hlen fun idx h1 h2 => ?_
  have hgetD : cat₁.getD idx false = cat₂.getD idx false := by
    by_cases hlt : idx < (2 * d + 1) * n * n * m
    · let b := idx % m
      let q1 := idx / m
      let v := q1 % n
      let q2 := q1 / n
      let u := q2 % n
      let r := q2 / n
      have hb : b < m := Nat.mod_lt _ hm
      have hv : v < n := Nat.mod_lt _ hn
      have hu : u < n := Nat.mod_lt _ hn
      have hq1_lt : q1 < (2 * d + 1) * n * n :=
        Nat.div_lt_of_lt_mul (calc idx < (2 * d + 1) * n * n * m := hlt
          _ = m * ((2 * d + 1) * n * n) := Nat.mul_comm _ m)
      have hq2_lt : q2 < (2 * d + 1) * n :=
        Nat.div_lt_of_lt_mul (calc q1 < (2 * d + 1) * n * n := hq1_lt
          _ = n * ((2 * d + 1) * n) := Nat.mul_comm _ n)
      have hr : r < 2 * d + 1 :=
        Nat.div_lt_of_lt_mul (calc q2 < (2 * d + 1) * n := hq2_lt
          _ = n * (2 * d + 1) := Nat.mul_comm _ n)
      have hidx : flatAddr n m r u v b = idx := by
        unfold flatAddr
        have hdm1 : m * q1 + b = idx := Nat.div_add_mod idx m
        have hdm2 : n * q2 + v = q1 := Nat.div_add_mod q1 n
        have hdm3 : n * r + u = q2 := Nat.div_add_mod q2 n
        calc ((r * n + u) * n + v) * m + b
            = ((n * r + u) * n + v) * m + b := by rw [Nat.mul_comm r n]
          _ = (q2 * n + v) * m + b := by rw [hdm3]
          _ = (n * q2 + v) * m + b := by rw [Nat.mul_comm q2 n]
          _ = q1 * m + b := by rw [hdm2]
          _ = m * q1 + b := by rw [Nat.mul_comm q1 m]
          _ = idx := hdm1
      have hme := congrFun (congrFun (congrFun hmat ⟨r, hr⟩) ⟨u, hu⟩) ⟨v, hv⟩
      have hbits : entryBits n m cat₁ r u v = entryBits n m cat₂ r u v :=
        ofBits_injective (by simpa [decodeMats] using hme)
      have hbi := congrFun hbits ⟨b, hb⟩
      simpa [entryBits, hidx] using hbi
    · exact htail idx (by omega)
  simpa [List.getD_eq_getElem?_getD, h1, h2] using hgetD

private def encodeFrame (f : MatPowFrame) : ℕ :=
  (if f.whichTarget then 18 else 0) + (if f.sign then 9 else 0) + f.phase.val

private def encodeStack : List MatPowFrame → ℕ
  | [] => 0
  | f :: rest => encodeStack rest * 37 + (encodeFrame f + 1)

private theorem encodeFrame_lt (f : MatPowFrame) : encodeFrame f < 36 := by
  have := f.phase.isLt
  unfold encodeFrame
  cases f.whichTarget <;> cases f.sign <;> simp <;> omega

private theorem encodeStack_cons_pos (f : MatPowFrame) (rest : List MatPowFrame) :
    0 < encodeStack (f :: rest) := by
  simp [encodeStack]

private theorem encodeStack_cons_mod (f : MatPowFrame) (rest : List MatPowFrame) :
    encodeStack (f :: rest) % 37 - 1 = encodeFrame f := by
  have hlt := encodeFrame_lt f
  simp only [encodeStack]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem encodeStack_cons_div (f : MatPowFrame) (rest : List MatPowFrame) :
    encodeStack (f :: rest) / 37 = encodeStack rest := by
  have hlt := encodeFrame_lt f
  simp only [encodeStack]
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]

private theorem encodeStack_lt_pow : ∀ st : List MatPowFrame, encodeStack st < 37 ^ st.length
  | [] => by simp [encodeStack]
  | f :: rest => by
    have ih := encodeStack_lt_pow rest
    have hf := encodeFrame_lt f
    simp only [encodeStack, List.length_cons, pow_succ]
    nlinarith

/-! ### The 117-instruction, 28-register catalytic counter program for `MatPowThreshold` -/

/-- 7-instruction ripple-carry / ripple-borrow block starting at `base`, returning to `ret`. -/
private def rippleBlock (base ret : ℕ) : List CatInstr :=
  let a := addrExpr (reg 18) (reg 22) (reg 23) (reg 27)
  [ .lt (reg 27) (reg 8) (base + 1) ret,
    .catRead a (base + 2) (base + 4) ret,
    .catFlip a (base + 3),
    .lt (const 0) (reg 21) (base + 6) ret,
    .catFlip a (base + 5),
    .lt (const 0) (reg 21) ret (base + 6),
    .assign 27 (add (reg 27) (const 1)) base ]

/-- Polynomial catalytic tape length `(2 * N + 1) * N * (2 * N ^ 2 + 3 * N + 2)`. -/
private noncomputable def matPowThresholdCatPoly : Polynomial ℕ :=
  (Polynomial.C 2 * Polynomial.X + 1) * Polynomial.X *
    (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 2)

private theorem matPowThresholdCatPoly_eval (N : ℕ) :
    matPowThresholdCatPoly.eval N = (2 * N + 1) * N * (2 * N ^ 2 + 3 * N + 2) := by
  simp [matPowThresholdCatPoly]

/-- Complete 117-instruction, 28-register catalytic counter program deciding `MatPowThreshold`
over `ZMod (2 ^ m)` with exact bit-for-bit catalytic tape restoration. -/
def matPowThresholdCatProgram : CatalyticCounterProgram where
  registers := 28
  code :=
    -- 0..9: unary header reader (n, s, t, steps, thr into regs 0..4)
    [ .inRead (reg 0) 1 2 2,
      .assign 0 (add (reg 0) (const 1)) 0,
      .inRead (add (add (reg 0) (const 1)) (reg 1)) 3 4 4,
      .assign 1 (add (reg 1) (const 1)) 2,
      .inRead (add (add (add (reg 0) (reg 1)) (const 2)) (reg 2)) 5 6 6,
      .assign 2 (add (reg 2) (const 1)) 4,
      .inRead (add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)) (reg 3)) 7 8 8,
      .assign 3 (add (reg 3) (const 1)) 6,
      .inRead (add (add (add (add (add (reg 0) (reg 1)) (reg 2)) (reg 3)) (const 4)) (reg 4))
        9 10 10,
      .assign 4 (add (reg 4) (const 1)) 8,
      -- 10..19: setup hdr, d = clog 2 steps, pow2 = 2^d, clogN = clog 2 n, m
      .assign 5 (add (add (add (add (add (reg 0) (reg 1)) (reg 2)) (reg 3)) (reg 4)) (const 5)) 11,
      .assign 7 (const 1) 12,
      .lt (reg 7) (reg 3) 13 15,
      .assign 6 (add (reg 6) (const 1)) 14,
      .assign 7 (mul (const 2) (reg 7)) 12,
      .assign 25 (const 1) 16,
      .lt (reg 25) (reg 0) 17 19,
      .assign 24 (add (reg 24) (const 1)) 18,
      .assign 25 (mul (const 2) (reg 25)) 16,
      .assign 8 (add (add (mul (reg 7) (add (reg 24) (const 1))) (reg 4)) (const 2)) 20,
      -- 20..45: outer LSB-to-MSB streaming extraction & threshold comparison loop
      .lt (reg 9) (reg 8) 21 43,
      .catRead (addrExpr (const 0) (reg 1) (reg 2) (reg 9)) 22 23 23,
      .assign 10 (const 1) 24,
      .assign 10 (const 0) 24,
      .assign 15 (const 10) 25,
      .assign 16 (const 0) 26,
      .assign 14 (const 0) 46,
      .lt (const 0) (reg 14) 42 28,
      .catRead (addrExpr (const 0) (reg 1) (reg 2) (reg 9)) 29 30 30,
      .assign 25 (const 1) 31,
      .assign 25 (const 0) 31,
      .assign 26 (mod (add (add (reg 25) (reg 10)) (reg 11)) (const 2)) 32,
      .assign 11 (div (add (add (reg 10) (reg 26)) (reg 11)) (const 2)) 33,
      .lt (const 0) (reg 26) 34 39,
      .lt (reg 9) (reg 4) 35 36,
      .assign 12 (const 1) 39,
      .lt (reg 4) (reg 9) 38 37,
      .lt (const 0) (reg 12) 38 39,
      .assign 13 (const 1) 39,
      .assign 15 (const 1) 40,
      .assign 16 (const 0) 41,
      .assign 14 (const 1) 46,
      .assign 9 (add (reg 9) (const 1)) 20,
      .lt (const 0) (reg 13) 44 45,
      .halt true,
      .halt false,
      -- 46..73: iterative matPowIterStep dispatcher
      .lt (const 0) (reg 15) 47 27,
      .assign 17 (sub (mod (reg 15) (const 37)) (const 1)) 48,
      .assign 15 (div (reg 15) (const 37)) 49,
      .lt (const 0) (reg 16) 51 50,
      .assign 18 (const 0) 54,
      .lt (const 0) (div (reg 17) (const 18)) 53 52,
      .assign 18 (add (mul (const 2) (sub (reg 6) (reg 16))) (const 1)) 54,
      .assign 18 (add (mul (const 2) (sub (reg 6) (reg 16))) (const 2)) 54,
      .lt (const 0) (sub (reg 6) (reg 16)) 56 55,
      .assign 21 (mod (div (reg 17) (const 9)) (const 2)) 74,
      .assign 19 (add (mul (const 2) (sub (sub (reg 6) (reg 16)) (const 1))) (const 1)) 57,
      .assign 20 (add (mul (const 2) (sub (sub (reg 6) (reg 16)) (const 1))) (const 2)) 58,
      .lt (mod (reg 17) (const 9)) (const 8) 59 73,
      .lt (const 0) (mod (mod (reg 17) (const 9)) (const 2)) 64 60,
      .lt (const 0) (mod (div (mod (reg 17) (const 9)) (const 2)) (const 2)) 62 61,
      .assign 21 (mod (div (reg 17) (const 9)) (const 2)) 63,
      .assign 21 (sub (const 1) (mod (div (reg 17) (const 9)) (const 2))) 63,
      .assign 15 (add (mul (reg 15) (const 37)) (add (reg 17) (const 2))) 92,
      .assign 15 (add (mul (reg 15) (const 37)) (add (reg 17) (const 2))) 65,
      .lt (mod (reg 17) (const 9)) (const 3) 68 66,
      .lt (mod (reg 17) (const 9)) (const 5) 69 67,
      .lt (mod (reg 17) (const 9)) (const 7) 70 71,
      .assign 15 (add (mul (reg 15) (const 37)) (const 10)) 72,
      .assign 15 (add (mul (reg 15) (const 37)) (const 28)) 72,
      .assign 15 (add (mul (reg 15) (const 37)) (const 1)) 72,
      .assign 15 (add (mul (reg 15) (const 37)) (const 19)) 72,
      .assign 16 (add (reg 16) (const 1)) 46,
      .assign 16 (sub (reg 16) (const 1)) 46,
      -- 74..84: leaf matrix addition loop for 2-bit {0, 1, 2} entries (returns to 73)
      .assign 22 (const 0) 75,
      .lt (reg 22) (reg 0) 76 73,
      .assign 23 (const 0) 77,
      .lt (reg 23) (reg 0) 78 84,
      .assign 24 (const 0) 79,
      .inRead (add (reg 5) (add (mul (const 2) (add (mul (reg 22) (reg 0)) (reg 23))) (reg 24)))
        80 81 81,
      .assign 27 (const 0) 85,
      .lt (reg 24) (const 1) 82 83,
      .assign 24 (const 1) 79,
      .assign 23 (add (reg 23) (const 1)) 77,
      .assign 22 (add (reg 22) (const 1)) 75 ] ++
    -- 85..91: leaf rippleBlock (returns to 81)
    rippleBlock 85 81 ++
    -- 92..109: matrix addMul loop (returns to 46)
    [ .assign 22 (const 0) 93,
      .lt (reg 22) (reg 0) 94 46,
      .assign 23 (const 0) 95,
      .lt (reg 23) (reg 0) 96 106,
      .assign 24 (const 0) 97,
      .lt (reg 24) (reg 0) 98 105,
      .assign 25 (const 0) 99,
      .lt (reg 25) (reg 8) 100 104,
      .catRead (addrExpr (reg 19) (reg 22) (reg 24) (reg 25)) 101 103 103,
      .assign 26 (const 0) 102,
      .lt (reg 26) (reg 8) 107 103,
      .assign 25 (add (reg 25) (const 1)) 99,
      .assign 24 (add (reg 24) (const 1)) 97,
      .assign 23 (add (reg 23) (const 1)) 95,
      .assign 22 (add (reg 22) (const 1)) 93,
      .catRead (addrExpr (reg 20) (reg 24) (reg 23) (reg 26)) 108 109 109,
      .assign 27 (add (reg 25) (reg 26)) 110,
      .assign 26 (add (reg 26) (const 1)) 102 ] ++
    -- 110..116: addMul rippleBlock (returns to 109)
    rippleBlock 110 109

private theorem code_length : matPowThresholdCatProgram.code.length = 117 := by decide

private theorem step_of_instr {w : List Bool} {B : ℕ}
    (lbl : ℕ) (regs : List ℕ) (cat : List Bool)
    (hr : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28) (hlbl : lbl ≤ 117)
    (hnh : match matPowThresholdCatProgram.instr lbl with | .halt _ => False | _ => True) :
    matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B) ⟨lbl, regs, cat⟩
      (matPowThresholdCatProgram.exec w ⟨lbl, regs, cat⟩) :=
  .step ⟨hr, hlen, by rw [code_length]; exact hlbl,
    fun b h => by rw [h] at hnh; exact hnh⟩ (.refl _)

private theorem exec_assign {w : List Bool} {lbl dst next : ℕ} {rhs : CounterProgram.Expr}
    {regs : List ℕ} {cat : List Bool}
    (hi : matPowThresholdCatProgram.instr lbl = .assign dst rhs next) :
    matPowThresholdCatProgram.exec w ⟨lbl, regs, cat⟩ =
      ⟨next, regs.set dst (rhs.eval regs), cat⟩ := by
  simp [CatalyticCounterProgram.exec, hi]

private theorem exec_lt {w : List Bool} {lbl onT onF : ℕ} {a b : CounterProgram.Expr}
    {regs : List ℕ} {cat : List Bool}
    (hi : matPowThresholdCatProgram.instr lbl = .lt a b onT onF) :
    matPowThresholdCatProgram.exec w ⟨lbl, regs, cat⟩ =
      ⟨if a.eval regs < b.eval regs then onT else onF, regs, cat⟩ := by
  simp [CatalyticCounterProgram.exec, hi]

private theorem exec_inRead {w : List Bool} {lbl onT onF onN : ℕ} {addr : CounterProgram.Expr}
    {regs : List ℕ} {cat : List Bool}
    (hi : matPowThresholdCatProgram.instr lbl = .inRead addr onT onF onN) :
    matPowThresholdCatProgram.exec w ⟨lbl, regs, cat⟩ =
      ⟨match w[addr.eval regs]? with | some true => onT | some false => onF | none => onN,
        regs, cat⟩ := by
  rw [CatalyticCounterProgram.exec, hi]; rfl

private theorem exec_catRead {w : List Bool} {lbl onT onF onN : ℕ} {addr : CounterProgram.Expr}
    {regs : List ℕ} {cat : List Bool}
    (hi : matPowThresholdCatProgram.instr lbl = .catRead addr onT onF onN) :
    matPowThresholdCatProgram.exec w ⟨lbl, regs, cat⟩ =
      ⟨match cat[addr.eval regs]? with | some true => onT | some false => onF | none => onN,
        regs, cat⟩ := by
  rw [CatalyticCounterProgram.exec, hi]; rfl

private theorem exec_catFlip {w : List Bool} {lbl next : ℕ} {addr : CounterProgram.Expr}
    {regs : List ℕ} {cat : List Bool}
    (hi : matPowThresholdCatProgram.instr lbl = .catFlip addr next) :
    matPowThresholdCatProgram.exec w ⟨lbl, regs, cat⟩ =
      ⟨next, regs, flipBitList cat (addr.eval regs)⟩ := by
  simp [CatalyticCounterProgram.exec, hi]

private theorem forall_mem_set_le {l : List ℕ} {B i v : ℕ}
    (hl : ∀ x ∈ l, x ≤ B) (hv : v ≤ B) : ∀ x ∈ l.set i v, x ≤ B := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hl x hx
  · exact hv

private theorem getD_set_eq {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_set_ne {l : List ℕ} {i j v : ℕ} (hne : i ≠ j) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem fin_sum_ite_ge_step {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin m → M) {k : ℕ} (hk : k < m) :
    f ⟨k, hk⟩ + (∑ j : Fin m, if k + 1 ≤ j.val then f j else 0) =
      ∑ j : Fin m, if k ≤ j.val then f j else 0 := by
  let j0 : Fin m := ⟨k, hk⟩
  conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
  conv_lhs => arg 2; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
  have hj0 : ¬ (k + 1 ≤ j0.val) := by simp [j0]
  simp only [hj0, ↓reduceIte, zero_add, show k ≤ j0.val by simp [j0]]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j.val ≠ k := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
  split_ifs <;> first | omega | rfl

private theorem reaches_forLoop {w : List Bool} {B lHead lBody lInc lExit idxReg boundReg bound : ℕ}
    (hlHead : lHead ≤ 117) (hlInc : lInc ≤ 117)
    (hHead : matPowThresholdCatProgram.instr lHead = .lt (reg idxReg) (reg boundReg) lBody lExit)
    (hInc : matPowThresholdCatProgram.instr lInc =
      .assign idxReg (add (reg idxReg) (const 1)) lHead)
    (hidx : idxReg < 28) (hbound_lt : boundReg < idxReg) (hboundB : bound ≤ B)
    (RegInv : List ℕ → Prop)
    (hRegInv : ∀ rg rg', (∀ i < idxReg, rg'.getD i 0 = rg.getD i 0) → RegInv rg → RegInv rg')
    (CatInv : List Bool → Prop)
    (Rel : ℕ → List Bool → List Bool → Prop)
    (hRel_done : ∀ ct, CatInv ct → Rel bound ct ct)
    (hbody : ∀ k < bound, ∀ rg ct,
      (∀ x ∈ rg, x ≤ B) → rg.length = 28 → rg.getD boundReg 0 = bound →
      rg.getD idxReg 0 = k → RegInv rg → CatInv ct →
      ∃ rg1 ct1,
        matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
          ⟨lBody, rg, ct⟩ ⟨lInc, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 28 ∧
        (∀ i ≤ idxReg, rg1.getD i 0 = rg.getD i 0) ∧
        CatInv ct1 ∧
        (∀ ct', Rel (k + 1) ct1 ct' → Rel k ct ct')) :
    ∀ (rem k : ℕ) (rg : List ℕ) (ct : List Bool),
      k + rem = bound →
      (∀ x ∈ rg, x ≤ B) → rg.length = 28 → rg.getD boundReg 0 = bound →
      rg.getD idxReg 0 = k → RegInv rg → CatInv ct →
      ∃ rg' ct',
        matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
          ⟨lHead, rg, ct⟩ ⟨lExit, rg', ct'⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 28 ∧
        (∀ i < idxReg, rg'.getD i 0 = rg.getD i 0) ∧
        CatInv ct' ∧ Rel k ct ct' := by
  intro rem
  induction rem with
  | zero =>
    intro k rg ct hk hB hlen hbd hix hRI hCI
    obtain rfl : k = bound := by omega
    have hs := step_of_instr (w := w) lHead rg ct hB hlen hlHead (by rw [hHead]; trivial)
    have hex : matPowThresholdCatProgram.exec w ⟨lHead, rg, ct⟩ = ⟨lExit, rg, ct⟩ := by
      rw [exec_lt hHead]; simp [-List.getD_eq_getElem?_getD, hix, hbd]
    rw [hex] at hs
    exact ⟨rg, ct, hs, hB, hlen, fun _ _ => rfl, hCI, hRel_done ct hCI⟩
  | succ rem ih =>
    intro k rg ct hk hB hlen hbd hix hRI hCI
    have hlt : k < bound := by omega
    have hsH := step_of_instr (w := w) lHead rg ct hB hlen hlHead (by rw [hHead]; trivial)
    have hexH : matPowThresholdCatProgram.exec w ⟨lHead, rg, ct⟩ = ⟨lBody, rg, ct⟩ := by
      rw [exec_lt hHead]; simp [-List.getD_eq_getElem?_getD, hix, hbd, hlt]
    rw [hexH] at hsH
    obtain ⟨rg1, ct1, hrunB, hB1, hlen1, hreg1, hCI1, hstepRel⟩ :=
      hbody k hlt rg ct hB hlen hbd hix hRI hCI
    have hsI := step_of_instr (w := w) lInc rg1 ct1 hB1 hlen1 hlInc (by rw [hInc]; trivial)
    let rg2 := rg1.set idxReg (k + 1)
    have hexI : matPowThresholdCatProgram.exec w ⟨lInc, rg1, ct1⟩ = ⟨lHead, rg2, ct1⟩ := by
      rw [exec_assign hInc]
      simp [-List.getD_eq_getElem?_getD, hreg1 idxReg le_rfl, hix, rg2]
    rw [hexI] at hsI
    have hrg2_lt : ∀ i < idxReg, rg2.getD i 0 = rg.getD i 0 := fun i hi => by
      rw [getD_set_ne (by omega), hreg1 i (by omega)]
    obtain ⟨rg', ct', htail, hB', hlen', hreg', hCI', hRel'⟩ :=
      ih (k + 1) rg2 ct1 (by omega) (forall_mem_set_le hB1 (by omega)) (by simp [rg2, hlen1])
        (by rw [hrg2_lt boundReg hbound_lt, hbd]) (by rw [getD_set_eq (by omega)])
        (hRegInv rg rg2 hrg2_lt hRI) hCI1
    exact ⟨rg', ct', ((hsH.trans hrunB).trans hsI).trans htail, hB', hlen',
      fun i hi => by rw [hreg' i hi, hrg2_lt i hi], hCI', hstepRel ct' hRel'⟩

private theorem reaches_forLoop_init
    {w : List Bool} {B lInit lHead lBody lInc lExit idxReg boundReg bound : ℕ}
    (hlInit : lInit ≤ 117) (hlHead : lHead ≤ 117) (hlInc : lInc ≤ 117)
    (hInit : matPowThresholdCatProgram.instr lInit = .assign idxReg (const 0) lHead)
    (hHead : matPowThresholdCatProgram.instr lHead = .lt (reg idxReg) (reg boundReg) lBody lExit)
    (hInc : matPowThresholdCatProgram.instr lInc =
      .assign idxReg (add (reg idxReg) (const 1)) lHead)
    (hidx : idxReg < 28) (hbound_lt : boundReg < idxReg) (hboundB : bound ≤ B)
    (RegInv : List ℕ → Prop)
    (hRegInv : ∀ rg rg', (∀ i < idxReg, rg'.getD i 0 = rg.getD i 0) → RegInv rg → RegInv rg')
    (CatInv : List Bool → Prop)
    (Rel : ℕ → List Bool → List Bool → Prop)
    (hRel_done : ∀ ct, CatInv ct → Rel bound ct ct)
    (hbody : ∀ k < bound, ∀ rg ct,
      (∀ x ∈ rg, x ≤ B) → rg.length = 28 → rg.getD boundReg 0 = bound →
      rg.getD idxReg 0 = k → RegInv rg → CatInv ct →
      ∃ rg1 ct1,
        matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
          ⟨lBody, rg, ct⟩ ⟨lInc, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 28 ∧
        (∀ i ≤ idxReg, rg1.getD i 0 = rg.getD i 0) ∧
        CatInv ct1 ∧
        (∀ ct', Rel (k + 1) ct1 ct' → Rel k ct ct'))
    (rg : List ℕ) (ct : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 28) (hbd : rg.getD boundReg 0 = bound)
    (hRI : RegInv rg) (hCI : CatInv ct) :
    ∃ rg' ct',
      matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨lInit, rg, ct⟩ ⟨lExit, rg', ct'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 28 ∧
      (∀ i < idxReg, rg'.getD i 0 = rg.getD i 0) ∧
      CatInv ct' ∧ Rel 0 ct ct' := by
  have hs0 := step_of_instr (w := w) lInit rg ct hB hlen hlInit (by rw [hInit]; trivial)
  let rg0 := rg.set idxReg 0
  have hex0 : matPowThresholdCatProgram.exec w ⟨lInit, rg, ct⟩ = ⟨lHead, rg0, ct⟩ := by
    rw [exec_assign hInit]; simp [-List.getD_eq_getElem?_getD, rg0]
  rw [hex0] at hs0
  have hrg0_lt : ∀ i < idxReg, rg0.getD i 0 = rg.getD i 0 := fun i hi => getD_set_ne (by omega)
  obtain ⟨rg', ct', hloop, hB', hlen', hreg', hCI', hRel'⟩ :=
    reaches_forLoop hlHead hlInc hHead hInc hidx hbound_lt hboundB RegInv hRegInv CatInv Rel
      hRel_done hbody bound 0 rg0 ct (Nat.zero_add bound)
      (forall_mem_set_le hB (Nat.zero_le _)) (by simp [rg0, hlen])
      (by rw [hrg0_lt boundReg hbound_lt, hbd]) (by rw [getD_set_eq (by omega)])
      (hRegInv rg rg0 hrg0_lt hRI) hCI
  exact ⟨rg', ct', hs0.trans hloop, hB', hlen', fun i hi => by rw [hreg' i hi, hrg0_lt i hi],
    hCI', hRel'⟩

private theorem flipBitList_getD {cat : List Bool} {idx j : ℕ} (hidx : idx < cat.length) :
    (flipBitList cat idx).getD j false =
      if j = idx then !(cat.getD idx false) else cat.getD j false := by
  simp only [flipBitList, List.getElem?_eq_getElem hidx]
  by_cases hj : j = idx
  · subst hj
    simp [List.getD_eq_getElem?_getD, hidx]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj), hj]

private theorem entryBits_flip_self {n m : ℕ} {cat : List Bool} {r u v p : ℕ}
    (hp : p < m) (hidx : flatAddr n m r u v p < cat.length) :
    entryBits n m (flipBitList cat (flatAddr n m r u v p)) r u v =
      Function.update (entryBits n m cat r u v) ⟨p, hp⟩
        (!(entryBits n m cat r u v ⟨p, hp⟩)) := by
  funext b
  simp only [entryBits, flipBitList_getD hidx]
  by_cases hb : b.val = p
  · have hbe : b = ⟨p, hp⟩ := Fin.ext hb
    subst hbe; simp
  · have hne : flatAddr n m r u v b.val ≠ flatAddr n m r u v p := by
      unfold flatAddr; intro heq; exact hb (Nat.add_left_cancel heq)
    have hbe : b ≠ ⟨p, hp⟩ := fun h => hb (congrArg Fin.val h)
    simp [entryBits, hne, hbe, -List.getD_eq_getElem?_getD]

/-! ### Correctness of `rippleBlock`, `leafBlock`, and `addMulBlock` -/

private theorem reaches_rippleBlock {w : List Bool} {B base ret n d m dst u v : ℕ}
    (hcode : matPowThresholdCatProgram.CodeAt base (rippleBlock base ret))
    (hbase : base + 6 ≤ 117)
    (hdst : dst < 2 * d + 1) (hu : u < n) (hv : v < n) (hmB : m ≤ B)
    (sgn : Bool) :
    ∀ (rem p : ℕ) (regs : List ℕ) (cat : List Bool),
      p + rem = m →
      (∀ x ∈ regs, x ≤ B) → regs.length = 28 →
      regs.getD 0 0 = n → regs.getD 8 0 = m → regs.getD 18 0 = dst →
      regs.getD 21 0 = (if sgn then 1 else 0) →
      regs.getD 22 0 = u → regs.getD 23 0 = v → regs.getD 27 0 = p →
      (2 * d + 1) * n * n * m ≤ cat.length →
      ∃ regs' cat',
        matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
          ⟨base, regs, cat⟩ ⟨ret, regs', cat'⟩ ∧
        (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
        (∀ i ≠ 27, regs'.getD i 0 = regs.getD i 0) ∧
        cat'.length = cat.length ∧
        entryBits n m cat' dst u v =
          (if sgn then rippleAddBit m p else rippleSubBit m p) (entryBits n m cat dst u v) ∧
        (∀ idx, (∀ b < m, idx ≠ flatAddr n m dst u v b) →
          cat'.getD idx false = cat.getD idx false) := by
  have hi := fun i (h : i < 7) => hcode i (by simpa [rippleBlock] using h)
  have hi0 : matPowThresholdCatProgram.instr base = .lt (reg 27) (reg 8) (base + 1) ret := by
    simpa [rippleBlock] using hi 0 (by omega)
  have hi1 : matPowThresholdCatProgram.instr (base + 1) =
      .catRead (addrExpr (reg 18) (reg 22) (reg 23) (reg 27)) (base + 2) (base + 4) ret := by
    simpa [rippleBlock] using hi 1 (by omega)
  have hi2 : matPowThresholdCatProgram.instr (base + 2) =
      .catFlip (addrExpr (reg 18) (reg 22) (reg 23) (reg 27)) (base + 3) := by
    simpa [rippleBlock] using hi 2 (by omega)
  have hi3 : matPowThresholdCatProgram.instr (base + 3) =
      .lt (const 0) (reg 21) (base + 6) ret := by
    simpa [rippleBlock] using hi 3 (by omega)
  have hi4 : matPowThresholdCatProgram.instr (base + 4) =
      .catFlip (addrExpr (reg 18) (reg 22) (reg 23) (reg 27)) (base + 5) := by
    simpa [rippleBlock] using hi 4 (by omega)
  have hi5 : matPowThresholdCatProgram.instr (base + 5) =
      .lt (const 0) (reg 21) ret (base + 6) := by
    simpa [rippleBlock] using hi 5 (by omega)
  have hi6 : matPowThresholdCatProgram.instr (base + 6) =
      .assign 27 (add (reg 27) (const 1)) base := by
    simpa [rippleBlock] using hi 6 (by omega)
  intro rem
  induction rem with
  | zero =>
    intro p regs cat hp hB hlen h0 h8 h18 h21 h22 h23 h27 hclen
    have hpm_eq : p = m := by omega
    have hs0 := step_of_instr (w := w) base regs cat hB hlen (by omega) (by rw [hi0]; trivial)
    have hex : matPowThresholdCatProgram.exec w ⟨base, regs, cat⟩ = ⟨ret, regs, cat⟩ := by
      rw [exec_lt hi0]
      simp [-List.getD_eq_getElem?_getD, h27, h8, hpm_eq]
    rw [hex] at hs0
    refine ⟨regs, cat, hs0, hB, hlen, fun _ _ => rfl, rfl, ?_, fun _ _ => rfl⟩
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [rippleSubBit.eq_1]; simp [hpm_eq]
    · simp only [↓reduceIte]; rw [rippleAddBit.eq_1]; simp [hpm_eq]
  | succ rem ih =>
    intro p regs cat hp hB hlen h0 h8 h18 h21 h22 h23 h27 hclen
    have hpm : p < m := by omega
    have haddr_lt : flatAddr n m dst u v p < cat.length :=
      (flatAddr_lt hdst hu hv hpm).trans_le hclen
    have ha_eval : (addrExpr (reg 18) (reg 22) (reg 23) (reg 27)).eval regs =
        flatAddr n m dst u v p := by
      simp [addrExpr, flatAddr, -List.getD_eq_getElem?_getD, h18, h22, h23, h27, h0, h8]
    have hs0 := step_of_instr (w := w) base regs cat hB hlen (by omega) (by rw [hi0]; trivial)
    have hex0 : matPowThresholdCatProgram.exec w ⟨base, regs, cat⟩ = ⟨base + 1, regs, cat⟩ := by
      rw [exec_lt hi0]
      simp [-List.getD_eq_getElem?_getD, h27, h8, hpm]
    rw [hex0] at hs0
    let oldBit := cat.getD (flatAddr n m dst u v p) false
    have hcat_get : cat[flatAddr n m dst u v p]? = some oldBit := by
      simp [oldBit, List.getD_eq_getElem?_getD, haddr_lt]
    let cat1 := flipBitList cat (flatAddr n m dst u v p)
    have hcat1_len : cat1.length = cat.length := length_flipBitList _ _
    have hcat1_other : ∀ idx, (∀ b < m, idx ≠ flatAddr n m dst u v b) →
        cat1.getD idx false = cat.getD idx false := fun idx hidx => by
      simp [cat1, -List.getD_eq_getElem?_getD, flipBitList_getD haddr_lt, hidx p hpm]
    have hcat1_entry : entryBits n m cat1 dst u v =
        Function.update (entryBits n m cat dst u v) ⟨p, hpm⟩ (!oldBit) :=
      entryBits_flip_self hpm haddr_lt
    have hcont : matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨base, regs, cat⟩ ⟨base + 6, regs, cat1⟩ →
        oldBit = sgn →
        ∃ regs' cat',
          matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
            ⟨base, regs, cat⟩ ⟨ret, regs', cat'⟩ ∧
          (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
          (∀ i ≠ 27, regs'.getD i 0 = regs.getD i 0) ∧
          cat'.length = cat.length ∧
          entryBits n m cat' dst u v =
            (if sgn then rippleAddBit m p else rippleSubBit m p) (entryBits n m cat dst u v) ∧
          (∀ idx, (∀ b < m, idx ≠ flatAddr n m dst u v b) →
            cat'.getD idx false = cat.getD idx false) := by
      intro hto6 heq_s
      have hs6 := step_of_instr (w := w) (base + 6) regs cat1 hB hlen (by omega)
        (by rw [hi6]; trivial)
      let regs1 := regs.set 27 (p + 1)
      have hex6 : matPowThresholdCatProgram.exec w ⟨base + 6, regs, cat1⟩ =
          ⟨base, regs1, cat1⟩ := by
        rw [exec_assign hi6]; simp [-List.getD_eq_getElem?_getD, h27, regs1]
      rw [hex6] at hs6
      obtain ⟨regs', cat', hrest, hB', hlen', hreg', hclen', hent', hoth'⟩ :=
        ih (p + 1) regs1 cat1 (by omega) (forall_mem_set_le hB (by omega))
          (by simp [regs1, hlen])
          (by rw [getD_set_ne (by decide), h0]) (by rw [getD_set_ne (by decide), h8])
          (by rw [getD_set_ne (by decide), h18]) (by rw [getD_set_ne (by decide), h21])
          (by rw [getD_set_ne (by decide), h22]) (by rw [getD_set_ne (by decide), h23])
          (by rw [getD_set_eq (by omega)]) (by omega)
      refine ⟨regs', cat', hto6.trans (hs6.trans hrest), hB', hlen',
        fun i hi => by rw [hreg' i hi, getD_set_ne hi.symm], hclen'.trans hcat1_len, ?_,
        fun idx hidx => (hoth' idx hidx).trans (hcat1_other idx hidx)⟩
      have hob : entryBits n m cat dst u v ⟨p, hpm⟩ = sgn := heq_s
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hent' ⊢
        rw [hent', hcat1_entry]
        conv_rhs => rw [rippleSubBit.eq_1]
        simp [hpm, hob, heq_s]
      · simp only [↓reduceIte] at hent' ⊢
        rw [hent', hcat1_entry]
        conv_rhs => rw [rippleAddBit.eq_1]
        simp [hpm, hob, heq_s]
    have hs1 := step_of_instr (w := w) (base + 1) regs cat hB hlen (by omega)
      (by rw [hi1]; trivial)
    cases hold : oldBit
    · have hex1 : matPowThresholdCatProgram.exec w ⟨base + 1, regs, cat⟩ =
          ⟨base + 4, regs, cat⟩ := by
        rw [exec_catRead hi1]; simp [ha_eval, hcat_get, hold]
      rw [hex1] at hs1
      have hs4 := step_of_instr (w := w) (base + 4) regs cat hB hlen (by omega)
        (by rw [hi4]; trivial)
      have hex4 : matPowThresholdCatProgram.exec w ⟨base + 4, regs, cat⟩ =
          ⟨base + 5, regs, cat1⟩ := by
        rw [exec_catFlip hi4, ha_eval]
      rw [hex4] at hs4
      have hs5 := step_of_instr (w := w) (base + 5) regs cat1 hB hlen (by omega)
        (by rw [hi5]; trivial)
      cases sgn
      · have hex5 : matPowThresholdCatProgram.exec w ⟨base + 5, regs, cat1⟩ =
            ⟨base + 6, regs, cat1⟩ := by
          rw [exec_lt hi5]; simp [-List.getD_eq_getElem?_getD, h21]
        rw [hex5] at hs5
        exact hcont (((hs0.trans hs1).trans hs4).trans hs5) hold
      · have hex5 : matPowThresholdCatProgram.exec w ⟨base + 5, regs, cat1⟩ =
            ⟨ret, regs, cat1⟩ := by
          rw [exec_lt hi5]; simp [-List.getD_eq_getElem?_getD, h21]
        rw [hex5] at hs5
        refine ⟨regs, cat1, ((hs0.trans hs1).trans hs4).trans hs5,
          hB, hlen, fun _ _ => rfl, hcat1_len, ?_, hcat1_other⟩
        simp only [↓reduceIte]
        rw [hcat1_entry]
        conv_rhs => rw [rippleAddBit.eq_1]
        have hob : entryBits n m cat dst u v ⟨p, hpm⟩ = false := hold
        simp [hpm, hob, hold]
    · have hex1 : matPowThresholdCatProgram.exec w ⟨base + 1, regs, cat⟩ =
          ⟨base + 2, regs, cat⟩ := by
        rw [exec_catRead hi1]; simp [ha_eval, hcat_get, hold]
      rw [hex1] at hs1
      have hs2 := step_of_instr (w := w) (base + 2) regs cat hB hlen (by omega)
        (by rw [hi2]; trivial)
      have hex2 : matPowThresholdCatProgram.exec w ⟨base + 2, regs, cat⟩ =
          ⟨base + 3, regs, cat1⟩ := by
        rw [exec_catFlip hi2, ha_eval]
      rw [hex2] at hs2
      have hs3 := step_of_instr (w := w) (base + 3) regs cat1 hB hlen (by omega)
        (by rw [hi3]; trivial)
      cases sgn
      · have hex3 : matPowThresholdCatProgram.exec w ⟨base + 3, regs, cat1⟩ =
            ⟨ret, regs, cat1⟩ := by
          rw [exec_lt hi3]; simp [-List.getD_eq_getElem?_getD, h21]
        rw [hex3] at hs3
        refine ⟨regs, cat1, ((hs0.trans hs1).trans hs2).trans hs3,
          hB, hlen, fun _ _ => rfl, hcat1_len, ?_, hcat1_other⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hcat1_entry]
        conv_rhs => rw [rippleSubBit.eq_1]
        have hob : entryBits n m cat dst u v ⟨p, hpm⟩ = true := hold
        simp [hpm, hob, hold]
      · have hex3 : matPowThresholdCatProgram.exec w ⟨base + 3, regs, cat1⟩ =
            ⟨base + 6, regs, cat1⟩ := by
          rw [exec_lt hi3]; simp [-List.getD_eq_getElem?_getD, h21]
        rw [hex3] at hs3
        exact hcont (((hs0.trans hs1).trans hs2).trans hs3) hold

private theorem codeAt_ripple85 : matPowThresholdCatProgram.CodeAt 85 (rippleBlock 85 81) := by
  intro i hi
  simp only [rippleBlock, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega

private theorem codeAt_ripple110 : matPowThresholdCatProgram.CodeAt 110 (rippleBlock 110 109) := by
  intro i hi
  simp only [rippleBlock, List.length_cons, List.length_nil] at hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega

/-- Leaf matrix addition block (`74 → 73`): adds `signedOne sgn * I.toMatrix (ZMod (2 ^ m))` to
matrix register `dst`, preserving all other matrix registers, tail bits, and registers `< 22`. -/
private theorem reaches_leafBlock (I : MatPowThresholdInstance) {B d m dst : ℕ}
    (hdst : dst < 2 * d + 1) (hnB : I.n ≤ B) (hmB : m ≤ B) (h1B : 1 ≤ B) (sgn : Bool)
    (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28)
    (h0 : regs.getD 0 0 = I.n) (h5 : regs.getD 5 0 = I.headerLen)
    (h8 : regs.getD 8 0 = m) (h18 : regs.getD 18 0 = dst)
    (h21 : regs.getD 21 0 = (if sgn then 1 else 0))
    (hclen : (2 * d + 1) * I.n * I.n * m ≤ cat.length) :
    ∃ regs' cat',
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨74, regs, cat⟩ ⟨73, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 22, regs'.getD i 0 = regs.getD i 0) ∧
      cat'.length = cat.length ∧
      decodeMats I.n d m cat' =
        Function.update (decodeMats I.n d m cat) ⟨dst, hdst⟩
          (decodeMats I.n d m cat ⟨dst, hdst⟩ + signedOne sgn * I.toMatrix (ZMod (2 ^ m))) ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  let A : Matrix (Fin I.n) (Fin I.n) (ZMod (2 ^ m)) := I.toMatrix (ZMod (2 ^ m))
  let LeafInv (rg : List ℕ) : Prop :=
    rg.getD 5 0 = I.headerLen ∧ rg.getD 8 0 = m ∧
      rg.getD 18 0 = dst ∧ rg.getD 21 0 = (if sgn then 1 else 0)
  let CatOk (ct : List Bool) : Prop := (2 * d + 1) * I.n * I.n * m ≤ ct.length
  let URel (u : ℕ) (ct ct' : List Bool) : Prop :=
    ct'.length = ct.length ∧
      (∀ r' : Fin (2 * d + 1), ∀ u' v' : Fin I.n,
        decodeMats I.n d m ct' r' u' v' =
          decodeMats I.n d m ct r' u' v' +
            if r'.val = dst ∧ u ≤ u'.val then signedOne sgn * A u' v' else 0) ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx → ct'.getD idx false = ct.getD idx false)
  -- Helper: single bit-check step at label 79 → 81 for bit c ∈ {0, 1} of entry (u, v)
  have hbitStep : ∀ (u v : ℕ) (hu : u < I.n) (hv : v < I.n) (c : Fin 2)
      (rg : List ℕ) (ct : List Bool),
      (∀ x ∈ rg, x ≤ B) → rg.length = 28 → rg.getD 0 0 = I.n →
      LeafInv rg → rg.getD 22 0 = u → rg.getD 23 0 = v → rg.getD 24 0 = c.val →
      CatOk ct →
      ∃ rg1 ct1,
        matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
          ⟨79, rg, ct⟩ ⟨81, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 28 ∧
        (∀ i ≤ 24, rg1.getD i 0 = rg.getD i 0) ∧
        ct1.length = ct.length ∧
        (∀ r' : Fin (2 * d + 1), ∀ u' v' : Fin I.n,
          decodeMats I.n d m ct1 r' u' v' =
            decodeMats I.n d m ct r' u' v' +
              if r'.val = dst ∧ u'.val = u ∧ v'.val = v then
                if decide (c.val < (I.entry ⟨u, hu⟩ ⟨v, hv⟩).val) then signedOne sgn else 0
              else 0) ∧
        (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx →
          ct1.getD idx false = ct.getD idx false) := by
    intro u v hu hv c rg ct hB_ hlen_ h0_ ⟨h5_, h8_, h18_, h21_⟩ h22_ h23_ h24_ hCI
    have hs79 := step_of_instr (w := I.encode) 79 rg ct hB_ hlen_ (by omega) trivial
    have hread := I.getElem?_encode_entry ⟨u, hu⟩ ⟨v, hv⟩ c
    have haddr : (add (reg 5) (add (mul (const 2) (add (mul (reg 22) (reg 0)) (reg 23)))
        (reg 24))).eval rg = I.headerLen + (2 * (u * I.n + v) + c.val) := by
      simp [-List.getD_eq_getElem?_getD, h5_, h22_, h0_, h23_, h24_]
    cases hbit : decide (c.val < (I.entry ⟨u, hu⟩ ⟨v, hv⟩).val)
    · have hex79 : matPowThresholdCatProgram.exec I.encode ⟨79, rg, ct⟩ = ⟨81, rg, ct⟩ := by
        rw [exec_inRead (show matPowThresholdCatProgram.instr 79 = _ from rfl), haddr, hread, hbit]
      rw [hex79] at hs79
      exact ⟨rg, ct, hs79, hB_, hlen_, fun _ _ => rfl, rfl, fun _ _ _ => by simp, fun _ _ => rfl⟩
    · have hex79 : matPowThresholdCatProgram.exec I.encode ⟨79, rg, ct⟩ = ⟨80, rg, ct⟩ := by
        rw [exec_inRead (show matPowThresholdCatProgram.instr 79 = _ from rfl), haddr, hread, hbit]
      rw [hex79] at hs79
      have hs80 := step_of_instr (w := I.encode) 80 rg ct hB_ hlen_ (by omega) trivial
      let rg0 := rg.set 27 0
      have hex80 : matPowThresholdCatProgram.exec I.encode ⟨80, rg, ct⟩ = ⟨85, rg0, ct⟩ := by
        rw [exec_assign (show matPowThresholdCatProgram.instr 80 = _ from rfl)]
        simp [-List.getD_eq_getElem?_getD, rg0]
      rw [hex80] at hs80
      obtain ⟨rgB, ctB, hrip, hBB, hlenB, hregB, hclB, hentB, hothB⟩ :=
        reaches_rippleBlock (w := I.encode) codeAt_ripple85 (by omega) hdst hu hv hmB sgn
          m 0 rg0 ct (by omega) (forall_mem_set_le hB_ (Nat.zero_le _)) (by simp [rg0, hlen_])
          (by rw [getD_set_ne (by decide), h0_]) (by rw [getD_set_ne (by decide), h8_])
          (by rw [getD_set_ne (by decide), h18_]) (by rw [getD_set_ne (by decide), h21_])
          (by rw [getD_set_ne (by decide), h22_]) (by rw [getD_set_ne (by decide), h23_])
          (by rw [getD_set_eq (by omega)]) hCI
      refine ⟨rgB, ctB, (hs79.trans hs80).trans hrip, hBB, hlenB,
        fun i hi => by rw [hregB i (by omega), getD_set_ne (by omega)], hclB,
        fun r' u' v' => ?_, fun idx hidx => hothB idx fun b hb =>
          ne_of_gt ((flatAddr_lt hdst hu hv hb).trans_le hidx)⟩
      by_cases hmeq : r'.val = dst ∧ u'.val = u ∧ v'.val = v
      · rcases hmeq with ⟨hr', hu', hv'⟩
        simp only [hr', hu', hv', and_self, ↓reduceIte, decodeMats, Matrix.of_apply]
        rw [hentB]
        cases sgn
        · simp [ofBits_rippleSubBit, sub_eq_add_neg]
        · simp [ofBits_rippleAddBit]
      · simp only [hmeq, ↓reduceIte, add_zero, decodeMats, Matrix.of_apply]
        congr 1; funext b
        exact hothB _ fun b' hb' heq => by
          obtain ⟨h1, h2, h3, _⟩ := flatAddr_inj u'.isLt v'.isLt b.isLt hu hv hb' heq
          exact hmeq ⟨h1, h2, h3⟩
  obtain ⟨regs', cat', hout, hB', hlen', hreg', _, hcl', hmat', hoth'⟩ :=
    reaches_forLoop_init (w := I.encode) (B := B) (lInit := 74) (lHead := 75) (lBody := 76)
      (lInc := 84) (lExit := 73) (idxReg := 22) (boundReg := 0) (bound := I.n)
      (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega) hnB
      LeafInv (fun _ _ heq ⟨h5_, h8_, h18_, h21_⟩ =>
        ⟨by rw [heq 5 (by omega), h5_], by rw [heq 8 (by omega), h8_],
         by rw [heq 18 (by omega), h18_], by rw [heq 21 (by omega), h21_]⟩)
      CatOk URel
      (fun ct _ => ⟨rfl, fun _ _ _ => by simp [show ∀ u' : Fin I.n, ¬ (I.n ≤ u'.val) by omega],
        fun _ _ => rfl⟩)
      (fun u hu rg ct hB_ hlen_ h0_ h22_ hLI hCI => by
        let VRel (v : ℕ) (ct1 ct2 : List Bool) : Prop :=
          ct2.length = ct1.length ∧
            (∀ r' : Fin (2 * d + 1), ∀ u' v' : Fin I.n,
              decodeMats I.n d m ct2 r' u' v' =
                decodeMats I.n d m ct1 r' u' v' +
                  if r'.val = dst ∧ u'.val = u ∧ v ≤ v'.val then
                    signedOne sgn * A u' v'
                  else 0) ∧
            (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx →
              ct2.getD idx false = ct1.getD idx false)
        obtain ⟨rg1, ct1, hv_run, hB1, hlen1, hreg1, hCI1, hcl1, hmat1, hoth1⟩ :=
          reaches_forLoop_init (w := I.encode) (B := B) (lInit := 76) (lHead := 77) (lBody := 78)
            (lInc := 83) (lExit := 84) (idxReg := 23) (boundReg := 0) (bound := I.n)
            (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega) hnB
            (fun r => LeafInv r ∧ r.getD 22 0 = u)
            (fun _ _ heq ⟨⟨h5_, h8_, h18_, h21_⟩, hu_⟩ =>
              ⟨⟨by rw [heq 5 (by omega), h5_], by rw [heq 8 (by omega), h8_],
                by rw [heq 18 (by omega), h18_], by rw [heq 21 (by omega), h21_]⟩,
               by rw [heq 22 (by omega), hu_]⟩)
            CatOk VRel
            (fun ct1 _ => ⟨rfl, fun _ _ _ => by
                simp [show ∀ v' : Fin I.n, ¬ (I.n ≤ v'.val) by omega], fun _ _ => rfl⟩)
            (fun v hvn rgV ctV hBV hlenV h0V h23V ⟨hLIV, h22V⟩ hCIV => by
              -- 78: c := 0; run bit 0 (79 → 81); 81→82 (c := 1); run bit 1 (79 → 81); 81→83
              have hs78 := step_of_instr (w := I.encode) 78 rgV ctV hBV hlenV (by omega) trivial
              let rgC0 := rgV.set 24 0
              have hex78 : matPowThresholdCatProgram.exec I.encode ⟨78, rgV, ctV⟩ =
                  ⟨79, rgC0, ctV⟩ := by
                rw [exec_assign (show matPowThresholdCatProgram.instr 78 = _ from rfl)]
                simp [-List.getD_eq_getElem?_getD, rgC0]
              rw [hex78] at hs78
              have hBC0 : ∀ x ∈ rgC0, x ≤ B := forall_mem_set_le hBV (Nat.zero_le _)
              have hlenC0 : rgC0.length = 28 := by simp [rgC0, hlenV]
              obtain ⟨rgA, ctA, hb0, hBA, hlenA, hregA, hclA, hmatA, hothA⟩ :=
                hbitStep u v hu hvn 0 rgC0 ctV hBC0 hlenC0
                  (by rw [getD_set_ne (by decide), h0V])
                  ⟨by rw [getD_set_ne (by decide), hLIV.1],
                   by rw [getD_set_ne (by decide), hLIV.2.1],
                   by rw [getD_set_ne (by decide), hLIV.2.2.1],
                   by rw [getD_set_ne (by decide), hLIV.2.2.2]⟩
                  (by rw [getD_set_ne (by decide), h22V])
                  (by rw [getD_set_ne (by decide), h23V])
                  (by rw [getD_set_eq (by omega)]; rfl) hCIV
              have hrgA_lt24 : ∀ i < 24, rgA.getD i 0 = rgV.getD i 0 := fun i hi => by
                rw [hregA i (by omega), getD_set_ne (by omega)]
              have hrgA_24 : rgA.getD 24 0 = 0 := by
                rw [hregA 24 le_rfl, getD_set_eq (by omega)]
              have hs81a := step_of_instr (w := I.encode) 81 rgA ctA hBA hlenA (by omega) trivial
              have hex81a : matPowThresholdCatProgram.exec I.encode ⟨81, rgA, ctA⟩ =
                  ⟨82, rgA, ctA⟩ := by
                rw [exec_lt (show matPowThresholdCatProgram.instr 81 = _ from rfl)]
                simp [-List.getD_eq_getElem?_getD, hrgA_24]
              rw [hex81a] at hs81a
              have hs82 := step_of_instr (w := I.encode) 82 rgA ctA hBA hlenA (by omega) trivial
              let rgC1 := rgA.set 24 1
              have hex82 : matPowThresholdCatProgram.exec I.encode ⟨82, rgA, ctA⟩ =
                  ⟨79, rgC1, ctA⟩ := by
                rw [exec_assign (show matPowThresholdCatProgram.instr 82 = _ from rfl)]
                simp [-List.getD_eq_getElem?_getD, rgC1]
              rw [hex82] at hs82
              have hBC1 : ∀ x ∈ rgC1, x ≤ B := forall_mem_set_le hBA h1B
              have hlenC1 : rgC1.length = 28 := by simp [rgC1, hlenA]
              obtain ⟨rgB, ctB, hb1, hBB, hlenB, hregB, hclB, hmatB, hothB⟩ :=
                hbitStep u v hu hvn 1 rgC1 ctA hBC1 hlenC1
                  (by rw [getD_set_ne (by decide), hrgA_lt24 0 (by omega), h0V])
                  ⟨by rw [getD_set_ne (by decide), hrgA_lt24 5 (by omega), hLIV.1],
                   by rw [getD_set_ne (by decide), hrgA_lt24 8 (by omega), hLIV.2.1],
                   by rw [getD_set_ne (by decide), hrgA_lt24 18 (by omega), hLIV.2.2.1],
                   by rw [getD_set_ne (by decide), hrgA_lt24 21 (by omega), hLIV.2.2.2]⟩
                  (by rw [getD_set_ne (by decide), hrgA_lt24 22 (by omega), h22V])
                  (by rw [getD_set_ne (by decide), hrgA_lt24 23 (by omega), h23V])
                  (by rw [getD_set_eq (by omega)]; rfl)
                  (by dsimp only [CatOk] at hCIV ⊢; rw [hclA]; exact hCIV)
              have hrgB_24 : rgB.getD 24 0 = 1 := by
                rw [hregB 24 le_rfl, getD_set_eq (by omega)]
              have hs81b := step_of_instr (w := I.encode) 81 rgB ctB hBB hlenB (by omega) trivial
              have hex81b : matPowThresholdCatProgram.exec I.encode ⟨81, rgB, ctB⟩ =
                  ⟨83, rgB, ctB⟩ := by
                rw [exec_lt (show matPowThresholdCatProgram.instr 81 = _ from rfl)]
                simp [-List.getD_eq_getElem?_getD, hrgB_24]
              rw [hex81b] at hs81b
              refine ⟨rgB, ctB, ((((hs78.trans hb0).trans hs81a).trans hs82).trans hb1).trans hs81b,
                hBB, hlenB,
                fun i hi => by
                  rw [hregB i (by omega), getD_set_ne (by omega), hrgA_lt24 i (by omega)],
                by dsimp only [CatOk] at hCIV ⊢; rw [hclB, hclA]; exact hCIV,
                fun ct' ⟨hcl', hmat', hoth'⟩ =>
                  ⟨hcl'.trans (hclB.trans hclA), fun r' u' v' => ?_,
                    fun idx hidx => ((hoth' idx hidx).trans (hothB idx hidx)).trans
                      (hothA idx hidx)⟩⟩
              rw [hmat', hmatB, hmatA, add_assoc, add_assoc]
              congr 1
              by_cases hru : r'.val = dst ∧ u'.val = u
              · rcases hru with ⟨hr', hu'⟩
                by_cases hveq : v'.val = v
                · have hu'e : u' = ⟨u, hu⟩ := Fin.ext hu'
                  have hv'e : v' = ⟨v, hvn⟩ := Fin.ext hveq
                  subst hu'e hv'e
                  simp only [hr', true_and, le_refl, ↓reduceIte, show ¬ (v + 1 ≤ v) by omega,
                    add_zero, Fin.val_zero, Fin.val_one]
                  have he : (I.entry ⟨u, hu⟩ ⟨v, hvn⟩).val < 3 := (I.entry ⟨u, hu⟩ ⟨v, hvn⟩).isLt
                  change (if decide (0 < (I.entry ⟨u, hu⟩ ⟨v, hvn⟩).val) then signedOne sgn
                      else 0) +
                    (if decide (1 < (I.entry ⟨u, hu⟩ ⟨v, hvn⟩).val) then signedOne sgn else 0) =
                    signedOne sgn * ((I.entry ⟨u, hu⟩ ⟨v, hvn⟩).val : ZMod (2 ^ m))
                  rcases hval : (I.entry ⟨u, hu⟩ ⟨v, hvn⟩).val with _ | _ | _ | k
                  · simp
                  · simp
                  · simp [mul_two]
                  · omega
                · simp only [hr', hu', hveq, and_false, ↓reduceIte, zero_add, true_and]
                  split_ifs <;> first | omega | rfl
              · rw [not_and_or] at hru; rcases hru with h | h <;> simp [h])
            rg ct hB_ hlen_ h0_ ⟨hLI, h22_⟩ hCI
        refine ⟨rg1, ct1, hv_run, hB1, hlen1, fun i hi => hreg1 i (by omega), hCI1,
          fun ct' ⟨hcl', hmat', hoth'⟩ =>
            ⟨hcl'.trans hcl1, fun r' u' v' => ?_,
              fun idx hidx => (hoth' idx hidx).trans (hoth1 idx hidx)⟩⟩
        rw [hmat', hmat1, add_assoc]; congr 1
        by_cases hr' : r'.val = dst
        · simp only [hr', true_and]; split_ifs <;> first | omega | simp
        · simp [hr'])
      regs cat hB hlen h0 ⟨h5, h8, h18, h21⟩ hclen
  refine ⟨regs', cat', hout, hB', hlen', hreg', hcl', ?_, hoth'⟩
  funext r'; ext u' v'
  rw [hmat' r' u' v']
  by_cases hr' : r' = ⟨dst, hdst⟩
  · subst hr'; cases sgn <;> simp [signedOne, A]
  · have : r'.val ≠ dst := fun h => hr' (Fin.ext h)
    simp [hr', this]

/-- Matrix multiply-accumulate block (`92 → 46`): adds `signedOne sgn * (S regA * S regB)` into
matrix register `dst` (for `dst ≠ regA`, `dst ≠ regB`), preserving registers `< 22`. -/
private theorem reaches_addMulBlock {w : List Bool} {B n d m dst regA regB : ℕ}
    (hdst : dst < 2 * d + 1) (ha : regA < 2 * d + 1) (hb : regB < 2 * d + 1)
    (hda : dst ≠ regA) (hdb : dst ≠ regB) (hnB : n ≤ B) (hm2B : 2 * m ≤ B) (sgn : Bool)
    (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28)
    (h0 : regs.getD 0 0 = n) (h8 : regs.getD 8 0 = m) (h18 : regs.getD 18 0 = dst)
    (h19 : regs.getD 19 0 = regA) (h20 : regs.getD 20 0 = regB)
    (h21 : regs.getD 21 0 = (if sgn then 1 else 0))
    (hclen : (2 * d + 1) * n * n * m ≤ cat.length) :
    ∃ regs' cat',
      matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨92, regs, cat⟩ ⟨46, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 22, regs'.getD i 0 = regs.getD i 0) ∧
      cat'.length = cat.length ∧
      decodeMats n d m cat' =
        Function.update (decodeMats n d m cat) ⟨dst, hdst⟩
          (decodeMats n d m cat ⟨dst, hdst⟩ +
            signedOne sgn *
              (decodeMats n d m cat ⟨regA, ha⟩ * decodeMats n d m cat ⟨regB, hb⟩)) ∧
      (∀ idx, (2 * d + 1) * n * n * m ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  have hmB : m ≤ B := by omega
  let BaseInv (rg : List ℕ) : Prop :=
    rg.getD 0 0 = n ∧ rg.getD 8 0 = m ∧ rg.getD 18 0 = dst ∧
      rg.getD 19 0 = regA ∧ rg.getD 20 0 = regB ∧ rg.getD 21 0 = (if sgn then 1 else 0)
  have hBaseInv : ∀ {k : ℕ}, 22 ≤ k → ∀ rg rg',
      (∀ i < k, rg'.getD i 0 = rg.getD i 0) → BaseInv rg → BaseInv rg' :=
    fun hk _ _ heq ⟨h0_, h8_, h18_, h19_, h20_, h21_⟩ =>
      ⟨by rw [heq 0 (by omega), h0_], by rw [heq 8 (by omega), h8_],
       by rw [heq 18 (by omega), h18_], by rw [heq 19 (by omega), h19_],
       by rw [heq 20 (by omega), h20_], by rw [heq 21 (by omega), h21_]⟩
  let CatOk (ct : List Bool) : Prop := (2 * d + 1) * n * n * m ≤ ct.length
  let OnlyDst (u v : ℕ) (ct ct' : List Bool) : Prop :=
    ∀ idx, (∀ b < m, idx ≠ flatAddr n m dst u v b) → ct'.getD idx false = ct.getD idx false
  have hentry_pres : ∀ {u v r' u' v' : ℕ} {ct ct' : List Bool},
      u < n → v < n → u' < n → v' < n → r' ≠ dst → OnlyDst u v ct ct' →
      entryBits n m ct' r' u' v' = entryBits n m ct r' u' v' := by
    intro u v r' u' v' ct ct' hu hv hu' hv' hne hoth
    funext b
    exact hoth _ fun b' hb' heq => by
      obtain ⟨hr, _, _, _⟩ := flatAddr_inj hu' hv' b.isLt hu hv hb' heq
      exact hne hr
  have hmat_pres : ∀ {u v r' : ℕ} (hr' : r' < 2 * d + 1) {ct ct' : List Bool},
      u < n → v < n → r' ≠ dst → OnlyDst u v ct ct' →
      decodeMats n d m ct' ⟨r', hr'⟩ = decodeMats n d m ct ⟨r', hr'⟩ := by
    intro u v r' hr' ct ct' hu hv hne hoth
    ext u' v'; simp only [decodeMats, Matrix.of_apply]
    rw [hentry_pres hu hv u'.isLt v'.isLt hne hoth]
  let loopBJ (u v wk bi : ℕ) (hu : u < n) (hv : v < n) (hwk : wk < n) (hbi : bi < m) :=
    reaches_forLoop_init (w := w) (B := B) (lInit := 101) (lHead := 102) (lBody := 107)
      (lInc := 109) (lExit := 103) (idxReg := 26) (boundReg := 8) (bound := m)
      (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega) hmB
      (fun r => BaseInv r ∧ r.getD 22 0 = u ∧ r.getD 23 0 = v ∧
        r.getD 24 0 = wk ∧ r.getD 25 0 = bi)
      (fun rg rg' heq ⟨hBI, h22, h23, h24, h25⟩ =>
        ⟨hBaseInv (by omega) rg rg' heq hBI, by rw [heq 22 (by omega), h22],
         by rw [heq 23 (by omega), h23], by rw [heq 24 (by omega), h24],
         by rw [heq 25 (by omega), h25]⟩)
      CatOk
      (fun bj ct ct' => ct'.length = ct.length ∧ OnlyDst u v ct ct' ∧
        ofBits (entryBits n m ct' dst u v) =
          ofBits (entryBits n m ct dst u v) +
            ∑ j : Fin m, if bj ≤ j.val then
              (if entryBits n m ct regB wk v j = true then
                signedOne sgn * (2 ^ (bi + j.val) : ZMod (2 ^ m)) else 0)
            else 0)
      (fun ct _ => ⟨rfl, fun _ _ => rfl, by
        simp [show ∀ j : Fin m, ¬ (m ≤ j.val) by omega]⟩)
      (fun bj hbjm rg ct hB_ hlen_ h8_ h26_
          ⟨⟨h0_, _, h18_, _, h20_, h21_⟩, h22_, h23_, h24_, h25_⟩ hCI => by
        have hs107 := step_of_instr (w := w) 107 rg ct hB_ hlen_ (by omega) trivial
        have hblt : flatAddr n m regB wk v bj < ct.length :=
          (flatAddr_lt hb hwk hv hbjm).trans_le hCI
        let bbit := entryBits n m ct regB wk v ⟨bj, hbjm⟩
        have hgetB : ct[flatAddr n m regB wk v bj]? = some bbit := by
          simp [bbit, entryBits, List.getD_eq_getElem?_getD, hblt]
        have ha107 : (addrExpr (reg 20) (reg 24) (reg 23) (reg 26)).eval rg =
            flatAddr n m regB wk v bj := by
          simp [addrExpr, flatAddr, -List.getD_eq_getElem?_getD, h20_, h24_, h0_, h23_, h8_, h26_]
        have hstep1 : ∃ rg1 ct1,
            matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
              ⟨107, rg, ct⟩ ⟨109, rg1, ct1⟩ ∧
            (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 28 ∧
            (∀ i ≤ 26, rg1.getD i 0 = rg.getD i 0) ∧
            ct1.length = ct.length ∧ OnlyDst u v ct ct1 ∧
            ofBits (entryBits n m ct1 dst u v) =
              ofBits (entryBits n m ct dst u v) +
                (if bbit = true then signedOne sgn * (2 ^ (bi + bj) : ZMod (2 ^ m)) else 0) := by
          cases hbb : bbit
          · have hex107 : matPowThresholdCatProgram.exec w ⟨107, rg, ct⟩ = ⟨109, rg, ct⟩ := by
              rw [exec_catRead (show matPowThresholdCatProgram.instr 107 = _ from rfl)]
              simp [ha107, hgetB, hbb]
            rw [hex107] at hs107
            exact ⟨rg, ct, hs107, hB_, hlen_, fun _ _ => rfl, rfl, fun _ _ => rfl, by simp⟩
          · have hex107 : matPowThresholdCatProgram.exec w ⟨107, rg, ct⟩ = ⟨108, rg, ct⟩ := by
              rw [exec_catRead (show matPowThresholdCatProgram.instr 107 = _ from rfl)]
              simp [ha107, hgetB, hbb]
            rw [hex107] at hs107
            have hs108 := step_of_instr (w := w) 108 rg ct hB_ hlen_ (by omega) trivial
            let rg0 := rg.set 27 (bi + bj)
            have hex108 : matPowThresholdCatProgram.exec w ⟨108, rg, ct⟩ = ⟨110, rg0, ct⟩ := by
              rw [exec_assign (show matPowThresholdCatProgram.instr 108 = _ from rfl)]
              simp [-List.getD_eq_getElem?_getD, h25_, h26_, rg0]
            rw [hex108] at hs108
            by_cases hsum : bi + bj < m
            · obtain ⟨rg1, ct1, hrip, hB1, hlen1, hreg1, hcl1, hent1, hoth1⟩ :=
                reaches_rippleBlock (w := w) codeAt_ripple110 (by omega) hdst hu hv hmB sgn
                  (m - (bi + bj)) (bi + bj) rg0 ct (by omega)
                  (forall_mem_set_le hB_ (by omega)) (by simp [rg0, hlen_])
                  (by rw [getD_set_ne (by decide), h0_]) (by rw [getD_set_ne (by decide), h8_])
                  (by rw [getD_set_ne (by decide), h18_]) (by rw [getD_set_ne (by decide), h21_])
                  (by rw [getD_set_ne (by decide), h22_]) (by rw [getD_set_ne (by decide), h23_])
                  (by rw [getD_set_eq (by omega)]) hCI
              refine ⟨rg1, ct1, (hs107.trans hs108).trans hrip, hB1, hlen1,
                fun i hi => by rw [hreg1 i (by omega), getD_set_ne (by omega)], hcl1, hoth1, ?_⟩
              rw [hent1]
              cases sgn <;> simp [ofBits_rippleAddBit, ofBits_rippleSubBit, sub_eq_add_neg]
            · have hs110 := step_of_instr (w := w) 110 rg0 ct
                (forall_mem_set_le hB_ (by omega)) (by simp [rg0, hlen_]) (by omega) trivial
              have hex110 : matPowThresholdCatProgram.exec w ⟨110, rg0, ct⟩ = ⟨109, rg0, ct⟩ := by
                rw [exec_lt (show matPowThresholdCatProgram.instr 110 = _ from rfl)]
                simp [-List.getD_eq_getElem?_getD, rg0,
                  getD_set_eq (show 27 < rg.length by omega),
                  getD_set_ne (show 27 ≠ 8 by decide), h8_, hsum]
              rw [hex110] at hs110
              have hpow0 : (2 ^ (bi + bj) : ZMod (2 ^ m)) = 0 := by
                have hcast : ((2 ^ (bi + bj) : ℕ) : ZMod (2 ^ m)) = 0 :=
                  (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 (by omega))
                simpa using hcast
              exact ⟨rg0, ct, (hs107.trans hs108).trans hs110, forall_mem_set_le hB_ (by omega),
                by simp [rg0, hlen_], fun i hi => getD_set_ne (by omega), rfl, fun _ _ => rfl,
                by simp [hpow0]⟩
        obtain ⟨rg1, ct1, hst1, hB1, hlen1, hreg1, hcl1, hoth1, hof1⟩ := hstep1
        have hentB := hentry_pres hu hv hwk hv hdb.symm hoth1
        refine ⟨rg1, ct1, hst1, hB1, hlen1, hreg1,
          by dsimp only [CatOk] at hCI ⊢; rw [hcl1]; exact hCI,
          fun ct' ⟨hcl', hoth', hof'⟩ =>
            ⟨hcl'.trans hcl1, fun idx hidx => (hoth' idx hidx).trans (hoth1 idx hidx), ?_⟩⟩
        rw [hof', hof1, hentB, add_assoc]
        exact congrArg (ofBits (entryBits n m ct dst u v) + ·)
          (fin_sum_ite_ge_step
            (fun j : Fin m => if entryBits n m ct regB wk v j = true then
              signedOne sgn * (2 ^ (bi + j.val) : ZMod (2 ^ m)) else 0) hbjm))
  let loopBI (u v wk : ℕ) (hu : u < n) (hv : v < n) (hwk : wk < n) :=
    reaches_forLoop_init (w := w) (B := B) (lInit := 98) (lHead := 99) (lBody := 100)
      (lInc := 103) (lExit := 104) (idxReg := 25) (boundReg := 8) (bound := m)
      (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega) hmB
      (fun r => BaseInv r ∧ r.getD 22 0 = u ∧ r.getD 23 0 = v ∧ r.getD 24 0 = wk)
      (fun rg rg' heq ⟨hBI, h22, h23, h24⟩ =>
        ⟨hBaseInv (by omega) rg rg' heq hBI, by rw [heq 22 (by omega), h22],
         by rw [heq 23 (by omega), h23], by rw [heq 24 (by omega), h24]⟩)
      CatOk
      (fun bi ct ct' => ct'.length = ct.length ∧ OnlyDst u v ct ct' ∧
        ofBits (entryBits n m ct' dst u v) =
          ofBits (entryBits n m ct dst u v) +
            ∑ i : Fin m, if bi ≤ i.val then
              (if entryBits n m ct regA u wk i = true then
                signedOne sgn * ((2 ^ i.val : ZMod (2 ^ m)) *
                  ofBits (entryBits n m ct regB wk v)) else 0)
            else 0)
      (fun ct _ => ⟨rfl, fun _ _ => rfl, by
        simp [show ∀ i : Fin m, ¬ (m ≤ i.val) by omega]⟩)
      (fun bi hbim rg ct hB_ hlen_ h8_ h25_
          ⟨hBI, h22_, h23_, h24_⟩ hCI => by
        have hs100 := step_of_instr (w := w) 100 rg ct hB_ hlen_ (by omega) trivial
        have halt : flatAddr n m regA u wk bi < ct.length :=
          (flatAddr_lt ha hu hwk hbim).trans_le hCI
        let abit := entryBits n m ct regA u wk ⟨bi, hbim⟩
        have hgetA : ct[flatAddr n m regA u wk bi]? = some abit := by
          simp [abit, entryBits, List.getD_eq_getElem?_getD, halt]
        have ha100 : (addrExpr (reg 19) (reg 22) (reg 24) (reg 25)).eval rg =
            flatAddr n m regA u wk bi := by
          simp [addrExpr, flatAddr, -List.getD_eq_getElem?_getD, hBI.2.2.2.1, h22_, hBI.1,
            h24_, h8_, h25_]
        have hstep1 : ∃ rg1 ct1,
            matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
              ⟨100, rg, ct⟩ ⟨103, rg1, ct1⟩ ∧
            (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 28 ∧
            (∀ i ≤ 25, rg1.getD i 0 = rg.getD i 0) ∧
            ct1.length = ct.length ∧ OnlyDst u v ct ct1 ∧
            ofBits (entryBits n m ct1 dst u v) =
              ofBits (entryBits n m ct dst u v) +
                (if abit = true then
                  signedOne sgn * ((2 ^ bi : ZMod (2 ^ m)) * ofBits (entryBits n m ct regB wk v))
                else 0) := by
          cases hab : abit
          · have hex100 : matPowThresholdCatProgram.exec w ⟨100, rg, ct⟩ = ⟨103, rg, ct⟩ := by
              rw [exec_catRead (show matPowThresholdCatProgram.instr 100 = _ from rfl)]
              simp [ha100, hgetA, hab]
            rw [hex100] at hs100
            exact ⟨rg, ct, hs100, hB_, hlen_, fun _ _ => rfl, rfl, fun _ _ => rfl, by simp⟩
          · have hex100 : matPowThresholdCatProgram.exec w ⟨100, rg, ct⟩ = ⟨101, rg, ct⟩ := by
              rw [exec_catRead (show matPowThresholdCatProgram.instr 100 = _ from rfl)]
              simp [ha100, hgetA, hab]
            rw [hex100] at hs100
            obtain ⟨rg1, ct1, hbj, hB1, hlen1, hreg1, _, hcl1, hoth1, hof1⟩ :=
              loopBJ u v wk bi hu hv hwk hbim rg ct hB_ hlen_ h8_
                ⟨hBI, h22_, h23_, h24_, h25_⟩ hCI
            refine ⟨rg1, ct1, hs100.trans hbj, hB1, hlen1, fun i hi => hreg1 i (by omega),
              hcl1, hoth1, ?_⟩
            rw [hof1]
            simp only [↓reduceIte, Nat.zero_le]
            congr 1; simp only [ofBits, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            cases entryBits n m ct regB wk v j <;> simp [pow_add]
        obtain ⟨rg1, ct1, hst1, hB1, hlen1, hreg1, hcl1, hoth1, hof1⟩ := hstep1
        have hentA := hentry_pres hu hv hu hwk hda.symm hoth1
        have hentB := hentry_pres hu hv hwk hv hdb.symm hoth1
        refine ⟨rg1, ct1, hst1, hB1, hlen1, hreg1,
          by dsimp only [CatOk] at hCI ⊢; rw [hcl1]; exact hCI,
          fun ct' ⟨hcl', hoth', hof'⟩ =>
            ⟨hcl'.trans hcl1, fun idx hidx => (hoth' idx hidx).trans (hoth1 idx hidx), ?_⟩⟩
        rw [hof', hof1, hentA, hentB, add_assoc]
        exact congrArg (ofBits (entryBits n m ct dst u v) + ·)
          (fin_sum_ite_ge_step
            (fun i : Fin m => if entryBits n m ct regA u wk i = true then
              signedOne sgn * ((2 ^ i.val : ZMod (2 ^ m)) *
                ofBits (entryBits n m ct regB wk v)) else 0) hbim))
  let loopW (u v : ℕ) (hu : u < n) (hv : v < n) :=
    reaches_forLoop_init (w := w) (B := B) (lInit := 96) (lHead := 97) (lBody := 98)
      (lInc := 104) (lExit := 105) (idxReg := 24) (boundReg := 0) (bound := n)
      (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega) hnB
      (fun r => BaseInv r ∧ r.getD 22 0 = u ∧ r.getD 23 0 = v)
      (fun rg rg' heq ⟨hBI, h22, h23⟩ =>
        ⟨hBaseInv (by omega) rg rg' heq hBI, by rw [heq 22 (by omega), h22],
         by rw [heq 23 (by omega), h23]⟩)
      CatOk
      (fun wk ct ct' => ct'.length = ct.length ∧ OnlyDst u v ct ct' ∧
        ofBits (entryBits n m ct' dst u v) =
          ofBits (entryBits n m ct dst u v) +
            ∑ k : Fin n, if wk ≤ k.val then
              signedOne sgn * (ofBits (entryBits n m ct regA u k.val) *
                ofBits (entryBits n m ct regB k.val v))
            else 0)
      (fun ct _ => ⟨rfl, fun _ _ => rfl, by
        simp [show ∀ k : Fin n, ¬ (n ≤ k.val) by omega]⟩)
      (fun wk hwkn rg ct hB_ hlen_ _ h24_ ⟨hBI, h22_, h23_⟩ hCI => by
        obtain ⟨rg1, ct1, hbi, hB1, hlen1, hreg1, hCI1, hcl1, hoth1, hof1⟩ :=
          loopBI u v wk hu hv hwkn rg ct hB_ hlen_ hBI.2.1 ⟨hBI, h22_, h23_, h24_⟩ hCI
        have hterm : (∑ i : Fin m, if 0 ≤ i.val then
            (if entryBits n m ct regA u wk i = true then
              signedOne sgn * ((2 ^ i.val : ZMod (2 ^ m)) *
                ofBits (entryBits n m ct regB wk v)) else 0) else 0) =
            signedOne sgn * (ofBits (entryBits n m ct regA u wk) *
              ofBits (entryBits n m ct regB wk v)) := by
          conv_rhs => rw [ofBits, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases entryBits n m ct regA u wk i <;> simp
        refine ⟨rg1, ct1, hbi, hB1, hlen1, fun i hi => hreg1 i (by omega), hCI1,
          fun ct' ⟨hcl', hoth', hof'⟩ =>
            ⟨hcl'.trans hcl1, fun idx hidx => (hoth' idx hidx).trans (hoth1 idx hidx), ?_⟩⟩
        have hsum_eq : (∑ k : Fin n, if wk + 1 ≤ k.val then
            signedOne sgn * (ofBits (entryBits n m ct1 regA u k.val) *
              ofBits (entryBits n m ct1 regB k.val v)) else 0) =
            ∑ k : Fin n, if wk + 1 ≤ k.val then
              signedOne sgn * (ofBits (entryBits n m ct regA u k.val) *
                ofBits (entryBits n m ct regB k.val v)) else 0 :=
          Finset.sum_congr rfl fun k _ => by
            rw [hentry_pres hu hv hu k.isLt hda.symm hoth1,
              hentry_pres hu hv k.isLt hv hdb.symm hoth1]
        rw [hof', hof1, hterm, hsum_eq, add_assoc]
        exact congrArg (ofBits (entryBits n m ct dst u v) + ·)
          (fin_sum_ite_ge_step
            (fun k : Fin n => signedOne sgn * (ofBits (entryBits n m ct regA u k.val) *
              ofBits (entryBits n m ct regB k.val v))) hwkn))
  let loopV (u : ℕ) (hu : u < n) :=
    reaches_forLoop_init (w := w) (B := B) (lInit := 94) (lHead := 95) (lBody := 96)
      (lInc := 105) (lExit := 106) (idxReg := 23) (boundReg := 0) (bound := n)
      (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega) hnB
      (fun r => BaseInv r ∧ r.getD 22 0 = u)
      (fun rg rg' heq ⟨hBI, h22⟩ =>
        ⟨hBaseInv (by omega) rg rg' heq hBI, by rw [heq 22 (by omega), h22]⟩)
      CatOk
      (fun v ct ct' => ct'.length = ct.length ∧
        (∀ r' : Fin (2 * d + 1), ∀ u' v' : Fin n,
          decodeMats n d m ct' r' u' v' =
            decodeMats n d m ct r' u' v' +
              if r'.val = dst ∧ u'.val = u ∧ v ≤ v'.val then
                signedOne sgn *
                  (decodeMats n d m ct ⟨regA, ha⟩ * decodeMats n d m ct ⟨regB, hb⟩) u' v'
              else 0) ∧
        (∀ idx, (2 * d + 1) * n * n * m ≤ idx → ct'.getD idx false = ct.getD idx false))
      (fun ct _ => ⟨rfl, fun _ _ _ => by simp, fun _ _ => rfl⟩)
      (fun v hvn rg ct hB_ hlen_ h0_ h23_ ⟨hBI, h22_⟩ hCI => by
        obtain ⟨rg1, ct1, hw_run, hB1, hlen1, hreg1, hCI1, hcl1, hoth1, hof1⟩ :=
          loopW u v hu hvn rg ct hB_ hlen_ h0_ ⟨hBI, h22_, h23_⟩ hCI
        have hmatA := hmat_pres ha hu hvn hda.symm hoth1
        have hmatB := hmat_pres hb hu hvn hdb.symm hoth1
        refine ⟨rg1, ct1, hw_run, hB1, hlen1, fun i hi => hreg1 i (by omega), hCI1,
          fun ct' ⟨hcl', hmat', hoth'⟩ =>
            ⟨hcl'.trans hcl1, fun r' u' v' => ?_,
              fun idx hidx => (hoth' idx hidx).trans (hoth1 idx fun b hb' =>
                ne_of_gt ((flatAddr_lt hdst hu hvn hb').trans_le hidx))⟩⟩
        rw [hmat', hmatA, hmatB]
        by_cases hru : r'.val = dst ∧ u'.val = u
        · rcases hru with ⟨hr', hu'⟩
          by_cases hveq : v'.val = v
          · simp only [hr', hu', hveq, le_refl, and_self, ↓reduceIte,
              show ¬ (v + 1 ≤ v) by omega, and_false, add_zero, decodeMats, Matrix.of_apply]
            rw [hof1]; congr 1
            cases sgn <;> simp [signedOne, Matrix.mul_apply, Finset.mul_sum, hu', hveq]
          · have hct1_eq : decodeMats n d m ct1 r' u' v' = decodeMats n d m ct r' u' v' := by
              simp only [decodeMats, Matrix.of_apply]; congr 1; funext b
              exact hoth1 _ fun b' hb' heq => by
                obtain ⟨_, _, hv_, _⟩ := flatAddr_inj u'.isLt v'.isLt b.isLt hu hvn hb' heq
                exact hveq hv_
            rw [hct1_eq]; simp only [hr', hu', true_and]
            split_ifs <;> try omega
            · cases sgn <;> simp [signedOne]
            · rfl
        · have hct1_eq : decodeMats n d m ct1 r' u' v' = decodeMats n d m ct r' u' v' := by
            simp only [decodeMats, Matrix.of_apply]; congr 1; funext b
            exact hoth1 _ fun b' hb' heq => by
              obtain ⟨hr_, hu_, _, _⟩ := flatAddr_inj u'.isLt v'.isLt b.isLt hu hvn hb' heq
              exact hru ⟨hr_, hu_⟩
          rw [not_and_or] at hru; rcases hru with h | h <;> simp [h, hct1_eq])
  obtain ⟨regs', cat', hout, hB', hlen', hreg', _, hcl', hmat', hoth'⟩ :=
    reaches_forLoop_init (w := w) (B := B) (lInit := 92) (lHead := 93) (lBody := 94)
      (lInc := 106) (lExit := 46) (idxReg := 22) (boundReg := 0) (bound := n)
      (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega) hnB
      BaseInv (hBaseInv le_rfl) CatOk
      (fun u ct ct' => ct'.length = ct.length ∧
        (∀ r' : Fin (2 * d + 1), ∀ u' v' : Fin n,
          decodeMats n d m ct' r' u' v' =
            decodeMats n d m ct r' u' v' +
              if r'.val = dst ∧ u ≤ u'.val then
                signedOne sgn *
                  (decodeMats n d m ct ⟨regA, ha⟩ * decodeMats n d m ct ⟨regB, hb⟩) u' v'
              else 0) ∧
        (∀ idx, (2 * d + 1) * n * n * m ≤ idx → ct'.getD idx false = ct.getD idx false))
      (fun ct _ => ⟨rfl, fun _ _ _ => by simp, fun _ _ => rfl⟩)
      (fun u hu rg ct hB_ hlen_ h0_ h22_ hBI hCI => by
        obtain ⟨rg1, ct1, hv_run, hB1, hlen1, hreg1, hCI1, hcl1, hmat1, hoth1⟩ :=
          loopV u hu rg ct hB_ hlen_ h0_ ⟨hBI, h22_⟩ hCI
        have hmatA : decodeMats n d m ct1 ⟨regA, ha⟩ = decodeMats n d m ct ⟨regA, ha⟩ := by
          ext u' v'; rw [hmat1]; simp [hda.symm]
        have hmatB : decodeMats n d m ct1 ⟨regB, hb⟩ = decodeMats n d m ct ⟨regB, hb⟩ := by
          ext u' v'; rw [hmat1]; simp [hdb.symm]
        refine ⟨rg1, ct1, hv_run, hB1, hlen1, fun i hi => hreg1 i (by omega), hCI1,
          fun ct' ⟨hcl', hmat', hoth'⟩ =>
            ⟨hcl'.trans hcl1, fun r' u' v' => ?_,
              fun idx hidx => (hoth' idx hidx).trans (hoth1 idx hidx)⟩⟩
        rw [hmat', hmat1, hmatA, hmatB, add_assoc]; congr 1
        by_cases hr' : r'.val = dst
        · simp only [hr', true_and]; split_ifs <;> first | omega | simp
        · simp [hr'])
      regs cat hB hlen h0 ⟨h0, h8, h18, h19, h20, h21⟩ hclen
  refine ⟨regs', cat', hout, hB', hlen', hreg', hcl', ?_, hoth'⟩
  funext r'; ext u' v'
  rw [hmat' r' u' v']
  by_cases hr' : r' = ⟨dst, hdst⟩
  · subst hr'; cases sgn <;> simp [signedOne]
  · have : r'.val ≠ dst := fun h => hr' (Fin.ext h)
    simp [hr', this]

/-! ### Iterative `matPowIterStep` dispatcher (`46 → 27`) -/

private theorem reaches_matPow_oneStep_succ (I : MatPowThresholdInstance) {B d m k' : ℕ}
    (hnB : I.n ≤ B) (hm2B : 2 * m ≤ B) (hdB : 2 * d + 2 ≤ B) (h37B : 37 ^ (d + 1) ≤ B)
    (f : MatPowFrame) (rest : List MatPowFrame) (hrest : rest.length ≤ d)
    (hk : d - rest.length = k' + 1)
    (r54 : List ℕ) (cat : List Bool)
    (hB54 : ∀ x ∈ r54, x ≤ B) (hlen54 : r54.length = 28)
    (h0 : r54.getD 0 0 = I.n) (_h5 : r54.getD 5 0 = I.headerLen)
    (h6 : r54.getD 6 0 = d) (h8 : r54.getD 8 0 = m)
    (h54_15 : r54.getD 15 0 = encodeStack rest)
    (h54_16 : r54.getD 16 0 = rest.length)
    (h54_17 : r54.getD 17 0 = encodeFrame f)
    (h54_18 : r54.getD 18 0 = (matPowTarget d rest.length f.whichTarget).val)
    (hsgn_div : encodeFrame f / 9 % 2 = if f.sign then 1 else 0)
    (hph_mod : encodeFrame f % 9 = f.phase.val)
    (hclen : (2 * d + 1) * I.n * I.n * m ≤ cat.length) :
    let res := matPowIterStep (I.toMatrix (ZMod (2 ^ m))) d
      (f :: rest, decodeMats I.n d m cat)
    ∃ regs' cat',
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨54, r54, cat⟩ ⟨46, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 15, regs'.getD i 0 = r54.getD i 0) ∧
      regs'.getD 15 0 = encodeStack res.1 ∧
      (res.1 ≠ [] → regs'.getD 16 0 = res.1.length - 1) ∧
      cat'.length = cat.length ∧
      decodeMats I.n d m cat' = res.2 ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  intro res
  let dstFin := matPowTarget d rest.length f.whichTarget
  have hs54 := step_of_instr (w := I.encode) 54 r54 cat hB54 hlen54 (by omega) trivial
  have hex54 : matPowThresholdCatProgram.exec I.encode ⟨54, r54, cat⟩ = ⟨56, r54, cat⟩ := by
    rw [exec_lt (show matPowThresholdCatProgram.instr 54 = _ from rfl)]
    simp [-List.getD_eq_getElem?_getD, h6, h54_16, hk]
  rw [hex54] at hs54
  let aIdx := 2 * k' + 1
  let bIdx := 2 * k' + 2
  have haLt : aIdx < 2 * d + 1 := by omega
  have hbLt : bIdx < 2 * d + 1 := by omega
  have hdisj : dstFin.val ≠ aIdx ∧ dstFin.val ≠ bIdx := by
    simp only [dstFin, matPowTarget, aIdx, bIdx]
    split_ifs <;> simp <;> omega
  let r57 := r54.set 19 aIdx
  have hs56 := step_of_instr (w := I.encode) 56 r54 cat hB54 hlen54 (by omega) trivial
  have hex56 : matPowThresholdCatProgram.exec I.encode ⟨56, r54, cat⟩ = ⟨57, r57, cat⟩ := by
    rw [exec_assign (show matPowThresholdCatProgram.instr 56 = _ from rfl)]
    simp [-List.getD_eq_getElem?_getD, h6, h54_16, hk, aIdx, r57]
  rw [hex56] at hs56
  have hB57 : ∀ x ∈ r57, x ≤ B := forall_mem_set_le hB54 (by omega)
  have hlen57 : r57.length = 28 := by simp [r57, hlen54]
  let r58 := r57.set 20 bIdx
  have hs57 := step_of_instr (w := I.encode) 57 r57 cat hB57 hlen57 (by omega) trivial
  have hex57 : matPowThresholdCatProgram.exec I.encode ⟨57, r57, cat⟩ = ⟨58, r58, cat⟩ := by
    rw [exec_assign (show matPowThresholdCatProgram.instr 57 = _ from rfl)]
    simp [-List.getD_eq_getElem?_getD, r57, getD_set_ne (show 19 ≠ 6 by decide),
      getD_set_ne (show 19 ≠ 16 by decide), h6, h54_16, hk, bIdx, r58]
  rw [hex57] at hs57
  have hB58 : ∀ x ∈ r58, x ≤ B := forall_mem_set_le hB57 (by omega)
  have hlen58 : r58.length = 28 := by simp [r58, hlen57]
  have h58_lt15 : ∀ i < 15, r58.getD i 0 = r54.getD i 0 := fun i hi => by
    simp only [r58, r57, getD_set_ne (show 20 ≠ i by omega), getD_set_ne (show 19 ≠ i by omega)]
  have h58_15 : r58.getD 15 0 = encodeStack rest := by
    rw [getD_set_ne (by decide), getD_set_ne (by decide), h54_15]
  have h58_16 : r58.getD 16 0 = rest.length := by
    rw [getD_set_ne (by decide), getD_set_ne (by decide), h54_16]
  have h58_17 : r58.getD 17 0 = encodeFrame f := by
    rw [getD_set_ne (by decide), getD_set_ne (by decide), h54_17]
  have h58_18 : r58.getD 18 0 = dstFin.val := by
    rw [getD_set_ne (by decide), getD_set_ne (by decide), h54_18]
  have h58_19 : r58.getD 19 0 = aIdx := by
    rw [getD_set_ne (by decide), getD_set_eq (by omega)]
  have h58_20 : r58.getD 20 0 = bIdx := by rw [getD_set_eq (by omega)]
  have hpre58 := (hs54.trans hs56).trans hs57
  have hs58 := step_of_instr (w := I.encode) 58 r58 cat hB58 hlen58 (by omega) trivial
  rcases f with ⟨wT, sgn, ⟨ph, hph⟩⟩
  have hph_m : encodeFrame ⟨wT, sgn, ⟨ph, hph⟩⟩ % 9 = ph := hph_mod
  have hnext_enc : ∀ (hph8 : ph < 8),
      encodeStack rest * 37 + (encodeFrame ⟨wT, sgn, ⟨ph, hph⟩⟩ + 2) =
        encodeStack (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest) := fun _ => by
    cases wT <;> cases sgn <;> simp [encodeStack, encodeFrame] <;> omega
  have hpush1_B : ∀ (hph8 : ph < 8),
      encodeStack (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest) ≤ B := fun hph8 => by
    have h1 := encodeStack_lt_pow (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest)
    have h2 : 37 ^ (rest.length + 1) ≤ 37 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [List.length_cons] at h1
    exact (h1.le.trans h2).trans h37B
  have hpush2_B : ∀ (hph8 : ph < 8) (cw cs : Bool),
      encodeStack (⟨cw, cs, ⟨0, by decide⟩⟩ :: ⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest) ≤ B :=
    fun hph8 cw cs => by
      have h1 := encodeStack_lt_pow
        (⟨cw, cs, ⟨0, by decide⟩⟩ :: ⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest)
      have hrest_lt' : rest.length < d := by omega
      have h2 : 37 ^ (rest.length + 1 + 1) ≤ 37 ^ (d + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [List.length_cons, List.length_cons] at h1
      exact (h1.le.trans h2).trans h37B
  have hres_succ : res =
      match (⟨ph, hph⟩ : Fin 9) with
      | ⟨0, _⟩ => (⟨wT, sgn, ⟨1, by decide⟩⟩ :: rest,
          Function.update (decodeMats I.n d m cat) dstFin
            (decodeMats I.n d m cat dstFin +
              signedOne sgn * (decodeMats I.n d m cat ⟨aIdx, haLt⟩ *
                decodeMats I.n d m cat ⟨bIdx, hbLt⟩)))
      | ⟨1, _⟩ => (⟨false, true, ⟨0, by decide⟩⟩ :: ⟨wT, sgn, ⟨2, by decide⟩⟩ :: rest,
          decodeMats I.n d m cat)
      | ⟨2, _⟩ => (⟨wT, sgn, ⟨3, by decide⟩⟩ :: rest,
          Function.update (decodeMats I.n d m cat) dstFin
            (decodeMats I.n d m cat dstFin +
              signedOne (!sgn) * (decodeMats I.n d m cat ⟨aIdx, haLt⟩ *
                decodeMats I.n d m cat ⟨bIdx, hbLt⟩)))
      | ⟨3, _⟩ => (⟨true, true, ⟨0, by decide⟩⟩ :: ⟨wT, sgn, ⟨4, by decide⟩⟩ :: rest,
          decodeMats I.n d m cat)
      | ⟨4, _⟩ => (⟨wT, sgn, ⟨5, by decide⟩⟩ :: rest,
          Function.update (decodeMats I.n d m cat) dstFin
            (decodeMats I.n d m cat dstFin +
              signedOne sgn * (decodeMats I.n d m cat ⟨aIdx, haLt⟩ *
                decodeMats I.n d m cat ⟨bIdx, hbLt⟩)))
      | ⟨5, _⟩ => (⟨false, false, ⟨0, by decide⟩⟩ :: ⟨wT, sgn, ⟨6, by decide⟩⟩ :: rest,
          decodeMats I.n d m cat)
      | ⟨6, _⟩ => (⟨wT, sgn, ⟨7, by decide⟩⟩ :: rest,
          Function.update (decodeMats I.n d m cat) dstFin
            (decodeMats I.n d m cat dstFin +
              signedOne (!sgn) * (decodeMats I.n d m cat ⟨aIdx, haLt⟩ *
                decodeMats I.n d m cat ⟨bIdx, hbLt⟩)))
      | ⟨7, _⟩ => (⟨true, false, ⟨0, by decide⟩⟩ :: ⟨wT, sgn, ⟨8, by decide⟩⟩ :: rest,
          decodeMats I.n d m cat)
      | ⟨8, _⟩ => (rest, decodeMats I.n d m cat) := by
    dsimp only [res, matPowIterStep]
    split
    · omega
    · rename_i k'' hk''
      obtain rfl : k'' = k' := by omega
      rfl
  have doEven : ∀ (hph8 : ph < 8) (heven : ph % 2 = 0),
      let opSgn := if ph / 2 % 2 = 0 then sgn else !sgn
      ∃ regs' cat',
        matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
          ⟨58, r58, cat⟩ ⟨46, regs', cat'⟩ ∧
        (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
        (∀ i < 15, regs'.getD i 0 = r54.getD i 0) ∧
        regs'.getD 15 0 = encodeStack (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
        regs'.getD 16 0 = rest.length ∧
        cat'.length = cat.length ∧
        decodeMats I.n d m cat' =
          Function.update (decodeMats I.n d m cat) dstFin
            (decodeMats I.n d m cat dstFin +
              signedOne opSgn * (decodeMats I.n d m cat ⟨aIdx, haLt⟩ *
                decodeMats I.n d m cat ⟨bIdx, hbLt⟩)) ∧
        (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx →
          cat'.getD idx false = cat.getD idx false) := by
    intro hph8 heven opSgn
    have hex58 : matPowThresholdCatProgram.exec I.encode ⟨58, r58, cat⟩ = ⟨59, r58, cat⟩ := by
      rw [exec_lt (show matPowThresholdCatProgram.instr 58 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h58_17, hph_m, hph8]
    have hs58' := hs58; rw [hex58] at hs58'
    have hs59 := step_of_instr (w := I.encode) 59 r58 cat hB58 hlen58 (by omega) trivial
    have hex59 : matPowThresholdCatProgram.exec I.encode ⟨59, r58, cat⟩ = ⟨60, r58, cat⟩ := by
      rw [exec_lt (show matPowThresholdCatProgram.instr 59 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h58_17, hph_m, heven]
    rw [hex59] at hs59
    have hs60 := step_of_instr (w := I.encode) 60 r58 cat hB58 hlen58 (by omega) trivial
    let r63 := r58.set 21 (if opSgn then 1 else 0)
    have hto63 : matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨60, r58, cat⟩ ⟨63, r63, cat⟩ := by
      by_cases hdiv : ph / 2 % 2 = 0
      · have hex60 : matPowThresholdCatProgram.exec I.encode ⟨60, r58, cat⟩ = ⟨61, r58, cat⟩ := by
          rw [exec_lt (show matPowThresholdCatProgram.instr 60 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h58_17, hph_m, hdiv]
        rw [hex60] at hs60
        have hs61 := step_of_instr (w := I.encode) 61 r58 cat hB58 hlen58 (by omega) trivial
        have hex61 : matPowThresholdCatProgram.exec I.encode ⟨61, r58, cat⟩ = ⟨63, r63, cat⟩ := by
          rw [exec_assign (show matPowThresholdCatProgram.instr 61 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h58_17, hsgn_div, r63, opSgn, hdiv]
        rw [hex61] at hs61
        exact hs60.trans hs61
      · have hex60 : matPowThresholdCatProgram.exec I.encode ⟨60, r58, cat⟩ = ⟨62, r58, cat⟩ := by
          rw [exec_lt (show matPowThresholdCatProgram.instr 60 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h58_17, hph_m, show 0 < ph / 2 % 2 by omega]
        rw [hex60] at hs60
        have hs62 := step_of_instr (w := I.encode) 62 r58 cat hB58 hlen58 (by omega) trivial
        have hsub : 1 - (if sgn then 1 else 0) = if !sgn then 1 else 0 := by cases sgn <;> rfl
        have hex62 : matPowThresholdCatProgram.exec I.encode ⟨62, r58, cat⟩ = ⟨63, r63, cat⟩ := by
          rw [exec_assign (show matPowThresholdCatProgram.instr 62 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h58_17, hsgn_div, hsub, r63, opSgn, hdiv]
        rw [hex62] at hs62
        exact hs60.trans hs62
    have hB63 : ∀ x ∈ r63, x ≤ B :=
      forall_mem_set_le hB58 (by cases opSgn <;> simp; omega)
    have hlen63 : r63.length = 28 := by simp [r63, hlen58]
    let r92 := r63.set 15 (encodeStack (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest))
    have hs63 := step_of_instr (w := I.encode) 63 r63 cat hB63 hlen63 (by omega) trivial
    have hex63 : matPowThresholdCatProgram.exec I.encode ⟨63, r63, cat⟩ = ⟨92, r92, cat⟩ := by
      rw [exec_assign (show matPowThresholdCatProgram.instr 63 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, r63, getD_set_ne (show 21 ≠ 15 by decide),
        getD_set_ne (show 21 ≠ 17 by decide), h58_15, h58_17, hnext_enc hph8, r92]
    rw [hex63] at hs63
    obtain ⟨regs', cat', hmul, hB', hlen', hreg', hcl', hmat', hoth'⟩ :=
      reaches_addMulBlock (w := I.encode) dstFin.isLt haLt hbLt hdisj.1 hdisj.2 hnB hm2B opSgn
        r92 cat (forall_mem_set_le hB63 (hpush1_B hph8)) (by simp [r92, hlen63])
        (by rw [getD_set_ne (by decide), getD_set_ne (by decide), h58_lt15 0 (by omega), h0])
        (by rw [getD_set_ne (by decide), getD_set_ne (by decide), h58_lt15 8 (by omega), h8])
        (by rw [getD_set_ne (by decide), getD_set_ne (by decide), h58_18])
        (by rw [getD_set_ne (by decide), getD_set_ne (by decide), h58_19])
        (by rw [getD_set_ne (by decide), getD_set_ne (by decide), h58_20])
        (by rw [getD_set_ne (by decide), getD_set_eq (by omega)]) hclen
    exact ⟨regs', cat', (((hs58'.trans hs59).trans hto63).trans hs63).trans hmul, hB', hlen',
      fun i hi => by
        rw [hreg' i (by omega), getD_set_ne (by omega), getD_set_ne (by omega), h58_lt15 i hi],
      by rw [hreg' 15 (by omega), getD_set_eq (by omega)],
      by rw [hreg' 16 (by omega), getD_set_ne (by decide), getD_set_ne (by decide), h58_16],
      hcl', hmat', hoth'⟩
  have doOdd : ∀ (hph8 : ph < 8) (hodd : ph % 2 = 1) (cw cs : Bool) (ccode : ℕ),
      ccode = encodeFrame ⟨cw, cs, ⟨0, by decide⟩⟩ + 1 →
      ((ph = 1 ∧ ccode = 10) ∨ (ph = 3 ∧ ccode = 28) ∨
        (ph = 5 ∧ ccode = 1) ∨ (ph = 7 ∧ ccode = 19)) →
      ∃ regs',
        matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
          ⟨58, r58, cat⟩ ⟨46, regs', cat⟩ ∧
        (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
        (∀ i < 15, regs'.getD i 0 = r54.getD i 0) ∧
        regs'.getD 15 0 =
          encodeStack (⟨cw, cs, ⟨0, by decide⟩⟩ :: ⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
        regs'.getD 16 0 = rest.length + 1 := by
    intro hph8 hodd cw cs ccode hcc hcases
    have hex58 : matPowThresholdCatProgram.exec I.encode ⟨58, r58, cat⟩ = ⟨59, r58, cat⟩ := by
      rw [exec_lt (show matPowThresholdCatProgram.instr 58 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h58_17, hph_m, hph8]
    have hs58' := hs58; rw [hex58] at hs58'
    have hs59 := step_of_instr (w := I.encode) 59 r58 cat hB58 hlen58 (by omega) trivial
    have hex59 : matPowThresholdCatProgram.exec I.encode ⟨59, r58, cat⟩ = ⟨64, r58, cat⟩ := by
      rw [exec_lt (show matPowThresholdCatProgram.instr 59 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h58_17, hph_m, hodd]
    rw [hex59] at hs59
    let s1 := encodeStack (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest)
    let r65 := r58.set 15 s1
    have hs64 := step_of_instr (w := I.encode) 64 r58 cat hB58 hlen58 (by omega) trivial
    have hex64 : matPowThresholdCatProgram.exec I.encode ⟨64, r58, cat⟩ = ⟨65, r65, cat⟩ := by
      rw [exec_assign (show matPowThresholdCatProgram.instr 64 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h58_15, h58_17, hnext_enc hph8, r65, s1]
    rw [hex64] at hs64
    have hB65 : ∀ x ∈ r65, x ≤ B := forall_mem_set_le hB58 (hpush1_B hph8)
    have hlen65 : r65.length = 28 := by simp [r65, hlen58]
    let s2 := encodeStack (⟨cw, cs, ⟨0, by decide⟩⟩ :: ⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest)
    have hs2_eq : s1 * 37 + ccode = s2 := by simp [s1, s2, hcc, encodeStack]
    let r72 := r65.set 15 s2
    have h65_15 : r65.getD 15 0 = s1 := by rw [getD_set_eq (by omega)]
    have h65_17 : r65.getD 17 0 = encodeFrame ⟨wT, sgn, ⟨ph, hph⟩⟩ := by
      rw [getD_set_ne (by decide), h58_17]
    have h65_ph : r65.getD 17 0 % 9 = ph := h65_17.symm ▸ hph_m
    have hto72 : matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨65, r65, cat⟩ ⟨72, r72, cat⟩ := by
      have hbr_lt : ∀ (l lT lF k : ℕ), l ≤ 117 →
          matPowThresholdCatProgram.instr l = .lt (mod (reg 17) (const 9)) (const k) lT lF →
          matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
            ⟨l, r65, cat⟩ ⟨if ph < k then lT else lF, r65, cat⟩ := fun l lT lF k hl hi => by
        have hs := step_of_instr (w := I.encode) l r65 cat hB65 hlen65 hl (by rw [hi]; trivial)
        have hex : matPowThresholdCatProgram.exec I.encode ⟨l, r65, cat⟩ =
            ⟨if ph < k then lT else lF, r65, cat⟩ := by
          rw [exec_lt hi]; simp [-List.getD_eq_getElem?_getD, h65_ph]
        rwa [hex] at hs
      have hpush72 : ∀ (l : ℕ), l ≤ 117 →
          matPowThresholdCatProgram.instr l =
            .assign 15 (add (mul (reg 15) (const 37)) (const ccode)) 72 →
          matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
            ⟨l, r65, cat⟩ ⟨72, r72, cat⟩ := fun l hl hi => by
        have hs := step_of_instr (w := I.encode) l r65 cat hB65 hlen65 hl (by rw [hi]; trivial)
        have hex : matPowThresholdCatProgram.exec I.encode ⟨l, r65, cat⟩ = ⟨72, r72, cat⟩ := by
          rw [exec_assign hi]; simp [-List.getD_eq_getElem?_getD, h65_15, hs2_eq, r72]
        rwa [hex] at hs
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hbr_lt 65 68 66 3 (by omega) rfl).trans (hpush72 68 (by omega) rfl)
      · exact ((hbr_lt 65 68 66 3 (by omega) rfl).trans (hbr_lt 66 69 67 5 (by omega) rfl)).trans
          (hpush72 69 (by omega) rfl)
      · exact (((hbr_lt 65 68 66 3 (by omega) rfl).trans
          (hbr_lt 66 69 67 5 (by omega) rfl)).trans
          (hbr_lt 67 70 71 7 (by omega) rfl)).trans (hpush72 70 (by omega) rfl)
      · exact (((hbr_lt 65 68 66 3 (by omega) rfl).trans
          (hbr_lt 66 69 67 5 (by omega) rfl)).trans
          (hbr_lt 67 70 71 7 (by omega) rfl)).trans (hpush72 71 (by omega) rfl)
    have hB72 : ∀ x ∈ r72, x ≤ B := forall_mem_set_le hB65 (hpush2_B hph8 cw cs)
    have hlen72 : r72.length = 28 := by simp [r72, hlen65]
    let rEnd := r72.set 16 (rest.length + 1)
    have hs72 := step_of_instr (w := I.encode) 72 r72 cat hB72 hlen72 (by omega) trivial
    have hex72 : matPowThresholdCatProgram.exec I.encode ⟨72, r72, cat⟩ = ⟨46, rEnd, cat⟩ := by
      rw [exec_assign (show matPowThresholdCatProgram.instr 72 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, r72, r65, getD_set_ne (show 15 ≠ 16 by decide), h58_16,
        rEnd]
    rw [hex72] at hs72
    exact ⟨rEnd, (((hs58'.trans hs59).trans hs64).trans hto72).trans hs72,
      forall_mem_set_le hB72 (by omega), by simp [rEnd, hlen72],
      fun i hi => by
        rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
          h58_lt15 i hi],
      by rw [getD_set_ne (by decide), getD_set_eq (by omega)],
      by rw [getD_set_eq (by omega)]⟩
  have hph9 : ph = 0 ∨ ph = 1 ∨ ph = 2 ∨ ph = 3 ∨ ph = 4 ∨
      ph = 5 ∨ ph = 6 ∨ ph = 7 ∨ ph = 8 := by omega
  rcases hph9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨rg', ct', hrun, hB', hlen', hreg', h15', h16', hcl', hmat', hoth'⟩ :=
      doEven (by omega) (by omega)
    rw [hres_succ]
    exact ⟨rg', ct', hpre58.trans hrun, hB', hlen', hreg', h15',
      fun _ => by rw [List.length_cons, Nat.add_sub_cancel]; exact h16', hcl', hmat', hoth'⟩
  · obtain ⟨rg', hrun, hB', hlen', hreg', h15', h16'⟩ :=
      doOdd (by omega) (by omega) false true 10 rfl (Or.inl ⟨rfl, rfl⟩)
    rw [hres_succ]
    exact ⟨rg', cat, hpre58.trans hrun, hB', hlen', hreg', h15',
      fun _ => by rw [List.length_cons, Nat.add_sub_cancel]; exact h16',
      rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨rg', ct', hrun, hB', hlen', hreg', h15', h16', hcl', hmat', hoth'⟩ :=
      doEven (by omega) (by omega)
    rw [hres_succ]
    exact ⟨rg', ct', hpre58.trans hrun, hB', hlen', hreg', h15',
      fun _ => by rw [List.length_cons, Nat.add_sub_cancel]; exact h16', hcl', hmat', hoth'⟩
  · obtain ⟨rg', hrun, hB', hlen', hreg', h15', h16'⟩ :=
      doOdd (by omega) (by omega) true true 28 rfl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [hres_succ]
    exact ⟨rg', cat, hpre58.trans hrun, hB', hlen', hreg', h15',
      fun _ => by rw [List.length_cons, Nat.add_sub_cancel]; exact h16',
      rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨rg', ct', hrun, hB', hlen', hreg', h15', h16', hcl', hmat', hoth'⟩ :=
      doEven (by omega) (by omega)
    rw [hres_succ]
    exact ⟨rg', ct', hpre58.trans hrun, hB', hlen', hreg', h15',
      fun _ => by rw [List.length_cons, Nat.add_sub_cancel]; exact h16', hcl', hmat', hoth'⟩
  · obtain ⟨rg', hrun, hB', hlen', hreg', h15', h16'⟩ :=
      doOdd (by omega) (by omega) false false 1 rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    rw [hres_succ]
    exact ⟨rg', cat, hpre58.trans hrun, hB', hlen', hreg', h15',
      fun _ => by rw [List.length_cons, Nat.add_sub_cancel]; exact h16',
      rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨rg', ct', hrun, hB', hlen', hreg', h15', h16', hcl', hmat', hoth'⟩ :=
      doEven (by omega) (by omega)
    rw [hres_succ]
    exact ⟨rg', ct', hpre58.trans hrun, hB', hlen', hreg', h15',
      fun _ => by rw [List.length_cons, Nat.add_sub_cancel]; exact h16', hcl', hmat', hoth'⟩
  · obtain ⟨rg', hrun, hB', hlen', hreg', h15', h16'⟩ :=
      doOdd (by omega) (by omega) true false 19 rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    rw [hres_succ]
    exact ⟨rg', cat, hpre58.trans hrun, hB', hlen', hreg', h15',
      fun _ => by rw [List.length_cons, Nat.add_sub_cancel]; exact h16',
      rfl, rfl, fun _ _ => rfl⟩
  · have h58_ph : r58.getD 17 0 % 9 = 8 := h58_17.symm ▸ hph_m
    have hex58 : matPowThresholdCatProgram.exec I.encode ⟨58, r58, cat⟩ = ⟨73, r58, cat⟩ := by
      rw [exec_lt (show matPowThresholdCatProgram.instr 58 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h58_ph]
    rw [hex58] at hs58
    have hs73 := step_of_instr (w := I.encode) 73 r58 cat hB58 hlen58 (by omega) trivial
    let rEnd := r58.set 16 (rest.length - 1)
    have hex73 : matPowThresholdCatProgram.exec I.encode ⟨73, r58, cat⟩ = ⟨46, rEnd, cat⟩ := by
      rw [exec_assign (show matPowThresholdCatProgram.instr 73 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h58_16, rEnd]
    rw [hex73] at hs73
    rw [hres_succ]
    exact ⟨rEnd, cat, (hpre58.trans hs58).trans hs73, forall_mem_set_le hB58 (by omega),
      by simp [rEnd, hlen58], fun i hi => by rw [getD_set_ne (by omega), h58_lt15 i hi],
      by rw [getD_set_ne (by decide), h58_15], fun _ => by rw [getD_set_eq (by omega)],
      rfl, rfl, fun _ _ => rfl⟩

private theorem reaches_matPow_oneStep (I : MatPowThresholdInstance) {B d m : ℕ}
    (hnB : I.n ≤ B) (hm2B : 2 * m ≤ B) (hdB : 2 * d + 2 ≤ B) (h37B : 37 ^ (d + 1) ≤ B)
    (f : MatPowFrame) (rest : List MatPowFrame) (hrest : rest.length ≤ d)
    (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28)
    (h0 : regs.getD 0 0 = I.n) (h5 : regs.getD 5 0 = I.headerLen)
    (h6 : regs.getD 6 0 = d) (h8 : regs.getD 8 0 = m)
    (h15 : regs.getD 15 0 = encodeStack (f :: rest))
    (h16 : regs.getD 16 0 = rest.length)
    (hclen : (2 * d + 1) * I.n * I.n * m ≤ cat.length) :
    let res := matPowIterStep (I.toMatrix (ZMod (2 ^ m))) d
      (f :: rest, decodeMats I.n d m cat)
    ∃ regs' cat',
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨46, regs, cat⟩ ⟨46, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 15, regs'.getD i 0 = regs.getD i 0) ∧
      regs'.getD 15 0 = encodeStack res.1 ∧
      (res.1 ≠ [] → regs'.getD 16 0 = res.1.length - 1) ∧
      cat'.length = cat.length ∧
      decodeMats I.n d m cat' = res.2 ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  intro res
  have hpos : 0 < encodeStack (f :: rest) := encodeStack_cons_pos f rest
  have hflt : encodeFrame f < 36 := encodeFrame_lt f
  have hfB : encodeFrame f ≤ B := by
    have : 37 ≤ 37 ^ (d + 1) := by
      calc 37 = 37 ^ 1 := (pow_one 37).symm
        _ ≤ 37 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hrest_lt : encodeStack rest < 37 ^ rest.length := encodeStack_lt_pow rest
  have hrest_B : encodeStack rest ≤ B := by
    have : 37 ^ rest.length ≤ 37 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hs46 := step_of_instr (w := I.encode) 46 regs cat hB hlen (by omega) trivial
  have hex46 : matPowThresholdCatProgram.exec I.encode ⟨46, regs, cat⟩ = ⟨47, regs, cat⟩ := by
    rw [exec_lt (show matPowThresholdCatProgram.instr 46 = _ from rfl)]
    simp [-List.getD_eq_getElem?_getD, h15, hpos]
  rw [hex46] at hs46
  let r48 := regs.set 17 (encodeFrame f)
  have hs47 := step_of_instr (w := I.encode) 47 regs cat hB hlen (by omega) trivial
  have hex47 : matPowThresholdCatProgram.exec I.encode ⟨47, regs, cat⟩ = ⟨48, r48, cat⟩ := by
    rw [exec_assign (show matPowThresholdCatProgram.instr 47 = _ from rfl)]
    simp [-List.getD_eq_getElem?_getD, h15, encodeStack_cons_mod, r48]
  rw [hex47] at hs47
  have hB48 : ∀ x ∈ r48, x ≤ B := forall_mem_set_le hB hfB
  have hlen48 : r48.length = 28 := by simp [r48, hlen]
  let r49 := r48.set 15 (encodeStack rest)
  have hs48 := step_of_instr (w := I.encode) 48 r48 cat hB48 hlen48 (by omega) trivial
  have hex48 : matPowThresholdCatProgram.exec I.encode ⟨48, r48, cat⟩ = ⟨49, r49, cat⟩ := by
    rw [exec_assign (show matPowThresholdCatProgram.instr 48 = _ from rfl)]
    simp [-List.getD_eq_getElem?_getD, r48, r49, getD_set_ne (show 17 ≠ 15 by decide), h15,
      encodeStack_cons_div]
  rw [hex48] at hs48
  have hB49 : ∀ x ∈ r49, x ≤ B := forall_mem_set_le hB48 hrest_B
  have hlen49 : r49.length = 28 := by simp [r49, hlen48]
  have h49_lt15 : ∀ i < 15, r49.getD i 0 = regs.getD i 0 := fun i hi => by
    simp only [r49, r48, getD_set_ne (show 15 ≠ i by omega), getD_set_ne (show 17 ≠ i by omega)]
  have h49_15 : r49.getD 15 0 = encodeStack rest := by rw [getD_set_eq (by omega)]
  have h49_16 : r49.getD 16 0 = rest.length := by
    rw [getD_set_ne (by decide), getD_set_ne (by decide), h16]
  have h49_17 : r49.getD 17 0 = encodeFrame f := by
    rw [getD_set_ne (by decide), getD_set_eq (by omega)]
  have hwT_div : encodeFrame f / 18 = if f.whichTarget then 1 else 0 := by
    have := f.phase.isLt
    unfold encodeFrame; cases f.whichTarget <;> cases f.sign <;> simp <;> omega
  have hsgn_div : encodeFrame f / 9 % 2 = if f.sign then 1 else 0 := by
    have := f.phase.isLt
    unfold encodeFrame; cases f.whichTarget <;> cases f.sign <;> simp <;> omega
  have hph_mod : encodeFrame f % 9 = f.phase.val := by
    have := f.phase.isLt
    unfold encodeFrame; cases f.whichTarget <;> cases f.sign <;> simp <;> omega
  let dstFin := matPowTarget d rest.length f.whichTarget
  let r54 := r49.set 18 dstFin.val
  have hto54 : matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
      ⟨49, r49, cat⟩ ⟨54, r54, cat⟩ := by
    have hs49 := step_of_instr (w := I.encode) 49 r49 cat hB49 hlen49 (by omega) trivial
    by_cases hr0 : rest.length = 0
    · have hex49 : matPowThresholdCatProgram.exec I.encode ⟨49, r49, cat⟩ = ⟨50, r49, cat⟩ := by
        rw [exec_lt (show matPowThresholdCatProgram.instr 49 = _ from rfl)]
        simp [-List.getD_eq_getElem?_getD, h49_16, hr0]
      rw [hex49] at hs49
      have hs50 := step_of_instr (w := I.encode) 50 r49 cat hB49 hlen49 (by omega) trivial
      have hdst0 : dstFin.val = 0 := by simp [dstFin, matPowTarget, hr0]
      have hex50 : matPowThresholdCatProgram.exec I.encode ⟨50, r49, cat⟩ = ⟨54, r54, cat⟩ := by
        rw [exec_assign (show matPowThresholdCatProgram.instr 50 = _ from rfl)]
        simp [-List.getD_eq_getElem?_getD, r54, hdst0]
      rw [hex50] at hs50
      exact hs49.trans hs50
    · have hex49 : matPowThresholdCatProgram.exec I.encode ⟨49, r49, cat⟩ = ⟨51, r49, cat⟩ := by
        rw [exec_lt (show matPowThresholdCatProgram.instr 49 = _ from rfl)]
        simp [-List.getD_eq_getElem?_getD, h49_16, show 0 < rest.length by omega]
      rw [hex49] at hs49
      have hs51 := step_of_instr (w := I.encode) 51 r49 cat hB49 hlen49 (by omega) trivial
      cases hwT : f.whichTarget
      · have hex51 : matPowThresholdCatProgram.exec I.encode ⟨51, r49, cat⟩ = ⟨52, r49, cat⟩ := by
          rw [exec_lt (show matPowThresholdCatProgram.instr 51 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h49_17, hwT_div, hwT]
        rw [hex51] at hs51
        have hs52 := step_of_instr (w := I.encode) 52 r49 cat hB49 hlen49 (by omega) trivial
        have hdst1 : dstFin.val = 2 * (d - rest.length) + 1 := by
          simp [dstFin, matPowTarget, hr0, hrest, hwT]
        have hex52 : matPowThresholdCatProgram.exec I.encode ⟨52, r49, cat⟩ = ⟨54, r54, cat⟩ := by
          rw [exec_assign (show matPowThresholdCatProgram.instr 52 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, r54, hdst1, h49_lt15 6 (by omega), h6, h49_16]
        rw [hex52] at hs52
        exact (hs49.trans hs51).trans hs52
      · have hex51 : matPowThresholdCatProgram.exec I.encode ⟨51, r49, cat⟩ = ⟨53, r49, cat⟩ := by
          rw [exec_lt (show matPowThresholdCatProgram.instr 51 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h49_17, hwT_div, hwT]
        rw [hex51] at hs51
        have hs53 := step_of_instr (w := I.encode) 53 r49 cat hB49 hlen49 (by omega) trivial
        have hdst2 : dstFin.val = 2 * (d - rest.length) + 2 := by
          simp [dstFin, matPowTarget, hr0, hrest, hwT]
        have hex53 : matPowThresholdCatProgram.exec I.encode ⟨53, r49, cat⟩ = ⟨54, r54, cat⟩ := by
          rw [exec_assign (show matPowThresholdCatProgram.instr 53 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, r54, hdst2, h49_lt15 6 (by omega), h6, h49_16]
        rw [hex53] at hs53
        exact (hs49.trans hs51).trans hs53
  have hB54 : ∀ x ∈ r54, x ≤ B := forall_mem_set_le hB49 (by have := dstFin.isLt; omega)
  have hlen54 : r54.length = 28 := by simp [r54, hlen49]
  have h54_lt15 : ∀ i < 15, r54.getD i 0 = regs.getD i 0 := fun i hi => by
    rw [getD_set_ne (show 18 ≠ i by omega), h49_lt15 i hi]
  have h54_15 : r54.getD 15 0 = encodeStack rest := by rw [getD_set_ne (by decide), h49_15]
  have h54_16 : r54.getD 16 0 = rest.length := by rw [getD_set_ne (by decide), h49_16]
  have h54_17 : r54.getD 17 0 = encodeFrame f := by rw [getD_set_ne (by decide), h49_17]
  have h54_18 : r54.getD 18 0 = dstFin.val := by rw [getD_set_eq (by omega)]
  have hpre54 := ((hs46.trans hs47).trans hs48).trans hto54
  cases hk : d - rest.length with
  | zero =>
    have hs54 := step_of_instr (w := I.encode) 54 r54 cat hB54 hlen54 (by omega) trivial
    have hres_eq : res = (rest, Function.update (decodeMats I.n d m cat) dstFin
        (decodeMats I.n d m cat dstFin + signedOne f.sign * I.toMatrix (ZMod (2 ^ m)))) := by
      dsimp only [res, matPowIterStep]; split
      · rfl
      · omega
    have hex54 : matPowThresholdCatProgram.exec I.encode ⟨54, r54, cat⟩ = ⟨55, r54, cat⟩ := by
      rw [exec_lt (show matPowThresholdCatProgram.instr 54 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h54_lt15 6 (by omega), h6, h54_16, hk]
    rw [hex54] at hs54
    let r74 := r54.set 21 (if f.sign then 1 else 0)
    have hs55 := step_of_instr (w := I.encode) 55 r54 cat hB54 hlen54 (by omega) trivial
    have hex55 : matPowThresholdCatProgram.exec I.encode ⟨55, r54, cat⟩ = ⟨74, r74, cat⟩ := by
      rw [exec_assign (show matPowThresholdCatProgram.instr 55 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h54_17, hsgn_div, r74]
    rw [hex55] at hs55
    obtain ⟨r73, cat', hleaf, hB73, hlen73, hreg73, hcl', hmat', hoth'⟩ :=
      reaches_leafBlock I dstFin.isLt hnB (by omega) (by omega) f.sign r74 cat
        (forall_mem_set_le hB54 (by cases f.sign <;> simp; omega))
        (by simp [r74, hlen54])
        (by rw [getD_set_ne (by decide), h54_lt15 0 (by omega), h0])
        (by rw [getD_set_ne (by decide), h54_lt15 5 (by omega), h5])
        (by rw [getD_set_ne (by decide), h54_lt15 8 (by omega), h8])
        (by rw [getD_set_ne (by decide), h54_18])
        (by rw [getD_set_eq (by omega)]) hclen
    have hs73 := step_of_instr (w := I.encode) 73 r73 cat' hB73 hlen73 (by omega) trivial
    let rEnd := r73.set 16 (rest.length - 1)
    have hex73 : matPowThresholdCatProgram.exec I.encode ⟨73, r73, cat'⟩ = ⟨46, rEnd, cat'⟩ := by
      rw [exec_assign (show matPowThresholdCatProgram.instr 73 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, hreg73 16 (by omega), r74,
        getD_set_ne (show 21 ≠ 16 by decide), h54_16, rEnd]
    rw [hex73] at hs73
    refine ⟨rEnd, cat', (((hpre54.trans hs54).trans hs55).trans hleaf).trans hs73,
      forall_mem_set_le hB73 (by omega), by simp [rEnd, hlen73],
      fun i hi => by
        rw [getD_set_ne (by omega), hreg73 i (by omega), getD_set_ne (by omega), h54_lt15 i hi],
      by rw [hres_eq, getD_set_ne (by decide), hreg73 15 (by omega),
        getD_set_ne (by decide), h54_15],
      fun _ => by rw [hres_eq, getD_set_eq (by omega)],
      hcl', by rw [hres_eq]; exact hmat', hoth'⟩
  | succ k' =>
    obtain ⟨rg', ct', hrun, hB', hlen', hreg', h15', h16', hcl', hmat', hoth'⟩ :=
      reaches_matPow_oneStep_succ I hnB hm2B hdB h37B f rest hrest hk r54 cat hB54 hlen54
        (by rw [h54_lt15 0 (by omega), h0]) (by rw [h54_lt15 5 (by omega), h5])
        (by rw [h54_lt15 6 (by omega), h6]) (by rw [h54_lt15 8 (by omega), h8])
        h54_15 h54_16 h54_17 h54_18 hsgn_div hph_mod hclen
    exact ⟨rg', ct', hpre54.trans hrun, hB', hlen',
      fun i hi => by rw [hreg' i hi, h54_lt15 i hi], h15', h16', hcl', hmat', hoth'⟩

private theorem reaches_matPow (I : MatPowThresholdInstance) {B d m : ℕ}
    (hnB : I.n ≤ B) (hm2B : 2 * m ≤ B) (hdB : 2 * d + 2 ≤ B) (h37B : 37 ^ (d + 1) ≤ B)
    (topSign : Bool) (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28)
    (h0 : regs.getD 0 0 = I.n) (h5 : regs.getD 5 0 = I.headerLen)
    (h6 : regs.getD 6 0 = d) (h8 : regs.getD 8 0 = m)
    (h15 : regs.getD 15 0 = encodeStack [⟨false, topSign, ⟨0, by decide⟩⟩])
    (h16 : regs.getD 16 0 = 0)
    (hclen : (2 * d + 1) * I.n * I.n * m ≤ cat.length) :
    ∃ regs' cat',
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨46, regs, cat⟩ ⟨27, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 15, regs'.getD i 0 = regs.getD i 0) ∧
      cat'.length = cat.length ∧
      decodeMats I.n d m cat' =
        Function.update (decodeMats I.n d m cat) ⟨0, by omega⟩
          (decodeMats I.n d m cat ⟨0, by omega⟩ +
            signedOne topSign * (I.toMatrix (ZMod (2 ^ m)) ^ (2 ^ d))) ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  let A : Matrix (Fin I.n) (Fin I.n) (ZMod (2 ^ m)) := I.toMatrix (ZMod (2 ^ m))
  let S0 := decodeMats I.n d m cat
  let st0 : List MatPowFrame := [⟨false, topSign, ⟨0, by decide⟩⟩]
  have hiter : ∀ t : ℕ, ∃ rg ct,
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨46, regs, cat⟩ ⟨46, rg, ct⟩ ∧
      (∀ x ∈ rg, x ≤ B) ∧ rg.length = 28 ∧
      (∀ i < 15, rg.getD i 0 = regs.getD i 0) ∧
      rg.getD 15 0 = encodeStack ((matPowIterStep A d)^[t] (st0, S0)).1 ∧
      (((matPowIterStep A d)^[t] (st0, S0)).1 ≠ [] →
        rg.getD 16 0 = ((matPowIterStep A d)^[t] (st0, S0)).1.length - 1) ∧
      ct.length = cat.length ∧
      decodeMats I.n d m ct = ((matPowIterStep A d)^[t] (st0, S0)).2 ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx → ct.getD idx false = cat.getD idx false) := by
    intro t
    induction t with
    | zero =>
      exact ⟨regs, cat, .refl _, hB, hlen, fun _ _ => rfl, h15, fun _ => h16, rfl, rfl,
        fun _ _ => rfl⟩
    | succ t ih =>
      obtain ⟨rg, ct, hrun, hB_, hlen_, hreg_, h15_, h16_, hcl_, hmat_, hoth_⟩ := ih
      have hst_le : ((matPowIterStep A d)^[t] (st0, S0)).1.length ≤ d + 1 :=
        matPowIterStep_stack_le A d t st0 (by simp [st0]) S0
      rw [Function.iterate_succ_apply']
      rcases hst : (matPowIterStep A d)^[t] (st0, S0) with ⟨_ | ⟨f, rest⟩, S⟩
      · exact ⟨rg, ct, hrun, hB_, hlen_, hreg_, by simpa [hst, matPowIterStep] using h15_,
          fun h => absurd rfl h, hcl_, by simpa [hst, matPowIterStep] using hmat_, hoth_⟩
      · rw [hst] at hst_le h15_ h16_ hmat_
        have hrl : rest.length ≤ d := by simp only [List.length_cons] at hst_le; omega
        have h16' : rg.getD 16 0 = rest.length := by
          simpa using h16_ (List.cons_ne_nil f rest)
        obtain ⟨rg', ct', hone, hB', hlen', hreg', h15', h16'', hcl', hmat', hoth'⟩ :=
          reaches_matPow_oneStep I hnB hm2B hdB h37B f rest hrl rg ct hB_ hlen_
            (by rw [hreg_ 0 (by omega), h0]) (by rw [hreg_ 5 (by omega), h5])
            (by rw [hreg_ 6 (by omega), h6]) (by rw [hreg_ 8 (by omega), h8])
            h15_ h16' (by omega)
        dsimp only at hmat_
        refine ⟨rg', ct', hrun.trans hone, hB', hlen',
          fun i hi => by rw [hreg' i hi, hreg_ i hi],
          by simpa [hst, hmat_] using h15',
          fun hne => by simpa [hst, hmat_] using h16'' (by simpa [hst, hmat_] using hne),
          hcl'.trans hcl_, by simpa [hst, hmat_] using hmat',
          fun idx hidx => (hoth' idx hidx).trans (hoth_ idx hidx)⟩
  obtain ⟨rg, ct, hrun, hB_, hlen_, hreg_, h15_, _, hcl_, hmat_, hoth_⟩ :=
    hiter (matPowIterSteps d)
  have hspec := matPowIterStep_spec A d topSign S0
  have h15_zero : rg.getD 15 0 = 0 := by rw [h15_, hspec]; rfl
  have hs46 := step_of_instr (w := I.encode) 46 rg ct hB_ hlen_ (by omega) trivial
  have hex46 : matPowThresholdCatProgram.exec I.encode ⟨46, rg, ct⟩ = ⟨27, rg, ct⟩ := by
    rw [exec_lt (show matPowThresholdCatProgram.instr 46 = _ from rfl)]
    simp [-List.getD_eq_getElem?_getD, h15_zero]
  rw [hex46] at hs46
  refine ⟨rg, ct, hrun.trans hs46, hB_, hlen_, hreg_, hcl_, ?_, hoth_⟩
  rw [hmat_, hspec]; rfl

/-! ### Unary header & `Nat.clog 2` setup helpers -/

private theorem reaches_count_inRead {w : List Bool} {B lbl rIdx target : ℕ}
    (Inv : List ℕ → Prop)
    (hInv_set : ∀ regs v, Inv regs → Inv (regs.set rIdx v))
    (hstep_read : ∀ (regs : List ℕ) (cat : List Bool) (j : ℕ), Inv regs → regs.getD rIdx 0 = j →
      (j < target → matPowThresholdCatProgram.exec w ⟨lbl, regs, cat⟩ = ⟨lbl + 1, regs, cat⟩) ∧
      (j = target → matPowThresholdCatProgram.exec w ⟨lbl, regs, cat⟩ = ⟨lbl + 2, regs, cat⟩))
    (hstep_inc : ∀ (regs : List ℕ) (cat : List Bool) (j : ℕ), Inv regs → regs.getD rIdx 0 = j →
      matPowThresholdCatProgram.exec w ⟨lbl + 1, regs, cat⟩ = ⟨lbl, regs.set rIdx (j + 1), cat⟩)
    (hlbl : lbl + 1 ≤ 117)
    (hnh1 : match matPowThresholdCatProgram.instr lbl with | .halt _ => False | _ => True)
    (hnh2 : match matPowThresholdCatProgram.instr (lbl + 1) with | .halt _ => False | _ => True)
    (hrIdx : rIdx < 28) (htB : target ≤ B) :
    ∀ (rem j : ℕ) (regs : List ℕ) (cat : List Bool),
      j + rem = target → Inv regs → (∀ x ∈ regs, x ≤ B) → regs.length = 28 →
      regs.getD rIdx 0 = j →
      matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨lbl, regs, cat⟩ ⟨lbl + 2, regs.set rIdx target, cat⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro j regs cat hj hInv hB hlen hget
    have hj_eq : j = target := by omega
    have hs := step_of_instr (w := w) lbl regs cat hB hlen (by omega) hnh1
    rw [(hstep_read regs cat j hInv hget).2 hj_eq] at hs
    have hset : regs.set rIdx target = regs := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      by_cases hi : i = rIdx
      · subst hi; simp [List.getD_eq_getElem?_getD, hi2] at hget; simp [hget, hj_eq]
      · simp [List.getElem_set_ne (Ne.symm hi)]
    rwa [hset]
  | succ rem ih =>
    intro j regs cat hj hInv hB hlen hget
    have hlt : j < target := by omega
    have hs1 := step_of_instr (w := w) lbl regs cat hB hlen (by omega) hnh1
    rw [(hstep_read regs cat j hInv hget).1 hlt] at hs1
    have hs2 := step_of_instr (w := w) (lbl + 1) regs cat hB hlen (by omega) hnh2
    rw [hstep_inc regs cat j hInv hget] at hs2
    have htail := ih (j + 1) (regs.set rIdx (j + 1)) cat (by omega) (hInv_set regs (j + 1) hInv)
      (forall_mem_set_le hB (by omega)) (by simp [hlen]) (getD_set_eq (by omega))
    rw [List.set_set] at htail
    exact (hs1.trans hs2).trans htail

private theorem reaches_clog_loop {w : List Bool} {B lbl rTarget rLog rPow target : ℕ}
    (hlbl : lbl + 2 ≤ 117)
    (hi0 : matPowThresholdCatProgram.instr lbl = .lt (reg rPow) (reg rTarget) (lbl + 1) (lbl + 3))
    (hi1 : matPowThresholdCatProgram.instr (lbl + 1) =
      .assign rLog (add (reg rLog) (const 1)) (lbl + 2))
    (hi2 : matPowThresholdCatProgram.instr (lbl + 2) =
      .assign rPow (mul (const 2) (reg rPow)) lbl)
    (hLog : rLog < 28) (hPow : rPow < 28)
    (hneLT : rLog ≠ rTarget) (hnePT : rPow ≠ rTarget) (hneLP : rLog ≠ rPow)
    (hpB : 2 ^ Nat.clog 2 target ≤ B) (hdB : Nat.clog 2 target ≤ B) :
    ∀ (rem k : ℕ) (regs : List ℕ) (cat : List Bool),
      k + rem = Nat.clog 2 target →
      (∀ x ∈ regs, x ≤ B) → regs.length = 28 →
      regs.getD rTarget 0 = target → regs.getD rLog 0 = k → regs.getD rPow 0 = 2 ^ k →
      matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨lbl, regs, cat⟩
        ⟨lbl + 3, (regs.set rLog (Nat.clog 2 target)).set rPow (2 ^ Nat.clog 2 target), cat⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro k regs cat hk hB hlen hT hL hP
    obtain rfl : k = Nat.clog 2 target := by omega
    have hge : target ≤ 2 ^ Nat.clog 2 target := Nat.le_pow_clog (by omega) target
    have hs0 := step_of_instr (w := w) lbl regs cat hB hlen (by omega) (by rw [hi0]; trivial)
    have hex0 : matPowThresholdCatProgram.exec w ⟨lbl, regs, cat⟩ = ⟨lbl + 3, regs, cat⟩ := by
      rw [exec_lt hi0]
      simp [-List.getD_eq_getElem?_getD, hP, hT, show ¬ (2 ^ Nat.clog 2 target < target) by omega]
    rw [hex0] at hs0
    have hset : (regs.set rLog (Nat.clog 2 target)).set rPow (2 ^ Nat.clog 2 target) = regs := by
      refine List.ext_getElem (by simp) fun i hi1_lt hi2_lt => ?_
      by_cases hpi : i = rPow
      · subst hpi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2_lt,
          Option.getD_some] at hP
        simp [hP]
      · rw [List.getElem_set_ne (Ne.symm hpi)]
        by_cases hli : i = rLog
        · subst hli
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2_lt,
            Option.getD_some] at hL
          simp [hL]
        · simp [List.getElem_set_ne (Ne.symm hli)]
    rwa [hset]
  | succ rem ih =>
    intro k regs cat hk hB hlen hT hL hP
    have hlt : 2 ^ k < target := by
      by_contra hge
      have := (Nat.clog_le_iff_le_pow (by omega)).mpr (show target ≤ 2 ^ k by omega)
      omega
    have hs0 := step_of_instr (w := w) lbl regs cat hB hlen (by omega) (by rw [hi0]; trivial)
    have hex0 : matPowThresholdCatProgram.exec w ⟨lbl, regs, cat⟩ = ⟨lbl + 1, regs, cat⟩ := by
      rw [exec_lt hi0]
      simp [-List.getD_eq_getElem?_getD, hP, hT, hlt]
    rw [hex0] at hs0
    let r1 := regs.set rLog (k + 1)
    have hs1 := step_of_instr (w := w) (lbl + 1) regs cat hB hlen (by omega) (by rw [hi1]; trivial)
    have hex1 : matPowThresholdCatProgram.exec w ⟨lbl + 1, regs, cat⟩ = ⟨lbl + 2, r1, cat⟩ := by
      rw [exec_assign hi1]
      simp [-List.getD_eq_getElem?_getD, hL, r1]
    rw [hex1] at hs1
    have hB1 : ∀ x ∈ r1, x ≤ B := forall_mem_set_le hB (by omega)
    have hlen1 : r1.length = 28 := by simp [r1, hlen]
    let r2 := r1.set rPow (2 ^ (k + 1))
    have hs2 := step_of_instr (w := w) (lbl + 2) r1 cat hB1 hlen1 (by omega) (by rw [hi2]; trivial)
    have hex2 : matPowThresholdCatProgram.exec w ⟨lbl + 2, r1, cat⟩ = ⟨lbl, r2, cat⟩ := by
      have hmul : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [exec_assign hi2]
      simp [-List.getD_eq_getElem?_getD, r1, getD_set_ne hneLP, hP, hmul, r2]
    rw [hex2] at hs2
    have hpk1 : 2 ^ (k + 1) ≤ B :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans hpB
    have htail := ih (k + 1) r2 cat (by omega) (forall_mem_set_le hB1 hpk1) (by simp [r2, hlen1])
      (by rw [getD_set_ne hnePT, getD_set_ne hneLT, hT])
      (by rw [getD_set_ne hneLP.symm, getD_set_eq (by omega)])
      (by rw [getD_set_eq (by omega)])
    have heq : (r2.set rLog (Nat.clog 2 target)).set rPow (2 ^ Nat.clog 2 target) =
        (regs.set rLog (Nat.clog 2 target)).set rPow (2 ^ Nat.clog 2 target) := by
      refine List.ext_getElem (by simp [r2, r1]) fun i hi1 hi2 => ?_
      by_cases hpi : i = rPow
      · subst hpi; simp [r2, r1]
      · simp only [List.getElem_set_ne (Ne.symm hpi)]
        by_cases hli : i = rLog
        · subst hli; simp [r2, r1]
        · simp [r2, r1, List.getElem_set_ne (Ne.symm hli), List.getElem_set_ne (Ne.symm hpi)]
    rw [heq] at htail
    exact ((hs0.trans hs1).trans hs2).trans htail

/-! ### Outer streaming extraction and threshold comparison loop (`20 → 43`) -/

private theorem bool_xor3_toNat (a b c : Bool) :
    (a.toNat + b.toNat + c.toNat) % 2 = (a ^^ b ^^ c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_maj3_toNat (a b c : Bool) :
    (a.toNat + b.toNat + c.toNat) / 2 = ((a && b) || (a && c) || (b && c)).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem reaches_outerBit (I : MatPowThresholdInstance) {B : ℕ}
    (hnB : I.n ≤ B) (hm2B : 2 * I.bitWidth ≤ B) (hdB : 2 * Nat.clog 2 I.steps + 2 ≤ B)
    (h37B : 37 ^ (Nat.clog 2 I.steps + 1) ≤ B) (h10B : 10 ≤ B)
    (τ : List Bool)
    (hcat_fits : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ τ.length) :
    let d := Nat.clog 2 I.steps
    let m := I.bitWidth
    let A : Matrix (Fin I.n) (Fin I.n) (ZMod (2 ^ m)) := I.toMatrix (ZMod (2 ^ m))
    let baseVal : ZMod (2 ^ m) := decodeMats I.n d m τ ⟨0, by omega⟩ I.s I.t
    let powVal : ZMod (2 ^ m) := (A ^ (2 ^ d)) I.s I.t
    let loProp (k : ℕ) : Prop :=
      ∃ j : Fin m, j.val < k ∧ j.val < I.thr ∧ powVal.val.testBit j.val = true
    let ansProp (k : ℕ) : Prop :=
      (∃ j : Fin m, j.val < k ∧ I.thr < j.val ∧ powVal.val.testBit j.val = true) ∨
      (I.thr < k ∧ powVal.val.testBit I.thr = true ∧
        ∃ j : Fin m, j.val < I.thr ∧ powVal.val.testBit j.val = true)
    ∀ (rem bitIdx : ℕ) (rg : List ℕ),
      bitIdx + rem = m →
      (∀ x ∈ rg, x ≤ B) → rg.length = 28 →
      rg.getD 0 0 = I.n → rg.getD 1 0 = (I.s : ℕ) → rg.getD 2 0 = (I.t : ℕ) →
      rg.getD 4 0 = I.thr → rg.getD 5 0 = I.headerLen →
      rg.getD 6 0 = d → rg.getD 8 0 = m → rg.getD 9 0 = bitIdx →
      rg.getD 11 0 = (extractCarry baseVal.val (baseVal + powVal).val bitIdx).toNat →
      rg.getD 12 0 = (open scoped Classical in if loProp bitIdx then 1 else 0) →
      rg.getD 13 0 = (open scoped Classical in if ansProp bitIdx then 1 else 0) →
      ∃ rg',
        matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
          ⟨20, rg, τ⟩ ⟨43, rg', τ⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 28 ∧
        rg'.getD 13 0 = (open scoped Classical in if ansProp m then 1 else 0) := by
  intro d m A baseVal powVal loProp ansProp rem
  have hn_pos : 0 < I.n := I.n_pos
  have hs_lt : (I.s : ℕ) < I.n := I.s.isLt
  have ht_lt : (I.t : ℕ) < I.n := I.t.isLt
  have hm_pos : 0 < m := by dsimp only [m, MatPowThresholdInstance.bitWidth]; omega
  induction rem with
  | zero =>
    intro bitIdx rg hbm hB_ hlen_ h0_ h1_ h2_ h4_ h5_ h6_ h8_ h9_ h11_ h12_ h13_
    have hbi_eq : bitIdx = m := by omega
    have hs20 := step_of_instr (w := I.encode) 20 rg τ hB_ hlen_ (by omega) trivial
    have hex20 : matPowThresholdCatProgram.exec I.encode ⟨20, rg, τ⟩ = ⟨43, rg, τ⟩ := by
      rw [exec_lt (show matPowThresholdCatProgram.instr 20 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h9_, h8_, hbi_eq]
    rw [hex20] at hs20
    exact ⟨rg, hs20, hB_, hlen_, hbi_eq ▸ h13_⟩
  | succ rem ih =>
    intro bitIdx rg hbm hB_ hlen_ h0_ h1_ h2_ h4_ h5_ h6_ h8_ h9_ h11_ h12_ h13_
    have hbit : bitIdx < m := by omega
    let jFin : Fin m := ⟨bitIdx, hbit⟩
    have haddr_lt : flatAddr I.n m 0 I.s I.t bitIdx < τ.length :=
      (flatAddr_lt (by omega) hs_lt ht_lt hbit).trans_le hcat_fits
    have ha_eval : ∀ l : List ℕ, l.getD 0 0 = I.n → l.getD 1 0 = (I.s : ℕ) →
        l.getD 2 0 = (I.t : ℕ) → l.getD 8 0 = m → l.getD 9 0 = bitIdx →
        (addrExpr (const 0) (reg 1) (reg 2) (reg 9)).eval l =
          flatAddr I.n m 0 I.s I.t bitIdx := by
      intro l l0 l1 l2 l8 l9
      simp [addrExpr, flatAddr, -List.getD_eq_getElem?_getD, l0, l1, l2, l8, l9]
    have hs20 := step_of_instr (w := I.encode) 20 rg τ hB_ hlen_ (by omega) trivial
    have hex20 : matPowThresholdCatProgram.exec I.encode ⟨20, rg, τ⟩ = ⟨21, rg, τ⟩ := by
      rw [exec_lt (show matPowThresholdCatProgram.instr 20 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h9_, h8_, hbit]
    rw [hex20] at hs20
    let snap := τ.getD (flatAddr I.n m 0 I.s I.t bitIdx) false
    have hsnap_get : τ[flatAddr I.n m 0 I.s I.t bitIdx]? = some snap := by
      simp [snap, List.getD_eq_getElem?_getD, haddr_lt]
    have hsnap_bits : snap = baseVal.val.testBit bitIdx := by
      have := congrFun (toBits_ofBits (entryBits I.n m τ 0 I.s I.t)) jFin
      simpa [baseVal, decodeMats, entryBits, toBits, snap, jFin] using this.symm
    let rg24 := rg.set 10 snap.toNat
    have h21_24 : matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨21, rg, τ⟩ ⟨24, rg24, τ⟩ := by
      have hs21 := step_of_instr (w := I.encode) 21 rg τ hB_ hlen_ (by omega) trivial
      cases hsb : snap with
      | true =>
        have hex21 : matPowThresholdCatProgram.exec I.encode ⟨21, rg, τ⟩ = ⟨22, rg, τ⟩ := by
          rw [exec_catRead (show matPowThresholdCatProgram.instr 21 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, ha_eval rg h0_ h1_ h2_ h8_ h9_, hsnap_get, hsb]
        have hs22 := step_of_instr (w := I.encode) 22 rg τ hB_ hlen_ (by omega) trivial
        have hex22 : matPowThresholdCatProgram.exec I.encode ⟨22, rg, τ⟩ = ⟨24, rg24, τ⟩ := by
          rw [exec_assign (show matPowThresholdCatProgram.instr 22 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, rg24, hsb]
        rw [hex21] at hs21; rw [hex22] at hs22; exact hs21.trans hs22
      | false =>
        have hex21 : matPowThresholdCatProgram.exec I.encode ⟨21, rg, τ⟩ = ⟨23, rg, τ⟩ := by
          rw [exec_catRead (show matPowThresholdCatProgram.instr 21 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, ha_eval rg h0_ h1_ h2_ h8_ h9_, hsnap_get, hsb]
        have hs23 := step_of_instr (w := I.encode) 23 rg τ hB_ hlen_ (by omega) trivial
        have hex23 : matPowThresholdCatProgram.exec I.encode ⟨23, rg, τ⟩ = ⟨24, rg24, τ⟩ := by
          rw [exec_assign (show matPowThresholdCatProgram.instr 23 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, rg24, hsb]
        rw [hex21] at hs21; rw [hex23] at hs23; exact hs21.trans hs23
    have hrun_mp : ∀ (l0 : ℕ) (topSign : Bool) (c15 c14 : ℕ)
        (hl0 : l0 + 2 ≤ 117)
        (hi0 : matPowThresholdCatProgram.instr l0 = .assign 15 (const c15) (l0 + 1))
        (hi1 : matPowThresholdCatProgram.instr (l0 + 1) = .assign 16 (const 0) (l0 + 2))
        (hi2 : matPowThresholdCatProgram.instr (l0 + 2) = .assign 14 (const c14) 46)
        (hc15 : c15 = encodeStack [⟨false, topSign, ⟨0, by decide⟩⟩])
        (hc15B : c15 ≤ B) (hc14B : c14 ≤ B)
        (rgIn : List ℕ) (ctIn : List Bool)
        (hBIn : ∀ x ∈ rgIn, x ≤ B) (hlenIn : rgIn.length = 28)
        (hIn0 : rgIn.getD 0 0 = I.n) (hIn5 : rgIn.getD 5 0 = I.headerLen)
        (hIn6 : rgIn.getD 6 0 = d) (hIn8 : rgIn.getD 8 0 = m)
        (hctIn : (2 * d + 1) * I.n * I.n * m ≤ ctIn.length),
        ∃ rgOut ctOut,
          matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
            ⟨l0, rgIn, ctIn⟩ ⟨27, rgOut, ctOut⟩ ∧
          (∀ x ∈ rgOut, x ≤ B) ∧ rgOut.length = 28 ∧
          (∀ i < 14, rgOut.getD i 0 = rgIn.getD i 0) ∧
          rgOut.getD 14 0 = c14 ∧
          ctOut.length = ctIn.length ∧
          decodeMats I.n d m ctOut =
            Function.update (decodeMats I.n d m ctIn) ⟨0, by omega⟩
              (decodeMats I.n d m ctIn ⟨0, by omega⟩ + signedOne topSign * (A ^ (2 ^ d))) ∧
          (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx →
            ctOut.getD idx false = ctIn.getD idx false) := by
      intro l0 topSign c15 c14 hl0 hi0 hi1 hi2 hc15 hc15B hc14B rgIn ctIn
        hBIn hlenIn hIn0 hIn5 hIn6 hIn8 hctIn
      let rA := rgIn.set 15 c15
      let rB := rA.set 16 0
      let rC := rB.set 14 c14
      have hs0 := step_of_instr (w := I.encode) l0 rgIn ctIn hBIn hlenIn (by omega)
        (by rw [hi0]; trivial)
      rw [exec_assign hi0] at hs0
      have hBA : ∀ x ∈ rA, x ≤ B := forall_mem_set_le hBIn hc15B
      have hlenA : rA.length = 28 := by simp [rA, hlenIn]
      have hs1 := step_of_instr (w := I.encode) (l0 + 1) rA ctIn hBA hlenA (by omega)
        (by rw [hi1]; trivial)
      rw [exec_assign hi1] at hs1
      have hBB : ∀ x ∈ rB, x ≤ B := forall_mem_set_le hBA (Nat.zero_le _)
      have hlenB : rB.length = 28 := by simp [rB, hlenA]
      have hs2 := step_of_instr (w := I.encode) (l0 + 2) rB ctIn hBB hlenB (by omega)
        (by rw [hi2]; trivial)
      rw [exec_assign hi2] at hs2
      have hBC : ∀ x ∈ rC, x ≤ B := forall_mem_set_le hBB hc14B
      have hlenC : rC.length = 28 := by simp [rC, hlenB]
      have hC_lt14 : ∀ i < 14, rC.getD i 0 = rgIn.getD i 0 := fun i hi => by
        simp only [rC, rB, rA]
        rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]
      obtain ⟨rgOut, ctOut, hmp, hBOut, hlenOut, hregOut, hclOut, hmatOut, hothOut⟩ :=
        reaches_matPow I hnB hm2B hdB h37B topSign rC ctIn hBC hlenC
          (by rw [hC_lt14 0 (by omega), hIn0]) (by rw [hC_lt14 5 (by omega), hIn5])
          (by rw [hC_lt14 6 (by omega), hIn6]) (by rw [hC_lt14 8 (by omega), hIn8])
          (by simp only [rC, rB, rA]; rw [getD_set_ne (by decide), getD_set_ne (by decide),
            getD_set_eq (by omega), hc15])
          (by simp only [rC, rB]; rw [getD_set_ne (by decide), getD_set_eq (by omega)])
          hctIn
      exact ⟨rgOut, ctOut, ((hs0.trans hs1).trans hs2).trans hmp, hBOut, hlenOut,
        fun i hi => by rw [hregOut i (by omega), hC_lt14 i hi],
        by rw [hregOut 14 (by omega), getD_set_eq (by omega)], hclOut, hmatOut, hothOut⟩
    have hB24 : ∀ x ∈ rg24, x ≤ B := forall_mem_set_le hB_ (by cases snap <;> simp; omega)
    have hlen24 : rg24.length = 28 := by simp [rg24, hlen_]
    have h24_lt10 : ∀ i < 10, rg24.getD i 0 = rg.getD i 0 := fun i hi => getD_set_ne (by omega)
    obtain ⟨rg27a, catPlus, hmp_plus, hB27a, hlen27a, hreg27a, h27a_14, hcl_plus, hmat_plus,
        hoth_plus⟩ :=
      hrun_mp 24 true 10 0 (by omega) rfl rfl rfl (by decide) h10B (Nat.zero_le _) rg24 τ
        hB24 hlen24 (by rw [h24_lt10 0 (by omega), h0_]) (by rw [h24_lt10 5 (by omega), h5_])
        (by rw [h24_lt10 6 (by omega), h6_]) (by rw [h24_lt10 8 (by omega), h8_]) hcat_fits
    have h27a_lt10 : ∀ i < 10, rg27a.getD i 0 = rg.getD i 0 := fun i hi => by
      rw [hreg27a i (by omega), h24_lt10 i hi]
    have h27a_10 : rg27a.getD 10 0 = snap.toNat := by
      rw [hreg27a 10 (by omega), getD_set_eq (by omega)]
    have h27a_11 : rg27a.getD 11 0 = rg.getD 11 0 := by
      rw [hreg27a 11 (by omega), getD_set_ne (by decide)]
    have h27a_12 : rg27a.getD 12 0 = rg.getD 12 0 := by
      rw [hreg27a 12 (by omega), getD_set_ne (by decide)]
    have h27a_13 : rg27a.getD 13 0 = rg.getD 13 0 := by
      rw [hreg27a 13 (by omega), getD_set_ne (by decide)]
    have hs27a := step_of_instr (w := I.encode) 27 rg27a catPlus hB27a hlen27a (by omega) trivial
    have hex27a : matPowThresholdCatProgram.exec I.encode ⟨27, rg27a, catPlus⟩ =
        ⟨28, rg27a, catPlus⟩ := by
      rw [exec_lt (show matPowThresholdCatProgram.instr 27 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h27a_14]
    rw [hex27a] at hs27a
    let after := catPlus.getD (flatAddr I.n m 0 I.s I.t bitIdx) false
    have hafter_lt : flatAddr I.n m 0 I.s I.t bitIdx < catPlus.length := by omega
    have hafter_get : catPlus[flatAddr I.n m 0 I.s I.t bitIdx]? = some after := by
      simp [after, List.getD_eq_getElem?_getD, hafter_lt]
    have hafter_bits : after = (baseVal + powVal).val.testBit bitIdx := by
      have hme := congrFun (congrFun (congrFun hmat_plus ⟨0, by omega⟩) I.s) I.t
      have hdec : decodeMats I.n d m catPlus ⟨0, by omega⟩ I.s I.t = baseVal + powVal := by
        simpa [baseVal, powVal, A, signedOne] using hme
      have htb := congrFun (toBits_ofBits (entryBits I.n m catPlus 0 I.s I.t)) jFin
      simpa [← hdec, decodeMats, entryBits, toBits, after, jFin] using htb.symm
    let rg31 := rg27a.set 25 after.toNat
    have h28_31 : matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨28, rg27a, catPlus⟩ ⟨31, rg31, catPlus⟩ := by
      have ha27 := ha_eval rg27a (by rw [h27a_lt10 0 (by omega), h0_])
        (by rw [h27a_lt10 1 (by omega), h1_]) (by rw [h27a_lt10 2 (by omega), h2_])
        (by rw [h27a_lt10 8 (by omega), h8_]) (by rw [h27a_lt10 9 (by omega), h9_])
      have hs28 := step_of_instr (w := I.encode) 28 rg27a catPlus hB27a hlen27a (by omega) trivial
      cases hab : after with
      | true =>
        have hex28 : matPowThresholdCatProgram.exec I.encode ⟨28, rg27a, catPlus⟩ =
            ⟨29, rg27a, catPlus⟩ := by
          rw [exec_catRead (show matPowThresholdCatProgram.instr 28 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, ha27, hafter_get, hab]
        have hs29 := step_of_instr (w := I.encode) 29 rg27a catPlus hB27a hlen27a (by omega) trivial
        have hex29 : matPowThresholdCatProgram.exec I.encode ⟨29, rg27a, catPlus⟩ =
            ⟨31, rg31, catPlus⟩ := by
          rw [exec_assign (show matPowThresholdCatProgram.instr 29 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, rg31, hab]
        rw [hex28] at hs28; rw [hex29] at hs29; exact hs28.trans hs29
      | false =>
        have hex28 : matPowThresholdCatProgram.exec I.encode ⟨28, rg27a, catPlus⟩ =
            ⟨30, rg27a, catPlus⟩ := by
          rw [exec_catRead (show matPowThresholdCatProgram.instr 28 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, ha27, hafter_get, hab]
        have hs30 := step_of_instr (w := I.encode) 30 rg27a catPlus hB27a hlen27a (by omega) trivial
        have hex30 : matPowThresholdCatProgram.exec I.encode ⟨30, rg27a, catPlus⟩ =
            ⟨31, rg31, catPlus⟩ := by
          rw [exec_assign (show matPowThresholdCatProgram.instr 30 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, rg31, hab]
        rw [hex28] at hs28; rw [hex30] at hs30; exact hs28.trans hs30
    have hB31 : ∀ x ∈ rg31, x ≤ B := forall_mem_set_le hB27a (by cases after <;> simp; omega)
    have hlen31 : rg31.length = 28 := by simp [rg31, hlen27a]
    let carryCur := extractCarry baseVal.val (baseVal + powVal).val bitIdx
    let xBit := extractBit baseVal.val (baseVal + powVal).val bitIdx
    let carryNext := extractCarry baseVal.val (baseVal + powVal).val (bitIdx + 1)
    have hxBit_eq : xBit = powVal.val.testBit bitIdx :=
      extractBit_zmod_add baseVal powVal jFin
    have hxBit_formula : (after.toNat + snap.toNat + carryCur.toNat) % 2 = xBit.toNat := by
      have hxdef : xBit = (after ^^ snap ^^ carryCur) := by
        simp [xBit, extractBit, hafter_bits, hsnap_bits, carryCur]
      rw [hxdef]
      exact bool_xor3_toNat after snap carryCur
    have hcarryNext_formula : (snap.toNat + xBit.toNat + carryCur.toNat) / 2 = carryNext.toNat := by
      have hcdef : carryNext = ((snap && xBit) || (snap && carryCur) || (xBit && carryCur)) := by
        simp [carryNext, extractCarry, hsnap_bits, xBit, extractBit, carryCur]
      rw [hcdef]
      exact bool_maj3_toNat snap xBit carryCur
    have h11c : rg.getD 11 0 = carryCur.toNat := h11_
    let rg32 := rg31.set 26 xBit.toNat
    have hs31 := step_of_instr (w := I.encode) 31 rg31 catPlus hB31 hlen31 (by omega) trivial
    have hex31 : matPowThresholdCatProgram.exec I.encode ⟨31, rg31, catPlus⟩ =
        ⟨32, rg32, catPlus⟩ := by
      rw [exec_assign (show matPowThresholdCatProgram.instr 31 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, rg31, getD_set_eq (show 25 < rg27a.length by omega),
        getD_set_ne (show 25 ≠ 10 by decide), getD_set_ne (show 25 ≠ 11 by decide),
        h27a_10, h27a_11, h11c, hxBit_formula, rg32]
    rw [hex31] at hs31
    have hB32 : ∀ x ∈ rg32, x ≤ B := forall_mem_set_le hB31 (by cases xBit <;> simp; omega)
    have hlen32 : rg32.length = 28 := by simp [rg32, hlen31]
    let rg33 := rg32.set 11 carryNext.toNat
    have hs32 := step_of_instr (w := I.encode) 32 rg32 catPlus hB32 hlen32 (by omega) trivial
    have hex32 : matPowThresholdCatProgram.exec I.encode ⟨32, rg32, catPlus⟩ =
        ⟨33, rg33, catPlus⟩ := by
      rw [exec_assign (show matPowThresholdCatProgram.instr 32 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, rg32, rg31,
        getD_set_eq (show 26 < (rg27a.set 25 after.toNat).length by simp [hlen27a]),
        getD_set_ne (show 26 ≠ 10 by decide), getD_set_ne (show 26 ≠ 11 by decide),
        getD_set_ne (show 25 ≠ 10 by decide), getD_set_ne (show 25 ≠ 11 by decide),
        h27a_10, h27a_11, h11c, hcarryNext_formula, rg33]
    rw [hex32] at hs32
    have hB33 : ∀ x ∈ rg33, x ≤ B := forall_mem_set_le hB32 (by cases carryNext <;> simp; omega)
    have hlen33 : rg33.length = 28 := by simp [rg33, hlen32]
    have h33_lt10 : ∀ i < 10, rg33.getD i 0 = rg.getD i 0 := fun i hi => by
      simp only [rg33, rg32, rg31]
      rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega), h27a_lt10 i hi]
    have h33_11 : rg33.getD 11 0 = carryNext.toNat := by rw [getD_set_eq (by omega)]
    have h33_12 : rg33.getD 12 0 = rg.getD 12 0 := by
      simp only [rg33, rg32, rg31]
      rw [getD_set_ne (by decide), getD_set_ne (by decide), getD_set_ne (by decide), h27a_12]
    have h33_13 : rg33.getD 13 0 = rg.getD 13 0 := by
      simp only [rg33, rg32, rg31]
      rw [getD_set_ne (by decide), getD_set_ne (by decide), getD_set_ne (by decide), h27a_13]
    have h33_26 : rg33.getD 26 0 = xBit.toNat := by
      rw [getD_set_ne (by decide), getD_set_eq (by omega)]
    -- Update loNonzero (reg 12) and ans (reg 13) in labels 33 → 39
    have h33_39 : ∃ rg39,
        matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
          ⟨33, rg33, catPlus⟩ ⟨39, rg39, catPlus⟩ ∧
        (∀ x ∈ rg39, x ≤ B) ∧ rg39.length = 28 ∧
        (∀ i < 12, rg39.getD i 0 = rg33.getD i 0) ∧
        rg39.getD 12 0 = (open scoped Classical in if loProp (bitIdx + 1) then 1 else 0) ∧
        rg39.getD 13 0 = (open scoped Classical in if ansProp (bitIdx + 1) then 1 else 0) := by
      open scoped Classical in
      have hs33 := step_of_instr (w := I.encode) 33 rg33 catPlus hB33 hlen33 (by omega) trivial
      cases hxb : xBit with
      | false =>
        have htbF : powVal.val.testBit bitIdx = false := by rw [← hxBit_eq, hxb]
        have hex33 : matPowThresholdCatProgram.exec I.encode ⟨33, rg33, catPlus⟩ =
            ⟨39, rg33, catPlus⟩ := by
          rw [exec_lt (show matPowThresholdCatProgram.instr 33 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h33_26, hxb]
        rw [hex33] at hs33
        have hlo_eq : loProp (bitIdx + 1) ↔ loProp bitIdx := by
          constructor
          · rintro ⟨j, hj1, hj2, hjt⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj1) with hlt | heq
            · exact ⟨j, hlt, hj2, hjt⟩
            · rw [heq, htbF] at hjt; exact absurd hjt (by decide)
          · rintro ⟨j, hj1, hj2, hjt⟩; exact ⟨j, by omega, hj2, hjt⟩
        have hans_eq : ansProp (bitIdx + 1) ↔ ansProp bitIdx := by
          constructor
          · rintro (⟨j, hj1, hj2, hjt⟩ | ⟨ht1, ht2, hj⟩)
            · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj1) with hlt | heq
              · exact Or.inl ⟨j, hlt, hj2, hjt⟩
              · rw [heq, htbF] at hjt; exact absurd hjt (by decide)
            · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht1) with hlt | heq
              · exact Or.inr ⟨hlt, ht2, hj⟩
              · rw [heq, htbF] at ht2; exact absurd ht2 (by decide)
          · rintro (⟨j, hj1, hj2, hjt⟩ | ⟨ht1, ht2, hj⟩)
            · exact Or.inl ⟨j, by omega, hj2, hjt⟩
            · exact Or.inr ⟨by omega, ht2, hj⟩
        refine ⟨rg33, hs33, hB33, hlen33, fun _ _ => rfl, ?_, ?_⟩
        · rw [h33_12, h12_]; exact if_congr hlo_eq.symm rfl rfl
        · rw [h33_13, h13_]; exact if_congr hans_eq.symm rfl rfl
      | true =>
        have htbT : powVal.val.testBit bitIdx = true := by rw [← hxBit_eq, hxb]
        have hex33 : matPowThresholdCatProgram.exec I.encode ⟨33, rg33, catPlus⟩ =
            ⟨34, rg33, catPlus⟩ := by
          rw [exec_lt (show matPowThresholdCatProgram.instr 33 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h33_26, hxb]
        rw [hex33] at hs33
        have hs34 := step_of_instr (w := I.encode) 34 rg33 catPlus hB33 hlen33 (by omega) trivial
        by_cases hlt_thr : bitIdx < I.thr
        · have hex34 : matPowThresholdCatProgram.exec I.encode ⟨34, rg33, catPlus⟩ =
              ⟨35, rg33, catPlus⟩ := by
            rw [exec_lt (show matPowThresholdCatProgram.instr 34 = _ from rfl)]
            simp [-List.getD_eq_getElem?_getD, h33_lt10 9 (by omega), h9_,
              h33_lt10 4 (by omega), h4_, hlt_thr]
          rw [hex34] at hs34
          let rg39 := rg33.set 12 1
          have hs35 := step_of_instr (w := I.encode) 35 rg33 catPlus hB33 hlen33 (by omega) trivial
          have hex35 : matPowThresholdCatProgram.exec I.encode ⟨35, rg33, catPlus⟩ =
              ⟨39, rg39, catPlus⟩ := by
            rw [exec_assign (show matPowThresholdCatProgram.instr 35 = _ from rfl)]
            simp [-List.getD_eq_getElem?_getD, rg39]
          rw [hex35] at hs35
          have hlo1 : loProp (bitIdx + 1) := ⟨jFin, by simp [jFin], hlt_thr, htbT⟩
          have hans_eq : ansProp (bitIdx + 1) ↔ ansProp bitIdx := by
            constructor
            · rintro (⟨j, hj1, hj2, hjt⟩ | ⟨ht1, ht2, hj⟩)
              · exact Or.inl ⟨j, by omega, hj2, hjt⟩
              · omega
            · rintro (⟨j, hj1, hj2, hjt⟩ | ⟨ht1, ht2, hj⟩)
              · exact Or.inl ⟨j, by omega, hj2, hjt⟩
              · exact Or.inr ⟨by omega, ht2, hj⟩
          refine ⟨rg39, (hs33.trans hs34).trans hs35, forall_mem_set_le hB33 (by omega),
            by simp [rg39, hlen33], fun i hi => getD_set_ne (by omega), ?_, ?_⟩
          · rw [getD_set_eq (by omega), ite_eq_left hlo1]
          · rw [getD_set_ne (by decide), h33_13, h13_]; exact if_congr hans_eq.symm rfl rfl
        · have hex34 : matPowThresholdCatProgram.exec I.encode ⟨34, rg33, catPlus⟩ =
              ⟨36, rg33, catPlus⟩ := by
            rw [exec_lt (show matPowThresholdCatProgram.instr 34 = _ from rfl)]
            simp [-List.getD_eq_getElem?_getD, h33_lt10 9 (by omega), h9_,
              h33_lt10 4 (by omega), h4_, hlt_thr]
          rw [hex34] at hs34
          have hlo_eq : loProp (bitIdx + 1) ↔ loProp bitIdx := by
            constructor
            · rintro ⟨j, hj1, hj2, hjt⟩; exact ⟨j, by omega, hj2, hjt⟩
            · rintro ⟨j, hj1, hj2, hjt⟩; exact ⟨j, by omega, hj2, hjt⟩
          have hs36 := step_of_instr (w := I.encode) 36 rg33 catPlus hB33 hlen33 (by omega) trivial
          by_cases hgt_thr : I.thr < bitIdx
          · have hex36 : matPowThresholdCatProgram.exec I.encode ⟨36, rg33, catPlus⟩ =
                ⟨38, rg33, catPlus⟩ := by
              rw [exec_lt (show matPowThresholdCatProgram.instr 36 = _ from rfl)]
              simp [-List.getD_eq_getElem?_getD, h33_lt10 9 (by omega), h9_,
                h33_lt10 4 (by omega), h4_, hgt_thr]
            rw [hex36] at hs36
            let rg39 := rg33.set 13 1
            have hs38 := step_of_instr (w := I.encode) 38 rg33 catPlus hB33 hlen33 (by omega)
              trivial
            have hex38 : matPowThresholdCatProgram.exec I.encode ⟨38, rg33, catPlus⟩ =
                ⟨39, rg39, catPlus⟩ := by
              rw [exec_assign (show matPowThresholdCatProgram.instr 38 = _ from rfl)]
              simp [-List.getD_eq_getElem?_getD, rg39]
            rw [hex38] at hs38
            have hans1 : ansProp (bitIdx + 1) := Or.inl ⟨jFin, by simp [jFin], hgt_thr, htbT⟩
            refine ⟨rg39, ((hs33.trans hs34).trans hs36).trans hs38,
              forall_mem_set_le hB33 (by omega), by simp [rg39, hlen33],
              fun i hi => getD_set_ne (by omega), ?_, ?_⟩
            · rw [getD_set_ne (by decide), h33_12, h12_]; exact if_congr hlo_eq.symm rfl rfl
            · rw [getD_set_eq (by omega), ite_eq_left hans1]
          · have heq_thr : bitIdx = I.thr := by omega
            have hex36 : matPowThresholdCatProgram.exec I.encode ⟨36, rg33, catPlus⟩ =
                ⟨37, rg33, catPlus⟩ := by
              rw [exec_lt (show matPowThresholdCatProgram.instr 36 = _ from rfl)]
              simp [-List.getD_eq_getElem?_getD, h33_lt10 9 (by omega), h9_,
                h33_lt10 4 (by omega), h4_, hgt_thr]
            rw [hex36] at hs36
            have hs37 := step_of_instr (w := I.encode) 37 rg33 catPlus hB33 hlen33 (by omega)
              trivial
            by_cases hlo : loProp bitIdx
            · have h12_1 : rg33.getD 12 0 = 1 := by rw [h33_12, h12_, ite_eq_left hlo]
              have hex37 : matPowThresholdCatProgram.exec I.encode ⟨37, rg33, catPlus⟩ =
                  ⟨38, rg33, catPlus⟩ := by
                rw [exec_lt (show matPowThresholdCatProgram.instr 37 = _ from rfl)]
                simp [-List.getD_eq_getElem?_getD, h12_1]
              rw [hex37] at hs37
              let rg39 := rg33.set 13 1
              have hs38 := step_of_instr (w := I.encode) 38 rg33 catPlus hB33 hlen33 (by omega)
                trivial
              have hex38 : matPowThresholdCatProgram.exec I.encode ⟨38, rg33, catPlus⟩ =
                  ⟨39, rg39, catPlus⟩ := by
                rw [exec_assign (show matPowThresholdCatProgram.instr 38 = _ from rfl)]
                simp [-List.getD_eq_getElem?_getD, rg39]
              rw [hex38] at hs38
              have hans1 : ansProp (bitIdx + 1) := by
                obtain ⟨j, _, hj2, hjt⟩ := hlo
                exact Or.inr ⟨by omega, heq_thr ▸ htbT, ⟨j, hj2, hjt⟩⟩
              refine ⟨rg39, (((hs33.trans hs34).trans hs36).trans hs37).trans hs38,
                forall_mem_set_le hB33 (by omega), by simp [rg39, hlen33],
                fun i hi => getD_set_ne (by omega), ?_, ?_⟩
              · rw [getD_set_ne (by decide), h33_12, h12_]; exact if_congr hlo_eq.symm rfl rfl
              · rw [getD_set_eq (by omega), ite_eq_left hans1]
            · have h12_0 : rg33.getD 12 0 = 0 := by rw [h33_12, h12_, ite_eq_right hlo]
              have hex37 : matPowThresholdCatProgram.exec I.encode ⟨37, rg33, catPlus⟩ =
                  ⟨39, rg33, catPlus⟩ := by
                rw [exec_lt (show matPowThresholdCatProgram.instr 37 = _ from rfl)]
                simp [-List.getD_eq_getElem?_getD, h12_0]
              rw [hex37] at hs37
              have hans_eq : ansProp (bitIdx + 1) ↔ ansProp bitIdx := by
                constructor
                · rintro (⟨j, hj1, hj2, hjt⟩ | ⟨_, _, ⟨j, hj2, hjt⟩⟩)
                  · omega
                  · exact absurd ⟨j, by omega, hj2, hjt⟩ hlo
                · rintro (⟨j, hj1, hj2, hjt⟩ | ⟨ht1, ht2, hj⟩)
                  · exact Or.inl ⟨j, by omega, hj2, hjt⟩
                  · exact Or.inr ⟨by omega, ht2, hj⟩
              refine ⟨rg33, ((hs33.trans hs34).trans hs36).trans hs37, hB33, hlen33,
                fun _ _ => rfl, ?_, ?_⟩
              · rw [h33_12, h12_]; exact if_congr hlo_eq.symm rfl rfl
              · rw [h33_13, h13_]; exact if_congr hans_eq.symm rfl rfl
    obtain ⟨rg39, hrun33_39, hB39, hlen39, h39_lt12, h39_12, h39_13⟩ := h33_39
    have h39_lt10 : ∀ i < 10, rg39.getD i 0 = rg.getD i 0 := fun i hi => by
      rw [h39_lt12 i (by omega), h33_lt10 i hi]
    obtain ⟨rg27b, catRest, hmp_sub, hB27b, hlen27b, hreg27b, h27b_14, hcl_rest, hmat_rest,
        hoth_rest⟩ :=
      hrun_mp 39 false 1 1 (by omega) rfl rfl rfl (by decide) (by omega) (by omega) rg39 catPlus
        hB39 hlen39 (by rw [h39_lt10 0 (by omega), h0_]) (by rw [h39_lt10 5 (by omega), h5_])
        (by rw [h39_lt10 6 (by omega), h6_]) (by rw [h39_lt10 8 (by omega), h8_])
        (by rw [hcl_plus]; exact hcat_fits)
    have hcat_eq : catRest = τ := by
      refine cat_eq_of_decodeMats_eq hn_pos hm_pos (hcl_rest.trans hcl_plus) ?_
        fun idx hidx => (hoth_rest idx hidx).trans (hoth_plus idx hidx)
      funext r
      rw [hmat_rest, hmat_plus]
      by_cases hr : r = ⟨0, by omega⟩
      · subst hr
        simp only [Function.update_self]
        ext u v; simp [signedOne, add_assoc]
      · simp only [Function.update_of_ne hr]
    subst hcat_eq
    have hs27b := step_of_instr (w := I.encode) 27 rg27b catRest hB27b hlen27b (by omega) trivial
    have hex27b : matPowThresholdCatProgram.exec I.encode ⟨27, rg27b, catRest⟩ =
        ⟨42, rg27b, catRest⟩ := by
      rw [exec_lt (show matPowThresholdCatProgram.instr 27 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h27b_14]
    rw [hex27b] at hs27b
    let rgNext := rg27b.set 9 (bitIdx + 1)
    have hs42 := step_of_instr (w := I.encode) 42 rg27b catRest hB27b hlen27b (by omega) trivial
    have hex42 : matPowThresholdCatProgram.exec I.encode ⟨42, rg27b, catRest⟩ =
        ⟨20, rgNext, catRest⟩ := by
      rw [exec_assign (show matPowThresholdCatProgram.instr 42 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, hreg27b 9 (by omega), h39_lt10 9 (by omega), h9_, rgNext]
    rw [hex42] at hs42
    have hbi1_B : bitIdx + 1 ≤ B := by omega
    obtain ⟨rg', htail, hB', hlen', h13'⟩ :=
      ih (bitIdx + 1) rgNext (by omega) (forall_mem_set_le hB27b hbi1_B)
        (by simp [rgNext, hlen27b])
        (by rw [getD_set_ne (by decide), hreg27b 0 (by omega), h39_lt10 0 (by omega), h0_])
        (by rw [getD_set_ne (by decide), hreg27b 1 (by omega), h39_lt10 1 (by omega), h1_])
        (by rw [getD_set_ne (by decide), hreg27b 2 (by omega), h39_lt10 2 (by omega), h2_])
        (by rw [getD_set_ne (by decide), hreg27b 4 (by omega), h39_lt10 4 (by omega), h4_])
        (by rw [getD_set_ne (by decide), hreg27b 5 (by omega), h39_lt10 5 (by omega), h5_])
        (by rw [getD_set_ne (by decide), hreg27b 6 (by omega), h39_lt10 6 (by omega), h6_])
        (by rw [getD_set_ne (by decide), hreg27b 8 (by omega), h39_lt10 8 (by omega), h8_])
        (by rw [getD_set_eq (by omega)])
        (by rw [getD_set_ne (by decide), hreg27b 11 (by omega), h39_lt12 11 (by omega), h33_11])
        (by rw [getD_set_ne (by decide), hreg27b 12 (by omega), h39_12])
        (by rw [getD_set_ne (by decide), hreg27b 13 (by omega), h39_13])
    refine ⟨rg', ((((((((hs20.trans h21_24).trans hmp_plus).trans hs27a).trans h28_31).trans
      hs31).trans hs32).trans hrun33_39).trans hmp_sub).trans ((hs27b.trans hs42).trans htail),
      hB', hlen', h13'⟩

/-! ### Full catalytic execution theorem and `MatPowThreshold ∈ CL` -/

/-- Full bounded execution of `matPowThresholdCatProgram`: for any instance `I` and any catalytic
bit-string `τ` of length at least `(2 * ⌈log₂ steps⌉ + 1) * n ^ 2 * I.bitWidth`, the program halts
with `cEnd.cat = τ` (exact bit-for-bit catalytic tape restoration) and exact threshold verdict
`decide (I ∈ MatPowThreshold)`. -/
theorem matPowThresholdCatProgram_reaches (I : MatPowThresholdInstance) (τ : List Bool)
    (hcat_fits : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ τ.length) :
    let B := (I.encode.length + 1) ^ 18
    ∃ cEnd,
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        (matPowThresholdCatProgram.initCfg τ) cEnd ∧
      (∀ x ∈ cEnd.regs, x ≤ B) ∧
      cEnd.regs.length = matPowThresholdCatProgram.registers ∧
      cEnd.label ≤ matPowThresholdCatProgram.code.length ∧
      cEnd.cat = τ ∧
      matPowThresholdCatProgram.instr cEnd.label =
        .halt (open scoped Classical in decide (I ∈ MatPowThreshold)) := by
  let N := I.encode.length
  let B := (N + 1) ^ 18
  let n := I.n
  let s := (I.s : ℕ)
  let t := (I.t : ℕ)
  let steps := I.steps
  let thr := I.thr
  let d := Nat.clog 2 steps
  let clogN := Nat.clog 2 n
  let m := I.bitWidth
  have hn_pos : 0 < n := I.n_pos
  have hs_lt : s < n := I.s.isLt
  have ht_lt : t < n := I.t.isLt
  have hsteps_pos : 0 < steps := I.stepsPos
  have hN_eq : N = I.headerLen + 2 * n ^ 2 := I.length_encode
  have hhdr_eq : I.headerLen = n + s + t + steps + thr + 5 := rfl
  have hN_ge5 : 5 ≤ N := by omega
  have hn_le_N : n ≤ N := by omega
  have hsteps_le_N : steps ≤ N := by omega
  have hthr_le_N : thr ≤ N := by omega
  have hclog_two_bound : ∀ k : ℕ, 0 < k → 2 ^ Nat.clog 2 k < 2 * k := by
    intro k hk
    rcases eq_or_ne k 1 with rfl | hne
    · simp
    · have hgt : 1 < k := by omega
      have hpos : 0 < Nat.clog 2 k := Nat.clog_pos (by decide) hgt
      have hlt : 2 ^ (Nat.clog 2 k - 1) < k := Nat.pow_pred_clog_lt_self 2 hgt
      have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      omega
  have hd_le_steps : d ≤ steps := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have hclogN_le_n : clogN ≤ n := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have h2d_lt : 2 ^ d < 2 * steps := hclog_two_bound steps hsteps_pos
  have h2clogN_lt : 2 ^ clogN < 2 * n := hclog_two_bound n hn_pos
  have hm_eq : m = 2 ^ d * (clogN + 1) + thr + 2 := rfl
  have h37B : 37 ^ (d + 1) ≤ B := by
    have h37 : 37 ^ d ≤ (2 ^ d) ^ 6 := by
      rw [← pow_mul, Nat.mul_comm d 6, pow_mul]
      exact Nat.pow_le_pow_left (by decide : 37 ≤ 2 ^ 6) d
    have h2d6 : (2 ^ d) ^ 6 ≤ (2 * N) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have h2N6 : 37 * (2 * N) ^ 6 ≤ (N + 1) ^ 18 := by
      have h1 : (2 * N) ^ 6 = 64 * N ^ 6 := by ring
      have h3 : 2368 ≤ (N + 1) ^ 12 := by
        calc 2368 ≤ 6 ^ 12 := by decide
          _ ≤ (N + 1) ^ 12 := Nat.pow_le_pow_left (by omega) 12
      have h4 : N ^ 6 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_left (Nat.le_succ N) 6
      calc 37 * (2 * N) ^ 6 = 2368 * N ^ 6 := by rw [h1]; ring
        _ ≤ (N + 1) ^ 12 * (N + 1) ^ 6 := Nat.mul_le_mul h3 h4
        _ = (N + 1) ^ 18 := by ring
    calc 37 ^ (d + 1) = 37 * 37 ^ d := by rw [pow_succ, mul_comm]
      _ ≤ 37 * (2 ^ d) ^ 6 := Nat.mul_le_mul_left 37 h37
      _ ≤ 37 * (2 * N) ^ 6 := Nat.mul_le_mul_left 37 h2d6
      _ ≤ (N + 1) ^ 18 := h2N6
  have hB_ge : (N + 1) ^ 3 ≤ B := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow3_exp : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
  have hm_le : m ≤ 2 * N * (N + 1) + N + 2 := by
    have h1 : 2 ^ d ≤ 2 * N := by omega
    have h2 : clogN + 1 ≤ N + 1 := by omega
    have h12 : 2 ^ d * (clogN + 1) ≤ (2 * N) * (N + 1) := Nat.mul_le_mul h1 h2
    omega
  have hm2B : 2 * m ≤ B := by nlinarith only [hm_le, hB_ge, hpow3_exp, hN_ge5]
  have h2NB : 2 * N + 2 ≤ B := by nlinarith only [hB_ge, hpow3_exp, hN_ge5]
  have hhdrB : I.headerLen ≤ B := by omega
  have hnB : n ≤ B := by omega
  have hdB : 2 * d + 2 ≤ B := by omega
  have h2dB : 2 ^ d ≤ B := by omega
  have h2clogNB : 2 ^ clogN ≤ B := by omega
  have hclogNB : clogN ≤ B := by omega
  have h10B : 10 ≤ B := by omega
  -- Step 1: Read unary header `1^n 0 1^s 0 1^t 0 1^steps 0 1^thr 0` (0 → 10)
  let r0 := List.replicate 28 0
  have hB0 : ∀ x ∈ r0, x ≤ B := fun x hx => by
    rw [List.mem_replicate] at hx; rw [hx.2]; exact Nat.zero_le _
  have hread_n : matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
      ⟨0, r0, τ⟩ ⟨2, r0.set 0 n, τ⟩ :=
    reaches_count_inRead (target := n) (fun _ => True) (fun _ _ _ => trivial)
      (fun regs cat j _ hj => ⟨fun hlt => by
          have := I.getElem?_encode_n hlt.le
          rw [exec_inRead (show matPowThresholdCatProgram.instr 0 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, hj, this, n, hlt],
        fun heq => by
          have := I.getElem?_encode_n le_rfl
          rw [exec_inRead (show matPowThresholdCatProgram.instr 0 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, hj, heq, this, n]⟩)
      (fun regs cat j _ hj => by
          rw [exec_assign (show matPowThresholdCatProgram.instr 1 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, hj])
      (by omega) trivial trivial (by omega) hnB n 0 r0 τ (by omega) trivial hB0
      (by simp [r0]) (by simp [r0])
  let r_n := r0.set 0 n
  have hBn : ∀ x ∈ r_n, x ≤ B := forall_mem_set_le hB0 hnB
  have hread_s : matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
      ⟨2, r_n, τ⟩ ⟨4, r_n.set 1 s, τ⟩ :=
    reaches_count_inRead (target := s) (fun regs => regs.getD 0 0 = n)
      (fun regs v h => by rw [getD_set_ne (by decide), h])
      (fun regs cat j h0 hj => ⟨fun hlt => by
          have := I.getElem?_encode_s hlt.le
          rw [exec_inRead (show matPowThresholdCatProgram.instr 2 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h0, hj, this, n, s, hlt],
        fun heq => by
          have := I.getElem?_encode_s le_rfl
          rw [exec_inRead (show matPowThresholdCatProgram.instr 2 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h0, hj, heq, this, n, s]⟩)
      (fun regs cat j _ hj => by
          rw [exec_assign (show matPowThresholdCatProgram.instr 3 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, hj])
      (by omega) trivial trivial (by omega) (by omega) s 0 r_n τ (by omega)
      (by simp [r_n, r0]) hBn (by simp [r_n, r0]) (by simp [r_n, r0])
  let r_ns := r_n.set 1 s
  have hBns : ∀ x ∈ r_ns, x ≤ B := forall_mem_set_le hBn (by omega)
  have hread_t : matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
      ⟨4, r_ns, τ⟩ ⟨6, r_ns.set 2 t, τ⟩ :=
    reaches_count_inRead (target := t) (fun regs => regs.getD 0 0 = n ∧ regs.getD 1 0 = s)
      (fun regs v ⟨h0, h1⟩ => ⟨by rw [getD_set_ne (by decide), h0],
        by rw [getD_set_ne (by decide), h1]⟩)
      (fun regs cat j ⟨h0, h1⟩ hj => ⟨fun hlt => by
          have := I.getElem?_encode_t hlt.le
          rw [exec_inRead (show matPowThresholdCatProgram.instr 4 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h0, h1, hj, this, n, s, t, hlt],
        fun heq => by
          have := I.getElem?_encode_t le_rfl
          rw [exec_inRead (show matPowThresholdCatProgram.instr 4 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h0, h1, hj, heq, this, n, s, t]⟩)
      (fun regs cat j _ hj => by
          rw [exec_assign (show matPowThresholdCatProgram.instr 5 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, hj])
      (by omega) trivial trivial (by omega) (by omega) t 0 r_ns τ (by omega)
      ⟨by rw [getD_set_ne (by decide), getD_set_eq (by simp [r0])],
        by rw [getD_set_eq (by simp [r_n, r0])]⟩
      hBns (by simp [r_ns, r_n, r0]) (by simp [r_ns, r_n, r0])
  let r_nst := r_ns.set 2 t
  have hBnst : ∀ x ∈ r_nst, x ≤ B := forall_mem_set_le hBns (by omega)
  have hread_steps : matPowThresholdCatProgram.Reaches I.encode
      (matPowThresholdCatProgram.Running B) ⟨6, r_nst, τ⟩ ⟨8, r_nst.set 3 steps, τ⟩ :=
    reaches_count_inRead (target := steps)
      (fun regs => regs.getD 0 0 = n ∧ regs.getD 1 0 = s ∧ regs.getD 2 0 = t)
      (fun regs v ⟨h0, h1, h2⟩ => ⟨by rw [getD_set_ne (by decide), h0],
        by rw [getD_set_ne (by decide), h1], by rw [getD_set_ne (by decide), h2]⟩)
      (fun regs cat j ⟨h0, h1, h2⟩ hj => ⟨fun hlt => by
          have := I.getElem?_encode_steps hlt.le
          rw [exec_inRead (show matPowThresholdCatProgram.instr 6 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h0, h1, h2, hj, this, n, s, t, steps, hlt],
        fun heq => by
          have := I.getElem?_encode_steps le_rfl
          rw [exec_inRead (show matPowThresholdCatProgram.instr 6 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h0, h1, h2, hj, heq, this, n, s, t, steps]⟩)
      (fun regs cat j _ hj => by
          rw [exec_assign (show matPowThresholdCatProgram.instr 7 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, hj])
      (by omega) trivial trivial (by omega) (by omega) steps 0 r_nst τ (by omega)
      ⟨by rw [getD_set_ne (by decide), getD_set_ne (by decide), getD_set_eq (by simp [r0])],
        by rw [getD_set_ne (by decide), getD_set_eq (by simp [r_n, r0])],
        by rw [getD_set_eq (by simp [r_ns, r_n, r0])]⟩
      hBnst (by simp [r_nst, r_ns, r_n, r0]) (by simp [r_nst, r_ns, r_n, r0])
  let r_nsts := r_nst.set 3 steps
  have hBnsts : ∀ x ∈ r_nsts, x ≤ B := forall_mem_set_le hBnst (by omega)
  have hread_thr : matPowThresholdCatProgram.Reaches I.encode
      (matPowThresholdCatProgram.Running B) ⟨8, r_nsts, τ⟩ ⟨10, r_nsts.set 4 thr, τ⟩ :=
    reaches_count_inRead (target := thr)
      (fun regs => regs.getD 0 0 = n ∧ regs.getD 1 0 = s ∧ regs.getD 2 0 = t ∧
        regs.getD 3 0 = steps)
      (fun regs v ⟨h0, h1, h2, h3⟩ => ⟨by rw [getD_set_ne (by decide), h0],
        by rw [getD_set_ne (by decide), h1], by rw [getD_set_ne (by decide), h2],
        by rw [getD_set_ne (by decide), h3]⟩)
      (fun regs cat j ⟨h0, h1, h2, h3⟩ hj => ⟨fun hlt => by
          have := I.getElem?_encode_thr hlt.le
          rw [exec_inRead (show matPowThresholdCatProgram.instr 8 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h0, h1, h2, h3, hj, this, n, s, t, steps, thr, hlt],
        fun heq => by
          have := I.getElem?_encode_thr le_rfl
          rw [exec_inRead (show matPowThresholdCatProgram.instr 8 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, h0, h1, h2, h3, hj, heq, this, n, s, t, steps, thr]⟩)
      (fun regs cat j _ hj => by
          rw [exec_assign (show matPowThresholdCatProgram.instr 9 = _ from rfl)]
          simp [-List.getD_eq_getElem?_getD, hj])
      (by omega) trivial trivial (by omega) (by omega) thr 0 r_nsts τ (by omega)
      ⟨by rw [getD_set_ne (by decide), getD_set_ne (by decide), getD_set_ne (by decide),
            getD_set_eq (by simp [r0])],
        by rw [getD_set_ne (by decide), getD_set_ne (by decide), getD_set_eq (by simp [r_n, r0])],
        by rw [getD_set_ne (by decide), getD_set_eq (by simp [r_ns, r_n, r0])],
        by rw [getD_set_eq (by simp [r_nst, r_ns, r_n, r0])]⟩
      hBnsts (by simp [r_nsts, r_nst, r_ns, r_n, r0]) (by simp [r_nsts, r_nst, r_ns, r_n, r0])
  -- Step 2: Setup hdr, d, 2^d, clogN, 2^clogN, m (10 → 20)
  let r10 := r_nsts.set 4 thr
  have hB10 : ∀ x ∈ r10, x ≤ B := forall_mem_set_le hBnsts (by omega)
  have hlen10 : r10.length = 28 := by simp [r10, r_nsts, r_nst, r_ns, r_n, r0]
  have h10_0 : r10.getD 0 0 = n := by
    simp only [r10, r_nsts, r_nst, r_ns, r_n]
    rw [getD_set_ne (by decide), getD_set_ne (by decide), getD_set_ne (by decide),
      getD_set_ne (by decide), getD_set_eq (by simp [r0])]
  have h10_1 : r10.getD 1 0 = s := by
    simp only [r10, r_nsts, r_nst, r_ns]
    rw [getD_set_ne (by decide), getD_set_ne (by decide), getD_set_ne (by decide),
      getD_set_eq (by simp [r_n, r0])]
  have h10_2 : r10.getD 2 0 = t := by
    simp only [r10, r_nsts, r_nst]
    rw [getD_set_ne (by decide), getD_set_ne (by decide), getD_set_eq (by simp [r_ns, r_n, r0])]
  have h10_3 : r10.getD 3 0 = steps := by
    simp only [r10, r_nsts]
    rw [getD_set_ne (by decide), getD_set_eq (by simp [r_nst, r_ns, r_n, r0])]
  have h10_4 : r10.getD 4 0 = thr := by
    rw [getD_set_eq (by simp [r_nsts, r_nst, r_ns, r_n, r0])]
  let r11 := r10.set 5 I.headerLen
  have hs10 := step_of_instr (w := I.encode) 10 r10 τ hB10 hlen10 (by omega) trivial
  have hex10 : matPowThresholdCatProgram.exec I.encode ⟨10, r10, τ⟩ = ⟨11, r11, τ⟩ := by
    rw [exec_assign (show matPowThresholdCatProgram.instr 10 = _ from rfl)]
    simp [-List.getD_eq_getElem?_getD, h10_0, h10_1, h10_2, h10_3, h10_4, hhdr_eq, r11]
  rw [hex10] at hs10
  have hB11 : ∀ x ∈ r11, x ≤ B := forall_mem_set_le hB10 hhdrB
  have hlen11 : r11.length = 28 := by simp [r11, hlen10]
  let r12 := r11.set 7 1
  have hs11 := step_of_instr (w := I.encode) 11 r11 τ hB11 hlen11 (by omega) trivial
  have hex11 : matPowThresholdCatProgram.exec I.encode ⟨11, r11, τ⟩ = ⟨12, r12, τ⟩ := by
    rw [exec_assign (show matPowThresholdCatProgram.instr 11 = _ from rfl)]
    simp [-List.getD_eq_getElem?_getD, r12]
  rw [hex11] at hs11
  have hB12 : ∀ x ∈ r12, x ≤ B := forall_mem_set_le hB11 (by omega)
  have hlen12 : r12.length = 28 := by simp [r12, hlen11]
  have hclog_steps := reaches_clog_loop (w := I.encode) (B := B) (lbl := 12)
    (rTarget := 3) (rLog := 6) (rPow := 7) (target := steps) (by omega) rfl rfl rfl
    (by omega) (by omega) (by decide) (by decide) (by decide) h2dB (by omega)
    d 0 r12 τ (Nat.zero_add d) hB12 hlen12
    (by rw [getD_set_ne (by decide), getD_set_ne (by decide), h10_3])
    (by simp [r12, r11, r10, r_nsts, r_nst, r_ns, r_n, r0])
    (by rw [getD_set_eq (by omega)]; rfl)
  let r15 := (r12.set 6 d).set 7 (2 ^ d)
  have hB15 : ∀ x ∈ r15, x ≤ B := forall_mem_set_le (forall_mem_set_le hB12 (by omega)) h2dB
  have hlen15 : r15.length = 28 := by simp [r15, hlen12]
  let r16 := r15.set 25 1
  have hs15 := step_of_instr (w := I.encode) 15 r15 τ hB15 hlen15 (by omega) trivial
  have hex15 : matPowThresholdCatProgram.exec I.encode ⟨15, r15, τ⟩ = ⟨16, r16, τ⟩ := by
    rw [exec_assign (show matPowThresholdCatProgram.instr 15 = _ from rfl)]
    simp [-List.getD_eq_getElem?_getD, r16]
  rw [hex15] at hs15
  have hB16 : ∀ x ∈ r16, x ≤ B := forall_mem_set_le hB15 (by omega)
  have hlen16 : r16.length = 28 := by simp [r16, hlen15]
  have hclog_n := reaches_clog_loop (w := I.encode) (B := B) (lbl := 16)
    (rTarget := 0) (rLog := 24) (rPow := 25) (target := n) (by omega) rfl rfl rfl
    (by omega) (by omega) (by decide) (by decide) (by decide) h2clogNB hclogNB
    clogN 0 r16 τ (Nat.zero_add clogN) hB16 hlen16
    (by simp only [r16, r15, r12, r11]; rw [getD_set_ne (by decide), getD_set_ne (by decide),
      getD_set_ne (by decide), getD_set_ne (by decide), getD_set_ne (by decide), h10_0])
    (by simp [r16, r15, r12, r11, r10, r_nsts, r_nst, r_ns, r_n, r0])
    (by rw [getD_set_eq (by omega)]; rfl)
  let r19 := (r16.set 24 clogN).set 25 (2 ^ clogN)
  have hB19 : ∀ x ∈ r19, x ≤ B := forall_mem_set_le (forall_mem_set_le hB16 hclogNB) h2clogNB
  have hlen19 : r19.length = 28 := by simp [r19, hlen16]
  have h19_4 : r19.getD 4 0 = thr := by
    simp only [r19, r16, r15, r12, r11]
    rw [getD_set_ne (by decide), getD_set_ne (by decide), getD_set_ne (by decide),
      getD_set_ne (by decide), getD_set_ne (by decide), getD_set_ne (by decide),
      getD_set_ne (by decide), h10_4]
  have h19_7 : r19.getD 7 0 = 2 ^ d := by
    simp only [r19, r16, r15]
    rw [getD_set_ne (by decide), getD_set_ne (by decide), getD_set_ne (by decide),
      getD_set_eq (by simp [hlen12])]
  have h19_24 : r19.getD 24 0 = clogN := by
    rw [getD_set_ne (by decide), getD_set_eq (by omega)]
  let r20 := r19.set 8 m
  have hs19 := step_of_instr (w := I.encode) 19 r19 τ hB19 hlen19 (by omega) trivial
  have hex19 : matPowThresholdCatProgram.exec I.encode ⟨19, r19, τ⟩ = ⟨20, r20, τ⟩ := by
    rw [exec_assign (show matPowThresholdCatProgram.instr 19 = _ from rfl)]
    simp [-List.getD_eq_getElem?_getD, h19_7, h19_24, h19_4, hm_eq, r20]
  rw [hex19] at hs19
  have hB20 : ∀ x ∈ r20, x ≤ B := forall_mem_set_le hB19 (by omega)
  have hlen20 : r20.length = 28 := by simp [r20, hlen19]
  -- Step 3: Outer LSB-to-MSB streaming extraction & threshold loop (20 → 43)
  let A : Matrix (Fin I.n) (Fin I.n) (ZMod (2 ^ m)) := I.toMatrix (ZMod (2 ^ m))
  let baseVal : ZMod (2 ^ m) := decodeMats I.n d m τ ⟨0, by omega⟩ I.s I.t
  let powVal : ZMod (2 ^ m) := (A ^ (2 ^ d)) I.s I.t
  obtain ⟨rg43, hloop, hB43, hlen43, h13_43⟩ :=
    reaches_outerBit I hnB hm2B hdB h37B h10B τ hcat_fits m 0 r20 (by omega) hB20 hlen20
      (by simp only [r20, r19, r16, r15, r12, r11]; repeat rw [getD_set_ne (by decide)]
          exact h10_0)
      (by simp only [r20, r19, r16, r15, r12, r11]; repeat rw [getD_set_ne (by decide)]
          exact h10_1)
      (by simp only [r20, r19, r16, r15, r12, r11]; repeat rw [getD_set_ne (by decide)]
          exact h10_2)
      (by rw [getD_set_ne (by decide), h19_4])
      (by simp only [r20, r19, r16, r15, r12]; repeat rw [getD_set_ne (by decide)]
          exact getD_set_eq (by omega))
      (by simp only [r20, r19, r16, r15]; repeat rw [getD_set_ne (by decide)]
          exact getD_set_eq (by omega))
      (by rw [getD_set_eq (by omega)])
      (by simp [r20, r19, r16, r15, r12, r11, r10, r_nsts, r_nst, r_ns, r_n, r0])
      (by simp [r20, r19, r16, r15, r12, r11, r10, r_nsts, r_nst, r_ns, r_n, r0, extractCarry])
      (by simp [r20, r19, r16, r15, r12, r11, r10, r_nsts, r_nst, r_ns, r_n, r0])
      (by simp [r20, r19, r16, r15, r12, r11, r10, r_nsts, r_nst, r_ns, r_n, r0])
  have hpre43 : matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
      (matPowThresholdCatProgram.initCfg τ) ⟨43, rg43, τ⟩ :=
    ((((((((((hread_n.trans hread_s).trans hread_t).trans hread_steps).trans hread_thr).trans
      hs10).trans hs11).trans hclog_steps).trans hs15).trans hclog_n).trans hs19).trans hloop
  -- Step 4: Halt with `true` iff `2 ^ thr < powVal.val` iff `I ∈ MatPowThreshold`
  have hans_iff :
      ((∃ j : Fin m, j.val < m ∧ I.thr < j.val ∧ powVal.val.testBit j.val = true) ∨
        (I.thr < m ∧ powVal.val.testBit I.thr = true ∧
          ∃ j : Fin m, j.val < I.thr ∧ powVal.val.testBit j.val = true)) ↔
      I ∈ MatPowThreshold := by
    have hthr_lt_m : I.thr < m := by dsimp only [m, MatPowThresholdInstance.bitWidth]; omega
    have hval_eq : powVal.val = (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) I.s I.t :=
      I.zmod_toMatrix_pow_val I.s I.t
    have hval_lt : powVal.val < 2 ^ m := by
      rw [hval_eq]; exact I.toMatrix_pow_lt_two_pow_bitWidth I.s I.t
    rw [mem_MatPowThreshold, ← hval_eq, two_pow_lt_iff_testBit hval_lt hthr_lt_m]
    constructor
    · rintro (⟨j, _, h1, h2⟩ | ⟨_, h1, h2⟩)
      · exact Or.inl ⟨j, h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · rintro (⟨j, h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨j, j.isLt, h1, h2⟩
      · exact Or.inr ⟨hthr_lt_m, h1, h2⟩
  have hs43 := step_of_instr (w := I.encode) 43 rg43 τ hB43 hlen43 (by omega) trivial
  open scoped Classical in
  by_cases hmem : I ∈ MatPowThreshold
  · have hans : _ := hans_iff.mpr hmem
    have h13eq : rg43.getD 13 0 = 1 := by
      rw [h13_43]
      split_ifs with h
      · rfl
      · exact absurd hans h
    have hex43 : matPowThresholdCatProgram.exec I.encode ⟨43, rg43, τ⟩ = ⟨44, rg43, τ⟩ := by
      rw [exec_lt (show matPowThresholdCatProgram.instr 43 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h13eq]
    rw [hex43] at hs43
    exact ⟨⟨44, rg43, τ⟩, hpre43.trans hs43, hB43, hlen43,
      (show 44 ≤ matPowThresholdCatProgram.code.length by rw [code_length]; decide), rfl, by
      rw [show matPowThresholdCatProgram.instr 44 = .halt true from rfl]; simp [hmem]⟩
  · have hnans : _ := fun h => hmem (hans_iff.mp h)
    have h13eq : rg43.getD 13 0 = 0 := by
      rw [h13_43]
      split_ifs with h
      · exact absurd h hnans
      · rfl
    have hex43 : matPowThresholdCatProgram.exec I.encode ⟨43, rg43, τ⟩ = ⟨45, rg43, τ⟩ := by
      rw [exec_lt (show matPowThresholdCatProgram.instr 43 = _ from rfl)]
      simp [-List.getD_eq_getElem?_getD, h13eq]
    rw [hex43] at hs43
    exact ⟨⟨45, rg43, τ⟩, hpre43.trans hs43, hB43, hlen43,
      (show 45 ≤ matPowThresholdCatProgram.code.length by rw [code_length]; decide), rfl, by
      rw [show matPowThresholdCatProgram.instr 45 = .halt false from rfl]; simp [hmem]⟩

/-- **Catalytic `ZMod (2 ^ m)` matrix powering threshold lies in `CL`**
(`MatPowThreshold ∈ CL encMatPowThreshold`) [BuhrmanCleveKouckyLoffSpeelman2014]. -/
theorem MatPowThreshold_mem_CL : MatPowThreshold ∈ CL encMatPowThreshold := by
  refine matPowThresholdCatProgram.mem_CL 18 matPowThresholdCatPoly fun I τ hlen => ?_
  have hcat_fits : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ τ.length := by
    rw [hlen, encMatPowThreshold_apply, matPowThresholdCatPoly_eval]
    set N := I.encode.length
    have hN_eq : N = I.headerLen + 2 * I.n ^ 2 := I.length_encode
    have hhdr : I.headerLen = I.n + I.s + I.t + I.steps + I.thr + 5 := rfl
    have hd_le : Nat.clog 2 I.steps ≤ N :=
      ((Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le).trans (by omega)
    have hclogN_le : Nat.clog 2 I.n ≤ N :=
      ((Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le).trans (by omega)
    have h2d_le : 2 ^ Nat.clog 2 I.steps ≤ 2 * N := by
      have hsteps_pos := I.stepsPos
      rcases eq_or_ne I.steps 1 with h1 | hne
      · rw [h1]; simp; omega
      · have hgt : 1 < I.steps := by omega
        have hpos : 0 < Nat.clog 2 I.steps := Nat.clog_pos (by decide) hgt
        have hlt : 2 ^ (Nat.clog 2 I.steps - 1) < I.steps :=
          Nat.pow_pred_clog_lt_self 2 hgt
        have hpow : 2 ^ Nat.clog 2 I.steps = 2 * 2 ^ (Nat.clog 2 I.steps - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
        omega
    have h1 : 2 * Nat.clog 2 I.steps + 1 ≤ 2 * N + 1 := by omega
    have h2 : I.n * I.n ≤ N := by nlinarith
    have h3 : I.bitWidth ≤ 2 * N ^ 2 + 3 * N + 2 := by
      have hm1 : 2 ^ Nat.clog 2 I.steps * (Nat.clog 2 I.n + 1) ≤ (2 * N) * (N + 1) :=
        Nat.mul_le_mul h2d_le (by omega)
      dsimp only [MatPowThresholdInstance.bitWidth]
      nlinarith
    have h12 : (2 * Nat.clog 2 I.steps + 1) * (I.n * I.n) ≤ (2 * N + 1) * N :=
      Nat.mul_le_mul h1 h2
    calc (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth
        = (2 * Nat.clog 2 I.steps + 1) * (I.n * I.n) * I.bitWidth := by ring
      _ ≤ (2 * N + 1) * N * (2 * N ^ 2 + 3 * N + 2) := Nat.mul_le_mul h12 h3
  exact matPowThresholdCatProgram_reaches I τ hcat_fits

end Cslib.Complexity
