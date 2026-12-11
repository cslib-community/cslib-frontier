/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.SemiCircuit.OfCircuit
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Parallel
public import CslibFrontier.Computability.Circuit.Wiring
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.ReplicationDepth
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Ring

/-!
# XOR-linear `B₂` primitives and polynomial/binary-field encodings

Shared building blocks for the `B₂` polynomial Taylor-shift, Gao–Mateer base-`(X² + X)` splitting,
Boolean-cube evaluation, and binary-field additive FFT circuits:

* **Pure-XOR `B₂` gate primitives (`xorGate`, `xorLinearMapCircuit`, `fieldVecLiftB2`):** single
  two-input XOR gates, balanced binary XOR trees for non-zero-row `𝔽₂`-linear maps, and bit-plane
  lifting of `B₂` circuits across `w`-bit `BinaryField w` coordinates.
* **Binary half-index embeddings (`finLo`, `finHi`) and bit-test lemmas:** canonical lower/upper
  half embeddings `Fin (2 ^ k) → Fin (2 ^ (k + 1))` and `Nat.testBit` identities for power-of-two
  halving.
* **Polynomial and field-vector encodings (`polyOfBitsFin`, `polyOfFieldVec`, `encodeFieldVec`,
  `decodeFieldVec`):** coefficient encodings into `(ZMod 2)[X]` and `(BinaryField w)[X]` together
  with flat bit-string codecs over `BinaryField w`.

## Main definitions

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.polyOfBitsFin`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.polyOfFieldVec`: univariate polynomial encodings over
  `ZMod 2` and `BinaryField w`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.encodeFieldVec`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.decodeFieldVec`: flat bit-string encoding and decoding
  of `Fin n → BinaryField w`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.xorGate`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.xorLinearMapCircuit`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.fieldVecLiftB2`: pure-XOR `B₂` circuit primitives.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.finLo`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.finHi`: canonical lower/upper half embeddings into
  `Fin (2 ^ (k + 1))`.

## Main results

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.coeff_polyOfBitsFin`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.polyOfBitsFin_injective`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.coeff_polyOfFieldVec`: coefficient extraction and
  injectivity for polynomial encodings.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.decodeFieldVec_encodeFieldVec`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.encodeFieldVec_decodeFieldVec`: exact round-trip
  identities for `encodeFieldVec` and `decodeFieldVec`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_xorLinearMapCircuit`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_xorLinearMapCircuit_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_xorLinearMapCircuit_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_xorLinearMapCircuit`: correctness,
  size, depth, and pure-XOR cost of balanced XOR-tree linear maps.

## Implementation notes

* `finLo` and `finHi` are `abbrev`s so downstream statements reduce definitionally to `Fin.mk`
  indices without proof-term friction, while `finCast_finLo` and `finCast_finHi` normalize
  `Fin.cast` into `Fin.castAdd` / `Fin.natAdd`.
* Every gate primitive in this module uses `xorOpB2` exclusively, so `program.cost binaryB2Cost`
  equals `size` identically across all derived circuits.
* `xorTreeCircuit` stays `private` because external consumers only need `xorLinearMapCircuit`.
-/

public section

namespace Cslib.Circuits.Boolean.SparsePolyShiftFFT

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean.SemiCircuit
open Polynomial Finset

/-! ### 1. Power-of-two halving indices and `testBit` helpers -/

/-- Power-of-two doubling identity `2 ^ (k + 1) = 2 ^ k + 2 ^ k`. -/
theorem two_pow_succ_eq (k : ℕ) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  ring

/-- Embed a lower-half index `j : Fin (2 ^ k)` into `Fin (2 ^ (k + 1))`. -/
abbrev finLo {k : ℕ} (j : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨j.val, lt_trans j.isLt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k))⟩

/-- Embed an upper-half index `j : Fin (2 ^ k)` into `Fin (2 ^ (k + 1))` as `2 ^ k + j`. -/
abbrev finHi {k : ℕ} (j : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + j.val, (two_pow_succ_eq k).symm ▸ Nat.add_lt_add_left j.isLt (2 ^ k)⟩

/-- Casting `finLo j` along `2 ^ (k + 1) = 2 ^ k + 2 ^ k` yields `Fin.castAdd (2 ^ k) j`. -/
theorem finCast_finLo {k : ℕ} (h : 2 ^ (k + 1) = 2 ^ k + 2 ^ k) (j : Fin (2 ^ k)) :
    Fin.cast h (finLo j) = Fin.castAdd (2 ^ k) j :=
  Fin.ext rfl

/-- Casting `finHi j` along `2 ^ (k + 1) = 2 ^ k + 2 ^ k` yields `Fin.natAdd (2 ^ k) j`. -/
theorem finCast_finHi {k : ℕ} (h : 2 ^ (k + 1) = 2 ^ k + 2 ^ k) (j : Fin (2 ^ k)) :
    Fin.cast h (finHi j) = Fin.natAdd (2 ^ k) j :=
  Fin.ext rfl

/-- Adding `2 ^ k` does not change bit `j` whenever `j < k`. -/
theorem testBit_two_pow_add {k t j : ℕ} (hj : j < k) :
    (2 ^ k + t).testBit j = t.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpowEq : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
  have hdiv : (2 ^ k + t) / 2 ^ j = 2 ^ (k - j) + t / 2 ^ j := by
    rw [hpowEq, Nat.mul_add_div (Nat.two_pow_pos j)]
  have hpow : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
  rw [hdiv, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hpow, zero_add, Nat.mod_mod]

/-- Any `t < 2 ^ k` has bit `k` equal to `false`. -/
theorem testBit_self_of_lt {k t : ℕ} (ht : t < 2 ^ k) : t.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt ht]
  decide

/-- For any `t < 2 ^ k`, `2 ^ k + t` has bit `k` equal to `true`. -/
theorem testBit_self_two_pow_add {k t : ℕ} (ht : t < 2 ^ k) :
    (2 ^ k + t).testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_left _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt ht]
  decide

/-! ### 2. Pure XOR-linear `B₂` gate primitives and balanced XOR trees -/

/-- The binary XOR operation in the canonical full binary basis `B₂ = fullSignature 2 Bool`. -/
private def xorOpB2 : (fullSignature 2 Bool).Op :=
  .fn fun v => v 0 ^^ v 1

/-- A single two-input XOR gate in `B₂` reading wires `i` and `j`. -/
def xorGate {n : ℕ} (i j : Fin n) : Circuit (fullSignature 2 Bool) n 1 :=
  Circuit.oneGate (σ := fullSignature 2 Bool) xorOpB2 (fun a => if a.val = 0 then i else j)

/-- Evaluating `xorGate i j` returns the XOR of wires `i` and `j`. -/
@[simp] theorem eval_xorGate {n : ℕ} (i j : Fin n) (x : BitString n) (o : Fin 1) :
    (xorGate i j).eval fullInterpretation x o = (x i ^^ x j) := by
  rfl

/-- `xorGate i j` uses exactly one gate. -/
@[simp] theorem size_xorGate {n : ℕ} (i j : Fin n) : (xorGate i j).size = 1 := by
  rfl

/-- `xorGate i j` has depth `1`. -/
theorem depth_xorGate {n : ℕ} (i j : Fin n) : (xorGate i j).depth = 1 := by
  exact Circuit.depth_oneGate xorOpB2 _

/-- `xorGate i j` has `binaryB2Cost` equal to `1`. -/
@[simp] theorem cost_binaryB2Cost_xorGate {n : ℕ} (i j : Fin n) :
    (xorGate i j).program.cost binaryB2Cost = 1 := by
  rw [xorGate, Circuit.cost_program_oneGate]
  decide

/-- Shared depth bound for wiring-wrapped parallel composition after a preprocessing circuit. -/
theorem depth_wiring_parallel_wiring_comp_le {σ : Signature} {n m p q r s t : ℕ}
    (wOut : Fin s → Fin (m + q)) (c : Circuit σ n m) (d : Circuit σ p q)
    (wIn : Fin (n + p) → Fin r) (pre : Circuit σ t r) {D₁ D₂ : ℕ}
    (hc : c.depth ≤ D₁) (hd : d.depth ≤ D₁) (hpre : pre.depth ≤ D₂) :
    ((Circuit.wiring σ wOut).comp
      (((c.parallel d).comp (Circuit.wiring σ wIn)).comp pre)).depth ≤ D₁ + D₂ := by
  circuit_bound [Circuit.parallel]

section XorTree

private theorem take_half_ne_nil {α : Type*} (a b : α) (rest : List α) :
    (a :: b :: rest).take ((a :: b :: rest).length / 2) ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_take, List.length_nil, List.length_cons] at hlen
  omega

private theorem drop_half_ne_nil {α : Type*} (a b : α) (rest : List α) :
    (a :: b :: rest).drop ((a :: b :: rest).length / 2) ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_drop, List.length_nil, List.length_cons] at hlen
  omega

private theorem length_take_half_lt {α : Type*} (a b : α) (rest : List α) :
    ((a :: b :: rest).take ((a :: b :: rest).length / 2)).length < (a :: b :: rest).length := by
  simp only [List.length_take, List.length_cons]
  omega

private theorem length_drop_half_lt {α : Type*} (a b : α) (rest : List α) :
    ((a :: b :: rest).drop ((a :: b :: rest).length / 2)).length < (a :: b :: rest).length := by
  simp only [List.length_drop, List.length_cons]
  omega

/-- A balanced binary XOR tree over a non-empty list of input coordinates, using `idxs.length - 1`
pure `B₂` XOR gates and depth at most `Nat.clog 2 idxs.length`. -/
private def xorTreeCircuit {n : ℕ} :
    (idxs : List (Fin n)) → idxs ≠ [] → Circuit (fullSignature 2 Bool) n 1
  | [], h => absurd rfl h
  | [i], _ => Circuit.wiring (fullSignature 2 Bool) fun _ => i
  | a :: b :: rest, _ =>
    let xs := a :: b :: rest
    have _hltL : (xs.take (xs.length / 2)).length < xs.length := length_take_half_lt a b rest
    have _hltR : (xs.drop (xs.length / 2)).length < xs.length := length_drop_half_lt a b rest
    (xorGate (0 : Fin 2) 1).comp
      ((xorTreeCircuit (xs.take (xs.length / 2)) (take_half_ne_nil a b rest)).append
        (xorTreeCircuit (xs.drop (xs.length / 2)) (drop_half_ne_nil a b rest)))
termination_by idxs => idxs.length

private theorem foldl_xor_init {α : Type*} (f : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc a => acc ^^ f a) init = (init ^^ l.foldl (fun acc a => acc ^^ f a) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (init ^^ f a), ih (f a), Bool.xor_assoc]

private theorem eval_xorTreeCircuit {n : ℕ} (idxs : List (Fin n)) (h : idxs ≠ [])
    (x : BitString n) :
    (xorTreeCircuit idxs h).eval fullInterpretation x 0 =
      idxs.foldl (fun acc i => acc ^^ x i) false := by
  fun_induction xorTreeCircuit idxs h with
  | case1 => simp only [circuit_simps, List.foldl_cons, List.foldl_nil, Bool.false_xor]
  | case2 a b rest _ xs _ _ _ ihL ihR =>
    simp only [circuit_simps, eval_xorGate]
    change (Fin.append _ _ (Fin.castAdd 1 0) ^^ Fin.append _ _ (Fin.natAdd 1 0)) = _
    rw [Fin.append_left, Fin.append_right, ihL, ihR, ← foldl_xor_init, ← List.foldl_append,
      List.take_append_drop]

private theorem size_xorTreeCircuit {n : ℕ} (idxs : List (Fin n)) (h : idxs ≠ []) :
    (xorTreeCircuit idxs h).size = idxs.length - 1 := by
  fun_induction xorTreeCircuit idxs h with
  | case1 => simp
  | case2 a b rest _ xs _ _ _ ihL ihR =>
    simp only [circuit_simps, size_xorGate, ihL, ihR]
    have hlen : (xs.take (xs.length / 2)).length + (xs.drop (xs.length / 2)).length =
        xs.length := by
      rw [← List.length_append, List.take_append_drop]
    have hLpos := List.length_pos_of_ne_nil (take_half_ne_nil a b rest)
    have hRpos := List.length_pos_of_ne_nil (drop_half_ne_nil a b rest)
    simp only [xs, List.length_cons] at hlen hLpos hRpos ⊢
    omega

private theorem depth_xorTreeCircuit_le {n : ℕ} (idxs : List (Fin n)) (h : idxs ≠ []) :
    (xorTreeCircuit idxs h).depth ≤ Nat.clog 2 idxs.length := by
  fun_induction xorTreeCircuit idxs h with
  | case1 => simp
  | case2 a b rest _ xs _ _ _ ihL ihR =>
    have htake : (xs.take (xs.length / 2)).length ≤ (xs.length + 1) / 2 := by
      simp only [List.length_take, xs]
      omega
    have hdrop : (xs.drop (xs.length / 2)).length ≤ (xs.length + 1) / 2 := by
      simp only [List.length_drop, xs]
      omega
    have hL : (xorTreeCircuit (xs.take (xs.length / 2)) (take_half_ne_nil a b rest)).depth ≤
        Nat.clog 2 ((xs.length + 1) / 2) :=
      ihL.trans (Nat.clog_mono_right 2 htake)
    have hR : (xorTreeCircuit (xs.drop (xs.length / 2)) (drop_half_ne_nil a b rest)).depth ≤
        Nat.clog 2 ((xs.length + 1) / 2) :=
      ihR.trans (Nat.clog_mono_right 2 hdrop)
    have hclog : Nat.clog 2 xs.length = Nat.clog 2 ((xs.length + 1) / 2) + 1 :=
      Nat.clog_of_one_lt one_lt_two (by simp [xs])
    change _ ≤ Nat.clog 2 xs.length
    circuit_bound [depth_xorGate]

private theorem cost_binaryB2Cost_xorTreeCircuit {n : ℕ} (idxs : List (Fin n)) (h : idxs ≠ []) :
    (xorTreeCircuit idxs h).program.cost binaryB2Cost = (xorTreeCircuit idxs h).size := by
  fun_induction xorTreeCircuit idxs h with
  | case1 => simp only [circuit_simps]
  | case2 _ _ _ _ _ _ _ _ ihL ihR =>
    simp only [circuit_simps, ihL, ihR, cost_binaryB2Cost_xorGate, size_xorGate]

end XorTree

section XorLinearMap

variable {n m : ℕ} (M : Fin m → Fin n → Bool) (hrow : ∀ j : Fin m, ∃ i : Fin n, M j i = true)

/-- Build a pure-XOR `B₂` circuit for an `m × n` Boolean linear map whose every row has at least
one nonzero entry, using at most `m * (n - 1)` XOR gates and depth at most `Nat.clog 2 n`. -/
def xorLinearMapCircuit : Circuit (fullSignature 2 Bool) n m :=
  Circuit.pi fun j =>
    let supp := (List.finRange n).filter (fun i => M j i)
    have hsupp : supp ≠ [] := by
      obtain ⟨i, hi⟩ := hrow j
      intro hemp
      have hmem : i ∈ supp := List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩
      rw [hemp] at hmem
      exact List.not_mem_nil hmem
    xorTreeCircuit supp hsupp

/-- `xorLinearMapCircuit` computes the `𝔽₂` matrix-vector product `M * x`. -/
theorem eval_xorLinearMapCircuit (x : BitString n) (j : Fin m) :
    (xorLinearMapCircuit M hrow).eval fullInterpretation x j =
      bitEquiv (∑ i : Fin n, if M j i then bitEquiv.symm (x i) else 0) := by
  simp only [xorLinearMapCircuit, Circuit.eval_pi]
  rw [eval_xorTreeCircuit]
  apply bitEquiv.symm.injective
  rw [RingEquiv.symm_apply_apply, ← List.foldl_map (f := x) (g := xor), bitEquiv_symm_foldl_xor,
    List.map_map]
  have hsum :
      (∑ i : Fin n, if M j i = true then bitEquiv.symm (x i) else 0) =
        ((List.finRange n).map fun i => if M j i = true then bitEquiv.symm (x i) else 0).sum := by
    rw [← Fin.sum_univ_def]
  rw [hsum]
  clear hsum
  induction (List.finRange n) with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases M j a <;> simp [ih]

/-- `xorLinearMapCircuit` uses at most `m * (n - 1)` XOR gates. -/
theorem size_xorLinearMapCircuit_le : (xorLinearMapCircuit M hrow).size ≤ m * (n - 1) := by
  simp only [xorLinearMapCircuit, Circuit.size_pi]
  calc ∑ j : Fin m, (xorTreeCircuit ((List.finRange n).filter (fun i => M j i)) _).size
      = ∑ j : Fin m, (((List.finRange n).filter (fun i => M j i)).length - 1) :=
        Finset.sum_congr rfl fun j _ => size_xorTreeCircuit _ _
    _ ≤ ∑ _j : Fin m, (n - 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hlen := List.length_filter_le (fun i => M j i) (List.finRange n)
        rw [List.length_finRange] at hlen
        omega
    _ = m * (n - 1) := by simp

/-- `xorLinearMapCircuit` has depth at most `Nat.clog 2 n`. -/
theorem depth_xorLinearMapCircuit_le : (xorLinearMapCircuit M hrow).depth ≤ Nat.clog 2 n := by
  refine Circuit.depth_pi_le _ fun j => (depth_xorTreeCircuit_le _ _).trans ?_
  have hlen := List.length_filter_le (fun i => M j i) (List.finRange n)
  rw [List.length_finRange] at hlen
  exact Nat.clog_mono_right 2 hlen

/-- Every gate in `xorLinearMapCircuit` has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_xorLinearMapCircuit :
    (xorLinearMapCircuit M hrow).program.cost binaryB2Cost = (xorLinearMapCircuit M hrow).size := by
  simp only [xorLinearMapCircuit, circuit_simps]
  exact Finset.sum_congr rfl fun j _ => cost_binaryB2Cost_xorTreeCircuit _ _

end XorLinearMap

/-! ### 3. Polynomial and binary-field vector encodings -/

private theorem coeff_finPoly {R : Type*} [Semiring R] {n : ℕ} (c : Fin n → R) (j : ℕ) :
    (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val).coeff j =
      if h : j < n then c ⟨j, h⟩ else 0 := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hj : j < n
  · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hi
      have hne : j ≠ i.val := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · simp
  · rw [dite_eq_right hj, Finset.sum_eq_zero]
    intro i _
    have hne : j ≠ i.val := fun h => hj (h ▸ i.isLt)
    simp [hne]

/-- The univariate polynomial `∑_{i < n} a_i X^i ∈ (ZMod 2)[X]` encoded by `a : BitString n`. -/
@[expose] noncomputable def polyOfBitsFin {n : ℕ} (a : BitString n) : (ZMod 2)[X] :=
  ∑ i : Fin n, Polynomial.C (bitEquiv.symm (a i)) * Polynomial.X ^ i.val

/-- Coefficient `j` of `polyOfBitsFin a` is `bitEquiv.symm (a ⟨j, h⟩)` when `j < n`, and `0`
otherwise. -/
theorem coeff_polyOfBitsFin {n : ℕ} (a : BitString n) (j : ℕ) :
    (polyOfBitsFin a).coeff j = if h : j < n then bitEquiv.symm (a ⟨j, h⟩) else 0 :=
  coeff_finPoly (fun i => bitEquiv.symm (a i)) j

/-- Encoding `n`-bit strings as polynomials of degree `< n` over `ZMod 2` via `polyOfBitsFin` is
injective. -/
theorem polyOfBitsFin_injective {n : ℕ} : Function.Injective (@polyOfBitsFin n) := by
  intro a b h
  funext i
  have hc := congrArg (fun p => p.coeff i.val) h
  simp only [coeff_polyOfBitsFin, i.isLt, dite_true] at hc
  exact bitEquiv.symm.injective hc

/-- Pointwise XOR of bit strings corresponds to polynomial addition in `(ZMod 2)[X]`. -/
theorem polyOfBitsFin_xor {n : ℕ} (a b : BitString n) :
    polyOfBitsFin (fun i => a i ^^ b i) = polyOfBitsFin a + polyOfBitsFin b := by
  simp only [polyOfBitsFin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Bool.add_eq_xor, map_add, map_add, add_mul]

/-- Splitting an `n`-bit polynomial at any position `m ≤ n`. -/
theorem polyOfBitsFin_split {n m : ℕ} (hm : m ≤ n) (a : BitString n) :
    polyOfBitsFin a =
      polyOfBitsFin (fun i : Fin m => a ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) +
        Polynomial.X ^ m *
          polyOfBitsFin (fun i : Fin (n - m) => a ⟨m + i.val, by omega⟩) := by
  have hnm : m + (n - m) = n := by omega
  have h1 (i : Fin m) : Fin.cast hnm (Fin.castAdd (n - m) i) =
      ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ := rfl
  have h2 (i : Fin (n - m)) : Fin.cast hnm (Fin.natAdd m i) =
      ⟨m + i.val, by omega⟩ := rfl
  rw [polyOfBitsFin, ← Fin.sum_congr' _ hnm, Fin.sum_univ_add]
  sum_ring [polyOfBitsFin, h1, h2, pow_add]

/-- Splitting a `2 ^ (k + 1)`-bit polynomial into its lower and upper `2 ^ k`-bit halves. -/
theorem polyOfBitsFin_two_pow_split {k : ℕ} (b : BitString (2 ^ (k + 1))) :
    polyOfBitsFin b =
      polyOfBitsFin (b ∘ finLo) + Polynomial.X ^ 2 ^ k * polyOfBitsFin (b ∘ finHi) := by
  have h2 := two_pow_succ_eq k
  have hle : 2 ^ k ≤ 2 ^ (k + 1) := by
    rw [h2]
    exact Nat.le_add_right _ _
  have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
    rw [h2, Nat.add_sub_cancel]
  rw [polyOfBitsFin_split hle b]
  congr 2
  simp only [polyOfBitsFin]
  rw [← Fin.sum_congr' _ hsub]
  rfl

/-- The univariate polynomial `∑_{i < n} c_i X^i ∈ (BinaryField w)[X]` encoded by
`c : Fin n → BinaryField w`. -/
@[expose] noncomputable def polyOfFieldVec {n w : ℕ} (c : Fin n → BinaryField w) :
    (BinaryField w)[X] :=
  ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val

/-- Coefficient `j` of `polyOfFieldVec c` is `c ⟨j, h⟩` when `j < n`, and `0` otherwise. -/
theorem coeff_polyOfFieldVec {n w : ℕ} (c : Fin n → BinaryField w) (j : ℕ) :
    (polyOfFieldVec c).coeff j = if h : j < n then c ⟨j, h⟩ else 0 :=
  coeff_finPoly c j

section FieldVecCodec

variable {n w : ℕ} (hw : w ≠ 0)

/-- Encode a vector `c : Fin n → BinaryField w` as a flat bit string of length `n * w` via
`BinaryField.equivBits hw`. -/
@[expose] noncomputable def encodeFieldVec (c : Fin n → BinaryField w) : BitString (n * w) :=
  fun p =>
    let ij := finProdFinEquiv.symm p
    BinaryField.equivBits hw (c ij.1) ij.2

/-- Decode a flat bit string of length `n * w` into `Fin n → BinaryField w`. -/
@[expose] noncomputable def decodeFieldVec (x : BitString (n * w)) : Fin n → BinaryField w :=
  fun i => (BinaryField.equivBits hw).symm fun j => x (finProdFinEquiv (i, j))

/-- Decoding `encodeFieldVec hw c` recovers the field vector `c`. -/
@[simp] theorem decodeFieldVec_encodeFieldVec (c : Fin n → BinaryField w) :
    decodeFieldVec hw (encodeFieldVec hw c) = c := by
  funext i
  simp only [decodeFieldVec, encodeFieldVec, Equiv.symm_apply_apply]
  exact (BinaryField.equivBits hw).symm_apply_apply (c i)

/-- Re-encoding `decodeFieldVec hw x` recovers the flat bit string `x`. -/
@[simp] theorem encodeFieldVec_decodeFieldVec (x : BitString (n * w)) :
    encodeFieldVec hw (decodeFieldVec hw x) = x := by
  funext p
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [encodeFieldVec, decodeFieldVec, Equiv.symm_apply_apply, AddEquiv.apply_symm_apply]

end FieldVecCodec

section FieldVecLift

variable {n m : ℕ} (w : ℕ) (c : Circuit (fullSignature 2 Bool) n m)

/-- Parallel bit-plane lift of a `B₂` circuit `c` to `w`-bit blocks (e.g. elements of
`BinaryField w`), multiplying gate count by `w` and preserving depth. -/
def fieldVecLiftB2 : Circuit (fullSignature 2 Bool) (n * w) (m * w) :=
  let transposeIn := Circuit.wiringOn (fullSignature 2 Bool)
    (finProdFinEquiv (m := n) (n := w)) (finProdFinEquiv (m := w) (n := n)) Prod.swap
  let transposeOut := Circuit.wiringOn (fullSignature 2 Bool)
    (finProdFinEquiv (m := w) (n := m)) (finProdFinEquiv (m := m) (n := w)) Prod.swap
  transposeOut.comp ((c.replicate w).comp transposeIn)

/-- `fieldVecLiftB2 w c` uses `w * c.size` gates. -/
theorem size_fieldVecLiftB2 : (fieldVecLiftB2 w c).size = w * c.size := by
  simp only [fieldVecLiftB2, circuit_simps, Circuit.size_replicate, Nat.zero_add, Nat.add_zero]

/-- `fieldVecLiftB2 w c` preserves circuit depth. -/
theorem depth_fieldVecLiftB2_le : (fieldVecLiftB2 w c).depth ≤ c.depth := by
  circuit_bound [fieldVecLiftB2, Circuit.wiringOn]

/-- `fieldVecLiftB2 w c` multiplies `binaryB2Cost` by `w`. -/
theorem cost_binaryB2Cost_fieldVecLiftB2 :
    (fieldVecLiftB2 w c).program.cost binaryB2Cost = w * c.program.cost binaryB2Cost := by
  simp only [fieldVecLiftB2, circuit_simps, Circuit.cost_program_replicate, Nat.zero_add,
    Nat.add_zero]

/-- Evaluating `fieldVecLiftB2 w c` applies `c` independently to each bit plane `b : Fin w`. -/
theorem eval_fieldVecLiftB2 (x : BitString (n * w)) (i : Fin m) (b : Fin w) :
    (fieldVecLiftB2 w c).eval fullInterpretation x (finProdFinEquiv (i, b)) =
      c.eval fullInterpretation (fun r => x (finProdFinEquiv (r, b))) i := by
  simp only [fieldVecLiftB2, circuit_simps, Equiv.symm_apply_apply, Prod.swap_prod_mk]
  rw [Circuit.eval_replicate_apply]
  congr 1
  funext r
  simp only [BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply, Prod.swap_prod_mk]

end FieldVecLift

end Cslib.Circuits.Boolean.SparsePolyShiftFFT
