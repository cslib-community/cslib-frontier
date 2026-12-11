/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage
public import CslibFrontier.Computability.Circuit.Quantum.NoisyCircuit
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concatenated Steane code `[[7^k, 1, 3^k]]` and transversal Parity Halving circuit

This module formalizes the `k`-times concatenated `[[7^k, 1, 3^k]]` Steane CSS quantum
error-correcting code, its exact recursive majority/syndrome decoder for `7`-ary sparse fault sets,
its orthonormal logical basis states `steaneKet k b`, exact transversal phase (`S` / `S^†`) and
Hadamard (`H`) gate actions, the logical GHZ advice state `steaneGHzState m k`, and the depth-2
arity-`≤ 2` transversal Parity Halving circuit `steaneParityHalvingLayeredCircuit m k` together
with its exact noiseless output support characterization.

## Main definitions

* `Cslib.Quantum.blockSlice`, `Cslib.Quantum.repeatInput`, `Cslib.Quantum.steaneSubSlice`:
  block-slicing and input-repetition helpers for `m * B` and `7 ^ (k + 1) = 7 * 7 ^ k` registers.
* `Cslib.Quantum.hamming7Code`, `Cslib.Quantum.hamming7Dec`: the base `[7, 4, 3]` Hamming code
  split into its even-weight (`[7, 3, 4]` simplex) and odd-weight cosets, and its distance-`1`
  decoder.
* `Cslib.Quantum.steaneCode`, `Cslib.Quantum.steaneCard`, `Cslib.Quantum.steaneDec`,
  `Cslib.Quantum.IsGoodFaultSet`: the `k`-times concatenated `[[7^k, 1, 3^k]]` Steane code, its
  coset cardinality, its recursive decoder, and the recursive `7`-ary sparse fault-set predicate.
* `Cslib.Quantum.steaneKet`, `Cslib.Quantum.steanePhaseGate`, `Cslib.Quantum.steaneGHzState`:
  logical Steane basis states, level-dependent single-qubit phase gate (`S` for even `k`, `S^†` for
  odd `k`), and the `m`-block logical GHZ state.
* `Cslib.Quantum.steanePhaseLayer`, `Cslib.Quantum.steaneHadamardLayer`,
  `Cslib.Quantum.steaneParityHalvingLayeredCircuit`: the depth-2 arity-`≤ 2` transversal Parity
  Halving layered circuit on `m * 7 ^ k + m * 7 ^ k` qubits.

## Main results

* `Cslib.Quantum.card_hamming7Code`, `Cslib.Quantum.weight_hamming7Code_false`,
  `Cslib.Quantum.weight_hamming7Code_true`, `Cslib.Quantum.hamming7_hadamard_sum`,
  `Cslib.Quantum.hamming7Dec_of_dist_le_one`: exact weight, character-sum, and distance-`1`
  decoding properties of the base `[7, 4, 3]` code.
* `Cslib.Quantum.card_steaneCode`, `Cslib.Quantum.steaneCode_disjoint`,
  `Cslib.Quantum.steaneDec_of_agreeOff_good`: exact cardinality, disjointness, and recursive
  decoding under good `7`-ary sparse fault sets for all concatenation levels `k`.
* `Cslib.Quantum.norm_steaneKet`, `Cslib.Quantum.steane_phase_prod`,
  `Cslib.Quantum.steane_hadamard_sum`, `Cslib.Quantum.norm_steaneGHzState`: unit norms and exact
  transversal phase and Hadamard actions on `steaneCode k`.
* `Cslib.Quantum.steaneParityHalvingLayeredCircuit_depth`,
  `Cslib.Quantum.steaneParityHalvingLayeredCircuit_disjoint`,
  `Cslib.Quantum.steaneParityHalvingLayeredCircuit_arity`,
  `Cslib.Quantum.ideal_steaneParityHalving_support`: depth-2, wire-disjoint, arity-`≤ 2`
  structural bounds and exact noiseless output support characterization for Parity Halving.
-/

public section

namespace Cslib.Quantum

open Finset Matrix Cslib.BitString

/-! ### Section 1: Block-slicing and input-repetition helpers -/

/-- Extract the `i`-th contiguous block of length `B` from a `(m * B)`-bit string. -/
@[expose] def blockSlice {m B : ℕ} (y : Fin (m * B) → Bool) (i : Fin m) : Fin B → Bool :=
  fun j => y ⟨i.val * B + j.val, by have hi := i.isLt; have hj := j.isLt; nlinarith⟩

/-- Repeat each bit of `x : BitString m` across `B` consecutive coordinates (`0 < B`). -/
@[expose] def repeatInput (m B : ℕ) (_hB : 0 < B) (x : BitString m) : BitString (m * B) :=
  fun q => x ⟨q.val / B, Nat.div_lt_of_lt_mul (mul_comm m B ▸ q.isLt)⟩

/-- Indexing `repeatInput m B hB x` at coordinate `i * B + j` recovers `x i`. -/
theorem repeatInput_block_idx {m B : ℕ} (hB : 0 < B) (x : BitString m) (i : Fin m) (j : Fin B)
    (h : i.val * B + j.val < m * B := by have hi := i.isLt; have hj := j.isLt; nlinarith) :
    repeatInput m B hB x ⟨i.val * B + j.val, h⟩ = x i := by
  unfold repeatInput
  congr 1
  apply Fin.ext
  change (i.val * B + j.val) / B = i.val
  rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt j.isLt, add_zero]

/-- Slicing `repeatInput m B hB x` on block `i` yields the constant string `x i`. -/
theorem blockSlice_repeatInput {m B : ℕ} (hB : 0 < B) (x : BitString m) (i : Fin m) :
    blockSlice (repeatInput m B hB x) i = fun _ => x i := by
  funext j
  exact repeatInput_block_idx hB x i j

/-- Extract the `r`-th level-`k` sub-block of length `7 ^ k` from a `7 ^ (k + 1)`-bit string. -/
@[expose] def steaneSubSlice (k : ℕ) (y : Fin (7 ^ (k + 1)) → Bool) (r : Fin 7) :
    Fin (7 ^ k) → Bool :=
  fun j => y ⟨r.val * 7 ^ k + j.val, by
    have hr := r.isLt
    have hj := j.isLt
    rw [pow_succ']
    nlinarith⟩

/-- Index equivalence `Fin m × Fin B ≃ Fin (m * B)` sending `(i, j)` to `i * B + j`. -/
@[expose] def blockIdxEquiv (m B : ℕ) : Fin m × Fin B ≃ Fin (m * B) where
  toFun p := ⟨p.1.val * B + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
  invFun := finProdFinEquiv.symm
  left_inv p := by
    have h : (⟨p.1.val * B + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩ :
        Fin (m * B)) = finProdFinEquiv p :=
      Fin.ext (by simp only [finProdFinEquiv, Equiv.coe_fn_mk]; ring)
    dsimp only
    rw [h, Equiv.symm_apply_apply]
  right_inv q := by
    have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
    dsimp only [finProdFinEquiv, Equiv.coe_fn_mk] at h ⊢
    exact Fin.ext (by linarith)

/-- Equivalence splitting `Fin (m * B) → Bool` into `m` blocks of length `B`. -/
@[expose] def blockSplitEquiv (m B : ℕ) :
    (Fin (m * B) → Bool) ≃ (Fin m → Fin B → Bool) where
  toFun := blockSlice
  invFun f q := f ((blockIdxEquiv m B).symm q).1 ((blockIdxEquiv m B).symm q).2
  left_inv y := funext fun q => congrArg y ((blockIdxEquiv m B).apply_symm_apply q)
  right_inv f := funext fun i => funext fun j => by
    change f ((blockIdxEquiv m B).symm (blockIdxEquiv m B (i, j))).1
      ((blockIdxEquiv m B).symm (blockIdxEquiv m B (i, j))).2 = f i j
    rw [Equiv.symm_apply_apply]

/-- Index equivalence `Fin 7 × Fin (7 ^ k) ≃ Fin (7 ^ (k + 1))` sending `(r, j)` to
`r * 7 ^ k + j`. -/
@[expose] def steaneIdxEquiv (k : ℕ) : Fin 7 × Fin (7 ^ k) ≃ Fin (7 ^ (k + 1)) :=
  (blockIdxEquiv 7 (7 ^ k)).trans (finCongr (pow_succ' 7 k).symm)

/-- Equivalence splitting `BitString (7 ^ (k + 1))` into `7` sub-blocks of length `7 ^ k`. -/
@[expose] def steaneSplitEquiv (k : ℕ) :
    BitString (7 ^ (k + 1)) ≃ (Fin 7 → BitString (7 ^ k)) where
  toFun := steaneSubSlice k
  invFun f q := f ((steaneIdxEquiv k).symm q).1 ((steaneIdxEquiv k).symm q).2
  left_inv y := funext fun q => congrArg y ((steaneIdxEquiv k).apply_symm_apply q)
  right_inv f := funext fun r => funext fun j => by
    change f ((steaneIdxEquiv k).symm (steaneIdxEquiv k (r, j))).1
      ((steaneIdxEquiv k).symm (steaneIdxEquiv k (r, j))).2 = f r j
    rw [Equiv.symm_apply_apply]

/-! ### Section 2: Base `[7, 4, 3]` Hamming / Steane code -/

/-- Explicit linear parameterization of the `[7, 4, 3]` Hamming code: for logical bit `b` and
3-bit message `a`, `hamming7Word b a` is `b · 1111111 ⊕ a₀ g₀ ⊕ a₁ g₁ ⊕ a₂ g₂` with generators
`g₀ = [0,0,0,1,1,1,1]`, `g₁ = [0,1,1,0,0,1,1]`, `g₂ = [1,0,1,0,1,0,1]`. -/
@[expose] def hamming7Word (b : Bool) (a : Fin 3 → Bool) : BitString 7
  | ⟨0, _⟩ => b ^^ a 2
  | ⟨1, _⟩ => b ^^ a 1
  | ⟨2, _⟩ => (b ^^ a 1) ^^ a 2
  | ⟨3, _⟩ => b ^^ a 0
  | ⟨4, _⟩ => (b ^^ a 0) ^^ a 2
  | ⟨5, _⟩ => (b ^^ a 0) ^^ a 1
  | ⟨6, _⟩ => ((b ^^ a 0) ^^ a 1) ^^ a 2

/-- The two logical cosets of the `[7, 4, 3]` Hamming / Steane code: `hamming7Code false` is the
8-element even-weight `[7, 3, 4]` simplex code (weights `0` and `4`), and `hamming7Code true` is
its odd-weight coset shifted by `1111111` (weights `3` and `7`). -/
@[expose] def hamming7Code (b : Bool) : Finset (BitString 7) :=
  Finset.univ.image (hamming7Word b)

private theorem hamming7Word_injective (b : Bool) : Function.Injective (hamming7Word b) := by
  intro a₁ a₂ h
  have h0 : (b ^^ a₁ 2) = (b ^^ a₂ 2) := congrFun h 0
  have h1 : (b ^^ a₁ 1) = (b ^^ a₂ 1) := congrFun h 1
  have h3 : (b ^^ a₁ 0) = (b ^^ a₂ 0) := congrFun h 3
  funext i
  fin_cases i
  · cases b <;> cases a₁ 0 <;> cases a₂ 0 <;> simp_all
  · cases b <;> cases a₁ 1 <;> cases a₂ 1 <;> simp_all
  · cases b <;> cases a₁ 2 <;> cases a₂ 2 <;> simp_all

/-- Each logical coset of the `[7, 4, 3]` Hamming code has cardinality `8`. -/
theorem card_hamming7Code (b : Bool) : (hamming7Code b).card = 8 := by
  unfold hamming7Code
  rw [Finset.card_image_of_injective _ (hamming7Word_injective b), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

private theorem weight_hamming7Word_false (a : Fin 3 → Bool) :
    BitString.weight (hamming7Word false a) % 4 = 0 := by
  rw [BitString.weight_eq_sum_toNat, Fin.sum_univ_seven]
  dsimp only [hamming7Word]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

private theorem weight_hamming7Word_true (a : Fin 3 → Bool) :
    BitString.weight (hamming7Word true a) % 4 = 3 := by
  rw [BitString.weight_eq_sum_toNat, Fin.sum_univ_seven]
  dsimp only [hamming7Word]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

/-- Every codeword in `hamming7Code false` has Hamming weight divisible by `4` (`0` or `4`). -/
theorem weight_hamming7Code_false {w : BitString 7} (hw : w ∈ hamming7Code false) :
    BitString.weight w % 4 = 0 := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hw
  exact weight_hamming7Word_false a

/-- Every codeword in `hamming7Code true` has Hamming weight congruent to `3` modulo `4` (`3` or
`7`). -/
theorem weight_hamming7Code_true {w : BitString 7} (hw : w ∈ hamming7Code true) :
    BitString.weight w % 4 = 3 := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hw
  exact weight_hamming7Word_true a

private theorem hamming7Code_disjoint : Disjoint (hamming7Code false) (hamming7Code true) := by
  rw [Finset.disjoint_left]
  intro w h0 h1
  have hw0 := weight_hamming7Code_false h0
  have hw1 := weight_hamming7Code_true h1
  omega

/-- Bitwise XOR of two `[7, 4, 3]` Hamming codewords equals the codeword of their XORed inputs. -/
theorem hamming7Word_xor (b₁ b₂ : Bool) (a₁ a₂ : Fin 3 → Bool) :
    (fun j : Fin 7 => hamming7Word b₁ a₁ j ^^ hamming7Word b₂ a₂ j) =
      hamming7Word (b₁ ^^ b₂) (fun i => a₁ i ^^ a₂ i) := by
  funext j
  fin_cases j <;> dsimp only [hamming7Word]
  · cases b₁ <;> cases b₂ <;> cases a₁ 2 <;> cases a₂ 2 <;> rfl
  · cases b₁ <;> cases b₂ <;> cases a₁ 1 <;> cases a₂ 1 <;> rfl
  · cases b₁ <;> cases b₂ <;> cases a₁ 1 <;> cases a₂ 1 <;> cases a₁ 2 <;> cases a₂ 2 <;> rfl
  · cases b₁ <;> cases b₂ <;> cases a₁ 0 <;> cases a₂ 0 <;> rfl
  · cases b₁ <;> cases b₂ <;> cases a₁ 0 <;> cases a₂ 0 <;> cases a₁ 2 <;> cases a₂ 2 <;> rfl
  · cases b₁ <;> cases b₂ <;> cases a₁ 0 <;> cases a₂ 0 <;> cases a₁ 1 <;> cases a₂ 1 <;> rfl
  · cases b₁ <;> cases b₂ <;> cases a₁ 0 <;> cases a₂ 0 <;> cases a₁ 1 <;> cases a₂ 1 <;>
      cases a₁ 2 <;> cases a₂ 2 <;> rfl

private theorem hamming7_parity_helper (v0 v1 v2 v3 v4 v5 v6 b : Bool)
    (hs0 : ((v3 ^^ v4) ^^ (v5 ^^ v6)) = false)
    (hs1 : ((v1 ^^ v2) ^^ (v5 ^^ v6)) = false)
    (hs2 : ((v0 ^^ v2) ^^ (v4 ^^ v6)) = false)
    (hpar : ((((((v0 ^^ v1) ^^ v2) ^^ v3) ^^ v4) ^^ v5) ^^ v6) = b) :
    (b ^^ (v1 ^^ v2)) = v0 ∧
    (b ^^ (v0 ^^ v2)) = v1 ∧
    ((b ^^ (v0 ^^ v2)) ^^ (v1 ^^ v2)) = v2 ∧
    (b ^^ ((v0 ^^ v1) ^^ (v2 ^^ v3))) = v3 ∧
    ((b ^^ ((v0 ^^ v1) ^^ (v2 ^^ v3))) ^^ (v1 ^^ v2)) = v4 ∧
    ((b ^^ ((v0 ^^ v1) ^^ (v2 ^^ v3))) ^^ (v0 ^^ v2)) = v5 ∧
    (((b ^^ ((v0 ^^ v1) ^^ (v2 ^^ v3))) ^^ (v0 ^^ v2)) ^^ (v1 ^^ v2)) = v6 := by
  revert v0 v1 v2 v3 v4 v5 v6 b hs0 hs1 hs2 hpar
  decide

/-- Parity-check characterization of `hamming7Code b`: a 7-bit string `v` lies in `hamming7Code b`
iff its inner products with the three generators `g₀, g₁, g₂` vanish and its overall parity is
`b`. -/
private theorem mem_hamming7Code_iff (b : Bool) (v : BitString 7) :
    v ∈ hamming7Code b ↔
      (((v 3 ^^ v 4) ^^ (v 5 ^^ v 6)) = false ∧
       ((v 1 ^^ v 2) ^^ (v 5 ^^ v 6)) = false ∧
       ((v 0 ^^ v 2) ^^ (v 4 ^^ v 6)) = false ∧
       ((((((v 0 ^^ v 1) ^^ v 2) ^^ v 3) ^^ v 4) ^^ v 5) ^^ v 6) = b) := by
  constructor
  · intro hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
    dsimp only [hamming7Word]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      cases b <;> cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl
  · rintro ⟨hs0, hs1, hs2, hpar⟩
    refine Finset.mem_image.mpr ⟨![(v 0 ^^ v 1) ^^ (v 2 ^^ v 3), v 0 ^^ v 2, v 1 ^^ v 2],
      Finset.mem_univ _, ?_⟩
    have hrec := hamming7_parity_helper (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) b
      hs0 hs1 hs2 hpar
    funext j
    fin_cases j
    · exact hrec.1
    · exact hrec.2.1
    · exact hrec.2.2.1
    · exact hrec.2.2.2.1
    · exact hrec.2.2.2.2.1
    · exact hrec.2.2.2.2.2.1
    · exact hrec.2.2.2.2.2.2

/-- Helper converting a mod-2 inner product sign into a product of single-bit signs. -/
private theorem sign_mod_two_sum_eq_prod {n : ℕ} (v w : BitString n) :
    (if (∑ j : Fin n, if v j && w j then (1 : ℕ) else 0) % 2 = 1 then (-1 : ℂ) else 1) =
      ∏ j : Fin n, (if v j && w j then (-1 : ℂ) else 1) := by
  have hgen : ∀ S : Finset (Fin n),
      (if (∑ j ∈ S, if v j && w j then (1 : ℕ) else 0) % 2 = 1 then (-1 : ℂ) else 1) =
        ∏ j ∈ S, (if v j && w j then (-1 : ℂ) else 1) := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty, Nat.zero_mod, zero_ne_one, ↓reduceIte, prod_empty]
    | insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha, ← ih]
      cases v a <;> cases w a
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul]
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul]
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul]
      · simp only [Bool.and_self, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one (∑ j ∈ s, if v j && w j then (1 : ℕ) else 0) with h | h
        · have h1 : (1 + ∑ j ∈ s, if v j && w j then (1 : ℕ) else 0) % 2 = 1 := by omega
          simp only [h, h1, zero_ne_one, ↓reduceIte, mul_one]
        · have h0 : (1 + ∑ j ∈ s, if v j && w j then (1 : ℕ) else 0) % 2 = 0 := by omega
          simp only [h, h0, zero_ne_one, ↓reduceIte, mul_neg, mul_one, neg_neg]
  exact hgen Finset.univ

/-- Helper relating a single Boolean parity to a `±1` complex sign. -/
private theorem bool_xor_sign (c₁ c₂ : Bool) :
    (if c₁ ^^ c₂ then (-1 : ℂ) else 1) =
      (if c₁ then (-1 : ℂ) else 1) * (if c₂ then (-1 : ℂ) else 1) := by
  cases c₁ <;> cases c₂ <;> simp

/-- Exact Walsh-Hadamard character sum over `hamming7Code b`: equals `8` on `hamming7Code false`,
`(-1)^b * 8` on `hamming7Code true`, and `0` outside the `[7, 4, 3]` Hamming code. -/
theorem hamming7_hadamard_sum (b : Bool) (v : BitString 7) :
    ∑ w ∈ hamming7Code b,
      (if (∑ j : Fin 7, if v j && w j then (1 : ℕ) else 0) % 2 = 1 then (-1 : ℂ) else 1) =
      if v ∈ hamming7Code false then 8
      else if v ∈ hamming7Code true then (if b then -8 else 8)
      else 0 := by
  conv_lhs => unfold hamming7Code
  rw [Finset.sum_image (fun a₁ _ a₂ _ h => hamming7Word_injective b h)]
  let s0 : Bool := (v 3 ^^ v 4) ^^ (v 5 ^^ v 6)
  let s1 : Bool := (v 1 ^^ v 2) ^^ (v 5 ^^ v 6)
  let s2 : Bool := (v 0 ^^ v 2) ^^ (v 4 ^^ v 6)
  let sp : Bool := (((((v 0 ^^ v 1) ^^ v 2) ^^ v 3) ^^ v 4) ^^ v 5) ^^ v 6
  have hterm : ∀ a : Fin 3 → Bool,
      (if (∑ j : Fin 7, if v j && hamming7Word b a j then (1 : ℕ) else 0) % 2 = 1 then
        (-1 : ℂ) else 1) =
      (if b && sp then (-1 : ℂ) else 1) *
        (if a 0 && s0 then (-1 : ℂ) else 1) *
        (if a 1 && s1 then (-1 : ℂ) else 1) *
        (if a 2 && s2 then (-1 : ℂ) else 1) := fun a => by
    have hdot : decide ((∑ j : Fin 7, if v j && hamming7Word b a j then (1 : ℕ) else 0) % 2 = 1) =
        ((((b && sp) ^^ (a 0 && s0)) ^^ (a 1 && s1)) ^^ (a 2 && s2)) := by
      rw [Fin.sum_univ_seven]
      have hmod : ∀ n₁ n₂ : ℕ, decide ((n₁ + n₂) % 2 = 1) =
          (decide (n₁ % 2 = 1) ^^ decide (n₂ % 2 = 1)) := fun n₁ n₂ => by
        rcases Nat.mod_two_eq_zero_or_one n₁ with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one n₂ with h2 | h2 <;>
          simp [Nat.add_mod, h1, h2]
      have hsingle : ∀ c : Bool, decide ((if c then (1 : ℕ) else 0) % 2 = 1) = c := fun c => by
        cases c <;> rfl
      rw [hmod, hmod, hmod, hmod, hmod, hmod,
        hsingle, hsingle, hsingle, hsingle, hsingle, hsingle, hsingle]
      simp only [hamming7Word, s0, s1, s2, sp, ← Bool.add_eq_xor, ← Bool.mul_eq_and]
      ring
    have hiff : ((∑ j : Fin 7, if v j && hamming7Word b a j then (1 : ℕ) else 0) % 2 = 1) ↔
        ((((b && sp) ^^ (a 0 && s0)) ^^ (a 1 && s1)) ^^ (a 2 && s2)) = true := by
      rw [← hdot, decide_eq_true_eq]
    rw [if_congr hiff rfl rfl, bool_xor_sign, bool_xor_sign, bool_xor_sign]
  simp only [hterm]
  let eqv3 : (Fin 3 → Bool) ≃ Bool × (Bool × Bool) :=
    { toFun := fun a => (a 0, (a 1, a 2))
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun a => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hsum : (∑ a : Fin 3 → Bool,
      (if b && sp then (-1 : ℂ) else 1) *
        (if a 0 && s0 then (-1 : ℂ) else 1) *
        (if a 1 && s1 then (-1 : ℂ) else 1) *
        (if a 2 && s2 then (-1 : ℂ) else 1)) =
      (if b && sp then (-1 : ℂ) else 1) *
        ((1 + if s0 then (-1 : ℂ) else 1) *
         (1 + if s1 then (-1 : ℂ) else 1) *
         (1 + if s2 then (-1 : ℂ) else 1)) := by
    refine (Fintype.sum_equiv eqv3 _ (fun t =>
      (if b && sp then (-1 : ℂ) else 1) *
        (if t.1 && s0 then (-1 : ℂ) else 1) *
        (if t.2.1 && s1 then (-1 : ℂ) else 1) *
        (if t.2.2 && s2 then (-1 : ℂ) else 1)) (fun _ => rfl)).trans ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    ring
  rw [hsum]
  have hf_iff := mem_hamming7Code_iff false v
  have ht_iff := mem_hamming7Code_iff true v
  dsimp only [s0, s1, s2, sp] at *
  by_cases h0 : ((v 3 ^^ v 4) ^^ (v 5 ^^ v 6)) = false <;>
    by_cases h1 : ((v 1 ^^ v 2) ^^ (v 5 ^^ v 6)) = false <;>
    by_cases h2 : ((v 0 ^^ v 2) ^^ (v 4 ^^ v 6)) = false
  · by_cases hsp : ((((((v 0 ^^ v 1) ^^ v 2) ^^ v 3) ^^ v 4) ^^ v 5) ^^ v 6) = false
    · have hvf : v ∈ hamming7Code false := hf_iff.mpr ⟨h0, h1, h2, hsp⟩
      rw [ite_eq_left hvf]
      simp only [h0, h1, h2, hsp, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      norm_num
    · have hspt : ((((((v 0 ^^ v 1) ^^ v 2) ^^ v 3) ^^ v 4) ^^ v 5) ^^ v 6) = true :=
        Bool.eq_true_of_not_eq_false hsp
      have hvt : v ∈ hamming7Code true := ht_iff.mpr ⟨h0, h1, h2, hspt⟩
      have hvnf : v ∉ hamming7Code false := fun hf =>
        Finset.disjoint_left.mp hamming7Code_disjoint hf hvt
      rw [ite_eq_right hvnf, ite_eq_left hvt]
      simp only [h0, h1, h2, hspt, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      cases b <;> norm_num
  · have hvnf : v ∉ hamming7Code false := fun h => h2 (hf_iff.mp h).2.2.1
    have hvnt : v ∉ hamming7Code true := fun h => h2 (ht_iff.mp h).2.2.1
    have h2t : ((v 0 ^^ v 2) ^^ (v 4 ^^ v 6)) = true := Bool.eq_true_of_not_eq_false h2
    rw [ite_eq_right hvnf, ite_eq_right hvnt]
    simp only [h2t, ↓reduceIte]
    ring
  · have hvnf : v ∉ hamming7Code false := fun h => h1 (hf_iff.mp h).2.1
    have hvnt : v ∉ hamming7Code true := fun h => h1 (ht_iff.mp h).2.1
    have h1t : ((v 1 ^^ v 2) ^^ (v 5 ^^ v 6)) = true := Bool.eq_true_of_not_eq_false h1
    rw [ite_eq_right hvnf, ite_eq_right hvnt]
    simp only [h1t, ↓reduceIte]
    ring
  · have hvnf : v ∉ hamming7Code false := fun h => h1 (hf_iff.mp h).2.1
    have hvnt : v ∉ hamming7Code true := fun h => h1 (ht_iff.mp h).2.1
    have h1t : ((v 1 ^^ v 2) ^^ (v 5 ^^ v 6)) = true := Bool.eq_true_of_not_eq_false h1
    rw [ite_eq_right hvnf, ite_eq_right hvnt]
    simp only [h1t, ↓reduceIte]
    ring
  · have hvnf : v ∉ hamming7Code false := fun h => h0 (hf_iff.mp h).1
    have hvnt : v ∉ hamming7Code true := fun h => h0 (ht_iff.mp h).1
    have h0t : ((v 3 ^^ v 4) ^^ (v 5 ^^ v 6)) = true := Bool.eq_true_of_not_eq_false h0
    rw [ite_eq_right hvnf, ite_eq_right hvnt]
    simp only [h0t, ↓reduceIte]
    ring
  · have hvnf : v ∉ hamming7Code false := fun h => h0 (hf_iff.mp h).1
    have hvnt : v ∉ hamming7Code true := fun h => h0 (ht_iff.mp h).1
    have h0t : ((v 3 ^^ v 4) ^^ (v 5 ^^ v 6)) = true := Bool.eq_true_of_not_eq_false h0
    rw [ite_eq_right hvnf, ite_eq_right hvnt]
    simp only [h0t, ↓reduceIte]
    ring
  · have hvnf : v ∉ hamming7Code false := fun h => h0 (hf_iff.mp h).1
    have hvnt : v ∉ hamming7Code true := fun h => h0 (ht_iff.mp h).1
    have h0t : ((v 3 ^^ v 4) ^^ (v 5 ^^ v 6)) = true := Bool.eq_true_of_not_eq_false h0
    rw [ite_eq_right hvnf, ite_eq_right hvnt]
    simp only [h0t, ↓reduceIte]
    ring
  · have hvnf : v ∉ hamming7Code false := fun h => h0 (hf_iff.mp h).1
    have hvnt : v ∉ hamming7Code true := fun h => h0 (ht_iff.mp h).1
    have h0t : ((v 3 ^^ v 4) ^^ (v 5 ^^ v 6)) = true := Bool.eq_true_of_not_eq_false h0
    rw [ite_eq_right hvnf, ite_eq_right hvnt]
    simp only [h0t, ↓reduceIte]
    ring

/-- Distance-`1` logical decoder for the base `[7, 4, 3]` Hamming code: outputs `true` iff `y` is
within Hamming distance `1` of some odd-weight codeword in `hamming7Code true`. -/
@[expose] def hamming7Dec (y : BitString 7) : Bool :=
  decide (∃ u ∈ hamming7Code true, (Finset.univ.filter fun j : Fin 7 => y j ≠ u j).card ≤ 1)

/-- Any string within Hamming distance `1` of a codeword in `hamming7Code b` decodes to `b`. -/
theorem hamming7Dec_of_dist_le_one {b : Bool} {u y : BitString 7} (hu : u ∈ hamming7Code b)
    (hd : (Finset.univ.filter fun j : Fin 7 => y j ≠ u j).card ≤ 1) :
    hamming7Dec y = b := by
  cases b
  · unfold hamming7Dec
    rw [decide_eq_false_iff_not]
    rintro ⟨u', hu', hd'⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨a', -, rfl⟩ := Finset.mem_image.mp hu'
    have hdiff : (fun j : Fin 7 => hamming7Word false a j ^^ hamming7Word true a' j) ∈
        hamming7Code true := by
      rw [hamming7Word_xor, Bool.false_xor]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hwt3 : 3 ≤ BitString.weight
        (fun j : Fin 7 => hamming7Word false a j ^^ hamming7Word true a' j) := by
      have hmod := weight_hamming7Code_true hdiff
      omega
    have hsub : (Finset.univ.filter fun j : Fin 7 =>
          (hamming7Word false a j ^^ hamming7Word true a' j) = true) ⊆
        (Finset.univ.filter fun j : Fin 7 => y j ≠ hamming7Word false a j) ∪
        (Finset.univ.filter fun j : Fin 7 => y j ≠ hamming7Word true a' j) := by
      intro j hj
      have hne : hamming7Word false a j ≠ hamming7Word true a' j := by
        have hx := (Finset.mem_filter.mp hj).2
        intro heq
        rw [heq, Bool.xor_self] at hx
        exact Bool.false_ne_true hx
      by_cases h1 : y j = hamming7Word false a j
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 => hne (h1.symm.trans h2)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    have hle : BitString.weight
        (fun j : Fin 7 => hamming7Word false a j ^^ hamming7Word true a' j) ≤
        (Finset.univ.filter fun j : Fin 7 => y j ≠ hamming7Word false a j).card +
        (Finset.univ.filter fun j : Fin 7 => y j ≠ hamming7Word true a' j).card := by
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  · unfold hamming7Dec
    rw [decide_eq_true_eq]
    exact ⟨u, hu, hd⟩

/-! ### Section 3: Concatenated Steane code `[[7^k, 1, 3^k]]`, decoder, and good fault sets -/

/-- The `k`-times concatenated `[[7^k, 1, 3^k]]` Steane CSS code coset for logical bit `b`:
at level `0` it is the singleton `{fun _ => b}`; at level `k + 1` it consists of strings whose
`7` level-`k` sub-blocks belong to `steaneCode k (w r)` for some `w ∈ hamming7Code b`. -/
@[expose] def steaneCode : (k : ℕ) → Bool → Finset (BitString (7 ^ k))
  | 0, b => { fun _ => b }
  | k + 1, b =>
      Finset.univ.filter fun y =>
        ∃ w ∈ hamming7Code b, ∀ r : Fin 7, steaneSubSlice k y r ∈ steaneCode k (w r)

/-- Number of basis strings in each logical coset `steaneCode k b`: `1` at level `0` and
`8 * (steaneCard k) ^ 7` at level `k + 1`. -/
@[expose] def steaneCard : ℕ → ℕ
  | 0 => 1
  | k + 1 => 8 * (steaneCard k) ^ 7

theorem steaneCard_pos (k : ℕ) : 0 < steaneCard k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    unfold steaneCard
    positivity

private theorem steaneCode_word_unique {k : ℕ}
    (hdisj : Disjoint (steaneCode k false) (steaneCode k true))
    {y : BitString (7 ^ (k + 1))} {w₀ w₁ : BitString 7}
    (hsub₀ : ∀ r : Fin 7, steaneSubSlice k y r ∈ steaneCode k (w₀ r))
    (hsub₁ : ∀ r : Fin 7, steaneSubSlice k y r ∈ steaneCode k (w₁ r)) :
    w₀ = w₁ := by
  funext r
  by_contra hne
  cases h0 : w₀ r <;> cases h1 : w₁ r
  · exact hne (h0.trans h1.symm)
  · exact Finset.disjoint_left.mp hdisj (h0 ▸ hsub₀ r) (h1 ▸ hsub₁ r)
  · exact Finset.disjoint_left.mp hdisj (h1 ▸ hsub₁ r) (h0 ▸ hsub₀ r)
  · exact hne (h0.trans h1.symm)

/-- The two logical cosets `steaneCode k false` and `steaneCode k true` are disjoint at every
concatenation level `k`. -/
theorem steaneCode_disjoint (k : ℕ) : Disjoint (steaneCode k false) (steaneCode k true) := by
  induction k with
  | zero =>
    rw [Finset.disjoint_left]
    intro y h0 h1
    simp only [steaneCode, Finset.mem_singleton] at h0 h1
    have hcontra := congrFun (h0.symm.trans h1) ⟨0, by norm_num⟩
    exact Bool.false_ne_true hcontra
  | succ k ih =>
    rw [Finset.disjoint_left]
    intro y h0 h1
    simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    obtain ⟨w₀, hw₀, hsub₀⟩ := h0
    obtain ⟨w₁, hw₁, hsub₁⟩ := h1
    have heq : w₀ = w₁ := steaneCode_word_unique ih hsub₀ hsub₁
    subst heq
    exact Finset.disjoint_left.mp hamming7Code_disjoint hw₀ hw₁

/-- Decomposition of `steaneCode (k + 1) b` as a pairwise-disjoint `biUnion` over
`w ∈ hamming7Code b` of the `7`-fold Cartesian products `steaneCode k (w r)`. -/
private theorem steaneCode_succ_eq_biUnion (k : ℕ) (b : Bool) :
    steaneCode (k + 1) b =
      (hamming7Code b).biUnion fun w =>
        (Fintype.piFinset fun r : Fin 7 => steaneCode k (w r)).image (steaneSplitEquiv k).symm := by
  ext y
  simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨w, hw, hsub⟩
    exact ⟨w, hw, steaneSplitEquiv k y, hsub, Equiv.symm_apply_apply _ y⟩
  · rintro ⟨w, hw, g, hg, rfl⟩
    refine ⟨w, hw, fun r => ?_⟩
    have hslice : steaneSubSlice k ((steaneSplitEquiv k).symm g) r = g r :=
      congrFun ((steaneSplitEquiv k).apply_symm_apply g) r
    rw [hslice]
    exact hg r

/-- The pieces in `steaneCode_succ_eq_biUnion` are pairwise disjoint across distinct `w`. -/
private theorem steaneCode_succ_biUnion_disjoint (k : ℕ) (b : Bool) :
    ((hamming7Code b : Set (BitString 7))).PairwiseDisjoint fun w =>
      (Fintype.piFinset fun r : Fin 7 => steaneCode k (w r)).image (steaneSplitEquiv k).symm := by
  intro w₁ _ w₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hy₁
  obtain ⟨g₂, hg₂, heq⟩ := Finset.mem_image.mp hy₂
  have hg : g₁ = g₂ := (steaneSplitEquiv k).symm.injective heq.symm
  subst hg
  apply hne
  funext r
  have h1 := Fintype.mem_piFinset.mp hg₁ r
  have h2 := Fintype.mem_piFinset.mp hg₂ r
  cases hw1 : w₁ r <;> cases hw2 : w₂ r
  · rfl
  · exfalso
    rw [hw1] at h1
    rw [hw2] at h2
    exact Finset.disjoint_left.mp (steaneCode_disjoint k) h1 h2
  · exfalso
    rw [hw1] at h1
    rw [hw2] at h2
    exact Finset.disjoint_left.mp (steaneCode_disjoint k) h2 h1
  · rfl

/-- Exact cardinality of each logical coset `steaneCode k b`. -/
theorem card_steaneCode (k : ℕ) (b : Bool) : (steaneCode k b).card = steaneCard k := by
  induction k generalizing b with
  | zero =>
    simp only [steaneCode, Finset.card_singleton, steaneCard]
  | succ k ih =>
    rw [steaneCode_succ_eq_biUnion, Finset.card_biUnion (steaneCode_succ_biUnion_disjoint k b)]
    have hpiece : ∀ w ∈ hamming7Code b,
        ((Fintype.piFinset fun r : Fin 7 => steaneCode k (w r)).image
          (steaneSplitEquiv k).symm).card = (steaneCard k) ^ 7 := fun w _ => by
      rw [Finset.card_image_of_injective _ (steaneSplitEquiv k).symm.injective,
        Fintype.card_piFinset]
      simp only [ih, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hpiece, Finset.sum_const, card_hamming7Code, smul_eq_mul, steaneCard]

/-- Recursive decoder for the `k`-times concatenated `[[7^k, 1, 3^k]]` Steane code. -/
@[expose] def steaneDec : (k : ℕ) → BitString (7 ^ k) → Bool
  | 0, y => y ⟨0, by norm_num⟩
  | k + 1, y => hamming7Dec (fun r => steaneDec k (steaneSubSlice k y r))

/-- Computable Boolean evaluator for `IsGoodFaultSet`. -/
@[expose] def isGoodFaultSetBool : (k : ℕ) → (Fin (7 ^ k) → Bool) → Bool
  | 0, f => !f ⟨0, by norm_num⟩
  | k + 1, f =>
      decide ((Finset.univ.filter fun r : Fin 7 =>
        isGoodFaultSetBool k (steaneSubSlice k f r) = false).card ≤ 1)

/-- A fault indicator `f : Fin (7 ^ k) → Bool` (`true` marks a faulty qubit) is **good** for the
`k`-times concatenated Steane code if at level `0` the single qubit is fault-free, and at level
`k + 1` at most one of the `7` level-`k` sub-blocks fails to be good. -/
@[expose] def IsGoodFaultSet : (k : ℕ) → (Fin (7 ^ k) → Bool) → Prop
  | 0, f => f ⟨0, by norm_num⟩ = false
  | k + 1, f =>
      haveI : DecidablePred (fun r : Fin 7 => ¬ IsGoodFaultSet k (steaneSubSlice k f r)) :=
        Classical.decPred _
      (Finset.univ.filter fun r : Fin 7 => ¬ IsGoodFaultSet k (steaneSubSlice k f r)).card ≤ 1

theorem isGoodFaultSetBool_eq_true_iff (k : ℕ) (f : Fin (7 ^ k) → Bool) :
    isGoodFaultSetBool k f = true ↔ IsGoodFaultSet k f := by
  induction k with
  | zero =>
    simp only [isGoodFaultSetBool, IsGoodFaultSet, Bool.not_eq_true']
  | succ k ih =>
    simp only [isGoodFaultSetBool, IsGoodFaultSet, decide_eq_true_eq]
    have hfilt : (Finset.univ.filter fun r : Fin 7 =>
          isGoodFaultSetBool k (steaneSubSlice k f r) = false) =
        @Finset.filter (Fin 7) (fun r => ¬ IsGoodFaultSet k (steaneSubSlice k f r))
          (Classical.decPred _) Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← ih, Bool.not_eq_true]
    rw [hfilt]

/-- Computable `Decidable` instance for `IsGoodFaultSet`. -/
instance instDecidableIsGoodFaultSet (k : ℕ) (f : Fin (7 ^ k) → Bool) :
    Decidable (IsGoodFaultSet k f) :=
  decidable_of_iff (isGoodFaultSetBool k f = true) (isGoodFaultSetBool_eq_true_iff k f)

/-- Unfolding lemma for `IsGoodFaultSet (k + 1)` using the canonical `Decidable` instance. -/
theorem isGoodFaultSet_succ_iff (k : ℕ) (f : Fin (7 ^ (k + 1)) → Bool) :
    IsGoodFaultSet (k + 1) f ↔
      (Finset.univ.filter fun r : Fin 7 => ¬ IsGoodFaultSet k (steaneSubSlice k f r)).card ≤ 1 := by
  unfold IsGoodFaultSet
  exact Iff.of_eq (congrArg (fun S : Finset (Fin 7) => S.card ≤ 1)
    (Finset.filter_congr_decidable Finset.univ
      (fun r : Fin 7 => ¬ IsGoodFaultSet k (steaneSubSlice k f r)) _))

/-- **Exact recursive decoding under good `7`-ary sparse fault sets**: if `u ∈ steaneCode k b`,
`f` is a good fault set at level `k`, and `y` agrees with `u` on every fault-free coordinate
(`f j = false`), then `steaneDec k y = b`. -/
theorem steaneDec_of_agreeOff_good {k : ℕ} {b : Bool} {u y f : BitString (7 ^ k)}
    (hu : u ∈ steaneCode k b) (hf : IsGoodFaultSet k f)
    (hagree : ∀ j, f j = false → y j = u j) :
    steaneDec k y = b := by
  induction k generalizing b with
  | zero =>
    simp only [steaneCode, Finset.mem_singleton] at hu
    subst hu
    exact hagree ⟨0, by norm_num⟩ hf
  | succ k ih =>
    simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨w, hw, hsub⟩ := hu
    rw [isGoodFaultSet_succ_iff] at hf
    have hsub_bad : (Finset.univ.filter fun r : Fin 7 =>
          steaneDec k (steaneSubSlice k y r) ≠ w r) ⊆
        (Finset.univ.filter fun r : Fin 7 => ¬ IsGoodFaultSet k (steaneSubSlice k f r)) := by
      intro r hr
      have hne := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun hgood => hne ?_⟩
      exact ih (hsub r) hgood (fun j hj => hagree _ hj)
    exact hamming7Dec_of_dist_le_one hw ((Finset.card_le_card hsub_bad).trans hf)

/-! ### Section 4: Logical Steane states `steaneKet`, transversal `S_k` and `H` -/

/-- Logical basis state `|b_L⟩` of the `k`-times concatenated `[[7^k, 1, 3^k]]` Steane code:
uniform superposition over `steaneCode k b`. -/
@[expose] noncomputable def steaneKet (k : ℕ) (b : Bool) : Qubits (7 ^ k) :=
  WithLp.toLp 2 fun u =>
    if u ∈ steaneCode k b then (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- Each logical Steane basis state `steaneKet k b` has unit Euclidean norm. -/
theorem norm_steaneKet (k : ℕ) (b : Bool) : ‖steaneKet k b‖ = 1 := by
  have hpos : (0 : ℝ) < (steaneCard k : ℝ) := Nat.cast_pos.mpr (steaneCard_pos k)
  have hsq : ‖steaneKet k b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ u : BitString (7 ^ k),
        ‖(steaneKet k b).ofLp u‖ ^ 2 =
          if u ∈ steaneCode k b then (steaneCard k : ℝ)⁻¹ else 0 := fun u => by
      dsimp only [steaneKet]
      split_ifs with hu
      · rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          inv_pow, Real.sq_sqrt hpos.le]
      · simp only [norm_zero, zero_pow two_ne_zero]
    simp only [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, card_steaneCode, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (steaneKet k b)]

/-- Single-qubit phase eigenvalue for transversal `S_k`: `+i` for even `k` (`S`), `-i` for odd `k`
(`S^†`). -/
@[expose] noncomputable def steanePhaseVal (k : ℕ) : ℂ :=
  if k % 2 = 0 then Complex.I else -Complex.I

/-- Single-qubit phase gate `S_k = diag(1, steanePhaseVal k)` (`S` for even `k`, `S^†` for odd
`k`). -/
@[expose] noncomputable def steanePhaseGate (k : ℕ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (if x 0 then steanePhaseVal k else 1) else 0, by
    have hnorm : steanePhaseVal k * (starRingEnd ℂ) (steanePhaseVal k) = 1 := by
      unfold steanePhaseVal
      split_ifs
      · simp only [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
      · simp only [map_neg, Complex.conj_I, neg_neg, neg_mul, Complex.I_mul_I, neg_neg]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then steanePhaseVal k else 1) else 0) *
          star (if x 0 = z 0 then (if z 0 then steanePhaseVal k else 1) else 0)) =
        ∑ b : Bool,
          (if y 0 = b then (if b then steanePhaseVal k else 1) else 0) *
            star (if x 0 = b then (if b then steanePhaseVal k else 1) else 0) :=
      Fintype.sum_equiv eqv1 _ _ fun _ => rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0
    · simp
    · simp
    · simp
    · simp [hnorm]⟩

@[simp] theorem steanePhaseGate_apply (k : ℕ) (y x : Fin 1 → Bool) :
    (steanePhaseGate k : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then steanePhaseVal k else 1) else 0 :=
  rfl

private theorem neg_I_pow_of_mod_four {n : ℕ} :
    ((-Complex.I) ^ n : ℂ) =
      if n % 4 = 0 then 1
      else if n % 4 = 1 then -Complex.I
      else if n % 4 = 2 then -1
      else Complex.I := by
  have h4 : ((-Complex.I) ^ 4 : ℂ) = 1 := by
    calc ((-Complex.I) ^ 4 : ℂ) = ((-Complex.I) ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by
        congr 1
        rw [neg_sq, Complex.I_sq]
      _ = 1 := by norm_num
  have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, h4, one_pow, one_mul]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 4
  · simp
  · simp
  · simp [Complex.I_sq]
  · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
      ↓reduceIte]
    calc (-Complex.I) ^ 3 = (-Complex.I) ^ 2 * (-Complex.I) := by ring
      _ = (-1) * (-Complex.I) := by rw [neg_sq, Complex.I_sq]
      _ = Complex.I := by ring

/-- **Exact transversal phase eigenvalue identity**: applying `S_k^{⊗ 7^k}` to any codeword
`u ∈ steaneCode k b` multiplies it by the exact logical phase `if b then Complex.I else 1`. -/
theorem steane_phase_prod {k : ℕ} {b : Bool} {u : BitString (7 ^ k)} (hu : u ∈ steaneCode k b) :
    ∏ j : Fin (7 ^ k), (if u j then (if k % 2 = 0 then Complex.I else -Complex.I) else 1) =
      if b then Complex.I else 1 := by
  induction k generalizing b with
  | zero =>
    simp only [steaneCode, Finset.mem_singleton] at hu
    subst hu
    rw [show (7 ^ 0 : ℕ) = 1 from rfl, Fin.prod_univ_one]
    simp only [Nat.zero_mod, ↓reduceIte]
  | succ k ih =>
    simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨w, hw, hsub⟩ := hu
    rw [← Fintype.prod_equiv (steaneIdxEquiv k)
      (fun p => if u (steaneIdxEquiv k p) then
        (if (k + 1) % 2 = 0 then Complex.I else -Complex.I) else 1)
      (fun j => if u j then (if (k + 1) % 2 = 0 then Complex.I else -Complex.I) else 1)
      (fun _ => rfl), Fintype.prod_prod_type]
    have hconj_val : (if (k + 1) % 2 = 0 then Complex.I else -Complex.I) =
        (starRingEnd ℂ) (if k % 2 = 0 then Complex.I else -Complex.I) := by
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have hk1 : (k + 1) % 2 = 1 := by omega
        simp only [hk, hk1, one_ne_zero, ↓reduceIte, Complex.conj_I]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, hk1, one_ne_zero, ↓reduceIte, map_neg, Complex.conj_I, neg_neg]
    have hinner : ∀ r : Fin 7,
        (∏ j : Fin (7 ^ k),
          if u (steaneIdxEquiv k (r, j)) then
            (if (k + 1) % 2 = 0 then Complex.I else -Complex.I) else 1) =
        if w r then -Complex.I else 1 := fun r => by
      have hih := ih (hsub r)
      have hconj := congrArg (starRingEnd ℂ) hih
      rw [map_prod] at hconj
      have hterm : ∀ j : Fin (7 ^ k),
          (starRingEnd ℂ) (if steaneSubSlice k u r j then
              (if k % 2 = 0 then Complex.I else -Complex.I) else 1) =
            if u (steaneIdxEquiv k (r, j)) then
              (if (k + 1) % 2 = 0 then Complex.I else -Complex.I) else 1 := fun j => by
        change (starRingEnd ℂ) (if u (steaneIdxEquiv k (r, j)) then _ else 1) = _
        by_cases hu' : u (steaneIdxEquiv k (r, j)) = true
        · rw [ite_eq_left hu', ite_eq_left hu']
          exact hconj_val.symm
        · rw [ite_eq_right hu', ite_eq_right hu']
          exact map_one _
      rw [Finset.prod_congr rfl fun j _ => (hterm j).symm, hconj]
      cases w r <;> simp
    simp only [hinner, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    change (-Complex.I) ^ BitString.weight w = if b then Complex.I else 1
    rw [neg_I_pow_of_mod_four]
    cases b
    · have hmod := weight_hamming7Code_false hw
      simp only [hmod, ↓reduceIte, Bool.false_eq_true]
    · have hmod := weight_hamming7Code_true hw
      simp only [hmod, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]

private theorem seven_pow_mod_two (k : ℕ) : 7 ^ k % 2 = 1 := by
  induction k with
  | zero => norm_num
  | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm]

private theorem sum_piFinset_prod {ι α R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (t : ι → Finset α) (f : ι → α → R) :
    ∑ g ∈ Fintype.piFinset t, ∏ r : ι, f r (g r) = ∏ r : ι, ∑ x ∈ t r, f r x := by
  rw [Finset.prod_sum]
  symm
  refine Finset.sum_nbij'
    (fun g r => g r (Finset.mem_univ r))
    (fun h r _ => h r)
    (fun g hg => Fintype.mem_piFinset.mpr fun r => Finset.mem_pi.mp hg r (Finset.mem_univ r))
    (fun h hh => Finset.mem_pi.mpr fun r _ => Fintype.mem_piFinset.mp hh r)
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun g _ => by
      have hprod : ∏ r ∈ (Finset.univ : Finset ι).attach, f r.val (g r.val r.property) =
          ∏ r : ι, f r (g r (Finset.mem_univ r)) :=
        Finset.prod_attach (Finset.univ : Finset ι) (fun r => f r (g r (Finset.mem_univ r)))
      exact hprod)

/-- Unnormalized transversal Hadamard sum over `steaneCode k b`. -/
private theorem steane_hadamard_raw_sum (k : ℕ) (b : Bool) (v : BitString (7 ^ k)) :
    ∑ u ∈ steaneCode k b, ∏ j : Fin (7 ^ k), (if v j && u j then (-1 : ℂ) else 1) =
      ((2 : ℂ) ^ ((7 ^ k - 1) / 2)) *
        (if v ∈ steaneCode k false then 1
         else if v ∈ steaneCode k true then (if b then -1 else 1)
         else 0) := by
  induction k generalizing b with
  | zero =>
    simp only [steaneCode, Finset.sum_singleton, pow_zero, Nat.sub_self, Nat.zero_div, one_mul]
    have hfin0 : ∀ j : Fin (7 ^ 0), j = ⟨0, by norm_num⟩ := fun j =>
      Fin.ext (by have := j.isLt; simp only [pow_zero] at this; omega)
    cases hv : v ⟨0, by norm_num⟩
    · have hvf : v = fun _ => false := funext fun j => by rw [hfin0 j, hv]
      simp only [hvf, Finset.mem_singleton, ↓reduceIte, Bool.false_and, Bool.false_eq_true,
        Finset.prod_const_one]
    · have hvt : v = fun _ => true := funext fun j => by rw [hfin0 j, hv]
      have hne : (fun _ : Fin (7 ^ 0) => true) ≠ fun _ => false := fun h =>
        Bool.false_ne_true (congrFun h ⟨0, by norm_num⟩).symm
      simp only [hvt, Finset.mem_singleton, hne, ↓reduceIte, Bool.true_and, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, pow_zero, pow_one]
  | succ k ih =>
    rw [steaneCode_succ_eq_biUnion, Finset.sum_biUnion (steaneCode_succ_biUnion_disjoint k b)]
    have hpiece : ∀ w ∈ hamming7Code b,
        (∑ u ∈ (Fintype.piFinset fun r : Fin 7 => steaneCode k (w r)).image
            (steaneSplitEquiv k).symm,
          ∏ j : Fin (7 ^ (k + 1)), (if v j && u j then (-1 : ℂ) else 1)) =
        ∏ r : Fin 7, ∑ u' ∈ steaneCode k (w r),
          ∏ j : Fin (7 ^ k), (if steaneSubSlice k v r j && u' j then (-1 : ℂ) else 1) :=
      fun w _ => by
        rw [Finset.sum_image (fun g₁ _ g₂ _ h => (steaneSplitEquiv k).symm.injective h)]
        have hprod : ∀ g : Fin 7 → BitString (7 ^ k),
            (∏ j : Fin (7 ^ (k + 1)),
              (if v j && (steaneSplitEquiv k).symm g j then (-1 : ℂ) else 1)) =
            ∏ r : Fin 7, ∏ j : Fin (7 ^ k),
              (if steaneSubSlice k v r j && g r j then (-1 : ℂ) else 1) := fun g => by
          rw [← Fintype.prod_equiv (steaneIdxEquiv k)
            (fun p => if v (steaneIdxEquiv k p) && (steaneSplitEquiv k).symm g (steaneIdxEquiv k p)
              then (-1 : ℂ) else 1)
            (fun j => if v j && (steaneSplitEquiv k).symm g j then (-1 : ℂ) else 1)
            (fun _ => rfl), Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun j _ => ?_
          have hg : (steaneSplitEquiv k).symm g (steaneIdxEquiv k (r, j)) = g r j :=
            congrFun (congrFun ((steaneSplitEquiv k).apply_symm_apply g) r) j
          rw [hg]
          rfl
        rw [Finset.sum_congr rfl fun g _ => hprod g]
        exact sum_piFinset_prod (fun r : Fin 7 => steaneCode k (w r))
          (fun r u' => ∏ j : Fin (7 ^ k), (if steaneSubSlice k v r j && u' j then (-1 : ℂ) else 1))
    rw [Finset.sum_congr rfl hpiece]
    simp only [ih]
    by_cases hall : ∀ r : Fin 7,
        steaneSubSlice k v r ∈ steaneCode k false ∨ steaneSubSlice k v r ∈ steaneCode k true
    · let t : BitString 7 := fun r => decide (steaneSubSlice k v r ∈ steaneCode k true)
      have ht_mem : ∀ r : Fin 7, steaneSubSlice k v r ∈ steaneCode k (t r) := fun r => by
        rcases hall r with h0 | h1
        · have hnt : steaneSubSlice k v r ∉ steaneCode k true :=
            Finset.disjoint_left.mp (steaneCode_disjoint k) h0
          simp only [t, decide_eq_false hnt]
          exact h0
        · simp only [t, decide_eq_true h1]
          exact h1
      have hfactor : ∀ w : BitString 7,
          (∏ r : Fin 7, ((2 : ℂ) ^ ((7 ^ k - 1) / 2)) *
            (if steaneSubSlice k v r ∈ steaneCode k false then 1
             else if steaneSubSlice k v r ∈ steaneCode k true then (if w r then -1 else 1)
             else 0)) =
          ((2 : ℂ) ^ ((7 ^ k - 1) / 2)) ^ 7 *
            (if (∑ r : Fin 7, if t r && w r then (1 : ℕ) else 0) % 2 = 1 then (-1 : ℂ) else 1) :=
        fun w => by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            sign_mod_two_sum_eq_prod]
          congr 1
          refine Finset.prod_congr rfl fun r _ => ?_
          rcases hall r with h0 | h1
          · have hnt : steaneSubSlice k v r ∉ steaneCode k true :=
              Finset.disjoint_left.mp (steaneCode_disjoint k) h0
            simp only [t, h0, decide_eq_false hnt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          · have hnf : steaneSubSlice k v r ∉ steaneCode k false := fun h0 =>
              Finset.disjoint_left.mp (steaneCode_disjoint k) h0 h1
            simp only [t, h1, hnf, decide_eq_true h1, Bool.true_and, ↓reduceIte]
      rw [Finset.sum_congr rfl fun w _ => hfactor w, ← Finset.mul_sum, hamming7_hadamard_sum b t]
      have hmem_iff : ∀ c : Bool, t ∈ hamming7Code c ↔ v ∈ steaneCode (k + 1) c := fun c => by
        simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ht; exact ⟨t, ht, ht_mem⟩
        · rintro ⟨w, hw, hsub⟩
          have hwt : w = t := steaneCode_word_unique (steaneCode_disjoint k) hsub ht_mem
          rwa [← hwt]
      have hpow_exp : 7 * ((7 ^ k - 1) / 2) + 3 = (7 ^ (k + 1) - 1) / 2 := by
        have hodd : 7 ^ k % 2 = 1 := seven_pow_mod_two k
        have hpos : 1 ≤ 7 ^ k := Nat.one_le_pow k 7 (by norm_num)
        rw [pow_succ']
        omega
      have h8 : ((2 : ℂ) ^ ((7 ^ k - 1) / 2)) ^ 7 * 8 = (2 : ℂ) ^ ((7 ^ (k + 1) - 1) / 2) := by
        rw [← pow_mul, show (8 : ℂ) = (2 : ℂ) ^ 3 by norm_num, ← pow_add,
          mul_comm ((7 ^ k - 1) / 2) 7, hpow_exp]
      rw [if_congr (hmem_iff false) rfl (if_congr (hmem_iff true) rfl rfl)]
      split_ifs
      · rw [mul_one, h8]
      · calc ((2 : ℂ) ^ ((7 ^ k - 1) / 2)) ^ 7 * -8
            = -(((2 : ℂ) ^ ((7 ^ k - 1) / 2)) ^ 7 * 8) := by ring
          _ = -((2 : ℂ) ^ ((7 ^ (k + 1) - 1) / 2)) := by rw [h8]
          _ = (2 : ℂ) ^ ((7 ^ (k + 1) - 1) / 2) * -1 := by ring
      · rw [mul_one, h8]
      · simp only [mul_zero]
    · push Not at hall
      obtain ⟨r₀, hr₀0, hr₀1⟩ := hall
      have hvn0 : v ∉ steaneCode (k + 1) false := by
        simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro w _ hsub
        cases hwr : w r₀
        · exact hr₀0 (hwr ▸ hsub r₀)
        · exact hr₀1 (hwr ▸ hsub r₀)
      have hvn1 : v ∉ steaneCode (k + 1) true := by
        simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro w _ hsub
        cases hwr : w r₀
        · exact hr₀0 (hwr ▸ hsub r₀)
        · exact hr₀1 (hwr ▸ hsub r₀)
      rw [ite_eq_right hvn0, ite_eq_right hvn1, mul_zero]
      refine Finset.sum_eq_zero fun w _ => ?_
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      simp only [hr₀0, hr₀1, ↓reduceIte, mul_zero]

/-- **Exact transversal Hadamard action on `steaneCode k`**: applying `H^{⊗ 7^k}` to `steaneKet k b`
yields `(1 / √2) * (steaneKet k false + (-1)^b * steaneKet k true)`. -/
theorem steane_hadamard_sum (k : ℕ) (b : Bool) (v : BitString (7 ^ k)) :
    ∑ u ∈ steaneCode k b,
      (∏ j : Fin (7 ^ k), (if v j && u j then (-1 : ℂ) else 1)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) *
        (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((steaneKet k false).ofLp v + (if b then -1 else 1) * (steaneKet k true).ofLp v) := by
  have hmul : ∑ u ∈ steaneCode k b,
        (∏ j : Fin (7 ^ k), (if v j && u j then (-1 : ℂ) else 1)) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) *
          (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ) =
      (∑ u ∈ steaneCode k b, ∏ j : Fin (7 ^ k), (if v j && u j then (-1 : ℂ) else 1)) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) *
          (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hmul, steane_hadamard_raw_sum]
  have hodd : 7 ^ k % 2 = 1 := seven_pow_mod_two k
  have hpos : 1 ≤ 7 ^ k := Nat.one_le_pow k 7 (by norm_num)
  have hsplit : 7 ^ k = 2 * ((7 ^ k - 1) / 2) + 1 := by omega
  have hpow2 : (2 : ℂ) ^ ((7 ^ k - 1) / 2) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      rfl
    conv_lhs =>
      arg 2
      rw [hsplit, pow_add, pow_mul, hsq, pow_one]
    rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), one_mul]
  have hrearr : ((2 : ℂ) ^ ((7 ^ k - 1) / 2)) *
        (if v ∈ steaneCode k false then 1
         else if v ∈ steaneCode k true then (if b then -1 else 1)
         else 0) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) *
          (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ) *
        (if v ∈ steaneCode k false then 1
         else if v ∈ steaneCode k true then (if b then -1 else 1)
         else 0) := by
    calc _ = ((2 : ℂ) ^ ((7 ^ k - 1) / 2) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k)) *
            (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ) *
            (if v ∈ steaneCode k false then 1
             else if v ∈ steaneCode k true then (if b then -1 else 1)
             else 0) := by ring
      _ = _ := by rw [hpow2]
  rw [hrearr]
  dsimp only [steaneKet]
  by_cases hv0 : v ∈ steaneCode k false
  · have hv1 : v ∉ steaneCode k true := Finset.disjoint_left.mp (steaneCode_disjoint k) hv0
    simp only [hv0, hv1, ↓reduceIte, mul_one, mul_zero, add_zero]
  · by_cases hv1 : v ∈ steaneCode k true
    · simp only [hv0, hv1, ↓reduceIte, zero_add]
      ring
    · simp only [hv0, hv1, ↓reduceIte, mul_zero, add_zero]

/-! ### Section 5: Logical GHZ state and depth-2 arity-`≤ 2` Parity Halving circuit -/

/-- The `m`-block logical GHZ state `(|0_L⟩^{⊗ m} + |1_L⟩^{⊗ m}) / √2` encoded in the `k`-times
concatenated `[[7^k, 1, 3^k]]` Steane code on `m * 7 ^ k` qubits. -/
@[expose] noncomputable def steaneGHzState (m k : ℕ) : Qubits (m * 7 ^ k) :=
  WithLp.toLp 2 fun u =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((∏ i : Fin m, (steaneKet k false).ofLp (blockSlice u i)) +
        (∏ i : Fin m, (steaneKet k true).ofLp (blockSlice u i)))

/-- The logical GHZ state `steaneGHzState m k` has unit norm for every `1 ≤ m`. -/
theorem norm_steaneGHzState {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : ‖steaneGHzState m k‖ = 1 := by
  have hpos : 0 < 7 ^ k := by positivity
  have hdisj_prod : ∀ u : BitString (m * 7 ^ k),
      (∏ i : Fin m, (steaneKet k false).ofLp (blockSlice u i)) = 0 ∨
      (∏ i : Fin m, (steaneKet k true).ofLp (blockSlice u i)) = 0 := fun u => by
    by_cases h0 : blockSlice u ⟨0, hm⟩ ∈ steaneCode k false
    · right
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) ?_
      have hnt : blockSlice u ⟨0, hm⟩ ∉ steaneCode k true :=
        Finset.disjoint_left.mp (steaneCode_disjoint k) h0
      simp only [steaneKet, ite_eq_right hnt]
    · left
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) ?_
      simp only [steaneKet, ite_eq_right h0]
  have hnorm_branch : ∀ b : Bool,
      ∑ u : BitString (m * 7 ^ k),
        ‖∏ i : Fin m, (steaneKet k b).ofLp (blockSlice u i)‖ ^ 2 = 1 := fun b => by
    rw [Fintype.sum_equiv (blockSplitEquiv m (7 ^ k)) _
      (fun g => ∏ i : Fin m, ‖(steaneKet k b).ofLp (g i)‖ ^ 2) (fun u => by
        rw [norm_prod, Finset.prod_pow]; rfl)]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (w : BitString (7 ^ k)) =>
      ‖(steaneKet k b).ofLp w‖ ^ 2)]
    have h1 : ∑ w : BitString (7 ^ k), ‖(steaneKet k b).ofLp w‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_steaneKet, one_pow]
    simp only [h1, Finset.prod_const_one]
  have hsq : ‖steaneGHzState m k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ u : BitString (m * 7 ^ k),
        ‖(steaneGHzState m k).ofLp u‖ ^ 2 =
          (2 : ℝ)⁻¹ *
            (‖∏ i : Fin m, (steaneKet k false).ofLp (blockSlice u i)‖ ^ 2 +
             ‖∏ i : Fin m, (steaneKet k true).ofLp (blockSlice u i)‖ ^ 2) := fun u => by
      dsimp only [steaneGHzState]
      rw [norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      rcases hdisj_prod u with h0 | h1
      · rw [h0, zero_add, norm_zero, zero_pow two_ne_zero, zero_add]
      · rw [h1, add_zero, norm_zero, zero_pow two_ne_zero, add_zero]
    simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hnorm_branch]
    norm_num
  nlinarith [norm_nonneg (steaneGHzState m k)]

/-- Layer 1 of the transversal Steane Parity Halving circuit: controlled `steanePhaseGate k` on
each pair `(inWire r, dataWire r)` for `r : Fin (m * 7 ^ k)`. -/
@[expose] noncomputable def steanePhaseLayer (m k : ℕ) :
    List (PlacedGate (m * 7 ^ k + m * 7 ^ k)) :=
  pairDisjointLayer1 (M := m * 7 ^ k) fun _ => Gate.controlled (steanePhaseGate k)

/-- Layer 2 of the transversal Steane Parity Halving circuit: `Gate.hadamard` on each data wire
`dataWire r = m * 7 ^ k + r` for `r : Fin (m * 7 ^ k)`. -/
@[expose] noncomputable def steaneHadamardLayer (m k : ℕ) :
    List (PlacedGate (m * 7 ^ k + m * 7 ^ k)) :=
  pairDisjointLayer2 (M := m * 7 ^ k) fun _ => Gate.hadamard

/-- The depth-2 arity-`≤ 2` transversal Parity Halving layered circuit on `m * 7 ^ k + m * 7 ^ k`
qubits. -/
@[expose] noncomputable def steaneParityHalvingLayeredCircuit (m k : ℕ) :
    List (List (PlacedGate (m * 7 ^ k + m * 7 ^ k))) :=
  [steanePhaseLayer m k, steaneHadamardLayer m k]

/-- Constant depth `2`. -/
theorem steaneParityHalvingLayeredCircuit_depth (m k : ℕ) :
    (steaneParityHalvingLayeredCircuit m k).length = 2 :=
  pairDisjointLayeredCircuit_depth _ _

/-- Every layer of `steaneParityHalvingLayeredCircuit m k` consists of pairwise wire-disjoint
gates. -/
theorem steaneParityHalvingLayeredCircuit_disjoint (m k : ℕ) :
    ∀ L ∈ steaneParityHalvingLayeredCircuit m k, IsDisjointLayer L :=
  pairDisjointLayeredCircuit_pairwise _ _

/-- Every gate in every layer of `steaneParityHalvingLayeredCircuit m k` has arity at most `2`. -/
theorem steaneParityHalvingLayeredCircuit_arity (m k : ℕ) :
    ∀ L ∈ steaneParityHalvingLayeredCircuit m k, ∀ g ∈ L, g.arity ≤ 2 :=
  pairDisjointLayeredCircuit_arity _ _

/-- Logical product state `|b_L⟩^{⊗ m}` on `m * 7 ^ k` qubits. -/
private noncomputable def steaneLogicalProd (m k : ℕ) (b : Bool) : Qubits (m * 7 ^ k) :=
  WithLp.toLp 2 fun u => ∏ i : Fin m, (steaneKet k b).ofLp (blockSlice u i)

private theorem tensorInputState_add {n m : ℕ} (x : BitString n) (ψ₁ ψ₂ : Qubits m) :
    tensorInputState x (ψ₁ + ψ₂) = tensorInputState x ψ₁ + tensorInputState x ψ₂ := by
  ext u
  simp only [tensorInputState, WithLp.ofLp_add, Pi.add_apply]
  split_ifs
  · rfl
  · rw [add_zero]

/-- Exact matrix entry of `steanePhaseLayer m k`: diagonal with phase `steanePhaseVal k` on every
index `r` where both input wire `r` and data wire `N + r` are `true`. -/
private theorem matrix_steanePhaseLayer (m k : ℕ) (y u : Fin (m * 7 ^ k + m * 7 ^ k) → Bool) :
    (Circuit.matrix (steanePhaseLayer m k) : Matrix _ _ ℂ) y u =
      if y = u then
        ∏ r : Fin (m * 7 ^ k),
          if u ⟨r.val, by omega⟩ && u ⟨m * 7 ^ k + r.val, by omega⟩ then
            steanePhaseVal k
          else 1
      else 0 := by
  let N := m * 7 ^ k
  let embs : List (Fin 2 ↪ Fin (N + N)) := (List.finRange N).map (pairEmb N)
  let g0 : PlacedGate 2 :=
    PlacedGate.mk 2 (Gate.controlled (steanePhaseGate k)) (Function.Embedding.refl _)
  have hcirc : steanePhaseLayer m k = embs.flatMap (Circuit.mapWires · [g0]) := by
    simp only [steanePhaseLayer, pairDisjointLayer1, embs, g0, List.flatMap_map,
      Circuit.mapWires_cons, Circuit.mapWires_nil, PlacedGate.mapWires,
      Function.Embedding.refl_trans]
    exact List.map_eq_flatMap
  have hpair : embs.Pairwise fun e e' => ∀ i j, e i ≠ e' j :=
    List.pairwise_map.mpr ((List.nodup_finRange N).imp fun {r₁ r₂} hne i j h => by
      have hv := congrArg Fin.val h
      have h1 := r₁.isLt; have h2 := r₂.isLt
      have hi : i = 0 ∨ i = 1 :=
        if h0 : i.val = 0 then Or.inl (Fin.ext h0) else Or.inr (Fin.ext (by omega))
      have hj : j = 0 ∨ j = 1 :=
        if h0 : j.val = 0 then Or.inl (Fin.ext h0) else Or.inr (Fin.ext (by omega))
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · simp only [pairEmb_zero] at hv; exact hne (Fin.ext hv)
      · simp only [pairEmb_zero, pairEmb_one] at hv; omega
      · simp only [pairEmb_zero, pairEmb_one] at hv; omega
      · simp only [pairEmb_one] at hv; exact hne (Fin.ext (by omega)))
  have hcover : ∀ q : Fin (N + N), ∃ e ∈ embs, ∃ i, e i = q := fun q => by
    by_cases hq : q.val < N
    · exact ⟨pairEmb N ⟨q.val, hq⟩, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩,
        0, Fin.ext rfl⟩
    · exact ⟨pairEmb N ⟨q.val - N, by omega⟩, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩,
        1, Fin.ext (by simp only [pairEmb_one]; omega)⟩
  rw [hcirc, Circuit.matrix_flatMap_mapWires [g0] embs hpair]
  have htriv : ∀ q, (∀ e ∈ embs, ∀ i, e i ≠ q) → y q = u q := fun q hq => by
    obtain ⟨e, he, i, hi⟩ := hcover q
    exact absurd hi (hq e he i)
  rw [ite_eq_left htriv]
  have hsingle : ∀ r : Fin N,
      (Circuit.matrix [g0] : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (y ∘ pairEmb N r) (u ∘ pairEmb N r) =
      if y ∘ pairEmb N r = u ∘ pairEmb N r then
        if u ⟨r.val, by omega⟩ && u ⟨N + r.val, by omega⟩ then steanePhaseVal k else 1
      else 0 := fun r => by
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply, g0,
      Function.Embedding.refl_apply, exists_eq, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, ↓reduceIte, Function.Embedding.coe_refl, Function.comp_id,
      Gate.controlled_apply, steanePhaseGate_apply, Function.comp_apply, pairEmb_zero,
      pairEmb_one]
    have heq_iff : (y ∘ pairEmb N r = u ∘ pairEmb N r) ↔
        (y ⟨r.val, by omega⟩ = u ⟨r.val, by omega⟩ ∧
         y ⟨N + r.val, by omega⟩ = u ⟨N + r.val, by omega⟩) := by
      constructor
      · intro h
        exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨h0, h1⟩
        funext q
        fin_cases q
        · exact h0
        · exact h1
    rw [if_congr heq_iff rfl rfl]
    by_cases h0 : y ⟨r.val, by omega⟩ = u ⟨r.val, by omega⟩ <;>
      by_cases h1 : y ⟨N + r.val, by omega⟩ = u ⟨N + r.val, by omega⟩
    · simp only [h0, h1, and_self, ↓reduceIte]
      cases u ⟨r.val, by omega⟩ <;> cases u ⟨N + r.val, by omega⟩ <;> simp
    · simp only [h0, h1, and_false, ↓reduceIte]
      cases u ⟨r.val, by omega⟩ <;> simp
    · simp only [h0, false_and, ↓reduceIte]
    · simp only [h0, false_and, ↓reduceIte]
  by_cases hyu : y = u
  · subst hyu
    rw [ite_eq_left rfl]
    dsimp only [embs]
    rw [List.map_map, ← Fin.prod_ofFn]
    congr 1
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun r _ => ?_
    rw [Function.comp_apply, hsingle r, ite_eq_left rfl]
  · rw [ite_eq_right hyu]
    have hne_q : ∃ q, y q ≠ u q := by
      by_contra hall
      push Not at hall
      exact hyu (funext hall)
    obtain ⟨q, hq⟩ := hne_q
    obtain ⟨e, he, i, hi⟩ := hcover q
    simp only [embs, List.mem_map] at he
    obtain ⟨r, -, rfl⟩ := he
    refine List.prod_eq_zero (List.mem_map.mpr ⟨pairEmb N r,
      List.mem_map.mpr ⟨r, List.mem_finRange _, rfl⟩, ?_⟩)
    rw [hsingle r, ite_eq_right]
    intro heq
    exact hq (by rw [← hi]; exact congrFun heq i)

/-- Action of `steanePhaseLayer m k` on `tensorInputState (repeatInput ...) (steaneLogicalProd ..)`:
multiplies the logical `|b_L⟩^{⊗ m}` branch by `(if b then Complex.I else 1) ^ (weight x)`. -/
private theorem eval_steanePhaseLayer_logicalProd (m k : ℕ) (x : BitString m) (b : Bool) :
    Circuit.eval (steanePhaseLayer m k)
        (tensorInputState (repeatInput m (7 ^ k) (by positivity) x) (steaneLogicalProd m k b)) =
      (if b then Complex.I ^ (BitString.weight x) else 1) •
        tensorInputState (repeatInput m (7 ^ k) (by positivity) x) (steaneLogicalProd m k b) := by
  let N := m * 7 ^ k
  set x_rep := repeatInput m (7 ^ k) (by positivity) x
  have hpos : 0 < 7 ^ k := by positivity
  ext y
  rw [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  simp only [matrix_steanePhaseLayer, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  dsimp only [tensorInputState, steaneLogicalProd]
  by_cases hyx : y ∘ blockEmb 0 (by omega) = x_rep
  · rw [ite_eq_left hyx]
    let u : BitString N := y ∘ blockEmb N le_rfl
    by_cases hcode : ∀ i : Fin m, blockSlice u i ∈ steaneCode k b
    · have hy_in : ∀ r : Fin N, y ⟨r.val, by omega⟩ = x_rep r := fun r => by
        have hidx : (⟨r.val, by omega⟩ : Fin (N + N)) = blockEmb (m := N) 0 (by omega) r :=
          Fin.ext (by simp only [blockEmb_apply_val, add_zero])
        rw [hidx]
        exact congrFun hyx r
      have hy_data : ∀ r : Fin N, y ⟨N + r.val, by omega⟩ = u r := fun r => by
        have hidx : (⟨N + r.val, by omega⟩ : Fin (N + N)) = blockEmb N le_rfl r :=
          Fin.ext (by simp only [blockEmb_apply_val]; omega)
        rw [hidx]
        rfl
      have hprod_eq :
          (∏ r : Fin N,
            if y ⟨r.val, by omega⟩ && y ⟨N + r.val, by omega⟩ then steanePhaseVal k else 1) =
          ∏ r : Fin N, if x_rep r && u r then steanePhaseVal k else 1 :=
        Finset.prod_congr rfl fun r _ => by rw [hy_in r, hy_data r]
      rw [hprod_eq]
      rw [← Fintype.prod_equiv (blockIdxEquiv m (7 ^ k))
        (fun p => if x_rep (blockIdxEquiv m (7 ^ k) p) &&
            u (blockIdxEquiv m (7 ^ k) p) then steanePhaseVal k else 1)
        (fun r => if x_rep r && u r then steanePhaseVal k else 1)
        (fun _ => rfl), Fintype.prod_prod_type]
      have hblock : ∀ i : Fin m,
          (∏ j : Fin (7 ^ k),
            if x_rep (blockIdxEquiv m (7 ^ k) (i, j)) &&
                u (blockIdxEquiv m (7 ^ k) (i, j)) then steanePhaseVal k else 1) =
          if x i then (if b then Complex.I else 1) else 1 := fun i => by
        have hxrep : ∀ j : Fin (7 ^ k),
            x_rep (blockIdxEquiv m (7 ^ k) (i, j)) = x i := fun j =>
          repeatInput_block_idx hpos x i j
        simp only [hxrep]
        cases x i
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one]
        · simp only [Bool.true_and, ↓reduceIte]
          exact steane_phase_prod (hcode i)
      cases b
      · simp only [hblock, Bool.false_eq_true, ↓reduceIte, ite_self, Finset.prod_const_one]
      · simp only [hblock, ↓reduceIte, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.prod_const, BitString.weight]
    · push Not at hcode
      obtain ⟨i₀, hi₀⟩ := hcode
      have hzero : ∏ i : Fin m,
          (steaneKet k b).ofLp (blockSlice (y ∘ blockEmb (m * 7 ^ k) le_rfl) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by dsimp only [steaneKet]; exact ite_eq_right hi₀)
      rw [hzero]
      cases b <;> simp
  · rw [ite_eq_right hyx, mul_zero, mul_zero]
    cases b <;> simp

/-- Exact matrix entry of `steaneHadamardLayer m k`: identity on the input register `0 .. N - 1`
and `H^{⊗ N}` on the data register `N .. 2N - 1`. -/
private theorem matrix_steaneHadamardLayer (m k : ℕ) (v w : Fin (m * 7 ^ k + m * 7 ^ k) → Bool) :
    (Circuit.matrix (steaneHadamardLayer m k) : Matrix _ _ ℂ) v w =
      if v ∘ blockEmb (m := m * 7 ^ k) 0 (by omega) =
          w ∘ blockEmb (m := m * 7 ^ k) 0 (by omega) then
        ∏ r : Fin (m * 7 ^ k),
          ((if v ⟨m * 7 ^ k + r.val, by omega⟩ && w ⟨m * 7 ^ k + r.val, by omega⟩ then
              (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      else 0 := by
  let N := m * 7 ^ k
  let embs : List (Fin 1 ↪ Fin (N + N)) := (List.finRange N).map (pairDataWireEmb N)
  let g0 : PlacedGate 1 := PlacedGate.mk 1 Gate.hadamard (Function.Embedding.refl _)
  have hcirc : steaneHadamardLayer m k = embs.flatMap (Circuit.mapWires · [g0]) := by
    simp only [steaneHadamardLayer, pairDisjointLayer2, embs, g0, List.flatMap_map,
      Circuit.mapWires_cons, Circuit.mapWires_nil, PlacedGate.mapWires,
      Function.Embedding.refl_trans]
    exact List.map_eq_flatMap
  have hpair : embs.Pairwise fun e e' => ∀ i j, e i ≠ e' j := by
    dsimp only [embs]
    rw [List.pairwise_map]
    refine (List.nodup_finRange N).imp fun {r₁ r₂} hne i j h => ?_
    have hv := congrArg Fin.val h
    simp only [pairDataWireEmb, wire1_apply] at hv
    exact hne (Fin.ext (by omega))
  rw [hcirc, Circuit.matrix_flatMap_mapWires [g0] embs hpair]
  have hcond_iff : (∀ q, (∀ e ∈ embs, ∀ i, e i ≠ q) → v q = w q) ↔
      v ∘ blockEmb (m := N) 0 (by omega) = w ∘ blockEmb (m := N) 0 (by omega) := by
    constructor
    · intro hall
      funext r
      have hnot : ∀ e ∈ embs, ∀ i, e i ≠ blockEmb (m := N) 0 (by omega) r := by
        intro e he i h
        simp only [embs, List.mem_map] at he
        obtain ⟨r', -, rfl⟩ := he
        have hv := congrArg Fin.val h
        simp only [pairDataWireEmb, wire1_apply, blockEmb_apply_val, add_zero] at hv
        have := r.isLt
        omega
      exact hall _ hnot
    · intro hvw q hq
      by_cases hlt : q.val < N
      · have hqr : q = blockEmb (m := N) 0 (by omega) ⟨q.val, hlt⟩ :=
          Fin.ext (by simp only [blockEmb_apply_val, add_zero])
        rw [hqr]
        exact congrFun hvw ⟨q.val, hlt⟩
      · exfalso
        exact hq (pairDataWireEmb N ⟨q.val - N, by omega⟩)
          (List.mem_map.mpr ⟨⟨q.val - N, by omega⟩, List.mem_finRange _, rfl⟩) 0
          (Fin.ext (by simp only [pairDataWireEmb, wire1_apply]; omega))
  rw [if_congr hcond_iff rfl rfl]
  split_ifs
  · dsimp only [embs]
    rw [List.map_map, ← Fin.prod_ofFn]
    congr 1
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      PlacedGate.matrix_apply, g0, Function.Embedding.refl_apply, exists_eq, not_true_eq_false,
      IsEmpty.forall_iff, implies_true, ↓reduceIte, Function.Embedding.coe_refl, Function.comp_id,
      Gate.hadamard_apply, pairDataWireEmb, wire1_apply]
    rfl
  · rfl

/-- Concatenate an input bit string `x : BitString N` and a data bit string `u : BitString N`. -/
private def splitJoinBits {N : ℕ} (x u : BitString N) : Fin (N + N) → Bool :=
  fun q => if hq : q.val < N then x ⟨q.val, hq⟩ else u ⟨q.val - N, by omega⟩

private theorem splitJoinBits_in {N : ℕ} (x u : BitString N) :
    splitJoinBits x u ∘ blockEmb 0 (by omega) = x := by
  funext r
  simp only [Function.comp_apply, splitJoinBits, blockEmb_apply_val, add_zero, r.isLt, ↓reduceDIte,
    Fin.eta]

private theorem splitJoinBits_data {N : ℕ} (x u : BitString N) :
    splitJoinBits x u ∘ blockEmb N le_rfl = u := by
  funext r
  have hnot : ¬ (r.val + N < N) := by omega
  simp only [Function.comp_apply, splitJoinBits, blockEmb_apply_val, hnot, ↓reduceDIte]
  congr 1
  exact Fin.ext (Nat.add_sub_cancel r.val N)

private theorem splitJoinBits_eta {N : ℕ} (w : Fin (N + N) → Bool) :
    splitJoinBits (w ∘ blockEmb 0 (by omega)) (w ∘ blockEmb N le_rfl) = w := by
  funext q
  dsimp only [splitJoinBits]
  split_ifs with hq
  · rfl
  · simp only [Function.comp_apply]
    congr 1
    apply Fin.ext
    rw [blockEmb_apply_val]
    dsimp only
    omega

/-- Exact action of `steaneHadamardLayer m k` on `tensorInputState x_rep (steaneLogicalProd m k b)`:
factors across the `m` Steane blocks via `steane_hadamard_sum`. -/
private theorem eval_steaneHadamardLayer_logicalProd_apply (m k : ℕ) (x_rep : BitString (m * 7 ^ k))
    (b : Bool) (v : Fin (m * 7 ^ k + m * 7 ^ k) → Bool) :
    (Circuit.eval (steaneHadamardLayer m k)
        (tensorInputState x_rep (steaneLogicalProd m k b))).ofLp v =
      if v ∘ blockEmb 0 (by omega) = x_rep then
        ∏ i : Fin m,
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((steaneKet k false).ofLp (blockSlice (v ∘ blockEmb (m * 7 ^ k) le_rfl) i) +
              (if b then -1 else 1) *
                (steaneKet k true).ofLp (blockSlice (v ∘ blockEmb (m * 7 ^ k) le_rfl) i)))
      else 0 := by
  let N := m * 7 ^ k
  have hpos : 0 < 7 ^ k := by positivity
  rw [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [matrix_steaneHadamardLayer]
  by_cases hvx : v ∘ blockEmb (m := N) 0 (by omega) = x_rep
  · rw [ite_eq_left hvx]
    let v_data : BitString N := v ∘ blockEmb N le_rfl
    have hv_data : ∀ r : Fin N, v ⟨N + r.val, by omega⟩ = v_data r := fun r => by
      have hidx : (⟨N + r.val, by omega⟩ : Fin (N + N)) = blockEmb N le_rfl r :=
        Fin.ext (by simp only [blockEmb_apply_val]; omega)
      rw [hidx]
      rfl
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun w : Fin (N + N) → Bool => w ∘ blockEmb 0 (by omega) = x_rep)]
    have hzero : ∑ w ∈ Finset.univ.filter (fun w : Fin (N + N) → Bool =>
          ¬ w ∘ blockEmb 0 (by omega) = x_rep),
        (if v ∘ blockEmb (m := N) 0 (by omega) = w ∘ blockEmb (m := N) 0 (by omega) then
          ∏ r : Fin N,
            ((if v ⟨N + r.val, by omega⟩ && w ⟨N + r.val, by omega⟩ then (-1 : ℂ) else 1) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        else 0) * (tensorInputState x_rep (steaneLogicalProd m k b)).ofLp w = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hne := (Finset.mem_filter.mp hw).2
      simp only [tensorInputState, ite_eq_right hne, mul_zero]
    rw [hzero, add_zero]
    have hsum_u : ∑ w ∈ Finset.univ.filter (fun w : Fin (N + N) → Bool =>
          w ∘ blockEmb 0 (by omega) = x_rep),
        (if v ∘ blockEmb (m := N) 0 (by omega) = w ∘ blockEmb (m := N) 0 (by omega) then
          ∏ r : Fin N,
            ((if v ⟨N + r.val, by omega⟩ && w ⟨N + r.val, by omega⟩ then (-1 : ℂ) else 1) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        else 0) * (tensorInputState x_rep (steaneLogicalProd m k b)).ofLp w =
        ∑ u : BitString N,
          (∏ r : Fin N,
            ((if v_data r && u r then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) *
            (∏ i : Fin m, (steaneKet k b).ofLp (blockSlice u i)) := by
      refine Finset.sum_nbij' (fun w => w ∘ blockEmb N le_rfl) (splitJoinBits x_rep)
        (fun _ _ => Finset.mem_univ _)
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, splitJoinBits_in x_rep u⟩)
        (fun w hw => by rw [← (Finset.mem_filter.mp hw).2, splitJoinBits_eta])
        (fun u _ => splitJoinBits_data x_rep u)
        (fun w hw => by
          have hwx := (Finset.mem_filter.mp hw).2
          have hw_data : ∀ r : Fin N, w ⟨N + r.val, by omega⟩ = (w ∘ blockEmb N le_rfl) r :=
            fun r => by
              have hidx : (⟨N + r.val, by omega⟩ : Fin (N + N)) = blockEmb N le_rfl r :=
                Fin.ext (by simp only [blockEmb_apply_val]; omega)
              rw [hidx]
              rfl
          simp only [hvx, hwx, ↓reduceIte, hv_data, hw_data, tensorInputState, steaneLogicalProd]
          rfl)
    rw [hsum_u]
    rw [Fintype.sum_equiv (blockSplitEquiv m (7 ^ k)) _
      (fun g => ∏ i : Fin m,
        ((∏ j : Fin (7 ^ k), (if blockSlice v_data i j && g i j then (-1 : ℂ) else 1)) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) * (steaneKet k b).ofLp (g i)))
      (fun u => by
        rw [← Fintype.prod_equiv (blockIdxEquiv m (7 ^ k))
          (fun p => ((if v_data (blockIdxEquiv m (7 ^ k) p) &&
              u (blockIdxEquiv m (7 ^ k) p) then (-1 : ℂ) else 1) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)))
          (fun r => ((if v_data r && u r then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)))
          (fun _ => rfl), Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rfl)]
    rw [← Fintype.prod_sum (fun (i : Fin m) (u' : BitString (7 ^ k)) =>
      (∏ j : Fin (7 ^ k), (if blockSlice v_data i j && u' j then (-1 : ℂ) else 1)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) * (steaneKet k b).ofLp u')]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hrestrict :
        (∑ u' : BitString (7 ^ k),
          (∏ j : Fin (7 ^ k), (if blockSlice v_data i j && u' j then (-1 : ℂ) else 1)) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) * (steaneKet k b).ofLp u') =
        ∑ u' ∈ steaneCode k b,
          (∏ j : Fin (7 ^ k), (if blockSlice v_data i j && u' j then (-1 : ℂ) else 1)) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) *
            (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (steaneCode k b))]
      · refine Finset.sum_congr rfl fun u' hu' => ?_
        simp only [steaneKet, ite_eq_left hu']
      · intro u' _ hnot
        simp only [steaneKet, ite_eq_right hnot, mul_zero]
    rw [hrestrict, steane_hadamard_sum]
  · rw [ite_eq_right hvx]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hwx : w ∘ blockEmb (m := N) 0 (by omega) = x_rep
    · have hne : v ∘ blockEmb (m := N) 0 (by omega) ≠ w ∘ blockEmb (m := N) 0 (by omega) := by
        rwa [hwx]
      rw [ite_eq_right hne, zero_mul]
    · simp only [tensorInputState, ite_eq_right hwx, mul_zero]

private theorem I_pow_even_weight {m : ℕ} (x : BitString m) (hx : Cslib.parity m x = false) :
    Complex.I ^ (BitString.weight x) =
      if decide ((BitString.weight x / 2) % 2 = 1) then (-1 : ℂ) else 1 := by
  have heven : BitString.weight x % 2 = 0 := by
    have hpar : decide (BitString.weight x % 2 = 1) = false := hx
    rw [decide_eq_false_iff_not] at hpar
    omega
  have hmul : BitString.weight x = 2 * (BitString.weight x / 2) := by omega
  conv_lhs => rw [hmul, pow_mul, Complex.I_sq]
  rcases Nat.mod_two_eq_zero_or_one (BitString.weight x / 2) with h | h
  · have hdiv : BitString.weight x / 2 = 2 * (BitString.weight x / 2 / 2) := by omega
    conv_lhs => rw [hdiv, pow_mul, neg_one_sq, one_pow]
    simp only [h, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
  · have hdiv : BitString.weight x / 2 = 2 * (BitString.weight x / 2 / 2) + 1 := by omega
    conv_lhs => rw [hdiv, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    simp only [h, decide_true, ↓reduceIte]

private theorem prod_sign_eq_parity {m : ℕ} (z : BitString m) :
    (∏ i : Fin m, if z i then (-1 : ℂ) else 1) =
      if Cslib.parity m z then (-1 : ℂ) else 1 := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  change (-1 : ℂ) ^ (BitString.weight z) = if decide (BitString.weight z % 2 = 1) then -1 else 1
  rcases Nat.mod_two_eq_zero_or_one (BitString.weight z) with h | h
  · have hdiv : BitString.weight z = 2 * (BitString.weight z / 2) := by omega
    conv_lhs => rw [hdiv, pow_mul, neg_one_sq, one_pow]
    simp only [h, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
  · have hdiv : BitString.weight z = 2 * (BitString.weight z / 2) + 1 := by omega
    conv_lhs => rw [hdiv, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    simp only [h, decide_true, ↓reduceIte]

/-- **Exact noiseless output support characterization for transversal Steane Parity Halving**:
for every `1 ≤ m`, concatenation level `k`, and even-weight input `x : BitString m`, every
computational-basis outcome `v` with nonzero amplitude in the output state of
`steaneParityHalvingLayeredCircuit m k` decodes blockwise to a codeword tuple `z : BitString m`
whose parity equals `decide ((BitString.weight x / 2) % 2 = 1)`. -/
theorem ideal_steaneParityHalving_support {m : ℕ} (_hm : 1 ≤ m) (k : ℕ) (x : BitString m)
    (hx : Cslib.parity m x = false) (v : Fin (m * 7 ^ k + m * 7 ^ k) → Bool)
    (hv : (Circuit.eval (steaneParityHalvingLayeredCircuit m k).flatten
        (tensorInputState (repeatInput m (7 ^ k) (by positivity) x) (steaneGHzState m k))).ofLp v ≠
      0) :
    ∃ z : BitString m,
      Cslib.parity m z = decide ((BitString.weight x / 2) % 2 = 1) ∧
      ∀ i : Fin m, blockSlice (v ∘ blockEmb (m * 7 ^ k) le_rfl) i ∈ steaneCode k (z i) := by
  set x_rep := repeatInput m (7 ^ k) (by positivity) x
  set v_data := v ∘ blockEmb (m * 7 ^ k) le_rfl
  have hghz : steaneGHzState m k =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (steaneLogicalProd m k false + steaneLogicalProd m k true) := by
    ext u
    simp only [steaneGHzState, steaneLogicalProd, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hamp :
      (Circuit.eval (steaneParityHalvingLayeredCircuit m k).flatten
        (tensorInputState x_rep (steaneGHzState m k))).ofLp v =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((if v ∘ blockEmb 0 (by omega) = x_rep then
            ∏ i : Fin m,
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                ((steaneKet k false).ofLp (blockSlice v_data i) +
                  (steaneKet k true).ofLp (blockSlice v_data i)))
          else 0) +
         Complex.I ^ (BitString.weight x) *
          (if v ∘ blockEmb 0 (by omega) = x_rep then
            ∏ i : Fin m,
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                ((steaneKet k false).ofLp (blockSlice v_data i) +
                  (-1) * (steaneKet k true).ofLp (blockSlice v_data i)))
          else 0)) := by
    rw [hghz, tensorInputState_smul, tensorInputState_add]
    unfold steaneParityHalvingLayeredCircuit
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [Circuit.eval_append, map_smul, map_smul, map_add, map_add,
      eval_steanePhaseLayer_logicalProd m k x false,
      eval_steanePhaseLayer_logicalProd m k x true]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul, map_smul, WithLp.ofLp_smul,
      WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [eval_steaneHadamardLayer_logicalProd_apply m k x_rep false v,
      eval_steaneHadamardLayer_logicalProd_apply m k x_rep true v]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rfl
  rw [hamp] at hv
  have hvx : v ∘ blockEmb 0 (by omega) = x_rep := by
    by_contra hne
    simp only [ite_eq_right hne, mul_zero, add_zero] at hv
    exact hv rfl
  simp only [ite_eq_left hvx] at hv
  have hall : ∀ i : Fin m,
      blockSlice v_data i ∈ steaneCode k false ∨ blockSlice v_data i ∈ steaneCode k true := by
    intro i
    by_contra hnot
    push Not at hnot
    obtain ⟨h0, h1⟩ := hnot
    have hzero0 : (∏ j : Fin m,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((steaneKet k false).ofLp (blockSlice v_data j) +
            (steaneKet k true).ofLp (blockSlice v_data j)))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        simp only [steaneKet, ite_eq_right h0, ite_eq_right h1, add_zero, mul_zero])
    have hzero1 : (∏ j : Fin m,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((steaneKet k false).ofLp (blockSlice v_data j) +
            (-1) * (steaneKet k true).ofLp (blockSlice v_data j)))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        simp only [steaneKet, ite_eq_right h0, ite_eq_right h1, mul_zero, add_zero])
    rw [hzero0, hzero1, mul_zero, add_zero, mul_zero] at hv
    exact hv rfl
  let z : BitString m := fun i => decide (blockSlice v_data i ∈ steaneCode k true)
  have hz_mem : ∀ i : Fin m, blockSlice v_data i ∈ steaneCode k (z i) := fun i => by
    rcases hall i with h0 | h1
    · have hnt : blockSlice v_data i ∉ steaneCode k true :=
        Finset.disjoint_left.mp (steaneCode_disjoint k) h0
      simp only [z, decide_eq_false hnt]
      exact h0
    · simp only [z, decide_eq_true h1]
      exact h1
  refine ⟨z, ?_, hz_mem⟩
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ)
  have hprod0 : (∏ i : Fin m,
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((steaneKet k false).ofLp (blockSlice v_data i) +
          (steaneKet k true).ofLp (blockSlice v_data i)))) = c ^ m := by
    have hterm : ∀ i : Fin m,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((steaneKet k false).ofLp (blockSlice v_data i) +
            (steaneKet k true).ofLp (blockSlice v_data i)) = c := fun i => by
      rcases hall i with h0 | h1
      · have hnt : blockSlice v_data i ∉ steaneCode k true :=
          Finset.disjoint_left.mp (steaneCode_disjoint k) h0
        simp only [steaneKet, ite_eq_left h0, ite_eq_right hnt, add_zero, c]
      · have hnf : blockSlice v_data i ∉ steaneCode k false := fun h0 =>
          Finset.disjoint_left.mp (steaneCode_disjoint k) h0 h1
        simp only [steaneKet, ite_eq_right hnf, ite_eq_left h1, zero_add, c]
    simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod1 : (∏ i : Fin m,
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((steaneKet k false).ofLp (blockSlice v_data i) +
          (-1) * (steaneKet k true).ofLp (blockSlice v_data i)))) =
      (if Cslib.parity m z then (-1 : ℂ) else 1) * c ^ m := by
    have hterm : ∀ i : Fin m,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((steaneKet k false).ofLp (blockSlice v_data i) +
            (-1) * (steaneKet k true).ofLp (blockSlice v_data i)) =
        (if z i then (-1 : ℂ) else 1) * c := fun i => by
      rcases hall i with h0 | h1
      · have hnt : blockSlice v_data i ∉ steaneCode k true :=
          Finset.disjoint_left.mp (steaneCode_disjoint k) h0
        simp only [z, decide_eq_false hnt, Bool.false_eq_true, ↓reduceIte, one_mul,
          steaneKet, ite_eq_left h0, ite_eq_right hnt, mul_zero, add_zero, c]
      · have hnf : blockSlice v_data i ∉ steaneCode k false := fun h0 =>
          Finset.disjoint_left.mp (steaneCode_disjoint k) h0 h1
        simp only [z, decide_eq_true h1, ↓reduceIte, steaneKet, ite_eq_right hnf, ite_eq_left h1,
          zero_add, c]
        ring
    simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, prod_sign_eq_parity]
  rw [hprod0, hprod1, I_pow_even_weight x hx] at hv
  have hfactor : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (c ^ m +
        (if decide ((BitString.weight x / 2) % 2 = 1) then (-1 : ℂ) else 1) *
          ((if Cslib.parity m z then (-1 : ℂ) else 1) * c ^ m)) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c ^ m) *
        (1 + (if decide ((BitString.weight x / 2) % 2 = 1) then (-1 : ℂ) else 1) *
          (if Cslib.parity m z then (-1 : ℂ) else 1)) := by
    ring
  rw [hfactor] at hv
  have hsum_ne : (1 : ℂ) +
      (if decide ((BitString.weight x / 2) % 2 = 1) then (-1 : ℂ) else 1) *
        (if Cslib.parity m z then (-1 : ℂ) else 1) ≠ 0 :=
    fun h => hv (by rw [h, mul_zero])
  cases hpar : Cslib.parity m z <;> cases hwt : decide ((BitString.weight x / 2) % 2 = 1)
  · rfl
  · exfalso; rw [hpar, hwt] at hsum_ne; norm_num at hsum_ne
  · exfalso; rw [hpar, hwt] at hsum_ne; norm_num at hsum_ne
  · rfl

end Cslib.Quantum
