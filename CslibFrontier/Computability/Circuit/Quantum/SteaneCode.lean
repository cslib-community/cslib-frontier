/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.NoisyCircuit
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Tactic.FinsetCard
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
* `Cslib.Quantum.steaneKet`, `Cslib.Quantum.steanePhaseGate`, `Cslib.Quantum.steaneGHzState`,
  `Cslib.Quantum.steaneParityHalvingLayeredCircuit`: logical Steane basis states, level-dependent
  phase gate (`phaseS` for even `k`, `phaseS⁻¹` for odd `k`), `m`-block logical GHZ state, and the
  depth-2 arity-`≤ 2` transversal Parity Halving layered circuit on `m * 7 ^ k + m * 7 ^ k` qubits.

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
  fun j => y (finProdFinEquiv (i, j))

/-- Repeat each bit of `x : BitString m` across `B` consecutive coordinates. -/
@[expose] def repeatInput (m B : ℕ) (x : BitString m) : BitString (m * B) :=
  fun q => x ⟨q.val / B, Nat.div_lt_of_lt_mul (mul_comm m B ▸ q.isLt)⟩

private theorem repeatInput_block_idx {m B : ℕ} (x : BitString m) (i : Fin m) (j : Fin B) :
    repeatInput m B x (finProdFinEquiv (i, j)) = x i := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  unfold repeatInput
  congr 1
  apply Fin.ext
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  rw [add_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt j.isLt, add_zero]

/-- Extract the `r`-th level-`k` sub-block of length `7 ^ k` from a `7 ^ (k + 1)`-bit string. -/
@[expose] def steaneSubSlice (k : ℕ) (y : Fin (7 ^ (k + 1)) → Bool) (r : Fin 7) :
    Fin (7 ^ k) → Bool :=
  fun j => y (finCongr (pow_succ' 7 k).symm (finProdFinEquiv (r, j)))

private def blockSplitEquiv (m B : ℕ) :
    (Fin (m * B) → Bool) ≃ (Fin m → Fin B → Bool) where
  toFun := blockSlice
  invFun f q := f (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
  left_inv y := funext fun q => congrArg y (finProdFinEquiv.apply_symm_apply q)
  right_inv f := funext fun i => funext fun j => by
    change f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = f i j
    rw [Equiv.symm_apply_apply]

private def steaneIdxEquiv (k : ℕ) : Fin 7 × Fin (7 ^ k) ≃ Fin (7 ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' 7 k).symm)

private def steaneSplitEquiv (k : ℕ) :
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
private def hamming7Word (b : Bool) (a : Fin 3 → Bool) : BitString 7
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
def hamming7Code (b : Bool) : Finset (BitString 7) :=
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

private theorem hamming7Word_xor (b₁ b₂ : Bool) (a₁ a₂ : Fin 3 → Bool) :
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
      (if b && sp then (-1 : ℂ) else 1) * (if a 0 && s0 then (-1 : ℂ) else 1) *
        (if a 1 && s1 then (-1 : ℂ) else 1) * (if a 2 && s2 then (-1 : ℂ) else 1) := fun a => by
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
    rw [if_congr hiff rfl rfl, sign_xor, sign_xor, sign_xor]
  simp only [hterm]
  let eqv3 : (Fin 3 → Bool) ≃ Bool × (Bool × Bool) :=
    { toFun := fun a => (a 0, (a 1, a 2))
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun a => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hsum : (∑ a : Fin 3 → Bool,
      (if b && sp then (-1 : ℂ) else 1) * (if a 0 && s0 then (-1 : ℂ) else 1) *
        (if a 1 && s1 then (-1 : ℂ) else 1) * (if a 2 && s2 then (-1 : ℂ) else 1)) =
      (if b && sp then (-1 : ℂ) else 1) *
        ((1 + if s0 then (-1 : ℂ) else 1) * (1 + if s1 then (-1 : ℂ) else 1) *
          (1 + if s2 then (-1 : ℂ) else 1)) := by
    refine (Fintype.sum_equiv eqv3 _ (fun t =>
      (if b && sp then (-1 : ℂ) else 1) * (if t.1 && s0 then (-1 : ℂ) else 1) *
        (if t.2.1 && s1 then (-1 : ℂ) else 1) * (if t.2.2 && s2 then (-1 : ℂ) else 1))
      (fun _ => rfl)).trans ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    ring
  rw [hsum]
  have hf_iff := mem_hamming7Code_iff false v
  have ht_iff := mem_hamming7Code_iff true v
  by_cases hall : s0 = false ∧ s1 = false ∧ s2 = false
  · rcases hall with ⟨h0, h1, h2⟩
    cases hsp : sp
    · have hvf : v ∈ hamming7Code false := hf_iff.mpr ⟨h0, h1, h2, hsp⟩
      rw [ite_eq_left hvf]
      simp only [h0, h1, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      norm_num
    · have hvt : v ∈ hamming7Code true := ht_iff.mpr ⟨h0, h1, h2, hsp⟩
      have hvnf : v ∉ hamming7Code false := fun hf =>
        Finset.disjoint_left.mp hamming7Code_disjoint hf hvt
      rw [ite_eq_right hvnf, ite_eq_left hvt]
      simp only [h0, h1, h2, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      cases b <;> norm_num
  · have hvn (c : Bool) : v ∉ hamming7Code c := fun hc =>
      hall ⟨((mem_hamming7Code_iff c v).mp hc).1, ((mem_hamming7Code_iff c v).mp hc).2.1,
        ((mem_hamming7Code_iff c v).mp hc).2.2.1⟩
    rw [ite_eq_right (hvn false), ite_eq_right (hvn true)]
    cases hs0 : s0 <;> cases hs1 : s1 <;> cases hs2 : s2
    · exact absurd ⟨hs0, hs1, hs2⟩ hall
    all_goals simp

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
    change (Finset.univ.filter fun j : Fin 7 =>
      (hamming7Word false a j ^^ hamming7Word true a' j) = true).card ≥ 3 at hwt3
    finset_card [hsub, hd, hd', hwt3]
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

private theorem steaneCard_pos (k : ℕ) : 0 < steaneCard k := by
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
    exact Bool.false_ne_true (congrFun (h0.symm.trans h1) ⟨0, by norm_num⟩)
  | succ k ih =>
    rw [Finset.disjoint_left]
    intro y h0 h1
    simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    obtain ⟨w₀, hw₀, hsub₀⟩ := h0
    obtain ⟨w₁, hw₁, hsub₁⟩ := h1
    have heq : w₀ = w₁ := steaneCode_word_unique ih hsub₀ hsub₁
    subst heq
    exact Finset.disjoint_left.mp hamming7Code_disjoint hw₀ hw₁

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
  · exact absurd (hw2 ▸ h2) (Finset.disjoint_left.mp (steaneCode_disjoint k) (hw1 ▸ h1))
  · exact absurd (hw1 ▸ h1) (Finset.disjoint_left.mp (steaneCode_disjoint k) (hw2 ▸ h2))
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

/-- A fault indicator `f : Fin (7 ^ k) → Bool` (`true` marks a faulty qubit) is **good** for the
`k`-times concatenated Steane code if at level `0` the single qubit is fault-free, and at level
`k + 1` at most one of the `7` level-`k` sub-blocks fails to be good. -/
@[expose] def IsGoodFaultSet : (k : ℕ) → (Fin (7 ^ k) → Bool) → Prop
  | 0, f => f ⟨0, by norm_num⟩ = false
  | k + 1, f => ∃ r₀ : Fin 7, ∀ r : Fin 7, r ≠ r₀ → IsGoodFaultSet k (steaneSubSlice k f r)

/-- Computable `Decidable` instance for `IsGoodFaultSet`. -/
instance instDecidableIsGoodFaultSet :
    ∀ (k : ℕ) (f : Fin (7 ^ k) → Bool), Decidable (IsGoodFaultSet k f)
  | 0, _ => inferInstanceAs (Decidable (_ = _))
  | k + 1, f =>
      haveI := instDecidableIsGoodFaultSet k
      inferInstanceAs (Decidable (∃ r₀ : Fin 7, ∀ r : Fin 7, r ≠ r₀ →
        IsGoodFaultSet k (steaneSubSlice k f r)))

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
    obtain ⟨r₀, hr₀⟩ := hf
    have hsub_bad : (Finset.univ.filter fun r : Fin 7 =>
          steaneDec k (steaneSubSlice k y r) ≠ w r) ⊆ {r₀} := by
      intro r hr
      rw [Finset.mem_singleton]
      by_contra hne
      exact (Finset.mem_filter.mp hr).2 (ih (hsub r) (hr₀ r hne) (fun j hj => hagree _ hj))
    exact hamming7Dec_of_dist_le_one hw ((Finset.card_le_card hsub_bad).trans (by simp))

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

private noncomputable def steanePhaseVal (k : ℕ) : ℂ :=
  if k % 2 = 0 then Complex.I else -Complex.I

/-- Single-qubit phase gate `S_k` (`Gate.phaseS` for even `k`, `Gate.phaseS⁻¹` for odd `k`). -/
@[expose] noncomputable def steanePhaseGate (k : ℕ) : Gate 1 :=
  if k % 2 = 0 then Gate.phaseS else Gate.phaseS⁻¹

private theorem steanePhaseGate_apply (k : ℕ) (y x : Fin 1 → Bool) :
    (steanePhaseGate k : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then steanePhaseVal k else 1) else 0 := by
  unfold steanePhaseGate steanePhaseVal
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte, Gate.phaseS_apply]
  · simp only [hk, ↓reduceIte]
    change ((Gate.phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ) y x = _
    rw [Matrix.conjTranspose_apply, Gate.phaseS_apply]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [Complex.conj_I]

private theorem neg_I_pow_of_mod_four {n : ℕ} :
    ((-Complex.I) ^ n : ℂ) =
      if n % 4 = 0 then 1
      else if n % 4 = 1 then -Complex.I
      else if n % 4 = 2 then -1
      else Complex.I := by
  have h4 : ((-Complex.I) ^ 4 : ℂ) = 1 := by
    calc ((-Complex.I) ^ 4 : ℂ) = ((-Complex.I) ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [neg_sq, Complex.I_sq]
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
    rw [← Fintype.prod_equiv (steaneIdxEquiv k) _ _ (fun _ => rfl), Fintype.prod_prod_type]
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
      have hconj := congrArg (starRingEnd ℂ) (ih (hsub r))
      rw [map_prod] at hconj
      have hterm (j : Fin (7 ^ k)) :
          (starRingEnd ℂ) (if steaneSubSlice k u r j then
              (if k % 2 = 0 then Complex.I else -Complex.I) else 1) =
            if u (steaneIdxEquiv k (r, j)) then
              (if (k + 1) % 2 = 0 then Complex.I else -Complex.I) else 1 := by
        change (starRingEnd ℂ) (if u (steaneIdxEquiv k (r, j)) then _ else 1) = _
        cases u (steaneIdxEquiv k (r, j))
        · simp
        · simpa only [↓reduceIte] using hconj_val.symm
      rw [Finset.prod_congr rfl fun j _ => (hterm j).symm, hconj]
      cases w r <;> simp
    simp only [hinner, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    change (-Complex.I) ^ BitString.weight w = if b then Complex.I else 1
    rw [neg_I_pow_of_mod_four]
    cases b
    · simp only [weight_hamming7Code_false hw, ↓reduceIte, Bool.false_eq_true]
    · simp only [weight_hamming7Code_true hw, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]

private theorem seven_pow_mod_two (k : ℕ) : 7 ^ k % 2 = 1 := by
  induction k with
  | zero => norm_num
  | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm]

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
        rw [Finset.sum_image (fun g₁ _ g₂ _ h => (steaneSplitEquiv k).symm.injective h),
          Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Fintype.prod_equiv (steaneIdxEquiv k) _ _ (fun _ => rfl), Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun j _ => ?_
        have hg : (steaneSplitEquiv k).symm g (steaneIdxEquiv k (r, j)) = g r j :=
          congrFun (congrFun ((steaneSplitEquiv k).apply_symm_apply g) r) j
        rw [hg]
        rfl
    rw [Finset.sum_congr rfl hpiece]
    simp only [ih]
    by_cases hall : ∀ r : Fin 7,
        steaneSubSlice k v r ∈ steaneCode k false ∨ steaneSubSlice k v r ∈ steaneCode k true
    · let t : BitString 7 := fun r => decide (steaneSubSlice k v r ∈ steaneCode k true)
      have ht_mem : ∀ r : Fin 7, steaneSubSlice k v r ∈ steaneCode k (t r) := fun r => by
        rcases hall r with h0 | h1
        · simp only [t, decide_eq_false (Finset.disjoint_left.mp (steaneCode_disjoint k) h0)]
          exact h0
        · simp only [t, decide_eq_true h1]
          exact h1
      have hfactor (w : BitString 7) :
          (∏ r : Fin 7, ((2 : ℂ) ^ ((7 ^ k - 1) / 2)) *
            (if steaneSubSlice k v r ∈ steaneCode k false then 1
             else if steaneSubSlice k v r ∈ steaneCode k true then (if w r then -1 else 1)
             else 0)) =
          ((2 : ℂ) ^ ((7 ^ k - 1) / 2)) ^ 7 *
            (if (∑ r : Fin 7, if t r && w r then (1 : ℕ) else 0) % 2 = 1 then (-1 : ℂ) else 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          sign_mod_two_sum_eq_prod]
        congr 1
        refine Finset.prod_congr rfl fun r _ => ?_
        rcases hall r with h0 | h1
        · simp only [t, h0, decide_eq_false (Finset.disjoint_left.mp (steaneCode_disjoint k) h0),
            Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · have hnf : steaneSubSlice k v r ∉ steaneCode k false := fun h0 =>
            Finset.disjoint_left.mp (steaneCode_disjoint k) h0 h1
          simp only [t, h1, hnf, decide_eq_true h1, Bool.true_and, ↓reduceIte]
      rw [Finset.sum_congr rfl fun w _ => hfactor w, ← Finset.mul_sum, hamming7_hadamard_sum b t]
      have hmem_iff (c : Bool) : t ∈ hamming7Code c ↔ v ∈ steaneCode (k + 1) c := by
        simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ht => ⟨t, ht, ht_mem⟩, fun ⟨w, hw, hsub⟩ => ?_⟩
        rwa [← steaneCode_word_unique (steaneCode_disjoint k) hsub ht_mem]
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
      · rw [← h8]
        ring
      · rw [mul_one, h8]
      · simp only [mul_zero]
    · push Not at hall
      obtain ⟨r₀, hr₀0, hr₀1⟩ := hall
      have hvn (c : Bool) : v ∉ steaneCode (k + 1) c := by
        simp only [steaneCode, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro w _ hsub
        cases hwr : w r₀
        · exact hr₀0 (hwr ▸ hsub r₀)
        · exact hr₀1 (hwr ▸ hsub r₀)
      rw [ite_eq_right (hvn false), ite_eq_right (hvn true), mul_zero]
      refine Finset.sum_eq_zero fun w _ => Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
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
    exact Finset.sum_congr rfl fun _ _ => by ring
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
    conv_lhs => arg 2; rw [hsplit, pow_add, pow_mul, hsq, pow_one]
    rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), one_mul]
  calc _ = ((2 : ℂ) ^ ((7 ^ k - 1) / 2) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k)) *
          (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ) *
          (if v ∈ steaneCode k false then 1
           else if v ∈ steaneCode k true then (if b then -1 else 1)
           else 0) := by ring
    _ = _ := by
        rw [hpow2]
        dsimp only [steaneKet]
        by_cases hv0 : v ∈ steaneCode k false
        · simp only [hv0, Finset.disjoint_left.mp (steaneCode_disjoint k) hv0, ↓reduceIte,
            mul_one, mul_zero, add_zero]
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
  have hdisj_prod : ∀ u : BitString (m * 7 ^ k),
      (∏ i : Fin m, (steaneKet k false).ofLp (blockSlice u i)) = 0 ∨
      (∏ i : Fin m, (steaneKet k true).ofLp (blockSlice u i)) = 0 := fun u => by
    by_cases h0 : blockSlice u ⟨0, hm⟩ ∈ steaneCode k false
    · right
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) ?_
      simp only [steaneKet, ite_eq_right (Finset.disjoint_left.mp (steaneCode_disjoint k) h0)]
    · left
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) ?_
      simp only [steaneKet, ite_eq_right h0]
  have hnorm_branch : ∀ b : Bool,
      ∑ u : BitString (m * 7 ^ k),
        ‖∏ i : Fin m, (steaneKet k b).ofLp (blockSlice u i)‖ ^ 2 = 1 := fun b => by
    rw [Fintype.sum_equiv (blockSplitEquiv m (7 ^ k)) _
      (fun g => ∏ i : Fin m, ‖(steaneKet k b).ofLp (g i)‖ ^ 2)
      (fun u => by rw [norm_prod, Finset.prod_pow]; rfl),
      ← Fintype.prod_sum (fun (_ : Fin m) (w : BitString (7 ^ k)) => ‖(steaneKet k b).ofLp w‖ ^ 2)]
    have h1 : ∑ w : BitString (7 ^ k), ‖(steaneKet k b).ofLp w‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_steaneKet, one_pow]
    simp only [h1, Finset.prod_const_one]
  have hsq : ‖steaneGHzState m k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (u : BitString (m * 7 ^ k)) :
        ‖(steaneGHzState m k).ofLp u‖ ^ 2 =
          (2 : ℝ)⁻¹ *
            (‖∏ i : Fin m, (steaneKet k false).ofLp (blockSlice u i)‖ ^ 2 +
             ‖∏ i : Fin m, (steaneKet k true).ofLp (blockSlice u i)‖ ^ 2) := by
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

/-- The depth-2 arity-`≤ 2` transversal Parity Halving layered circuit on `m * 7 ^ k + m * 7 ^ k`
qubits: layer 1 applies controlled `steanePhaseGate k` across each `(inWire r, dataWire r)` pair,
and layer 2 applies `Gate.hadamard` on each data wire. -/
@[expose] noncomputable def steaneParityHalvingLayeredCircuit (m k : ℕ) :
    List (List (PlacedGate (m * 7 ^ k + m * 7 ^ k))) :=
  pairDisjointLayeredCircuit (M := m * 7 ^ k)
    (fun _ => Gate.controlled (steanePhaseGate k)) (fun _ => Gate.hadamard)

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

private noncomputable def steaneLogicalProd (m k : ℕ) (b : Bool) : Qubits (m * 7 ^ k) :=
  WithLp.toLp 2 fun u => ∏ i : Fin m, (steaneKet k b).ofLp (blockSlice u i)

private noncomputable def steanePhaseLayer (m k : ℕ) :
    List (PlacedGate (m * 7 ^ k + m * 7 ^ k)) :=
  pairDisjointLayer1 (M := m * 7 ^ k) fun _ => Gate.controlled (steanePhaseGate k)

private noncomputable def allHadamard (N : ℕ) : Circuit N :=
  (List.finRange N).map fun r => PlacedGate.mk 1 Gate.hadamard (wire1 r)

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
    List.pairwise_map.mpr ((List.nodup_finRange N).imp fun hne i j => pairEmb_disjoint hne i j)
  have hcover (q : Fin (N + N)) : ∃ e ∈ embs, ∃ i, e i = q := by
    obtain ⟨r, i, hri⟩ := pairEmb_surj N q
    exact ⟨pairEmb N r, List.mem_map.mpr ⟨r, List.mem_finRange _, rfl⟩, i, hri⟩
  rw [hcirc, Circuit.matrix_flatMap_mapWires [g0] embs hpair, ite_eq_left (fun q hq => by
    obtain ⟨e, he, i, hi⟩ := hcover q
    exact absurd hi (hq e he i))]
  have hsingle (r : Fin N) :
      (Circuit.matrix [g0] : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (y ∘ pairEmb N r) (u ∘ pairEmb N r) =
      if y ∘ pairEmb N r = u ∘ pairEmb N r then
        if u ⟨r.val, by omega⟩ && u ⟨N + r.val, by omega⟩ then steanePhaseVal k else 1
      else 0 := by
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply, g0,
      Function.Embedding.refl_apply, exists_eq, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, ↓reduceIte, Function.Embedding.coe_refl, Function.comp_id,
      Gate.controlled_apply, steanePhaseGate_apply, Function.comp_apply, pairEmb_zero,
      pairEmb_one]
    have heq_iff : (y ∘ pairEmb N r = u ∘ pairEmb N r) ↔
        (y ⟨r.val, by omega⟩ = u ⟨r.val, by omega⟩ ∧
         y ⟨N + r.val, by omega⟩ = u ⟨N + r.val, by omega⟩) :=
      ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩,
       fun ⟨h0, h1⟩ => funext fun q => by fin_cases q <;> assumption⟩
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
    obtain ⟨r, i, hri⟩ := pairEmb_surj N q
    refine List.prod_eq_zero (List.mem_map.mpr ⟨pairEmb N r,
      List.mem_map.mpr ⟨r, List.mem_finRange _, rfl⟩, ?_⟩)
    rw [hsingle r, ite_eq_right fun heq => hq (hri ▸ congrFun heq i)]

private theorem eval_steanePhaseLayer_logicalProd (m k : ℕ) (x : BitString m) (b : Bool) :
    Circuit.eval (steanePhaseLayer m k)
        (tensorInputState (repeatInput m (7 ^ k) x) (steaneLogicalProd m k b)) =
      (if b then Complex.I ^ (BitString.weight x) else 1) •
        tensorInputState (repeatInput m (7 ^ k) x) (steaneLogicalProd m k b) := by
  let N := m * 7 ^ k
  set x_rep := repeatInput m (7 ^ k) x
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
    · have hy_in (r : Fin N) : y ⟨r.val, by omega⟩ = x_rep r := by
        have hidx : (⟨r.val, by omega⟩ : Fin (N + N)) = blockEmb (m := N) 0 (by omega) r :=
          Fin.ext (by simp only [blockEmb_apply_val, add_zero])
        rw [hidx]
        exact congrFun hyx r
      have hy_data (r : Fin N) : y ⟨N + r.val, by omega⟩ = u r := by
        have hidx : (⟨N + r.val, by omega⟩ : Fin (N + N)) = blockEmb N le_rfl r :=
          Fin.ext (by simp only [blockEmb_apply_val]; omega)
        rw [hidx]
        rfl
      rw [Finset.prod_congr rfl (fun r _ => by rw [hy_in r, hy_data r]),
        ← Fintype.prod_equiv (finProdFinEquiv (m := m) (n := 7 ^ k)) _ _ (fun _ => rfl),
        Fintype.prod_prod_type]
      have hblock (i : Fin m) :
          (∏ j : Fin (7 ^ k),
            if x_rep (finProdFinEquiv (i, j)) && u (finProdFinEquiv (i, j)) then
              steanePhaseVal k else 1) =
          if x i then (if b then Complex.I else 1) else 1 := by
        simp only [x_rep, repeatInput_block_idx x i]
        cases x i
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one]
        · simp only [Bool.true_and, ↓reduceIte, steanePhaseVal]
          exact steane_phase_prod (hcode i)
      cases b
      · simp only [hblock, Bool.false_eq_true, ↓reduceIte, ite_self, Finset.prod_const_one, one_mul]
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

private theorem matrix_allHadamard (N : ℕ) (v u : Fin N → Bool) :
    (Circuit.matrix (allHadamard N) : Matrix _ _ ℂ) v u =
      ∏ r : Fin N, ((if v r && u r then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
  let embs : List (Fin 1 ↪ Fin N) := (List.finRange N).map wire1
  let g0 : PlacedGate 1 := PlacedGate.mk 1 Gate.hadamard (Function.Embedding.refl _)
  have hcirc : allHadamard N = embs.flatMap (Circuit.mapWires · [g0]) := by
    simp only [allHadamard, embs, g0, List.flatMap_map, Circuit.mapWires_cons,
      Circuit.mapWires_nil, PlacedGate.mapWires, Function.Embedding.refl_trans]
    exact List.map_eq_flatMap
  have hpair : embs.Pairwise fun e e' => ∀ i j, e i ≠ e' j :=
    List.pairwise_map.mpr ((List.nodup_finRange N).imp fun hne _ _ h => hne h)
  rw [hcirc, Circuit.matrix_flatMap_mapWires [g0] embs hpair,
    ite_eq_left (fun q hq => absurd rfl (hq (wire1 q)
      (List.mem_map.mpr ⟨q, List.mem_finRange _, rfl⟩) 0))]
  dsimp only [embs]
  rw [List.map_map, ← Fin.prod_ofFn]
  congr 1
  rw [List.ofFn_eq_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    PlacedGate.matrix_apply, g0, Function.Embedding.refl_apply, exists_eq, not_true_eq_false,
    IsEmpty.forall_iff, implies_true, ↓reduceIte, Function.Embedding.coe_refl, Function.comp_id,
    Gate.hadamard_apply, wire1_apply]
  rfl

private theorem eval_allHadamard_steaneLogicalProd (m k : ℕ) (b : Bool)
    (v : BitString (m * 7 ^ k)) :
    (Circuit.eval (allHadamard (m * 7 ^ k)) (steaneLogicalProd m k b)).ofLp v =
      ∏ i : Fin m,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((steaneKet k false).ofLp (blockSlice v i) +
            (if b then -1 else 1) * (steaneKet k true).ofLp (blockSlice v i))) := by
  rw [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [matrix_allHadamard, steaneLogicalProd]
  rw [Fintype.sum_equiv (blockSplitEquiv m (7 ^ k)) _
    (fun g => ∏ i : Fin m,
      ((∏ j : Fin (7 ^ k), (if blockSlice v i j && g i j then (-1 : ℂ) else 1)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) * (steaneKet k b).ofLp (g i)))
    (fun u => by
      rw [← Fintype.prod_equiv (finProdFinEquiv (m := m) (n := 7 ^ k)) _ _ (fun _ => rfl),
        Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl),
    ← Fintype.prod_sum (fun (i : Fin m) (u' : BitString (7 ^ k)) =>
      (∏ j : Fin (7 ^ k), (if blockSlice v i j && u' j then (-1 : ℂ) else 1)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (7 ^ k) * (steaneKet k b).ofLp u')]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (steaneCode k b))
    (fun u' _ hnot => by simp only [steaneKet, ite_eq_right hnot, mul_zero])]
  exact (Finset.sum_congr rfl fun u' hu' => by
    simp only [steaneKet, ite_eq_left hu']).trans (steane_hadamard_sum k b _)

private theorem pairDisjointLayer2_hadamard_eq_mapWires (N : ℕ) :
    pairDisjointLayer2 (M := N) (fun _ => Gate.hadamard) =
      Circuit.mapWires (blockEmb N le_rfl) (allHadamard N) := by
  simp only [pairDisjointLayer2, allHadamard, Circuit.mapWires, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, PlacedGate.mapWires]
  congr 1
  ext q
  simp only [pairDataWireEmb, Function.Embedding.trans_apply, wire1_apply, blockEmb_apply_val]
  omega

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
for every `m`, concatenation level `k`, and even-weight input `x : BitString m`, every
computational-basis outcome `v` with nonzero amplitude in the output state of
`steaneParityHalvingLayeredCircuit m k` decodes blockwise to a codeword tuple `z : BitString m`
whose parity equals `decide ((BitString.weight x / 2) % 2 = 1)`. -/
theorem ideal_steaneParityHalving_support {m : ℕ} (k : ℕ) (x : BitString m)
    (hx : Cslib.parity m x = false) (v : Fin (m * 7 ^ k + m * 7 ^ k) → Bool)
    (hv : (Circuit.eval (steaneParityHalvingLayeredCircuit m k).flatten
        (tensorInputState (repeatInput m (7 ^ k) x) (steaneGHzState m k))).ofLp v ≠
      0) :
    ∃ z : BitString m,
      Cslib.parity m z = decide ((BitString.weight x / 2) % 2 = 1) ∧
      ∀ i : Fin m, blockSlice (v ∘ blockEmb (m * 7 ^ k) le_rfl) i ∈ steaneCode k (z i) := by
  set x_rep := repeatInput m (7 ^ k) x
  set v_data := v ∘ blockEmb (m * 7 ^ k) le_rfl
  let branch (b : Bool) : ℂ :=
    ∏ i : Fin m,
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((steaneKet k false).ofLp (blockSlice v_data i) +
          (if b then -1 else 1) * (steaneKet k true).ofLp (blockSlice v_data i)))
  have hghz : steaneGHzState m k =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (steaneLogicalProd m k false + steaneLogicalProd m k true) := by
    ext u
    simp only [steaneGHzState, steaneLogicalProd, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hhad (b : Bool) :
      Circuit.eval (pairDisjointLayer2 (M := m * 7 ^ k) (fun _ => Gate.hadamard))
          (tensorInputState (repeatInput m (7 ^ k) x) (steaneLogicalProd m k b)) =
        tensorInputState (repeatInput m (7 ^ k) x)
          (Circuit.eval (allHadamard (m * 7 ^ k)) (steaneLogicalProd m k b)) := by
    rw [pairDisjointLayer2_hadamard_eq_mapWires, tensorInputState_eq_embedState,
      Circuit.eval_mapWires_embedState, ← tensorInputState_eq_embedState]
  have hamp :
      (Circuit.eval (steaneParityHalvingLayeredCircuit m k).flatten
        (tensorInputState x_rep (steaneGHzState m k))).ofLp v =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (if v ∘ blockEmb 0 (by omega) = x_rep then
          branch false + Complex.I ^ (BitString.weight x) * branch true
        else 0) := by
    rw [hghz, tensorInputState_smul, tensorInputState_add]
    unfold steaneParityHalvingLayeredCircuit pairDisjointLayeredCircuit
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [Circuit.eval_append, map_smul, map_smul, map_add, map_add]
    change ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (Circuit.eval (pairDisjointLayer2 (M := m * 7 ^ k) fun _ => Gate.hadamard)
        (Circuit.eval (steanePhaseLayer m k)
          (tensorInputState (repeatInput m (7 ^ k) x) (steaneLogicalProd m k false))) +
       Circuit.eval (pairDisjointLayer2 (M := m * 7 ^ k) fun _ => Gate.hadamard)
        (Circuit.eval (steanePhaseLayer m k)
          (tensorInputState (repeatInput m (7 ^ k) x) (steaneLogicalProd m k true))))).ofLp v = _
    rw [eval_steanePhaseLayer_logicalProd m k x false, eval_steanePhaseLayer_logicalProd m k x true]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul, map_smul, hhad, WithLp.ofLp_smul,
      WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    congr 1
    dsimp only [tensorInputState]
    by_cases hvx : v ∘ blockEmb 0 (by omega) = x_rep
    · simp only [hvx, x_rep, ↓reduceIte, eval_allHadamard_steaneLogicalProd, branch, v_data]
    · simp only [hvx, x_rep, ↓reduceIte, mul_zero, add_zero]
  rw [hamp] at hv
  have hvx : v ∘ blockEmb 0 (by omega) = x_rep := by
    by_contra hne
    rw [ite_eq_right hne, mul_zero] at hv
    exact hv rfl
  rw [ite_eq_left hvx] at hv
  have hall : ∀ i : Fin m,
      blockSlice v_data i ∈ steaneCode k false ∨ blockSlice v_data i ∈ steaneCode k true := by
    intro i
    by_contra hnot
    push Not at hnot
    obtain ⟨h0, h1⟩ := hnot
    have hzero (b : Bool) : branch b = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        simp only [steaneKet, ite_eq_right h0, ite_eq_right h1, mul_zero, add_zero])
    rw [hzero false, hzero true, mul_zero, add_zero, mul_zero] at hv
    exact hv rfl
  let z : BitString m := fun i => decide (blockSlice v_data i ∈ steaneCode k true)
  have hz_mem (i : Fin m) : blockSlice v_data i ∈ steaneCode k (z i) := by
    rcases hall i with h0 | h1
    · simp only [z, decide_eq_false (Finset.disjoint_left.mp (steaneCode_disjoint k) h0)]
      exact h0
    · simp only [z, decide_eq_true h1]
      exact h1
  refine ⟨z, ?_, hz_mem⟩
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (steaneCard k : ℝ))⁻¹ : ℝ) : ℂ)
  have hprod (b : Bool) :
      branch b = (if b && Cslib.parity m z then (-1 : ℂ) else 1) * c ^ m := by
    have hterm (i : Fin m) :
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((steaneKet k false).ofLp (blockSlice v_data i) +
            (if b then -1 else 1) * (steaneKet k true).ofLp (blockSlice v_data i)) =
        (if b && z i then (-1 : ℂ) else 1) * c := by
      rcases hall i with h0 | h1
      · have hnt := Finset.disjoint_left.mp (steaneCode_disjoint k) h0
        simp only [z, decide_eq_false hnt, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          one_mul, steaneKet, ite_eq_left h0, ite_eq_right hnt, mul_zero, add_zero, c]
      · have hnf : blockSlice v_data i ∉ steaneCode k false := fun h0 =>
          Finset.disjoint_left.mp (steaneCode_disjoint k) h0 h1
        simp only [z, decide_eq_true h1, Bool.and_true, steaneKet, ite_eq_right hnf,
          ite_eq_left h1, zero_add, c]
        cases b <;> ring
    dsimp only [branch]
    simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    cases b
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one]
    · simp only [Bool.true_and, prod_sign_eq_parity]
  rw [hprod false, hprod true, I_pow_even_weight x hx] at hv
  simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, one_mul] at hv
  have hsum_ne : (1 : ℂ) +
      (if decide ((BitString.weight x / 2) % 2 = 1) then (-1 : ℂ) else 1) *
        (if Cslib.parity m z then (-1 : ℂ) else 1) ≠ 0 :=
    fun h => hv (by linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * c ^ m * h)
  cases hpar : Cslib.parity m z <;> cases hwt : decide ((BitString.weight x / 2) % 2 = 1)
  · rfl
  · rw [hpar, hwt] at hsum_ne
    norm_num at hsum_ne
  · rw [hpar, hwt] at hsum_ne
    norm_num at hsum_ne
  · rfl

end Cslib.Quantum
