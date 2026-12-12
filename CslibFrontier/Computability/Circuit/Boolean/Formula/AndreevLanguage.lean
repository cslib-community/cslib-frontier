/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Languages.Slice
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
import CslibFrontier.Computability.Circuit.Boolean.Formula.TalAndreev
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Step
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform All-Length Andreev Language in `L` with Everywhere `Ω(N³ / log⁴ N)` Bounds

This module upgrades the sparse power-of-two Andreev lower bound of `Formula.TalAndreev`
([Andreev1987], [Tal2014], [Jukna2012]) to a uniform all-length language in deterministic
logarithmic space `L`:

* `Cslib.Circuits.Boolean.andreevWordEval` evaluates `Boolean.andreev b m` at every input length
  `N ≥ 8` with `b = ⌊log₂(N / 2)⌋` and `m = ⌊(N - 2 ^ b) / b⌋` (ignoring the `< b` trailing
  padding bits).
* A 22-instruction `Turing.CounterProgram` with 9 registers bounded by `N + 1` places
  `Cslib.Circuits.Boolean.andreevLanguage` in `L encBits` (`andreevLanguage_mem_L`).
* Zero-padding excess block coordinates onto `andreev b (2 ^ b / b)` eliminates power-of-two slice
  sparsity and yields an unconditional **everywhere** (`∀ N ≥ N₀`) `Ω(N³ / log⁴ N)` De Morgan
  formula leaf-size lower bound and (via the elementary binary-tree inequality
  `formulaSize_le_two_pow_formulaDepth`) a `3 log₂ N - 4 log₂(log N) - O(1)` depth lower bound
  (`andreevLanguage_everywhere_subcubic_formula_hard`).

## Main definitions

* `Cslib.Circuits.Boolean.andreevWordEval`, `Cslib.Circuits.Boolean.andreevLanguage`: uniform
  all-length padded Andreev evaluator and language over `Bool`.

## Main results

* `Cslib.Circuits.Boolean.andreevLanguage_mem_L`: `andreevLanguage ∈ L encBits`.
* `Cslib.Circuits.Boolean.andreevLanguage_everywhere_subcubic_formula_hard`: unconditional
  everywhere (`∀ N ≥ N₀`) `Ω(N³ / log⁴ N)` leaf-size and `3 log₂ N - 4 log₂(log N) - O(1)` depth
  lower bound for `andreevLanguage`.

## References

* [A. E. Andreev, *On a Method for Obtaining More Than Quadratic Effective Lower Bounds for the
  Complexity of π-Schemes*][Andreev1987]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 6][Jukna2012]
* [A. Tal, *Shrinkage of de Morgan formulae by spectral techniques*][Tal2014]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Complexity _root_.Turing _root_.Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Formula

/-- All-length padded Andreev slice evaluator at input length `N`: for `N ≥ 8`, sets
`b := Nat.log 2 (N / 2)` (`2 ^ b ≤ N / 2`) and `m := (N - 2 ^ b) / b` (`2 ^ b + b * m ≤ N`),
evaluating `Boolean.andreev b m` on the prefix of length `2 ^ b + b * m` and ignoring the `< b`
trailing padding bits. Inputs of length `< 8` evaluate to `false`. -/
@[expose] def andreevWordEval (w : List Bool) : Bool :=
  if w.length < 8 then false
  else
    let b := Nat.log 2 (w.length / 2)
    let m := (w.length - 2 ^ b) / b
    andreev b m (fun i => w.getD i.val false)

/-- **Uniform all-length Andreev language** over `Bool`. -/
@[expose] def andreevLanguage : Language Bool :=
  {w | andreevWordEval w = true}

/-- Membership characterization for `andreevLanguage`. -/
@[simp] theorem mem_andreevLanguage_iff (w : List Bool) :
    w ∈ andreevLanguage ↔ andreevWordEval w = true :=
  Iff.rfl

section AndreevLogSpace

open CounterProgram CounterProgram.Instr CounterProgram.Expr

/-- 22-instruction counter program evaluating `andreevWordEval` on an input bitstring `w` with all
9 registers bounded by `w.length + 1`:
- `r0 = N` (length of `w`)
- `r1 = b = Nat.log 2 (N / 2)`
- `r2 = p = 2 ^ b`
- `r3 = m = (N - p) / b`
- `r4 = j` (outer block index `0 .. b`)
- `r5 = bitPow = 2 ^ j`
- `r6 = idx` (accumulated `b`-bit truth-table index)
- `r7 = t` (inner block offset `0 .. m`)
- `r8 = par` (current block parity in `{0, 1}`). -/
private def andreevCounterProgram : CounterProgram where
  code :=
    [ read (reg 0) 1 1 2,
      assign 0 (add (reg 0) (const 1)) 0,
      lt (reg 0) (const 8) 21 3,
      assign 2 (const 1) 4,
      lt (div (reg 0) (const 2)) (mul (const 2) (reg 2)) 7 5,
      assign 2 (mul (const 2) (reg 2)) 6,
      assign 1 (add (reg 1) (const 1)) 4,
      assign 3 (div (sub (reg 0) (reg 2)) (reg 1)) 8,
      assign 5 (const 1) 9,
      lt (reg 4) (reg 1) 10 19,
      assign 7 (const 0) 11,
      assign 8 (const 0) 12,
      lt (reg 7) (reg 3) 13 16,
      read (add (reg 2) (add (mul (reg 4) (reg 3)) (reg 7))) 14 15 15,
      assign 8 (sub (const 1) (reg 8)) 15,
      assign 7 (add (reg 7) (const 1)) 12,
      assign 6 (add (reg 6) (mul (reg 8) (reg 5))) 17,
      assign 5 (mul (const 2) (reg 5)) 18,
      assign 4 (add (reg 4) (const 1)) 9,
      read (reg 6) 20 21 21,
      halt [true],
      halt [false] ]
  registers := 9

/-- Partial parity of the first `t` positions of block `j` in `w`. -/
private def blockParPrefix (p m : ℕ) (w : List Bool) (j : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => blockParPrefix p m w j t ^^ w.getD (p + (j * m + t)) false

private theorem filter_lt_succ {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter fun t : Fin n => t.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun t : Fin n => t.val < k) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem blockParPrefix_eq_parity {b m : ℕ} (w : List Bool) (j : Fin b) :
    blockParPrefix (2 ^ b) m w j.val m =
      parity m (fun t : Fin m => w.getD (andreevBlockVar b m j t).val false) := by
  suffices h : ∀ k (hk : k ≤ m), blockParPrefix (2 ^ b) m w j.val k =
      parityOn (Finset.univ.filter fun t : Fin m => t.val < k)
        (fun t : Fin m => w.getD (andreevBlockVar b m j t).val false) by
    simpa [parity] using h m le_rfl
  intro k hk
  induction k with
  | zero => simp [blockParPrefix, parityOn_empty]
  | succ k ih =>
    have hval : (andreevBlockVar b m j ⟨k, hk⟩).val = 2 ^ b + (j.val * m + k) := by
      change 2 ^ b + (k + m * j.val) = _; ring
    rw [blockParPrefix, ih (by omega), filter_lt_succ hk, parityOn_insert (by simp), hval,
      Bool.xor_comm]

/-- Partial truth-table index accumulated over the first `j` blocks. -/
private def idxPrefix (b m : ℕ) (w : List Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => idxPrefix b m w j + (blockParPrefix (2 ^ b) m w j m).toNat * 2 ^ j

private theorem idxPrefix_lt_two_pow (b m : ℕ) (w : List Bool) :
    ∀ j : ℕ, idxPrefix b m w j < 2 ^ j
  | 0 => by simp [idxPrefix]
  | j + 1 => by
    have ih := idxPrefix_lt_two_pow b m w j
    have hbit : (blockParPrefix (2 ^ b) m w j m).toNat ≤ 1 := Bool.toNat_le _
    simp only [idxPrefix, pow_succ]
    nlinarith

private theorem idxPrefix_eq_equivFin (b m : ℕ) (w : List Bool) :
    idxPrefix b m w b =
      (BitString.equivFin b
        (fun j : Fin b => parity m fun t : Fin m => w.getD (andreevBlockVar b m j t).val false) :
        ℕ) := by
  rw [BitString.val_equivFin_eq_sum]
  suffices h : ∀ k (hk : k ≤ b), idxPrefix b m w k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin b => j.val < k),
        (parity m fun t : Fin m => w.getD (andreevBlockVar b m j t).val false).toNat *
          2 ^ (j : ℕ) by
    simpa using h b le_rfl
  intro k hk
  induction k with
  | zero => simp [idxPrefix]
  | succ k ih =>
    rw [idxPrefix, ih (by omega), filter_lt_succ hk, Finset.sum_insert (by simp),
      ← blockParPrefix_eq_parity w ⟨k, hk⟩, add_comm]

private theorem andreevCounterProgram_run (w : List Bool) :
    ∃ s, andreevCounterProgram.Reaches w (andreevCounterProgram.Running (w.length + 1))
      andreevCounterProgram.init s ∧
      andreevCounterProgram.instr s.label = .halt (encBool (andreevWordEval w)) ∧
      ∀ r ∈ s.regs, r ≤ w.length + 1 := by
  set N := w.length
  set B := N + 1
  -- Phase 1: scan `w` to compute `r0 = N`.
  have hscan : ∀ k ≤ N,
      andreevCounterProgram.Reaches w (andreevCounterProgram.Running B)
        ⟨0, [k, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨2, [N, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by
    intro k hk
    induction hd : N - k generalizing k with
    | zero =>
      obtain rfl : k = N := by omega
      have hnone : w[N]? = none := List.getElem?_eq_none le_rfl
      cp_step [hnone]
    | succ d ih =>
      have hget? : w[k]? = some w[k] := List.getElem?_eq_getElem (by omega : k < N)
      cases hbit : w[k] <;> (
        cp_step [hget?, hbit]
        cp_step
        exact ih (k + 1) (by omega) (by omega))
  change ∃ s, andreevCounterProgram.Reaches w (andreevCounterProgram.Running B)
    ⟨0, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ s ∧ _
  by_cases hlt8 : N < 8
  · refine ⟨⟨21, [N, 0, 0, 0, 0, 0, 0, 0, 0]⟩, (hscan 0 (Nat.zero_le _)).trans ?_,
      by rw [andreevWordEval, ite_eq_left hlt8]; rfl, by simp [B]⟩
    cp_step [hlt8]
  · set b := Nat.log 2 (N / 2)
    set p := 2 ^ b
    set m := (N - p) / b
    have hb_ge2 : 2 ≤ b :=
      (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega : 2 ^ 2 ≤ N / 2)
    have hp_le : p ≤ N / 2 := Nat.pow_log_le_self 2 (by omega)
    have hlt_2p : N / 2 < 2 * p := by
      have := Nat.lt_pow_succ_log_self one_lt_two (N / 2)
      rw [pow_succ, mul_comm] at this
      exact this
    have hb_le_p : b ≤ p := b.lt_two_pow_self.le
    have hm_le : m ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hbm_le : b * m ≤ N - p := Nat.mul_div_le (N - p) b
    -- Phase 2: doubling loop computes `(r1, r2) = (b, 2 ^ b)`.
    have hlogLoop : ∀ k ≤ b,
        andreevCounterProgram.Reaches w (andreevCounterProgram.Running B)
          ⟨4, [N, k, 2 ^ k, 0, 0, 0, 0, 0, 0]⟩ ⟨7, [N, b, p, 0, 0, 0, 0, 0, 0]⟩ := by
      intro k hk
      induction hd : b - k generalizing k with
      | zero =>
        obtain rfl : k = b := by omega
        cp_step [hlt_2p]
      | succ d ih =>
        have h2k_le : 2 ^ (k + 1) ≤ p := Nat.pow_le_pow_right two_pos (by omega)
        have hmul : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
        have h2k_le_N : 2 ^ k ≤ N := (Nat.pow_le_pow_right two_pos hk).trans (by omega)
        cp_step [show ¬ N / 2 < 2 * 2 ^ k by omega]
        cp_step [hmul]
        cp_step
        exact ih (k + 1) (by omega) (by omega)
    -- Phase 3: inner loop computing `blockParPrefix p m w j m` in `r8`.
    have hinner : ∀ j < b, ∀ t ≤ m,
        andreevCounterProgram.Reaches w (andreevCounterProgram.Running B)
          ⟨12, [N, b, p, m, j, 2 ^ j, idxPrefix b m w j, t, (blockParPrefix p m w j t).toNat]⟩
          ⟨16, [N, b, p, m, j, 2 ^ j, idxPrefix b m w j, m,
            (blockParPrefix p m w j m).toNat]⟩ := by
      intro j hjb t ht
      have h2j_le : 2 ^ j ≤ p := Nat.pow_le_pow_right two_pos hjb.le
      have hidx_le : idxPrefix b m w j ≤ p := (idxPrefix_lt_two_pow b m w j).le.trans h2j_le
      induction hd : m - t generalizing t with
      | zero =>
        obtain rfl : t = m := by omega
        have := Bool.toNat_le (blockParPrefix p m w j m)
        cp_step
      | succ d ih =>
        have hpar_t := Bool.toNat_le (blockParPrefix p m w j t)
        have hpar_t1 := Bool.toNat_le (blockParPrefix p m w j (t + 1))
        have hpos_lt : p + (j * m + t) < N := by
          have := Nat.mul_le_mul_right m hjb
          rw [Nat.succ_mul] at this
          omega
        have hget? := List.getElem?_eq_getElem hpos_lt
        have hgetD : w.getD (p + (j * m + t)) false = w[p + (j * m + t)] := by
          simp [List.getD_eq_getElem?_getD, hget?]
        cp_step
        cp_step [hget?]
        cases hbit : w[p + (j * m + t)] with
        | true =>
          have hflip : 1 - (blockParPrefix p m w j t).toNat =
              (blockParPrefix p m w j (t + 1)).toNat := by
            simp only [blockParPrefix, hgetD, hbit]
            cases blockParPrefix p m w j t <;> rfl
          cp_step [hflip]
          cp_step
          exact ih (t + 1) (by omega) (by omega)
        | false =>
          have hsame : (blockParPrefix p m w j t).toNat =
              (blockParPrefix p m w j (t + 1)).toNat := by
            simp only [blockParPrefix, hgetD, hbit, Bool.xor_false]
          cp_step [hsame]
          exact ih (t + 1) (by omega) (by omega)
    -- Phase 4: outer loop over `j = 0 .. b`.
    have houter : ∀ j ≤ b, ∀ r7 r8, r7 ≤ m → r8 ≤ 1 → ∃ r7' r8', r7' ≤ m ∧ r8' ≤ 1 ∧
        andreevCounterProgram.Reaches w (andreevCounterProgram.Running B)
          ⟨9, [N, b, p, m, j, 2 ^ j, idxPrefix b m w j, r7, r8]⟩
          ⟨19, [N, b, p, m, b, p, idxPrefix b m w b, r7', r8']⟩ := by
      intro j hj
      induction hd : b - j generalizing j with
      | zero =>
        intro r7 r8 hr7 hr8
        obtain rfl : j = b := by omega
        have hidx_le : idxPrefix b m w b ≤ p := (idxPrefix_lt_two_pow b m w b).le
        exact ⟨r7, r8, hr7, hr8, by cp_step⟩
      | succ d ih =>
        intro r7 r8 hr7 hr8
        have h2j_le : 2 ^ j ≤ p := Nat.pow_le_pow_right two_pos (by omega)
        have h2j1_le : 2 ^ (j + 1) ≤ p := Nat.pow_le_pow_right two_pos (by omega)
        have hidx_le : idxPrefix b m w j ≤ p := (idxPrefix_lt_two_pow b m w j).le.trans h2j_le
        have hidx1_le : idxPrefix b m w (j + 1) ≤ p :=
          (idxPrefix_lt_two_pow b m w (j + 1)).le.trans h2j1_le
        have hparj := Bool.toNat_le (blockParPrefix p m w j m)
        obtain ⟨r7', r8', hr7', hr8', hih⟩ :=
          ih (j + 1) (by omega) (by omega) m (blockParPrefix p m w j m).toNat le_rfl hparj
        refine ⟨r7', r8', hr7', hr8', ?_⟩
        cp_step
        cp_step
        cp_step
        refine (hinner j (by omega) 0 (Nat.zero_le _)).trans ?_
        cp_step [show idxPrefix b m w j + (blockParPrefix p m w j m).toNat * 2 ^ j =
          idxPrefix b m w (j + 1) from rfl]
        cp_step [show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ, mul_comm]]
        cp_step
    -- Phase 5: final lookup at `r6 = idxPrefix b m w b` and halt.
    have hidx_lt : idxPrefix b m w b < N := (idxPrefix_lt_two_pow b m w b).trans_le (by omega)
    obtain ⟨r7', r8', hr7', hr8', houter0⟩ :=
      houter 0 (Nat.zero_le _) 0 0 (Nat.zero_le _) (Nat.zero_le _)
    simp only [pow_zero, idxPrefix] at houter0
    refine ⟨⟨if w[idxPrefix b m w b] then 20 else 21,
        [N, b, p, m, b, p, idxPrefix b m w b, r7', r8']⟩, ?_, ?_, by simp [B]; omega⟩
    · refine (hscan 0 (Nat.zero_le _)).trans ?_
      cp_step [hlt8]
      cp_step
      refine (hlogLoop 0 (Nat.zero_le _)).trans ?_
      cp_step
      cp_step
      refine houter0.trans ?_
      have hget? : w[idxPrefix b m w b]? = some w[idxPrefix b m w b] :=
        List.getElem?_eq_getElem hidx_lt
      cases hbit : w[idxPrefix b m w b]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cp_step [hget?, hbit]
      · simp only [↓reduceIte]
        cp_step [hget?, hbit]
    · have heval_eq : andreevWordEval w = w[idxPrefix b m w b] := by
        rw [andreevWordEval, ite_eq_right hlt8]
        dsimp only
        rw [andreev, andreevTableIndex, Fin.val_castAdd, ← idxPrefix_eq_equivFin b m w,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      rw [heval_eq]
      cases w[idxPrefix b m w b] <;> rfl

/-- **`andreevLanguage ∈ L`** (deterministic logarithmic space on canonical `MultiTapeTM`),
witnessed by the 9-register counter program `andreevCounterProgram`. -/
theorem andreevLanguage_mem_L : (andreevLanguage : Set (List Bool)) ∈ L encBits := by
  refine ⟨andreevWordEval, ?_, fun _ => Iff.rfl⟩
  refine andreevCounterProgram.computableInLogSpace_of_reaches 1 fun w => ?_
  simpa only [pow_one, encBits_apply] using andreevCounterProgram_run w

end AndreevLogSpace

/-! ### Everywhere `Ω(N³ / log⁴ N)` formula size and depth lower bounds -/

section EverywhereLowerBounds

/-- Padding a Boolean vector with trailing `false` entries leaves its parity unchanged. -/
private theorem parity_eq_of_pad_false {m₀ m : ℕ} (hm : m₀ ≤ m) (f : BitString m₀)
    (g : BitString m) (hg : ∀ t : Fin m, g t = if ht : t.val < m₀ then f ⟨t.val, ht⟩ else false) :
    parity m g = parity m₀ f := by
  rw [parity, parity, parityOn_eq_sum, parityOn_eq_sum]
  calc ∑ t : Fin m, g t
      = ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < m₀), g t := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
        rw [hg t, dite_eq_right (by simpa using ht)]
        rfl
    _ = ∑ t : Fin m₀, f t :=
        Finset.sum_bij (fun (t : Fin m) ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun t _ => ⟨⟨t.val, t.isLt.trans_le hm⟩, by simp [t.isLt], Fin.ext rfl⟩)
          fun t ht => by rw [hg t, dite_eq_left (Finset.mem_filter.mp ht).2]

/-- Padding the extra `m - m₀` coordinates in each block and trailing `< b` bits to `false`
projects `andreevLanguage.slice N` onto `andreev b (2 ^ b / b)` without increasing leaf size. -/
private theorem formulaSize_andreev_div_le_slice_andreevLanguage {N : ℕ} (hN : 8 ≤ N) :
    let b := Nat.log 2 (N / 2)
    formulaSize (andreev b (2 ^ b / b)) ≤ formulaSize (andreevLanguage.slice N) := by
  intro b
  set p := 2 ^ b
  set m := (N - p) / b
  set m₀ := p / b
  have hb_ge2 : 2 ≤ b := (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega)
  have hp_le : p ≤ N / 2 := Nat.pow_log_le_self 2 (by omega)
  have hm₀_le_m : m₀ ≤ m := Nat.div_le_div_right (by omega : p ≤ N - p)
  have hbm_le : p + b * m ≤ N :=
    (Nat.add_le_add_left (Nat.mul_div_le (N - p) b) p).trans_eq (Nat.add_sub_of_le (by omega))
  have hm_pos : 0 < m :=
    (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr (by have := b.lt_two_pow_self.le; omega)
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq (andreevLanguage.slice N)
  let σ : Fin N → Formula signature (p + b * m₀) := fun i =>
    if h1 : i.val < p then Formula.input (andreevTableIndex b m₀ ⟨i.val, h1⟩)
    else if h2 : i.val < p + b * m then
      if ht : (i.val - p) % m < m₀ then
        have hj : (i.val - p) / m < b :=
          Nat.lt_of_mul_lt_mul_right (a := m)
            ((Nat.div_mul_le_self (i.val - p) m).trans_lt (by omega))
        Formula.input (andreevBlockVar b m₀ ⟨(i.val - p) / m, hj⟩ ⟨(i.val - p) % m, ht⟩)
      else Formula.const false
    else Formula.const false
  have hbind : (F.bind σ).Computes interpretation (andreev b m₀) := by
    intro y
    rw [eval_bind, hF, Bool.eq_iff_iff, Language.slice_eq_true_iff, mem_andreevLanguage_iff]
    set w : List Bool := List.ofFn fun i : Fin N => (σ i).eval interpretation y
    rw [andreevWordEval, List.length_ofFn, ite_eq_right (by omega : ¬ N < 8)]
    dsimp only
    have hpar (j : Fin b) :
        parity m (fun t : Fin m => w.getD (andreevBlockVar b m j t).val false) =
          parity m₀ (fun t : Fin m₀ => y (andreevBlockVar b m₀ j t)) := by
      refine parity_eq_of_pad_false hm₀_le_m _ _ fun t => ?_
      have hlt_bm : (andreevBlockVar b m j t).val < p + b * m := (andreevBlockVar b m j t).isLt
      have hge_p : ¬ (andreevBlockVar b m j t).val < p := by simp [andreevBlockVar, p]
      have hoff : (andreevBlockVar b m j t).val - p = t.val + m * j.val :=
        Nat.add_sub_cancel_left p (t.val + m * j.val)
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (hlt_bm.trans_le hbm_le),
        Option.getD_some]
      dsimp only [σ]
      rw [dite_eq_right hge_p, dite_eq_left hlt_bm]
      simp only [hoff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt,
        Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt t.isLt, zero_add]
      split_ifs <;> simp [Fin.eta]
    suffices andreev b m (fun i => w.getD i.val false) = andreev b m₀ y by exact this ▸ Iff.rfl
    unfold andreev
    rw [congrArg (BitString.equivFin b) (funext hpar)]
    set idx := BitString.equivFin b (fun j => parity m₀ fun t => y (andreevBlockVar b m₀ j t))
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left (show (andreevTableIndex b m idx).val < N from idx.isLt.trans_le (by omega)),
      Option.getD_some]
    have hlt_p : idx.val < p := idx.isLt
    simp only [σ, andreevTableIndex, Fin.val_castAdd, hlt_p, ↓reduceDIte, eval_input]
  refine (formulaSize_le hbind).trans ((F.leafSize_bind_le fun i => ?_).trans hFL.le)
  dsimp only [σ]
  split_ifs <;> simp

/-- **Everywhere (`∀ N ≥ N₀`) `Ω(N³ / log⁴ N)` De Morgan formula leaf-size and
`3 * log₂ N - 4 * log₂(log N) - O(1)` binary-gate depth lower bound for `andreevLanguage`**
(which lies in `L encBits` by `andreevLanguage_mem_L`, hence in `P` and `E^NP`). -/
theorem andreevLanguage_everywhere_subcubic_formula_hard :
    ∃ c : ℝ, 0 < c ∧ ∃ C_d : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4 ≤ (formulaSize (andreevLanguage.slice N) : ℝ) ∧
      3 * Real.logb 2 (N : ℝ) - 4 * Real.logb 2 (Real.log (N : ℝ)) - C_d ≤
        (formulaDepth (andreevLanguage.slice N) : ℝ) := by
  obtain ⟨c₁, hc₁, B₁, hB₁⟩ := formulaSize_andreev_div_ge_pow_three_div_log_pow_four
  refine ⟨c₁ / 64, by positivity, -Real.logb 2 (c₁ / 64), 2 ^ (max B₁ 2 + 1), fun N hN => ?_⟩
  set B := max B₁ 2
  have hN8 : 8 ≤ N :=
    ((by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right two_pos (by omega))).trans hN
  set b := Nat.log 2 (N / 2)
  have hb_ge_B : B ≤ b := (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr <| by
    have : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ, mul_comm]
    omega
  have hp_le : 2 ^ b ≤ N / 2 := Nat.pow_log_le_self 2 (by omega)
  have hlt_2p : N / 2 < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self one_lt_two (N / 2)
  set M : ℕ := 2 ^ b + b * (2 ^ b / b)
  have hM_ge_4 : 4 ≤ M :=
    Nat.le_add_right_of_le ((by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hM_le_N : M ≤ N :=
    (Nat.add_le_add_left (Nat.mul_div_le (2 ^ b) b) (2 ^ b)).trans (by omega)
  have hN_le_4M : (N : ℝ) ≤ 4 * (M : ℝ) := by
    have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ, mul_comm]
    exact_mod_cast (by omega : N ≤ 4 * M)
  have h1_lt_M : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlogM_le_logN : Real.log (M : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (zero_lt_one.trans h1_lt_M) (by exact_mod_cast hM_le_N)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos h1_lt_M
  have hsize : (c₁ / 64) * (N : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4 ≤
      (formulaSize (andreevLanguage.slice N) : ℝ) := by
    calc (c₁ / 64) * (N : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4
        ≤ (c₁ / 64) * (4 * (M : ℝ)) ^ 3 / Real.log (N : ℝ) ^ 4 := by gcongr
      _ = c₁ * (M : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4 := by ring
      _ ≤ c₁ * (M : ℝ) ^ 3 / Real.log (M : ℝ) ^ 4 := by gcongr
      _ ≤ (formulaSize (andreev b (2 ^ b / b)) : ℝ) := hB₁ b ((le_max_left B₁ 2).trans hb_ge_B)
      _ ≤ (formulaSize (andreevLanguage.slice N) : ℝ) :=
          mod_cast formulaSize_andreev_div_le_slice_andreevLanguage hN8
  refine ⟨hsize, ?_⟩
  have hlogN_pos : 0 < Real.log (N : ℝ) := hlogM_pos.trans_le hlogM_le_logN
  have hlog_le : Real.logb 2 ((c₁ / 64) * (N : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4) ≤
      Real.logb 2 ((2 : ℝ) ^ (formulaDepth (andreevLanguage.slice N))) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (hsize.trans (mod_cast formulaSize_le_two_pow_formulaDepth (andreevLanguage.slice N)))
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    at hlog_le
  cast_linarith

end EverywhereLowerBounds

end Cslib.Circuits.Boolean
