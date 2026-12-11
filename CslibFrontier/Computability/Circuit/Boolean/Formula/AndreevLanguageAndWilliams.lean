/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Poly
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalAndreev
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.WilliamsNCAndPPoly
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.FormulaValue
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.Spira
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.SubexpBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform All-Length Andreev Language in `L` and Williams `FormulaPoly` Bridges

This module connects `CslibFrontier`'s De Morgan formula lower bounds, canonical uniform
complexity classes, and Williams's algorithm-to-lower-bound pipeline:

1. **Uniform all-length Andreev language in `L` with everywhere `Ω(N³ / log⁴ N)` formula bounds:**
   `Boolean.andreevWordEval` evaluates `Boolean.andreev b m` at every length `N ≥ 8` with
   `b = ⌊log₂(N / 2)⌋` and `m = ⌊(N - 2 ^ b) / b⌋` (ignoring `< b` trailing padding bits). A
   22-instruction `Turing.CounterProgram` with 9 registers bounded by `N + 1` places
   `Boolean.andreevLanguage` in `L encBits` (`andreevLanguage_mem_L`). Zero-padding excess block
   coordinates onto `andreev b (2 ^ b / b)` eliminates power-of-two slice sparsity from `TalAndreev`
   and establishes an unconditional **everywhere** (`∀ N ≥ N₀`) `Ω(N³ / log⁴ N)` De Morgan formula
   leaf-size and `3 log₂ N - 4 log₂(log N) - O(1)` depth lower bound directly on `andreevLanguage`
   (`andreevLanguage_everywhere_subcubic_formula_hard`).
2. **Williams `FormulaPoly` (`= NC¹`) SAT/CAPP bridges on the canonical prefix-token encoding:**
   reusing `Cslib.Complexity.encFormula` from
   `CslibFrontier/Computability/Complexity/Problems/FormulaValue.lean` via
   `Boolean.encDeMorganFormula`, transparent `ComputableInO` predicates
   `HasSuperpolySavingsFormulaSAT` and `HasForallSubexpFormulaCAPP` (no PCPs, no tautological
   hypothesis wrappers) reduce `HasSuperpolySavingsNCSAT 1` and `HasForallSubexpNCCAPP 1` via
   polynomial-time bounded depth-`O(log n)` circuit-to-formula unfolding
   (`hasSuperpolySavingsNCSAT_one_of_fast_FormulaSAT`,
   `hasForallSubexpNCCAPP_one_of_forall_subexp_FormulaCAPP`), yielding `E^NP ⊄ FormulaPoly` and
   `NEXP ⊄ FormulaPoly` from fast deterministic `Formula-SAT` and `NEXP ⊄ FormulaPoly` from
   subexponential white-box `Formula-CAPP`.

## Main definitions

* `Cslib.Circuits.Boolean.andreevWordEval`, `Cslib.Circuits.Boolean.andreevLanguage`: uniform
  all-length padded Andreev language over `Bool`.
* `Cslib.Circuits.Boolean.encDeMorganFormula`: arity-prefixed binary encoding of De Morgan
  formulas reusing `Cslib.Complexity.encFormula`.
* `Cslib.Circuits.Boolean.HasSuperpolySavingsFormulaSAT`,
  `Cslib.Circuits.Boolean.HasForallSubexpFormulaCAPP`: transparent `ComputableInO` algorithmic
  predicates for superpolynomial-savings deterministic `Formula-SAT` and subexponential white-box
  `Formula-CAPP` on polynomial-size De Morgan formulas.

## Main results

* `Cslib.Circuits.Boolean.andreevLanguage_mem_L`: `andreevLanguage ∈ L encBits`.
* `Cslib.Circuits.Boolean.andreevLanguage_everywhere_subcubic_formula_hard`: unconditional
  everywhere (`∀ N ≥ N₀`) `Ω(N³ / log⁴ N)` leaf-size and `3 log₂ N - 4 log₂(log N) - O(1)` depth
  lower bound for `andreevLanguage`.
* `Cslib.Circuits.Boolean.hasSuperpolySavingsNCSAT_one_of_fast_FormulaSAT`,
  `Cslib.Circuits.Boolean.hasForallSubexpNCCAPP_one_of_forall_subexp_FormulaCAPP`: polynomial-time
  bounded unfolding reductions from `Formula-SAT`/`Formula-CAPP` to `NC¹`-`CircuitSAT`/`CAPP`.
* `Cslib.Circuits.Boolean.exists_mem_ENP_notMem_FormulaPoly_of_fast_FormulaSAT`,
  `Cslib.Circuits.Boolean.exists_mem_NEXP_notMem_FormulaPoly_of_fast_FormulaSAT`,
  `Cslib.Circuits.Boolean.exists_mem_NEXP_notMem_FormulaPoly_of_forall_subexp_FormulaCAPP`:
  Williams and Impagliazzo–Kabanets–Wigderson lower-bound bridges against `FormulaPoly`.

## References

* [A. E. Andreev, *On a Method for Obtaining More Than Quadratic Effective Lower Bounds for the
  Complexity of π-Schemes*][Andreev1987]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In Search of an Easy Witness: Exponential Time vs.
  Probabilistic Polynomial Time*][ImpagliazzoKabanetsWigderson2002]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 6][Jukna2012]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
* A. Tal, *Shrinkage of de Morgan formulae by spectral techniques*, FOCS 2014
* [R. Williams, *Improving Exhaustive Search Implies Superpolynomial Lower Bounds*][Williams2010]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

/-! ### Part 1: Uniform all-length Andreev language in `L` -/

namespace Cslib.Circuits.Boolean

open Cslib.Complexity Cslib.Complexity.AlgorithmsToLowerBounds _root_.Turing
open _root_.Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Formula Filter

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

private theorem bounded9_regs {B a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℕ}
    (h₀ : a₀ ≤ B := by omega) (h₁ : a₁ ≤ B := by omega) (h₂ : a₂ ≤ B := by omega)
    (h₃ : a₃ ≤ B := by omega) (h₄ : a₄ ≤ B := by omega) (h₅ : a₅ ≤ B := by omega)
    (h₆ : a₆ ≤ B := by omega) (h₇ : a₇ ≤ B := by omega) (h₈ : a₈ ≤ B := by omega) :
    ∀ r ∈ [a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈], r ≤ B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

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
  have haux : ∀ k (hk : k ≤ m),
      blockParPrefix (2 ^ b) m w j.val k =
        parityOn (Finset.univ.filter fun t : Fin m => t.val < k)
          (fun t : Fin m => w.getD (andreevBlockVar b m j t).val false) := by
    intro k hk
    induction k with
    | zero =>
        rw [show (Finset.univ.filter fun t : Fin m => t.val < 0) = ∅ by ext t; simp, parityOn_empty]
        rfl
    | succ k ih =>
        have hval : (andreevBlockVar b m j ⟨k, hk⟩).val = 2 ^ b + (j.val * m + k) := by
          change 2 ^ b + (k + m * j.val) = 2 ^ b + (j.val * m + k)
          ring
        rw [blockParPrefix, ih (by omega), filter_lt_succ hk,
          parityOn_insert (by simp), hval, Bool.xor_comm]
  rw [haux m le_rfl, show (Finset.univ.filter fun t : Fin m => t.val < m) = Finset.univ by
    ext t; simp, parity]

/-- Partial truth-table index accumulated over the first `j` blocks. -/
private def idxPrefix (b m : ℕ) (w : List Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => idxPrefix b m w j + (blockParPrefix (2 ^ b) m w j m).toNat * 2 ^ j

private theorem idxPrefix_lt_two_pow (b m : ℕ) (w : List Bool) :
    ∀ j : ℕ, idxPrefix b m w j < 2 ^ j
  | 0 => by simp [idxPrefix]
  | j + 1 => by
      have ih := idxPrefix_lt_two_pow b m w j
      have hbit : (blockParPrefix (2 ^ b) m w j m).toNat ≤ 1 := by
        cases blockParPrefix (2 ^ b) m w j m <;> decide
      simp only [idxPrefix, pow_succ]
      nlinarith

private theorem idxPrefix_eq_equivFin (b m : ℕ) (w : List Bool) :
    idxPrefix b m w b =
      (BitString.equivFin b
        (fun j : Fin b => parity m fun t : Fin m => w.getD (andreevBlockVar b m j t).val false) :
        ℕ) := by
  rw [BitString.val_equivFin_eq_sum]
  have haux : ∀ k (hk : k ≤ b),
      idxPrefix b m w k =
        ∑ j ∈ Finset.univ.filter (fun j : Fin b => j.val < k),
          (parity m fun t : Fin m => w.getD (andreevBlockVar b m j t).val false).toNat *
            2 ^ (j : ℕ) := by
    intro k hk
    induction k with
    | zero =>
        rw [show (Finset.univ.filter fun j : Fin b => j.val < 0) = ∅ by ext j; simp,
          Finset.sum_empty]
        rfl
    | succ k ih =>
        rw [idxPrefix, ih (by omega), filter_lt_succ hk, Finset.sum_insert (by simp),
          ← blockParPrefix_eq_parity w ⟨k, hk⟩, add_comm]
  rw [haux b le_rfl, show (Finset.univ.filter fun j : Fin b => j.val < b) = Finset.univ by
    ext j; simp]

private theorem andreevCounterProgram_run (w : List Bool) :
    ∃ s, andreevCounterProgram.Reaches w (andreevCounterProgram.Running (w.length + 1))
      andreevCounterProgram.init s ∧
      andreevCounterProgram.instr s.label = .halt (encBool (andreevWordEval w)) ∧
      ∀ r ∈ s.regs, r ≤ w.length + 1 := by
  set N := w.length
  set B := N + 1
  have hstep {l j next : ℕ} {e : Expr} {regs regs' : List ℕ} {t : Config}
      (hi : andreevCounterProgram.instr l = .assign j e next)
      (hb : ∀ r ∈ regs, r ≤ B) (heq : regs.set j (e.eval regs) = regs')
      (h : andreevCounterProgram.Reaches w (andreevCounterProgram.Running B) ⟨next, regs'⟩ t) :
      andreevCounterProgram.Reaches w (andreevCounterProgram.Running B) ⟨l, regs⟩ t :=
    Reaches.assign hi hb (heq ▸ h)
  -- Phase 1: scan `w` to compute `r0 = N`.
  have hscan : ∀ k ≤ N,
      andreevCounterProgram.Reaches w (andreevCounterProgram.Running B)
        ⟨0, [k, 0, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨2, [N, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := by
    intro k hk
    induction hd : N - k generalizing k with
    | zero =>
        obtain rfl : k = N := by omega
        refine Reaches.read rfl bounded9_regs ?_
        have hnone : w[N]? = none := List.getElem?_eq_none le_rfl
        simpa only [eval_reg, List.getD_cons_zero, hnone, readLabel] using Reaches.refl _
    | succ d ih =>
        have hrl : readLabel 1 1 2 w[k]? = 1 := by
          rw [List.getElem?_eq_getElem (by omega : k < N)]
          cases w[k] <;> rfl
        refine Reaches.read rfl bounded9_regs ?_
        simp only [eval_reg, List.getD_cons_zero, hrl]
        exact Reaches.assign rfl bounded9_regs (ih (k + 1) (by omega) (by omega))
  change ∃ s, andreevCounterProgram.Reaches w (andreevCounterProgram.Running B)
    ⟨0, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ s ∧ _
  by_cases hlt8 : N < 8
  · refine ⟨⟨21, [N, 0, 0, 0, 0, 0, 0, 0, 0]⟩, (hscan 0 (Nat.zero_le _)).trans ?_,
      by rw [andreevWordEval, ite_eq_left hlt8]; rfl, bounded9_regs⟩
    refine Reaches.lt rfl bounded9_regs ?_
    simpa only [eval_reg, Expr.eval_const, List.getD_cons_zero, hlt8, ↓reduceIte] using
      Reaches.refl _
  · set b := Nat.log 2 (N / 2)
    set p := 2 ^ b
    set m := (N - p) / b
    have hb_ge2 : 2 ≤ b :=
      (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega : 2 ^ 2 ≤ N / 2)
    have hp_le : p ≤ N / 2 := Nat.pow_log_le_self 2 (by omega)
    have hlt_2p : N / 2 < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self one_lt_two (N / 2)
    have hb_le_p : b ≤ p := b.lt_two_pow_self.le
    have hm_le : m ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hbm_le : b * m ≤ N - p := Nat.mul_div_le (N - p) b
    have hpar_le (j t : ℕ) : (blockParPrefix p m w j t).toNat ≤ 1 := by
      cases blockParPrefix p m w j t <;> decide
    -- Phase 2: doubling loop computes `(r1, r2) = (b, 2 ^ b)`.
    have hlogLoop : ∀ k ≤ b,
        andreevCounterProgram.Reaches w (andreevCounterProgram.Running B)
          ⟨4, [N, k, 2 ^ k, 0, 0, 0, 0, 0, 0]⟩ ⟨7, [N, b, p, 0, 0, 0, 0, 0, 0]⟩ := by
      intro k hk
      induction hd : b - k generalizing k with
      | zero =>
          obtain rfl : k = b := by omega
          have hpow : N / 2 < 2 * p := by
            have : 2 ^ (b + 1) = 2 * p := by rw [pow_succ, mul_comm]
            omega
          refine Reaches.lt rfl bounded9_regs ?_
          simpa only [eval_div, eval_mul, eval_reg, Expr.eval_const, List.getD_cons_zero,
            List.getD_cons_succ, hpow, ↓reduceIte, p] using Reaches.refl _
      | succ d ih =>
          have h2k_le : 2 ^ (k + 1) ≤ p := Nat.pow_le_pow_right two_pos (by omega)
          have hmul : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
          have hnotlt : ¬ N / 2 < 2 * 2 ^ k := by omega
          have h2k_le_N : 2 ^ k ≤ N := (Nat.pow_le_pow_right two_pos hk).trans (by omega)
          refine Reaches.lt rfl bounded9_regs ?_
          simp only [eval_div, eval_mul, eval_reg, Expr.eval_const, List.getD_cons_zero,
            List.getD_cons_succ, hnotlt, ↓reduceIte]
          refine Reaches.assign rfl bounded9_regs ?_
          simp only [eval_mul, Expr.eval_const, eval_reg, List.getD_cons_succ, List.getD_cons_zero,
            List.set_cons_succ, List.set_cons_zero, hmul]
          exact Reaches.assign rfl bounded9_regs (ih (k + 1) (by omega) (by omega))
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
          have := hpar_le j m
          refine Reaches.lt rfl bounded9_regs ?_
          simpa only [eval_reg, List.getD_cons_succ, List.getD_cons_zero, lt_irrefl,
            ↓reduceIte] using Reaches.refl _
      | succ d ih =>
          have htm : t < m := by omega
          have := hpar_le j t
          have := hpar_le j (t + 1)
          have hpos_lt : p + (j * m + t) < N := by
            have := Nat.mul_le_mul_right m hjb
            rw [Nat.succ_mul] at this
            omega
          refine Reaches.lt rfl bounded9_regs ?_
          simp only [eval_reg, List.getD_cons_succ, List.getD_cons_zero, htm, ↓reduceIte]
          refine Reaches.read rfl bounded9_regs ?_
          have hget? := List.getElem?_eq_getElem hpos_lt
          have hgetD : w.getD (p + (j * m + t)) false = w[p + (j * m + t)] := by
            simp only [List.getD_eq_getElem?_getD, hget?, Option.getD_some]
          simp only [eval_add, eval_mul, eval_reg, List.getD_cons_succ, List.getD_cons_zero, hget?]
          cases hbit : w[p + (j * m + t)] with
          | true =>
              simp only [readLabel]
              refine Reaches.assign rfl bounded9_regs ?_
              have hflip : 1 - (blockParPrefix p m w j t).toNat =
                  (blockParPrefix p m w j (t + 1)).toNat := by
                simp only [blockParPrefix, hgetD, hbit]
                cases blockParPrefix p m w j t <;> rfl
              simp only [eval_sub, Expr.eval_const, eval_reg, List.getD_cons_succ,
                List.getD_cons_zero, List.set_cons_succ, List.set_cons_zero, hflip]
              exact Reaches.assign rfl bounded9_regs (ih (t + 1) (by omega) (by omega))
          | false =>
              simp only [readLabel]
              refine hstep (regs' := [N, b, p, m, j, 2 ^ j, idxPrefix b m w j, t + 1,
                (blockParPrefix p m w j (t + 1)).toNat]) rfl bounded9_regs ?_
                (ih (t + 1) (by omega) (by omega))
              change [N, b, p, m, j, 2 ^ j, idxPrefix b m w j, t + 1,
                (blockParPrefix p m w j t).toNat] = _
              simp only [blockParPrefix, hgetD, hbit, Bool.xor_false]
    -- Phase 4: outer loop over `j = 0 .. b`.
    have houter : ∀ j ≤ b, ∀ r7 r8, r7 ≤ m → r8 ≤ 1 →
        andreevCounterProgram.Reaches w (andreevCounterProgram.Running B)
          ⟨9, [N, b, p, m, j, 2 ^ j, idxPrefix b m w j, r7, r8]⟩
          ⟨19, [N, b, p, m, b, p, idxPrefix b m w b, if j = b then r7 else m,
            if j = b then r8 else (blockParPrefix p m w (b - 1) m).toNat]⟩ := by
      intro j hj
      induction hd : b - j generalizing j with
      | zero =>
          intro r7 r8 hr7 hr8
          obtain rfl : j = b := by omega
          have hidx_le : idxPrefix b m w b ≤ p := (idxPrefix_lt_two_pow b m w b).le
          refine Reaches.lt rfl bounded9_regs ?_
          simpa only [eval_reg, List.getD_cons_succ, List.getD_cons_zero, lt_irrefl,
            ↓reduceIte] using Reaches.refl _
      | succ d ih =>
          intro r7 r8 hr7 hr8
          have hjb : j < b := by omega
          have h2j_le : 2 ^ j ≤ p := Nat.pow_le_pow_right two_pos hjb.le
          have h2j1_le : 2 ^ (j + 1) ≤ p := Nat.pow_le_pow_right two_pos hjb
          have hidx_le : idxPrefix b m w j ≤ p := (idxPrefix_lt_two_pow b m w j).le.trans h2j_le
          have hidx1_le : idxPrefix b m w (j + 1) ≤ p :=
            (idxPrefix_lt_two_pow b m w (j + 1)).le.trans h2j1_le
          have hparj := hpar_le j m
          have hpow_eq : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
          refine Reaches.lt rfl bounded9_regs ?_
          simp only [eval_reg, List.getD_cons_succ, List.getD_cons_zero, hjb, ↓reduceIte]
          refine hstep (regs' := [N, b, p, m, j, 2 ^ j, idxPrefix b m w j, 0, r8]) rfl
            bounded9_regs rfl ?_
          refine hstep (regs' := [N, b, p, m, j, 2 ^ j, idxPrefix b m w j, 0, 0]) rfl
            bounded9_regs rfl ((hinner j hjb 0 (Nat.zero_le _)).trans ?_)
          refine hstep (regs' := [N, b, p, m, j, 2 ^ j, idxPrefix b m w (j + 1), m,
            (blockParPrefix p m w j m).toNat]) rfl bounded9_regs rfl ?_
          refine hstep (regs' := [N, b, p, m, j, 2 ^ (j + 1), idxPrefix b m w (j + 1), m,
            (blockParPrefix p m w j m).toNat]) rfl bounded9_regs
            (by change [N, b, p, m, j, 2 * 2 ^ j, _, _, _] = _; rw [hpow_eq]) ?_
          refine hstep (regs' := [N, b, p, m, j + 1, 2 ^ (j + 1), idxPrefix b m w (j + 1), m,
            (blockParPrefix p m w j m).toNat]) rfl bounded9_regs rfl ?_
          have hne : j ≠ b := by omega
          have hih := ih (j + 1) (by omega) (by omega) m (blockParPrefix p m w j m).toNat
            le_rfl hparj
          by_cases hjb1 : j + 1 = b
          · have hjm1 : b - 1 = j := by omega
            simpa only [hne, ↓reduceIte, hjb1, hjm1] using hih
          · simpa only [hne, hjb1, ↓reduceIte] using hih
    -- Phase 5: final lookup at `r6 = idxPrefix b m w b` and halt.
    have hidx_lt : idxPrefix b m w b < N := (idxPrefix_lt_two_pow b m w b).trans_le (by omega)
    have := hpar_le (b - 1) m
    have hreach19 :
        andreevCounterProgram.Reaches w (andreevCounterProgram.Running B)
          ⟨0, [0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
          ⟨19, [N, b, p, m, b, p, idxPrefix b m w b, m,
            (blockParPrefix p m w (b - 1) m).toNat]⟩ := by
      refine (hscan 0 (Nat.zero_le _)).trans (Reaches.lt rfl bounded9_regs ?_)
      simp only [eval_reg, Expr.eval_const, List.getD_cons_zero, hlt8, ↓reduceIte]
      refine hstep (regs' := [N, 0, 1, 0, 0, 0, 0, 0, 0]) rfl bounded9_regs rfl
        ((hlogLoop 0 (Nat.zero_le _)).trans ?_)
      refine hstep (regs' := [N, b, p, m, 0, 0, 0, 0, 0]) rfl bounded9_regs rfl ?_
      refine hstep (regs' := [N, b, p, m, 0, 1, 0, 0, 0]) rfl bounded9_regs rfl ?_
      have hbne : (0 : ℕ) ≠ b := by omega
      simpa only [hbne, ↓reduceIte, pow_zero, idxPrefix] using
        houter 0 (Nat.zero_le _) 0 0 (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨⟨if w[idxPrefix b m w b] then 20 else 21,
        [N, b, p, m, b, p, idxPrefix b m w b, m, (blockParPrefix p m w (b - 1) m).toNat]⟩,
      hreach19.trans ?_, ?_, bounded9_regs⟩
    · refine Reaches.read rfl bounded9_regs ?_
      simp only [eval_reg, List.getD_cons_succ, List.getD_cons_zero,
        List.getElem?_eq_getElem hidx_lt]
      cases w[idxPrefix b m w b] <;>
        simpa only [readLabel, ↓reduceIte, Bool.false_eq_true] using Reaches.refl _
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

/-! ### Part 2: Everywhere `Ω(N³ / log⁴ N)` formula size and depth lower bounds -/

section EverywhereLowerBounds

/-- Padding the extra `m - m₀` coordinates in each block and trailing `< b` bits to `false`
projects `andreevLanguage.slice N` onto `andreev b (2 ^ b / b)` without increasing leaf size. -/
private theorem formulaSize_andreev_div_le_slice_andreevLanguage {N : ℕ} (hN : 8 ≤ N) :
    let b := Nat.log 2 (N / 2)
    formulaSize (andreev b (2 ^ b / b)) ≤ formulaSize (andreevLanguage.slice N) := by
  intro b
  set p := 2 ^ b
  set m := (N - p) / b
  set m₀ := p / b
  have hb_ge2 : 2 ≤ b :=
    (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega : 2 ^ 2 ≤ N / 2)
  have hp_le : p ≤ N / 2 := Nat.pow_log_le_self 2 (by omega)
  have hm₀_le_m : m₀ ≤ m := Nat.div_le_div_right (by omega : p ≤ N - p)
  have hbm_le : p + b * m ≤ N := by
    have : b * m ≤ N - p := Nat.mul_div_le (N - p) b
    omega
  have hm_pos : 0 < m := by
    have := b.lt_two_pow_self.le
    have := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr (by omega : 1 * b ≤ p)
    omega
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq (andreevLanguage.slice N)
  let σ : Fin N → Formula signature (p + b * m₀) := fun i =>
    if h1 : i.val < p then Formula.input (andreevTableIndex b m₀ ⟨i.val, h1⟩)
    else if h2 : i.val < p + b * m then
      if ht : (i.val - p) % m < m₀ then
        have hj : (i.val - p) / m < b :=
          Nat.lt_of_mul_lt_mul_right (a := m) (by have := Nat.div_mul_le_self (i.val - p) m; omega)
        Formula.input (andreevBlockVar b m₀ ⟨(i.val - p) / m, hj⟩ ⟨(i.val - p) % m, ht⟩)
      else Formula.const false
    else Formula.const false
  have hσ_leaf (i : Fin N) : (σ i).leafSize ≤ 1 := by
    dsimp only [σ]
    split_ifs <;> simp
  have hbind : (F.bind σ).Computes interpretation (andreev b m₀) := by
    intro y
    rw [eval_bind, hF, Bool.eq_iff_iff, Language.slice_eq_true_iff, mem_andreevLanguage_iff]
    set w : List Bool := List.ofFn fun i : Fin N => (σ i).eval interpretation y
    rw [andreevWordEval, List.length_ofFn, ite_eq_right (by omega : ¬ N < 8)]
    dsimp only
    have hpar (j : Fin b) :
        parity m (fun t : Fin m => w.getD (andreevBlockVar b m j t).val false) =
          parity m₀ (fun t : Fin m₀ => y (andreevBlockVar b m₀ j t)) := by
      have hcoord (t : Fin m) :
          w.getD (andreevBlockVar b m j t).val false =
            if ht : t.val < m₀ then y (andreevBlockVar b m₀ j ⟨t.val, ht⟩) else false := by
        have hlt_bm : (andreevBlockVar b m j t).val < p + b * m := (andreevBlockVar b m j t).isLt
        have hge_p : ¬ (andreevBlockVar b m j t).val < p := by
          simp only [andreevBlockVar, Fin.val_natAdd, p]
          omega
        have hoff : (andreevBlockVar b m j t).val - p = t.val + m * j.val := by
          change (p + (t.val + m * j.val)) - p = t.val + m * j.val
          omega
        have hdiv : (t.val + m * j.val) / m = j.val := by
          rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt t.isLt, zero_add]
        have hmod : (t.val + m * j.val) % m = t.val := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),
          Option.getD_some, List.getElem_ofFn]
        dsimp only [σ]
        rw [dite_eq_right hge_p, dite_eq_left hlt_bm]
        simp only [hoff, hmod, hdiv]
        split_ifs <;> simp only [eval_input, eval_const, Fin.eta]
      have hsplit :
          parity m (fun t : Fin m => w.getD (andreevBlockVar b m j t).val false) =
            parityOn (Finset.univ.filter fun t : Fin m => t.val < m₀)
              (fun t : Fin m => w.getD (andreevBlockVar b m j t).val false) := by
        rw [parity, parityOn_eq_sum, parityOn_eq_sum]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
        rw [hcoord t, dite_eq_right
          (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ht)]
        rfl
      rw [hsplit, parity, parityOn_eq_sum, parityOn_eq_sum]
      refine Finset.sum_bij (fun (t : Fin m) ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun t _ => ⟨⟨t.val, t.isLt.trans_le hm₀_le_m⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and, t.isLt], Fin.ext rfl⟩)
        fun t ht => by rw [hcoord t, dite_eq_left (Finset.mem_filter.mp ht).2]
    have heq : andreev b m (fun i => w.getD i.val false) = andreev b m₀ y := by
      unfold andreev
      rw [congrArg (BitString.equivFin b) (funext hpar)]
      set idx := BitString.equivFin b (fun j => parity m₀ fun t => y (andreevBlockVar b m₀ j t))
      have hlt_p : idx.val < p := idx.isLt
      dsimp only
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by
          rw [List.length_ofFn]
          simp only [andreevTableIndex, Fin.val_castAdd]
          omega),
        Option.getD_some, List.getElem_ofFn]
      dsimp only [σ]
      rw [dite_eq_left (by simp only [andreevTableIndex, Fin.val_castAdd]; omega)]
      simp only [eval_input, andreevTableIndex, Fin.val_castAdd, Fin.eta]
    exact heq ▸ Iff.rfl
  exact (formulaSize_le hbind).trans ((F.leafSize_bind_le hσ_leaf).trans hFL.le)

/-- **Everywhere (`∀ N ≥ N₀`) `Ω(N³ / log⁴ N)` De Morgan formula leaf-size lower bound for
`andreevLanguage`**: eliminates power-of-two slice sparsity via `andreevWordEval`. -/
private theorem everywhere_pow_three_div_log_pow_four_le_formulaSize_andreevLanguage :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4 ≤
        (formulaSize (andreevLanguage.slice N) : ℝ) := by
  obtain ⟨c₁, hc₁, B₁, hB₁⟩ := formulaSize_andreev_div_ge_pow_three_div_log_pow_four
  refine ⟨c₁ / 64, by positivity, 2 ^ (max B₁ 2 + 1), fun N hN => ?_⟩
  set B := max B₁ 2
  have hN8 : 8 ≤ N := by
    have : 2 ^ 3 ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  set b := Nat.log 2 (N / 2)
  have hb_ge_B : B ≤ b := by
    have hdiv : 2 ^ B ≤ N / 2 := by
      have : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ]; ring
      omega
    exact (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr hdiv
  have hb_ge_B₁ : B₁ ≤ b := (le_max_left B₁ 2).trans hb_ge_B
  have hb_ge_2 : 2 ≤ b := (le_max_right B₁ 2).trans hb_ge_B
  have hp_le : 2 ^ b ≤ N / 2 := Nat.pow_log_le_self 2 (by omega)
  have hlt_2p : N / 2 < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self one_lt_two (N / 2)
  set M : ℕ := 2 ^ b + b * (2 ^ b / b)
  have hM_ge_4 : 4 ≤ M := by
    have : 4 ≤ 2 ^ b := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos hb_ge_2)
    omega
  have hM_le_N : M ≤ N := by
    have hmul : b * (2 ^ b / b) ≤ 2 ^ b := Nat.mul_div_le (2 ^ b) b
    omega
  have hN_le_4M : (N : ℝ) ≤ 4 * (M : ℝ) := by
    have hnat : N ≤ 4 * M := by
      have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
      omega
    exact_mod_cast hnat
  have hN3_le : (N : ℝ) ^ 3 ≤ 64 * (M : ℝ) ^ 3 := by
    calc (N : ℝ) ^ 3 ≤ (4 * (M : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le_4M 3
      _ = 64 * (M : ℝ) ^ 3 := by ring
  have h1_lt_M : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos h1_lt_M
  have hlogM_le_logN : Real.log (M : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (zero_lt_one.trans h1_lt_M) (by exact_mod_cast hM_le_N)
  have hlog4_le : Real.log (M : ℝ) ^ 4 ≤ Real.log (N : ℝ) ^ 4 :=
    pow_le_pow_left₀ hlogM_pos.le hlogM_le_logN 4
  have hproj : (formulaSize (andreev b (2 ^ b / b)) : ℝ) ≤
      (formulaSize (andreevLanguage.slice N) : ℝ) := by
    exact_mod_cast formulaSize_andreev_div_le_slice_andreevLanguage hN8
  calc (c₁ / 64) * (N : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4
      ≤ (c₁ / 64) * (64 * (M : ℝ) ^ 3) / Real.log (N : ℝ) ^ 4 := by gcongr
    _ = c₁ * (M : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4 := by ring
    _ ≤ c₁ * (M : ℝ) ^ 3 / Real.log (M : ℝ) ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlog4_le
    _ ≤ (formulaSize (andreev b (2 ^ b / b)) : ℝ) := hB₁ b hb_ge_B₁
    _ ≤ (formulaSize (andreevLanguage.slice N) : ℝ) := hproj

/-- **Everywhere (`∀ N ≥ N₀`) `Ω(N³ / log⁴ N)` De Morgan formula leaf-size and
`3 * log₂ N - 4 * log₂(log N) - O(1)` binary-gate depth lower bound for `andreevLanguage`**
(which lies in `L encBits` by `andreevLanguage_mem_L`, hence in `P` and `E^NP`). -/
theorem andreevLanguage_everywhere_subcubic_formula_hard :
    ∃ c : ℝ, 0 < c ∧ ∃ C_d : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4 ≤ (formulaSize (andreevLanguage.slice N) : ℝ) ∧
      3 * Real.logb 2 (N : ℝ) - 4 * Real.logb 2 (Real.log (N : ℝ)) - C_d ≤
        (formulaDepth (andreevLanguage.slice N) : ℝ) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := everywhere_pow_three_div_log_pow_four_le_formulaSize_andreevLanguage
  refine ⟨c, hc, -Real.logb 2 c, max N₀ 2, fun N hN => ?_⟩
  have hN_ge : N₀ ≤ N := (le_max_left N₀ 2).trans hN
  have hN2 : 2 ≤ N := (le_max_right N₀ 2).trans hN
  have hsize := hN₀ N hN_ge
  refine ⟨hsize, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN2))
  have hlhs_pos : 0 < c * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4 := by positivity
  have hpow : (formulaSize (andreevLanguage.slice N) : ℝ) ≤
      (2 : ℝ) ^ (formulaDepth (andreevLanguage.slice N)) := by
    exact_mod_cast formulaSize_le_two_pow_formulaDepth (andreevLanguage.slice N)
  have hlog_le :
      Real.logb 2 (c * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4) ≤
        Real.logb 2 ((2 : ℝ) ^ (formulaDepth (andreevLanguage.slice N))) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hlhs_pos (hsize.trans hpow)
  have hrhs :
      Real.logb 2 ((2 : ℝ) ^ (formulaDepth (andreevLanguage.slice N))) =
        (formulaDepth (andreevLanguage.slice N) : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hlhs :
      Real.logb 2 (c * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4) =
        3 * Real.logb 2 (N : ℝ) - 4 * Real.logb 2 (Real.log (N : ℝ)) - (-Real.logb 2 c) := by
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_mul hc.ne' (by positivity), Real.logb_pow, Real.logb_pow]
    push_cast
    ring
  linarith

end EverywhereLowerBounds

/-! ### Part 3: Bounded depth-`O(log n)` unfolding and Williams `FormulaPoly` bridges -/

section FormulaPolyWilliams

attribute [local irreducible] ComputableInO

/-- Binary encoding of a De Morgan Boolean formula paired with its input width: `n` in unary
followed by the canonical prefix-token encoding `Cslib.Complexity.encFormula` from
`CslibFrontier.Computability.Complexity.Problems.FormulaValue`. -/
abbrev encDeMorganFormula : (Σ n, Formula signature n) ↪ List Bool :=
  encSigma encUnary fun n => Cslib.Complexity.encFormula (n := n)

/-- **Transparent `ComputableInO` predicate for superpolynomial-savings deterministic
`Formula-SAT`** on polynomial-size De Morgan formulas (`Formula Boolean.signature`, encoded via
`encDeMorganFormula`): for every polynomial size envelope `c_size * (n + 1) ^ c_size`, there is a
single deterministic multi-tape Turing machine deciding satisfiability in time
`O(2 ^ n / (n + 1) ^ d)` for every `d : ℕ` (matching `WilliamsNCAndPPoly.HasSuperpolySavingsNCSAT`
and ruling out brute-force algorithms). -/
@[expose] def HasSuperpolySavingsFormulaSAT : Prop :=
  ∀ c_size : ℕ, ∃ (decideSat : (Σ n, Formula signature n) → Bool)
    (T S : (Σ n, Formula signature n) → ℕ),
    ComputableInO decideSat encDeMorganFormula encBool T S ∧
    (∀ x : Σ n, Formula signature n,
      x.2.size ≤ c_size * (x.1 + 1) ^ c_size →
      (decideSat x = true ↔ ∃ a : BitString x.1, x.2.eval interpretation a = true)) ∧
    ∀ d : ℕ, ∃ M : ℕ, ∀ x : Σ n, Formula signature n,
      M ≤ x.1 → x.2.size ≤ c_size * (x.1 + 1) ^ c_size →
      T x ≤ 2 ^ x.1 / (x.1 + 1) ^ d

/-- **Transparent `ComputableInO` predicate for subexponential white-box `Formula-CAPP`** on
polynomial-size De Morgan formulas (`±1/6` additive approximation in
`2 ^ Nat.nthRoot r n * poly(|enc|)` time for every `r ≥ 1`). -/
@[expose] def HasForallSubexpFormulaCAPP : Prop :=
  ∀ c_size r : ℕ, 1 ≤ r → ∃ (approx : (Σ n, Formula signature n) → ℚ)
    (T S : (Σ n, Formula signature n) → ℕ) (p : ℕ → ℕ),
    PolynomiallyBounded p ∧
    ComputableInO approx encDeMorganFormula encRat T S ∧
    ∀ x : Σ n, Formula signature n,
      x.2.size ≤ c_size * (x.1 + 1) ^ c_size →
      |(approx x : ℝ) -
          ((Finset.univ.filter fun a => x.2.eval interpretation a = true).card : ℝ) /
            (2 ^ x.1 : ℝ)| ≤ 1 / 6 ∧
      T x ≤ 2 ^ Nat.nthRoot r x.1 * p ((encDeMorganFormula x).length)

/-- Bounded depth-`d` unfolding of a wire in a De Morgan program: gate wires remaining at depth
budget `0` are truncated to `Formula.const false`. -/
@[expose] def wireFormulaBounded {n g : ℕ} (p : Program signature n g) :
    ℕ → Wire n g → Formula signature n
  | 0, .input i => .input i
  | 0, .gate _ => .const false
  | _ + 1, .input i => .input i
  | d + 1, .gate k =>
      .gate (p.lines k).op fun a => wireFormulaBounded p d ((p.lines k).wires a)

private theorem wireFormulaBounded_eq_wireFormula {n g : ℕ} (p : Program signature n g) :
    ∀ (d : ℕ) (w : Wire n g), p.wireDepths w ≤ d → wireFormulaBounded p d w = p.wireFormula w
  | 0, .input _, _ => rfl
  | 0, .gate k, h => by
      have hpos : 0 < p.depths k := Program.depths_pos p k
      change p.depths k ≤ 0 at h
      omega
  | _ + 1, .input _, _ => rfl
  | d + 1, .gate k, h => by
      rw [wireFormulaBounded, Program.wireFormula_gate, Program.gateFormula_eq_gate]
      congr 1 with a : 1
      have ha : p.wireDepths ((p.lines k).wires a) ≤ d := by
        change p.depths k ≤ d + 1 at h
        have hlt := Program.wireDepths_lines_lt p k a
        omega
      exact wireFormulaBounded_eq_wireFormula p d _ ha

/-- Bounded depth-`d` unfolding has strictly fewer than `2 ^ (d + 1)` operation nodes. -/
theorem size_wireFormulaBounded_lt {n g : ℕ} (p : Program signature n g) :
    ∀ (d : ℕ) (w : Wire n g), (wireFormulaBounded p d w).size < 2 ^ (d + 1)
  | 0, .input _ => by simp [wireFormulaBounded]
  | 0, .gate _ => by simp [wireFormulaBounded]
  | d + 1, .input _ => by simp [wireFormulaBounded]
  | d + 1, .gate k => by
      rw [wireFormulaBounded, Formula.size_gate]
      have hsum :
          ∑ a : Fin (signature.Arity (p.lines k).op),
              (wireFormulaBounded p d ((p.lines k).wires a)).size ≤
            2 * (2 ^ (d + 1) - 1) := by
        have h1 :
            ∑ a : Fin (signature.Arity (p.lines k).op),
                (wireFormulaBounded p d ((p.lines k).wires a)).size ≤
              ∑ _a : Fin (signature.Arity (p.lines k).op), (2 ^ (d + 1) - 1) :=
          Finset.sum_le_sum fun a _ =>
            Nat.le_sub_one_of_lt (size_wireFormulaBounded_lt p d ((p.lines k).wires a))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
        exact h1.trans (Nat.mul_le_mul_right _ (Boolean.arity_le_two _))
      have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
      rw [pow_succ]
      omega

/-- One synchronous top-down unfolding step on a prefix token list. -/
private def expandTok (n : ℕ) (gates : List (Op × List ℕ)) : ℕ ⊕ Op → List (ℕ ⊕ Op)
  | Sum.inr op => [Sum.inr op]
  | Sum.inl w =>
      if w < n then [Sum.inl w]
      else
        let g := gates.getD (w - n) (.const false, [])
        Sum.inr g.1 :: g.2.map Sum.inl

/-- Expand every wire token in a list by one gate level. -/
private def expandToks (n : ℕ) (gates : List (Op × List ℕ)) (toks : List (ℕ ⊕ Op)) :
    List (ℕ ⊕ Op) :=
  toks.flatMap (expandTok n gates)

/-- Replace any unexpanded gate wire `Sum.inl w` (`w ≥ n`) by `Sum.inr (.const false)`. -/
private def finishToks (n : ℕ) (toks : List (ℕ ⊕ Op)) : List (ℕ ⊕ Op) :=
  toks.map fun tok =>
    match tok with
    | Sum.inl w => if w < n then Sum.inl w else Sum.inr (.const false)
    | Sum.inr op => Sum.inr op

private theorem expandToks_append (n : ℕ) (gates : List (Op × List ℕ))
    (l₁ l₂ : List (ℕ ⊕ Op)) :
    expandToks n gates (l₁ ++ l₂) = expandToks n gates l₁ ++ expandToks n gates l₂ :=
  List.flatMap_append

private theorem iterate_expandToks_append (n : ℕ) (gates : List (Op × List ℕ)) :
    ∀ (d : ℕ) (l₁ l₂ : List (ℕ ⊕ Op)),
      (expandToks n gates)^[d] (l₁ ++ l₂) =
        (expandToks n gates)^[d] l₁ ++ (expandToks n gates)^[d] l₂
  | 0, _, _ => rfl
  | d + 1, l₁, l₂ => by
      simp only [Function.iterate_succ_apply, expandToks_append,
        iterate_expandToks_append n gates d]

private theorem iterate_expandToks_inr (n : ℕ) (gates : List (Op × List ℕ)) (op : Op) :
    ∀ d : ℕ, (expandToks n gates)^[d] [Sum.inr op] = [Sum.inr op]
  | 0 => rfl
  | d + 1 => by
      rw [Function.iterate_succ_apply]
      simpa only [expandToks, expandTok, List.flatMap_singleton] using
        iterate_expandToks_inr n gates op d

private theorem iterate_expandToks_flatMap (n : ℕ) (gates : List (Op × List ℕ)) (d : ℕ)
    {α : Type*} (l : List α) (f : α → List (ℕ ⊕ Op)) :
    (expandToks n gates)^[d] (l.flatMap f) =
      l.flatMap fun a => (expandToks n gates)^[d] (f a) := by
  induction l with
  | nil =>
      rw [List.flatMap_nil, List.flatMap_nil]
      induction d with
      | zero => rfl
      | succ d ih =>
          rw [Function.iterate_succ_apply]
          simpa only [expandToks, List.flatMap_nil] using ih
  | cons a l ih =>
      rw [List.flatMap_cons, List.flatMap_cons, iterate_expandToks_append, ih]

private theorem wireFormulaBounded_input {n g : ℕ} (p : Program signature n g) (d : ℕ)
    (i : Fin n) : wireFormulaBounded p d (.input i) = .input i := by
  cases d <;> rfl

/-- Map internal unfolding tokens `ℕ ⊕ Op` to the canonical `FormulaToken` of `FormulaValue`. -/
private def toFormulaToken : ℕ ⊕ Op → FormulaToken
  | Sum.inl w => .input w
  | Sum.inr (.const b) => .const b
  | Sum.inr .not => .not
  | Sum.inr .and => .and
  | Sum.inr .or => .or

private theorem finishToks_iterate_expandToks_eq_tokens {n g : ℕ} (p : Program signature n g) :
    ∀ (d : ℕ) (w : Wire n g),
      (finishToks n ((expandToks n p.code)^[d] [Sum.inl w.toNat])).map toFormulaToken =
        (wireFormulaBounded p d w).tokens
  | 0, .input i => by
      simp [finishToks, toFormulaToken, wireFormulaBounded, Wire.toNat, i.isLt, Formula.tokens]
  | 0, .gate k => by
      have hnot : ¬ n + k.val < n := by omega
      simp [finishToks, toFormulaToken, wireFormulaBounded, Wire.toNat, hnot, Formula.const,
        Formula.tokens]
  | d + 1, .input i => by
      rw [Function.iterate_succ_apply]
      have hstep :
          expandToks n p.code [Sum.inl (Wire.input i : Wire n g).toNat] =
            [Sum.inl (Wire.input i : Wire n g).toNat] := by
        simp [expandToks, expandTok, Wire.toNat, i.isLt]
      rw [hstep, finishToks_iterate_expandToks_eq_tokens p d (.input i),
        wireFormulaBounded_input, wireFormulaBounded_input]
  | d + 1, .gate k => by
      rw [Function.iterate_succ_apply]
      have hnot : ¬ (Wire.gate k : Wire n g).toNat < n := by simp [Wire.toNat]
      have hsub : (Wire.gate k : Wire n g).toNat - n = k.val := by simp [Wire.toNat]
      have hget : p.code.getD k.val (.const false, []) = (p.lines k).code :=
        Program.getD_code p k (.const false, [])
      have hstep :
          expandToks n p.code [Sum.inl (Wire.gate k : Wire n g).toNat] =
            [Sum.inr (p.lines k).op] ++
              (List.finRange (signature.Arity (p.lines k).op)).flatMap
                fun a => [Sum.inl ((p.lines k).wires a).toNat] := by
        simp only [expandToks, List.flatMap_singleton, expandTok, hnot, ↓reduceIte, hsub, hget,
          Line.code, List.singleton_append]
        congr 1
        rw [List.ofFn_eq_map, List.map_map]
        induction (List.finRange (signature.Arity (p.lines k).op)) with
        | nil => rfl
        | cons a l ih => simp only [List.map_cons, List.flatMap_cons, List.singleton_append,
            Function.comp_apply, ih]
      rw [hstep, iterate_expandToks_append, iterate_expandToks_inr,
        iterate_expandToks_flatMap, finishToks, List.map_append, List.map_singleton,
        List.map_flatMap, List.map_append, List.map_singleton, List.map_flatMap,
        wireFormulaBounded]
      have hargs_eq :
          ((List.finRange (signature.Arity (p.lines k).op)).flatMap fun a =>
            (finishToks n ((expandToks n p.code)^[d] [Sum.inl ((p.lines k).wires a).toNat])).map
              toFormulaToken) =
            (List.finRange (signature.Arity (p.lines k).op)).flatMap fun a =>
              (wireFormulaBounded p d ((p.lines k).wires a)).tokens :=
        List.flatMap_congr fun a _ =>
          finishToks_iterate_expandToks_eq_tokens p d ((p.lines k).wires a)
      simp only [List.singleton_append, List.map_map]
      have hfm :
          ((List.finRange (signature.Arity (p.lines k).op)).flatMap fun a =>
            ((expandToks n p.code)^[d] [Sum.inl ((p.lines k).wires a).toNat]).map
              (toFormulaToken ∘ fun tok =>
                match tok with
                | Sum.inl w => if w < n then Sum.inl w else Sum.inr (.const false)
                | Sum.inr op => Sum.inr op)) =
            (List.finRange (signature.Arity (p.lines k).op)).flatMap fun a =>
              (wireFormulaBounded p d ((p.lines k).wires a)).tokens := by
        simpa only [finishToks, List.map_map] using hargs_eq
      rw [hfm]
      have hgate_tok : ∀ (op : Op) (args : Fin (signature.Arity op) → Formula signature n),
          toFormulaToken (Sum.inr op) ::
              (List.finRange (signature.Arity op)).flatMap (fun a => (args a).tokens) =
            (Formula.gate op args).tokens := by
        intro op args
        cases op <;> simp [Formula.tokens, toFormulaToken, List.finRange_succ]
      exact hgate_tok (p.lines k).op fun a => wireFormulaBounded p d ((p.lines k).wires a)

private theorem expandToks_invariants {n g : ℕ} (p : Program signature n g) :
    ∀ (d : ℕ) (toks : List (ℕ ⊕ Op)),
      (∀ w, Sum.inl w ∈ toks → w < n + g) →
      ((expandToks n p.code)^[d] toks).length ≤ 3 ^ d * toks.length ∧
      ∀ w, Sum.inl w ∈ (expandToks n p.code)^[d] toks → w < n + g := by
  intro d
  induction d with
  | zero =>
      intro toks htoks
      simp only [Function.iterate_zero_apply, pow_zero, one_mul]
      exact ⟨le_rfl, htoks⟩
  | succ d ih =>
      intro toks htoks
      rw [Function.iterate_succ_apply]
      have h1_len : (expandToks n p.code toks).length ≤ 3 * toks.length := by
        rw [expandToks, List.length_flatMap]
        have heach : ∀ tok ∈ toks, (expandTok n p.code tok).length ≤ 3 := by
          intro tok _
          cases tok with
          | inr op => simp [expandTok]
          | inl w =>
              dsimp only [expandTok]
              split_ifs
              · simp
              · by_cases hlt : w - n < g
                · have hget : p.code.getD (w - n) (.const false, []) =
                      (p.lines ⟨w - n, hlt⟩).code :=
                    Program.getD_code p ⟨w - n, hlt⟩ (.const false, [])
                  rw [hget, List.length_cons, List.length_map, Line.length_code_snd]
                  have := Boolean.arity_le_two (p.lines ⟨w - n, hlt⟩).op
                  omega
                · rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (by rw [Program.length_code]; omega), Option.getD_none]
                  simp
        calc (toks.map fun tok => (expandTok n p.code tok).length).sum
            ≤ toks.length * 3 := by
              have hle := List.sum_le_length_nsmul
                (toks.map fun tok => (expandTok n p.code tok).length) 3
                (by
                  intro x hx
                  obtain ⟨tok, htok, rfl⟩ := List.mem_map.mp hx
                  exact heach tok htok)
              simpa only [List.length_map, smul_eq_mul] using hle
          _ = 3 * toks.length := mul_comm _ _
      have h1_mem : ∀ w, Sum.inl w ∈ expandToks n p.code toks → w < n + g := by
        intro w hw
        rw [expandToks, List.mem_flatMap] at hw
        obtain ⟨tok, htok, hw'⟩ := hw
        cases tok with
        | inr op => simp [expandTok] at hw'
        | inl u =>
            dsimp only [expandTok] at hw'
            split_ifs at hw' with hu
            · simp only [List.mem_singleton, Sum.inl.injEq] at hw'
              omega
            · simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_map, Sum.inl.injEq] at hw'
              obtain ⟨v, hv, rfl⟩ := hw'
              have hu_lt : u < n + g := htoks u htok
              have hsub_lt : u - n < g := by omega
              have hget : p.code.getD (u - n) (.const false, []) =
                  (p.lines ⟨u - n, hsub_lt⟩).code :=
                Program.getD_code p ⟨u - n, hsub_lt⟩ (.const false, [])
              rw [hget, Line.code, List.mem_ofFn] at hv
              obtain ⟨a, rfl⟩ := hv
              exact Wire.toNat_lt _
      obtain ⟨hlen, hmem⟩ := ih (expandToks n p.code toks) h1_mem
      refine ⟨hlen.trans ?_, hmem⟩
      calc 3 ^ d * (expandToks n p.code toks).length
          ≤ 3 ^ d * (3 * toks.length) := Nat.mul_le_mul_left _ h1_len
        _ = 3 ^ (d + 1) * toks.length := by rw [pow_succ]; ring

/-- Bounded unfolding map sending a De Morgan circuit `c` to the depth-`c_d * (Nat.log 2 c.1 + 1)`
bounded unfolding of its output wire. -/
@[expose] def unfoldBounded (c_d : ℕ) (c : Σ n, Circuit signature n 1) :
    Σ n, Formula signature n :=
  ⟨c.1, wireFormulaBounded c.2.program (c_d * (Nat.log 2 c.1 + 1)) (c.2.outputs 0)⟩

private abbrev encUnfoldTok : (ℕ ⊕ Op) ↪ List Bool :=
  encSum encNat Boolean.encOp

private abbrev encUnfoldToks : List (ℕ ⊕ Op) ↪ List Bool :=
  encList encUnfoldTok

private abbrev encUnfoldPar : (ℕ × List (Op × List ℕ)) ↪ List Bool :=
  encProd encNat (encList Boolean.encGate)

private theorem computableInPolyTime_expandToks :
    ComputableInPolyTime
      (fun p : (ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op) => expandToks p.1.1 p.1.2 p.2)
      (encProd encUnfoldPar encUnfoldToks) encUnfoldToks := by
  let encQ := encProd encUnfoldPar encUnfoldToks
  have hleft : ComputableInPolyTime
      (fun r : ((ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op)) × ℕ =>
        if r.2 < r.1.1.1 then [(Sum.inl r.2 : ℕ ⊕ Op)]
        else
          let g := r.1.1.2.getD (r.2 - r.1.1.1) (.const false, [])
          Sum.inr g.1 :: g.2.map Sum.inl)
      (encProd encQ encNat) encUnfoldToks := by
    have hr_n : ComputableInPolyTime
        (fun r : ((ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op)) × ℕ => r.1.1.1)
        (encProd encQ encNat) encNat :=
      (ComputableInPolyTime.fst encQ encNat).fst'.fst'
    have hr_g : ComputableInPolyTime
        (fun r : ((ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op)) × ℕ => r.1.1.2)
        (encProd encQ encNat) (encList Boolean.encGate) :=
      (ComputableInPolyTime.fst encQ encNat).fst'.snd'
    have hr_w : ComputableInPolyTime
        (fun r : ((ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op)) × ℕ => r.2)
        (encProd encQ encNat) encNat :=
      ComputableInPolyTime.snd encQ encNat
    have hcond : ComputableInPolyTime
        (fun r : ((ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op)) × ℕ => decide (r.2 < r.1.1.1))
        (encProd encQ encNat) encBool :=
      ComputableInPolyTime.binary_lt' hr_w hr_n
    have hthen : ComputableInPolyTime
        (fun r : ((ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op)) × ℕ => [(Sum.inl r.2 : ℕ ⊕ Op)])
        (encProd encQ encNat) encUnfoldToks :=
      (ComputableInPolyTime.cons encUnfoldTok).comp
        (((ComputableInPolyTime.sumInl encNat Boolean.encOp).comp hr_w).prod
          (ComputableInPolyTime.const []))
    have hsub : ComputableInPolyTime
        (fun r : ((ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op)) × ℕ => r.2 - r.1.1.1)
        (encProd encQ encNat) encNat :=
      ComputableInPolyTime.binary_sub' hr_w hr_n
    have hlookup : ComputableInPolyTime
        (fun r : ((ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op)) × ℕ =>
          r.1.1.2.getD (r.2 - r.1.1.1) (.const false, []))
        (encProd encQ encNat) Boolean.encGate :=
      ComputableInPolyTime.listGetD_binary (.const false, []) hr_g hsub
    have hargs_map : ComputableInPolyTime
        (fun r : ((ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op)) × ℕ =>
          (r.1.1.2.getD (r.2 - r.1.1.1) (.const false, [])).2.map Sum.inl)
        (encProd encQ encNat) encUnfoldToks :=
      (ComputableInPolyTime.map (ComputableInPolyTime.sumInl encNat Boolean.encOp)).comp
        hlookup.snd'
    have helse : ComputableInPolyTime
        (fun r : ((ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op)) × ℕ =>
          (Sum.inr (r.1.1.2.getD (r.2 - r.1.1.1) (.const false, [])).1 : ℕ ⊕ Op) ::
            (r.1.1.2.getD (r.2 - r.1.1.1) (.const false, [])).2.map Sum.inl)
        (encProd encQ encNat) encUnfoldToks :=
      (ComputableInPolyTime.cons encUnfoldTok).comp
        (((ComputableInPolyTime.sumInr encNat Boolean.encOp).comp hlookup.fst').prod hargs_map)
    exact (ComputableInPolyTime.ite hcond hthen helse).of_enc_eq fun r =>
      congrArg encUnfoldToks (by by_cases hlt : r.2 < r.1.1.1 <;> simp [hlt])
  have hright : ComputableInPolyTime
      (fun r : ((ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op)) × Op => [(Sum.inr r.2 : ℕ ⊕ Op)])
      (encProd encQ Boolean.encOp) encUnfoldToks :=
    (ComputableInPolyTime.cons encUnfoldTok).comp
      (((ComputableInPolyTime.sumInr encNat Boolean.encOp).comp
          (ComputableInPolyTime.snd encQ Boolean.encOp)).prod
        (ComputableInPolyTime.const []))
  have hexpandTok : ComputableInPolyTime
      (fun q : ((ℕ × List (Op × List ℕ)) × List (ℕ ⊕ Op)) × (ℕ ⊕ Op) =>
        expandTok q.1.1.1 q.1.1.2 q.2)
      (encProd encQ encUnfoldTok) encUnfoldToks := by
    refine (ComputableInPolyTime.sumElimSnd (ea := encNat) (eb := Boolean.encOp) (eg := encQ)
      (ed := encUnfoldToks)
      (left := fun q w =>
        if w < q.1.1 then [(Sum.inl w : ℕ ⊕ Op)]
        else
          let g := q.1.2.getD (w - q.1.1) (.const false, [])
          Sum.inr g.1 :: g.2.map Sum.inl)
      (right := fun _ op => [(Sum.inr op : ℕ ⊕ Op)]) hleft hright).of_enc_eq fun q => ?_
    rcases q with ⟨⟨⟨n, gates⟩, toks⟩, w | op⟩ <;> rfl
  exact ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.snd encUnfoldPar encUnfoldToks) hexpandTok

private theorem computableInPolyTime_finishTok :
    ComputableInPolyTime
      (fun p : ℕ × (ℕ ⊕ Op) =>
        match p.2 with
        | Sum.inl w => if w < p.1 then Sum.inl w else Sum.inr (.const false)
        | Sum.inr op => Sum.inr op)
      (encProd encNat encUnfoldTok) encUnfoldTok := by
  have hl : ComputableInPolyTime
      (fun q : ℕ × ℕ => if q.2 < q.1 then (Sum.inl q.2 : ℕ ⊕ Op) else Sum.inr (.const false))
      (encProd encNat encNat) encUnfoldTok := by
    have hlt := ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.snd encNat encNat) (ComputableInPolyTime.fst encNat encNat)
    have ht := (ComputableInPolyTime.sumInl encNat Boolean.encOp).comp
      (ComputableInPolyTime.snd encNat encNat)
    have he : ComputableInPolyTime (fun _ : ℕ × ℕ => (Sum.inr (.const false) : ℕ ⊕ Op))
        (encProd encNat encNat) encUnfoldTok :=
      ComputableInPolyTime.const _
    exact (ComputableInPolyTime.ite hlt ht he).of_enc_eq fun q =>
      congrArg encUnfoldTok (by by_cases hq : q.2 < q.1 <;> simp [hq])
  have hr : ComputableInPolyTime (fun q : ℕ × Op => (Sum.inr q.2 : ℕ ⊕ Op))
      (encProd encNat Boolean.encOp) encUnfoldTok :=
    (ComputableInPolyTime.sumInr encNat Boolean.encOp).comp
      (ComputableInPolyTime.snd encNat Boolean.encOp)
  refine (ComputableInPolyTime.sumElimSnd (ea := encNat) (eb := Boolean.encOp) (eg := encNat)
    (ed := encUnfoldTok)
    (left := fun n w => if w < n then (Sum.inl w : ℕ ⊕ Op) else Sum.inr (.const false))
    (right := fun _ op => (Sum.inr op : ℕ ⊕ Op)) hl hr).of_enc_eq fun p => ?_
  rcases p with ⟨n, w | op⟩ <;> rfl

private theorem computableInPolyTime_toFormulaToken :
    ComputableInPolyTime toFormulaToken encUnfoldTok encFormulaToken := by
  have hl : ComputableInPolyTime (fun w : ℕ => FormulaToken.input w) encNat encFormulaToken :=
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const (encIn := encNat) [false, true])
      (ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) (f := encNat)
        fun _ => rfl)).of_enc_eq fun _ => rfl
  have hr : ComputableInPolyTime (fun op : Op => toFormulaToken (Sum.inr op))
      Boolean.encOp encFormulaToken :=
    ComputableInPolyTime.of_finite _
  refine (ComputableInPolyTime.sumElim hl hr).of_enc_eq fun tok => ?_
  cases tok <;> rfl

/-- Polynomial-time computability of `unfoldBounded c_d` from `Boolean.encCircuit 1` to
`encDeMorganFormula`. -/
theorem computableInPolyTime_unfoldBounded (c_d : ℕ) :
    ComputableInPolyTime (unfoldBounded c_d) (Boolean.encCircuit 1) encDeMorganFormula := by
  open ComputableInPolyTime in
  have hcode := Boolean.computableInPolyTime_arity_code 1
  have hn_u := hcode.fst'
  have hn_b := unary_to_binary.comp hn_u
  have hpar : ComputableInPolyTime (fun c : Σ n, Circuit signature n 1 => (c.1, c.2.code.1))
      (Boolean.encCircuit 1) encUnfoldPar := hn_b.prod hcode.snd'.fst'
  have hcount : ComputableInPolyTime
      (fun c : Σ n, Circuit signature n 1 => c_d * (Nat.log 2 c.1 + 1))
      (Boolean.encCircuit 1) encUnary :=
    unary_mul' (const c_d) (unary_add' (unary_log_two.comp hn_u) (const 1))
  have hinit : ComputableInPolyTime
      (fun c : Σ n, Circuit signature n 1 => [(Sum.inl (c.2.code.2.getD 0 0) : ℕ ⊕ Op)])
      (Boolean.encCircuit 1) encUnfoldToks :=
    (cons encUnfoldTok).comp
      (((sumInl encNat Boolean.encOp).comp
        ((listGetD 0).comp (hcode.snd'.snd'.prod (const 0)))).prod (const []))
  let tokBound (c : Σ n, Circuit signature n 1) : ℕ :=
    2 ^ (2 * c_d) * ((Boolean.encCircuit 1 c).length + 1) ^ (2 * c_d) *
      (2 * ((Boolean.encCircuit 1 c).length + (Boolean.encCircuit 1 c).length + 6) + 1)
  have htokBound_poly :
      PolyBounded (fun c : Σ n, Circuit signature n 1 => (Boolean.encCircuit 1 c).length)
        tokBound :=
    PolyBounded.of_polynomiallyBounded _
      (show PolynomiallyBounded fun L : ℕ =>
        2 ^ (2 * c_d) * (L + 1) ^ (2 * c_d) * (2 * (L + L + 6) + 1) by fun_prop)
  have hiter : ComputableInPolyTime
      (fun c : Σ n, Circuit signature n 1 =>
        (expandToks c.1 c.2.code.1)^[c_d * (Nat.log 2 c.1 + 1)]
          [Sum.inl (c.2.code.2.getD 0 0)])
      (Boolean.encCircuit 1) encUnfoldToks := by
    refine iterateWith (step := fun par toks => expandToks par.1 par.2 toks)
      hpar hcount hinit computableInPolyTime_expandToks htokBound_poly fun c i hi => ?_
    have hout0_eq : c.2.code.2.getD 0 0 = (c.2.outputs 0).toNat := by simp [Circuit.code]
    rw [hout0_eq]
    have hinv := expandToks_invariants c.2.program i [Sum.inl (c.2.outputs 0).toNat] fun w hw => by
      simp only [List.mem_singleton, Sum.inl.injEq] at hw
      exact hw ▸ Wire.toNat_lt _
    have hlen_c1 : c.1 ≤ (Boolean.encCircuit 1 c).length := Boolean.le_length_encCircuit c
    have hlen_sz : c.2.size ≤ (Boolean.encCircuit 1 c).length :=
      Circuit.size_le_length_encCircuit (σ := signature) Boolean.encOp c
    have helem : ∀ tok ∈ (expandToks c.1 c.2.program.code)^[i] [Sum.inl (c.2.outputs 0).toNat],
        (encUnfoldTok tok).length ≤
          (Boolean.encCircuit 1 c).length + (Boolean.encCircuit 1 c).length + 6 := by
      intro tok htok
      rw [length_encSum]
      cases tok with
      | inl w =>
          have := hinv.2 w htok
          have := length_encNat_le_self w
          dsimp only [Sum.elim_inl]
          omega
      | inr op =>
          have hop : (Boolean.encOp op).length ≤ 4 := by
            cases op with
            | const b => cases b <;> decide
            | _ => decide
          dsimp only [Sum.elim_inr]
          omega
    have h3pow : 3 ^ i ≤ 2 ^ (2 * c_d) * ((Boolean.encCircuit 1 c).length + 1) ^ (2 * c_d) := by
      calc 3 ^ i ≤ 4 ^ (c_d * (Nat.log 2 c.1 + 1)) :=
            (Nat.pow_le_pow_left (by decide) i).trans (Nat.pow_le_pow_right (by decide) hi)
        _ = 2 ^ (2 * c_d) * (2 ^ Nat.log 2 c.1) ^ (2 * c_d) := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul,
              show 2 * (c_d * (Nat.log 2 c.1 + 1)) = 2 * c_d + Nat.log 2 c.1 * (2 * c_d) by ring,
              pow_add, pow_mul 2 (Nat.log 2 c.1)]
        _ ≤ 2 ^ (2 * c_d) * ((Boolean.encCircuit 1 c).length + 1) ^ (2 * c_d) :=
            Nat.mul_le_mul_left _
              (Nat.pow_le_pow_left ((Nat.pow_log_le_add_one 2 c.1).trans (by omega)) _)
    have hlen_toks := (by simpa only [List.length_singleton, mul_one] using hinv.1 :
      ((expandToks c.1 c.2.program.code)^[i] [Sum.inl (c.2.outputs 0).toNat]).length ≤ 3 ^ i).trans
      h3pow
    exact (length_encList_le encUnfoldTok _ helem).trans (Nat.mul_le_mul_right _ hlen_toks)
  have hfin := (map computableInPolyTime_toFormulaToken).comp
    (mapWith computableInPolyTime_finishTok hn_b hiter)
  refine (hn_u.prod hfin).of_enc_eq fun c => ?_
  change encProd encUnary (encList encFormulaToken) (c.1, (unfoldBounded c_d c).2.tokens) = _
  congr 1
  refine Prod.ext rfl ?_
  dsimp only [Function.comp_apply]
  have hout0_eq : c.2.code.2.getD 0 0 = (c.2.outputs 0).toNat := by simp [Circuit.code]
  rw [hout0_eq]
  exact (finishToks_iterate_expandToks_eq_tokens c.2.program (c_d * (Nat.log 2 c.1 + 1))
    (c.2.outputs 0)).symm

/-- Every bounded depth-`c_d * (Nat.log 2 n + 1)` unfolding has operation-node size bounded by
`max (2 ^ (c_d + 1)) c_d * (n + 1) ^ max (2 ^ (c_d + 1)) c_d`. -/
private theorem size_unfoldBounded_le (c_d : ℕ) (c : Σ n, Circuit signature n 1) :
    let c_size := max (2 ^ (c_d + 1)) c_d
    (unfoldBounded c_d c).2.size ≤ c_size * (c.1 + 1) ^ c_size := by
  intro c_size
  have hlt := size_wireFormulaBounded_lt c.2.program (c_d * (Nat.log 2 c.1 + 1)) (c.2.outputs 0)
  have hlog := Nat.pow_log_le_add_one 2 c.1
  have hpow : 2 ^ (c_d * (Nat.log 2 c.1 + 1) + 1) ≤ 2 ^ (c_d + 1) * (c.1 + 1) ^ c_d := by
    calc 2 ^ (c_d * (Nat.log 2 c.1 + 1) + 1)
        = 2 ^ (c_d + 1) * (2 ^ Nat.log 2 c.1) ^ c_d := by
          rw [mul_add, mul_one, add_assoc, pow_add, pow_add, mul_comm c_d, pow_mul]
          ring
      _ ≤ 2 ^ (c_d + 1) * (c.1 + 1) ^ c_d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog _)
  exact hlt.le.trans (hpow.trans (Nat.mul_le_mul (le_max_left _ _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))))

private theorem length_encCircuit_le_of_size_pow {d_s : ℕ}
    (c : Σ n, Circuit signature n 1) (hsz : c.2.size ≤ (c.1 + 1) ^ d_s) :
    (Boolean.encCircuit 1 c).length ≤
      2 * c.1 + 1 + (2 * (c.1 + 1) ^ d_s * (23 + 8 * (c.1 + (c.1 + 1) ^ d_s)) + 1 +
        (2 * (c.1 + (c.1 + 1) ^ d_s) + 1)) := by
  have hcode := length_encCode_le c.2
  rw [Boolean.encCircuit_apply, length_encProd, encUnary_apply, List.length_replicate]
  have h1 : 2 * c.2.size * (23 + 8 * (c.1 + c.2.size)) ≤
      2 * (c.1 + 1) ^ d_s * (23 + 8 * (c.1 + (c.1 + 1) ^ d_s)) := by gcongr
  dsimp only
  omega

/-- **Polynomial-time bounded unfolding reduction from `Formula-SAT` to `NC¹`-`CircuitSAT`:**
superpolynomial-savings deterministic `Formula-SAT` on polynomial-size De Morgan formulas implies
`WilliamsNCAndPPoly.HasSuperpolySavingsNCSAT 1`. -/
theorem hasSuperpolySavingsNCSAT_one_of_fast_FormulaSAT
    (hSat : HasSuperpolySavingsFormulaSAT) :
    HasSuperpolySavingsNCSAT 1 := by
  intro d_s c_d
  let c_size : ℕ := max (2 ^ (c_d + 1)) c_d
  obtain ⟨decideSat, T_f, S_f, hO_f, hspec_f, htime_f⟩ := hSat c_size
  obtain ⟨T_u, S_u, hTu_poly, hSu_poly, hO_u⟩ :=
    (computableInPolyTime_unfoldBounded c_d).exists_computableInO
  obtain ⟨Cu, du, hCu⟩ := hTu_poly.exists_le
  have hcomp : ComputableInO (decideSat ∘ unfoldBounded c_d) (Boolean.encCircuit 1) encBool
      (fun c => T_u c + T_f (unfoldBounded c_d c))
      (fun c => S_u c + S_f (unfoldBounded c_d c)) :=
    hO_f.comp hO_u
  have hsz_uf (c : Σ n, Circuit signature n 1) :
      (unfoldBounded c_d c).2.size ≤ c_size * (c.1 + 1) ^ c_size :=
    size_unfoldBounded_le c_d c
  refine ⟨decideSat ∘ unfoldBounded c_d, _, _, hcomp, fun c _ hdep => ?_, fun a => ?_⟩
  · rw [pow_one] at hdep
    have hunf : (unfoldBounded c_d c).2 = c.2.toFormula 0 :=
      wireFormulaBounded_eq_wireFormula c.2.program _ _
        ((c.2.outputDepths_le_depth 0).trans hdep)
    rw [Function.comp_apply, hspec_f (unfoldBounded c_d c) (hsz_uf c), hunf, mem_CircuitSAT]
    change (∃ a : BitString c.1, (c.2.toFormula 0).eval interpretation a = true) ↔
      ∃ x : BitString c.1, c.2.eval interpretation x 0 = true
    exact exists_congr fun x => by rw [Circuit.eval_toFormula]
  · let E_bd (n : ℕ) : ℕ :=
      2 * n + 1 + (2 * (n + 1) ^ d_s * (23 + 8 * (n + (n + 1) ^ d_s)) + 1 +
        (2 * (n + (n + 1) ^ d_s) + 1))
    let P_u (n : ℕ) : ℕ := Cu * (E_bd n + 1) ^ du
    have hpoly_ev : ∀ᶠ n : ℕ in atTop, 2 * P_u n * (n + 1) ^ a + 2 * (n + 1) ^ a < 2 ^ n :=
      PolynomiallyBounded.eventually_lt_two_pow (by dsimp only [P_u, E_bd]; fun_prop)
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hpoly_ev
    obtain ⟨M₂, hM₂⟩ := htime_f (a + 1)
    refine ⟨max (max M₁ M₂) 1, fun c hMc hsz _ => ?_⟩
    have hcM₁ : M₁ ≤ c.1 := ((le_max_left M₁ M₂).trans (le_max_left _ 1)).trans hMc
    have hcM₂ : M₂ ≤ c.1 := ((le_max_right M₁ M₂).trans (le_max_left _ 1)).trans hMc
    have hc1 : 1 ≤ c.1 := (le_max_right _ 1).trans hMc
    have hTu_le : T_u c ≤ P_u c.1 :=
      (hCu c).trans (Nat.mul_le_mul_left Cu
        (Nat.pow_le_pow_left (Nat.add_le_add_right (length_encCircuit_le_of_size_pow c hsz) 1) du))
    have hTf_le := hM₂ (unfoldBounded c_d c) hcM₂ (hsz_uf c)
    have hpow_pos : 0 < (c.1 + 1) ^ a := Nat.pow_pos (Nat.succ_pos c.1)
    have hTf_mul : 2 * T_f (unfoldBounded c_d c) * (c.1 + 1) ^ a ≤ 2 ^ c.1 := by
      have h1 : T_f (unfoldBounded c_d c) * (c.1 + 1) ^ (a + 1) ≤ 2 ^ c.1 :=
        (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos c.1))).mp hTf_le
      have h2 : 2 * (c.1 + 1) ^ a ≤ (c.1 + 1) ^ (a + 1) := by
        rw [pow_succ]
        have : 2 ≤ c.1 + 1 := by omega
        nlinarith
      nlinarith
    have hTu_mul : 2 * T_u c * (c.1 + 1) ^ a ≤ 2 ^ c.1 := by
      have hlt := hM₁ c.1 hcM₁
      have h1 := Nat.mul_le_mul_right ((c.1 + 1) ^ a) (Nat.mul_le_mul_left 2 hTu_le)
      omega
    exact (Nat.le_div_iff_mul_le hpow_pos).mpr (by linarith)

/-- **Williams Formula-SAT-to-Lower-Bound Bridge (`E^NP ⊄ FormulaPoly`)**: superpolynomial-savings
deterministic `Formula-SAT` on polynomial-size De Morgan formulas implies `E^NP ⊄ FormulaPoly`
(`= NC¹`) without PCPs ([Williams2010], [Williams2014]). -/
theorem exists_mem_ENP_notMem_FormulaPoly_of_fast_FormulaSAT
    (hSat : HasSuperpolySavingsFormulaSAT) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ FormulaPoly := by
  obtain ⟨L, hL, hnot⟩ :=
    exists_mem_ENP_notMem_NC_of_fast_NC_SAT (k := 1) le_rfl
      (hasSuperpolySavingsNCSAT_one_of_fast_FormulaSAT hSat)
  exact ⟨L, hL, by rwa [FormulaPoly_eq_NC_one]⟩

/-- **Williams Formula-SAT-to-Lower-Bound Bridge (`NEXP ⊄ FormulaPoly`)**: superpolynomial-savings
deterministic `Formula-SAT` on polynomial-size De Morgan formulas implies `NEXP ⊄ FormulaPoly`
(`= NC¹`) without PCPs ([Williams2010], [Williams2014]). -/
theorem exists_mem_NEXP_notMem_FormulaPoly_of_fast_FormulaSAT
    (hSat : HasSuperpolySavingsFormulaSAT) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ FormulaPoly := by
  obtain ⟨L, hL, hnot⟩ :=
    exists_mem_NEXP_notMem_NC_of_fast_NC_SAT (k := 1) le_rfl
      (hasSuperpolySavingsNCSAT_one_of_fast_FormulaSAT hSat)
  exact ⟨L, hL, by rwa [FormulaPoly_eq_NC_one]⟩

/-- For `1 ≤ r` and any polynomially bounded `Q`, `Q n * 2 ^ Nat.nthRoot (r + 1) n ≤
2 ^ Nat.nthRoot r n` for all sufficiently large `n`. -/
private theorem eventually_poly_mul_two_pow_nthRoot_succ_le {r : ℕ} (hr : 1 ≤ r) {Q : ℕ → ℕ}
    (hQ : PolynomiallyBounded Q) :
    ∀ᶠ n : ℕ in atTop, Q n * 2 ^ Nat.nthRoot (r + 1) n ≤ 2 ^ Nat.nthRoot r n := by
  obtain ⟨Cq, dq, hCq⟩ := polynomiallyBounded_iff_le.mp hQ
  have hr_ne : r ≠ 0 := by omega
  have hr1_ne : r + 1 ≠ 0 := by omega
  have hexp_lt : ((r + 1 : ℝ)⁻¹) < ((r : ℝ)⁻¹) :=
    inv_strictAnti₀ (by positivity) (by norm_cast; omega)
  have hdiff_pos : 0 < (r : ℝ)⁻¹ - (r + 1 : ℝ)⁻¹ := sub_pos.mpr hexp_lt
  -- Part A: `(n : ℝ) ^ (1 / (r + 1)) ≤ (1 / 2) * (n : ℝ) ^ (1 / r)` eventually.
  have h1 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((r + 1 : ℝ)⁻¹) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ((r : ℝ)⁻¹) := by
    have htend := (tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmul : 2 * (n : ℝ) ^ ((r + 1 : ℝ)⁻¹) ≤ (n : ℝ) ^ ((r : ℝ)⁻¹) := by
      calc 2 * (n : ℝ) ^ ((r + 1 : ℝ)⁻¹)
          ≤ (n : ℝ) ^ ((r : ℝ)⁻¹ - (r + 1 : ℝ)⁻¹) * (n : ℝ) ^ ((r + 1 : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ ((r : ℝ)⁻¹) := by rw [← Real.rpow_add hn_pos, sub_add_cancel]
    linarith
  -- Part B: `Cq.size + dq * (Nat.log 2 (n + 1) + 1) + 1 ≤ (1 / 2) * (n : ℝ) ^ (1 / r)` eventually.
  have h2 : ∀ᶠ n : ℕ in atTop,
      ((Cq.size + dq * (Nat.log 2 (n + 1) + 1) + 1 : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ ((r : ℝ)⁻¹) := by
    have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 1 1 1
      (K := (2 * (Cq.size + dq + 1) : ℝ)) (by positivity) (by positivity : (0 : ℝ) < (r : ℝ)⁻¹)
    filter_upwards [hlog] with n hln
    rw [pow_one] at hln
    push_cast at hln ⊢
    have h1log : (1 : ℝ) ≤ (Nat.log 2 (n + 1) : ℝ) + 1 := by
      linarith [(Nat.cast_nonneg (Nat.log 2 (n + 1)) : (0 : ℝ) ≤ _)]
    nlinarith
  filter_upwards [h1, h2] with n hn1 hn2
  have hQ_pow := (hCq n).trans (mul_add_one_pow_le_two_pow_log Cq dq n)
  refine (Nat.mul_le_mul_right _ hQ_pow).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right two_pos ?_
  have ha_le : (Nat.nthRoot (r + 1) n : ℝ) ≤ (n : ℝ) ^ ((r + 1 : ℝ)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.cast_nthRoot_le_rpow (r + 1) n hr1_ne
  have hlt_r := Real.rpow_lt_natCast_nthRoot_add_one r n hr_ne
  have hreal :
      ((Cq.size + dq * (Nat.log 2 (n + 1) + 1) + Nat.nthRoot (r + 1) n : ℕ) : ℝ) <
        (Nat.nthRoot r n : ℝ) + 1 := by
    push_cast at hn2 ⊢
    linarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hreal)

/-- The prefix token list of a De Morgan formula has length `F.leafSize + F.size`. -/
theorem length_deMorgan_tokens {n : ℕ} (F : Formula signature n) :
    F.tokens.length = F.leafSize + F.size := by
  induction F with
  | input i => simp [Formula.tokens]
  | gate op args ih =>
      cases op with
      | const b => simp [Formula.tokens]
      | not =>
          simp only [Formula.tokens, List.length_cons, Formula.leafSize_gate, Formula.size_gate,
            Fin.sum_univ_one]
          have := ih 0
          omega
      | and =>
          simp only [Formula.tokens, List.length_cons, List.length_append, Formula.leafSize_gate,
            Formula.size_gate, Fin.sum_univ_two]
          have h0 := ih 0
          have h1 := ih 1
          omega
      | or =>
          simp only [Formula.tokens, List.length_cons, List.length_append, Formula.leafSize_gate,
            Formula.size_gate, Fin.sum_univ_two]
          have h0 := ih 0
          have h1 := ih 1
          omega

/-- Every `ComputableInO f encIn encOut T S` certificate yields a `ComputableInO f encIn encOut T T`
certificate: a multi-tape Turing machine running in time `t` visits at most `O(t + 1)` work-tape
cells and emits at most `t` output bits. -/
private theorem computableInO_space_le_time {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {T S : α → ℕ}
    (h : ComputableInO f encIn encOut T S) :
    ComputableInO f encIn encOut T T := by
  obtain ⟨c, hts⟩ := h.computableInBigO
  obtain ⟨k, hlin⟩ := hts.exists_space_linear
  refine ComputableInO.of_bounds hlin ((k + 1) * c + k + 1)
    (fun a => Nat.mul_le_mul_right _ (by nlinarith))
    (fun a => by
      have h1 : k * (c * (T a + 1)) + k ≤ (k * c + k) * (T a + 1) := by nlinarith
      exact h1.trans (Nat.mul_le_mul_right _ (by nlinarith)))
    fun a => (hlin.length_le a).trans (Nat.mul_le_mul_right _ (by nlinarith))

/-- **Polynomial-time bounded unfolding reduction from `Formula-CAPP` to `NC¹`-`CAPP`:**
subexponential deterministic white-box `Formula-CAPP` on polynomial-size De Morgan formulas implies
`WilliamsNCAndPPoly.HasForallSubexpNCCAPP 1`. -/
theorem hasForallSubexpNCCAPP_one_of_forall_subexp_FormulaCAPP
    (hCapp : HasForallSubexpFormulaCAPP) :
    HasForallSubexpNCCAPP 1 := by
  intro d_s c_d r_exp hr_exp
  let c_size : ℕ := max (2 ^ (c_d + 1)) c_d
  obtain ⟨approx, T_a, S_a, p, hp, hO_a, hspec_a⟩ := hCapp c_size (r_exp + 1) (by omega)
  obtain ⟨T_u, S_u, hTu_poly, hSu_poly, hO_u⟩ :=
    (computableInPolyTime_unfoldBounded c_d).exists_computableInO
  obtain ⟨Cu, du, hCu⟩ := hTu_poly.exists_le
  obtain ⟨Cp, dp, hCp⟩ := polynomiallyBounded_iff_le.mp hp
  have hcomp : ComputableInO (approx ∘ unfoldBounded c_d) (Boolean.encCircuit 1) encRat
      (fun c => T_u c + T_a (unfoldBounded c_d c))
      (fun c => T_u c + T_a (unfoldBounded c_d c)) :=
    computableInO_space_le_time (hO_a.comp hO_u)
  have hsz_uf (c : Σ n, Circuit signature n 1) :
      (unfoldBounded c_d c).2.size ≤ c_size * (c.1 + 1) ^ c_size :=
    size_unfoldBounded_le c_d c
  let E_bd (n : ℕ) : ℕ :=
    2 * n + 1 + (2 * (n + 1) ^ d_s * (23 + 8 * (n + (n + 1) ^ d_s)) + 1 +
      (2 * (n + (n + 1) ^ d_s) + 1))
  let P_u (n : ℕ) : ℕ := Cu * (E_bd n + 1) ^ du
  let F_len_bd (n : ℕ) : ℕ :=
    2 * n + 1 + (2 * (c_size * (n + 1) ^ c_size) + 1) * (2 * (n + 5) + 1)
  let Q (n : ℕ) : ℕ := P_u n + Cp * (F_len_bd n + 1) ^ dp
  have hQ_pb : PolynomiallyBounded Q := by dsimp only [Q, P_u, E_bd, F_len_bd]; fun_prop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_poly_mul_two_pow_nthRoot_succ_le hr_exp hQ_pb)
  let C_fin : ℕ := Q N₀ * 2 ^ N₀ + 1
  refine ⟨approx ∘ unfoldBounded c_d, fun c => T_u c + T_a (unfoldBounded c_d c), C_fin, hcomp,
    fun c hsz hdep => ?_⟩
  rw [pow_one] at hdep
  have hunf : (unfoldBounded c_d c).2 = c.2.toFormula 0 :=
    wireFormulaBounded_eq_wireFormula c.2.program _ _ ((c.2.outputDepths_le_depth 0).trans hdep)
  obtain ⟨herr, hTa⟩ := hspec_a (unfoldBounded c_d c) (hsz_uf c)
  constructor
  · rw [← Rat.cast_le (K := ℝ)]
    push_cast
    have hsat_eq :
        (Finset.univ.filter fun a : BitString c.1 =>
          (wireFormulaBounded c.2.program (c_d * (Nat.log 2 c.1 + 1))
            (c.2.outputs 0)).eval interpretation a = true).card =
        c.2.satCount interpretation := by
      rw [Circuit.satCount]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hunf' : wireFormulaBounded c.2.program (c_d * (Nat.log 2 c.1 + 1))
          (c.2.outputs 0) = c.2.toFormula 0 := hunf
      rw [hunf', Circuit.eval_toFormula]
    change |(approx (unfoldBounded c_d c) : ℝ) -
      ((Finset.univ.filter fun a : BitString c.1 =>
        (wireFormulaBounded c.2.program (c_d * (Nat.log 2 c.1 + 1))
          (c.2.outputs 0)).eval interpretation a = true).card : ℝ) / (2 ^ c.1 : ℝ)| ≤ 1 / 6 at herr
    simpa only [Function.comp_apply, hsat_eq] using herr
  · have hTu_le : T_u c ≤ P_u c.1 :=
      (hCu c).trans (Nat.mul_le_mul_left Cu
        (Nat.pow_le_pow_left (Nat.add_le_add_right (length_encCircuit_le_of_size_pow c hsz) 1) du))
    have hF_len : (encDeMorganFormula (unfoldBounded c_d c)).length ≤ F_len_bd c.1 := by
      change (encProd encUnary (encList encFormulaToken)
        (c.1, (unfoldBounded c_d c).2.tokens)).length ≤ F_len_bd c.1
      rw [length_encProd, encUnary_apply, List.length_replicate]
      have hmem_in : ∀ (F : Formula signature c.1) (w : ℕ),
          FormulaToken.input w ∈ F.tokens → w < c.1 := by
        intro F
        induction F with
        | input i =>
            intro w hw
            simp only [Formula.tokens, List.mem_singleton, FormulaToken.input.injEq] at hw
            exact hw ▸ i.isLt
        | gate op args ih =>
            intro w hw
            cases op with
            | const _ => simp [Formula.tokens] at hw
            | not =>
                simp only [Formula.tokens, List.mem_cons, reduceCtorEq, false_or] at hw
                exact ih 0 w hw
            | and | or =>
                simp only [Formula.tokens, List.mem_cons, reduceCtorEq, false_or,
                  List.mem_append] at hw
                rcases hw with h0 | h1
                · exact ih 0 w h0
                · exact ih 1 w h1
      have htok_le : ∀ tok ∈ (unfoldBounded c_d c).2.tokens,
          (encFormulaToken tok).length ≤ c.1 + 5 := by
        intro tok htok
        cases tok with
        | input w =>
            have := hmem_in _ w htok
            have := length_encNat_le_self w
            change (false :: true :: encNat w).length ≤ c.1 + 5
            simp only [List.length_cons]
            omega
        | const _ => change 3 ≤ c.1 + 5; omega
        | not => change 2 ≤ c.1 + 5; omega
        | and | or => change 3 ≤ c.1 + 5; omega
      have hlist := length_encList_le encFormulaToken (unfoldBounded c_d c).2.tokens htok_le
      have hlen_t :
          (unfoldBounded c_d c).2.tokens.length ≤ 2 * (c_size * (c.1 + 1) ^ c_size) + 1 := by
        rw [length_deMorgan_tokens]
        have hleaf : (unfoldBounded c_d c).2.leafSize ≤ (unfoldBounded c_d c).2.size + 1 := by
          simpa using (unfoldBounded c_d c).2.leafSize_le Boolean.arity_le_two
        have := hsz_uf c
        omega
      dsimp only [F_len_bd]
      have := Nat.mul_le_mul_right (2 * (c.1 + 5) + 1) hlen_t
      omega
    have hp_le : p ((encDeMorganFormula (unfoldBounded c_d c)).length) ≤
        Cp * (F_len_bd c.1 + 1) ^ dp :=
      (hCp _).trans (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left (by omega) dp))
    have htot_le :
        T_u c + T_a (unfoldBounded c_d c) ≤ Q c.1 * 2 ^ Nat.nthRoot (r_exp + 1) c.1 := by
      have h2pos : 1 ≤ 2 ^ Nat.nthRoot (r_exp + 1) c.1 := Nat.one_le_two_pow
      have hTa' : T_a (unfoldBounded c_d c) ≤
          2 ^ Nat.nthRoot (r_exp + 1) c.1 * (Cp * (F_len_bd c.1 + 1) ^ dp) :=
        hTa.trans (Nat.mul_le_mul_left _ hp_le)
      dsimp only [Q]
      nlinarith
    by_cases hbig : N₀ ≤ c.1
    · have hdom := htot_le.trans (hN₀ c.1 hbig)
      have : 1 ≤ C_fin := by dsimp only [C_fin]; omega
      nlinarith
    · have hQ_mono : Q c.1 ≤ Q N₀ := by
        have : c.1 ≤ N₀ := by omega
        dsimp only [Q, P_u, E_bd, F_len_bd]
        gcongr
      have hnr_le : Nat.nthRoot (r_exp + 1) c.1 ≤ N₀ :=
        ((Nat.le_self_pow (by omega : r_exp + 1 ≠ 0) _).trans
          (Nat.pow_nthRoot_le (n := r_exp + 1) (a := c.1) (Or.inl (by omega)))).trans (by omega)
      have hsmall := Nat.mul_le_mul hQ_mono (Nat.pow_le_pow_right two_pos hnr_le)
      dsimp only [C_fin]
      omega

/-- **Williams–IKW Formula-CAPP-to-Lower-Bound Bridge (`NEXP ⊄ FormulaPoly`)**: subexponential
deterministic white-box `Formula-CAPP` on polynomial-size De Morgan formulas implies
`NEXP ⊄ FormulaPoly` (`= NC¹`) without PCPs ([ImpagliazzoKabanetsWigderson2002],
[Williams2014]). -/
theorem exists_mem_NEXP_notMem_FormulaPoly_of_forall_subexp_FormulaCAPP
    (hCapp : HasForallSubexpFormulaCAPP) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ FormulaPoly := by
  obtain ⟨L, hL, hnot⟩ :=
    exists_mem_NEXP_notMem_NC_of_forall_subexp_NC_CAPP (k := 1) le_rfl
      (hasForallSubexpNCCAPP_one_of_forall_subexp_FormulaCAPP hCapp)
  exact ⟨L, hL, by rwa [FormulaPoly_eq_NC_one]⟩

end FormulaPolyWilliams

end Cslib.Circuits.Boolean
