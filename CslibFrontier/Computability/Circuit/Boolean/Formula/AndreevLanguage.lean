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
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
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
* A 21-instruction `Turing.CounterProgram` with 8 registers bounded by `N + 1` places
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

/-- 21-instruction counter program evaluating `andreevWordEval` on an input bitstring `w` with all
8 registers bounded by `w.length + 1`:
- `r0 = N` (length of `w`)
- `r1 = b = Nat.log 2 (N / 2)`
- `r2 = p = 2 ^ b`
- `r3 = m = (N - p) / b`
- `r4 = j` (outer block counter counting down `b .. 0`)
- `r5 = idx` (accumulated `b`-bit truth-table index via Horner's rule)
- `r6 = t` (inner block counter counting down `m .. 0`)
- `r7 = par` (current block parity in `{0, 1}`). -/
private def andreevCounterProgram : CounterProgram where
  code :=
    [ read (reg 0) 1 1 2,
      assign 0 (add (reg 0) (const 1)) 0,
      lt (reg 0) (const 8) 20 3,
      assign 2 (const 1) 4,
      lt (div (reg 0) (const 2)) (mul (const 2) (reg 2)) 7 5,
      assign 2 (mul (const 2) (reg 2)) 6,
      assign 1 (add (reg 1) (const 1)) 4,
      assign 3 (div (sub (reg 0) (reg 2)) (reg 1)) 8,
      assign 4 (reg 1) 9,
      lt (const 0) (reg 4) 10 18,
      assign 4 (sub (reg 4) (const 1)) 11,
      assign 6 (reg 3) 12,
      assign 7 (const 0) 13,
      lt (const 0) (reg 6) 14 17,
      assign 6 (sub (reg 6) (const 1)) 15,
      read (add (reg 2) (add (mul (reg 4) (reg 3)) (reg 6))) 16 13 13,
      assign 7 (sub (const 1) (reg 7)) 13,
      assign 5 (add (mul (const 2) (reg 5)) (reg 7)) 9,
      read (reg 5) 19 20 20,
      halt [true],
      halt [false] ]
  registers := 8

/-- Partial parity of the first `t` positions of block `j` in `w`. -/
private def blockParPrefix (p m : ℕ) (w : List Bool) (j : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => blockParPrefix p m w j t ^^ w.getD (p + (j * m + t)) false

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
    rw [blockParPrefix, ih (by omega), Finset.filter_fin_lt_succ hk, parityOn_insert (by simp),
      hval, Bool.xor_comm]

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
    rw [idxPrefix, ih (by omega), Finset.filter_fin_lt_succ hk, Finset.sum_insert (by simp),
      ← blockParPrefix_eq_parity w ⟨k, hk⟩, add_comm]

/-- **`andreevLanguage ∈ L`** (deterministic logarithmic space on canonical `MultiTapeTM`),
witnessed by the 8-register counter program `andreevCounterProgram`. -/
theorem andreevLanguage_mem_L : (andreevLanguage : Set (List Bool)) ∈ L encBits := by
  refine ⟨andreevWordEval, andreevCounterProgram.computableInLogSpace_of_reaches 1 fun w => ?_,
    fun _ => Iff.rfl⟩
  simp only [pow_one, encBits_apply]
  set N := w.length
  let R := andreevCounterProgram.Reaches w (andreevCounterProgram.Running (N + 1))
  let rec hscan : ∀ d ≤ N,
      R ⟨0, [N - d, 0, 0, 0, 0, 0, 0, 0]⟩ ⟨2, [N, 0, 0, 0, 0, 0, 0, 0]⟩
    | 0, _ => by
      simp only [Nat.sub_zero]
      cp_step [show w[N]? = none from List.getElem?_eq_none le_rfl]
    | d + 1, hd => by
      have hget? : w[N - (d + 1)]? = some w[N - (d + 1)] := List.getElem?_eq_getElem (by omega)
      refine (by cases hbit : w[N - (d + 1)] <;> cp_step [hget?, hbit] :
        R _ ⟨1, [N - (d + 1), 0, 0, 0, 0, 0, 0, 0]⟩).trans ?_
      cp_step [show N - (d + 1) + 1 = N - d by omega]
      exact hscan d (by omega)
  change ∃ s, R ⟨0, [0, 0, 0, 0, 0, 0, 0, 0]⟩ s ∧ _
  by_cases hlt8 : N < 8
  · refine ⟨⟨20, [N, 0, 0, 0, 0, 0, 0, 0]⟩,
      (by simpa only [Nat.sub_self] using hscan N le_rfl : R _ _).trans ?_,
      by rw [andreevWordEval, ite_eq_left hlt8]; rfl, by simp⟩
    cp_step [hlt8]
  · set b := Nat.log 2 (N / 2)
    set p := 2 ^ b
    set m := (N - p) / b
    have hp_le : p ≤ N / 2 := Nat.pow_log_le_self 2 (by omega)
    have hlt_2p : N / 2 < 2 * p := (pow_succ' 2 _).symm ▸ Nat.lt_pow_succ_log_self one_lt_two _
    have hb_le_p : b ≤ p := b.lt_two_pow_self.le
    have hm_le : m ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hbm_le : b * m ≤ N - p := Nat.mul_div_le (N - p) b
    let rec hlogLoop : ∀ d ≤ b,
        R ⟨4, [N, b - d, 2 ^ (b - d), 0, 0, 0, 0, 0]⟩ ⟨7, [N, b, p, 0, 0, 0, 0, 0]⟩
      | 0, _ => by
        simp only [Nat.sub_zero]
        cp_step [hlt_2p]
      | d + 1, hd => by
        have hsub : b - (d + 1) + 1 = b - d := by omega
        have h2d : 2 ^ (b - d) ≤ p := Nat.pow_le_pow_right two_pos (Nat.sub_le b d)
        have h2k : 2 * 2 ^ (b - (d + 1)) ≤ p := (pow_succ' 2 _).symm ▸ hsub.symm ▸ h2d
        iterate 3 cp_step [← pow_succ', hsub]
        exact hlogLoop d (by omega)
    let rec hinner (j idx : ℕ) (hjb : j < b) (hidx : idx ≤ p) : ∀ d ≤ m, ∀ acc : Bool,
        R ⟨13, [N, b, p, m, j, idx, d, acc.toNat]⟩
          ⟨17, [N, b, p, m, j, idx, 0, (acc ^^ blockParPrefix p m w j d).toNat]⟩
      | 0, _, acc => by
        have := Bool.toNat_le acc
        cp_step [blockParPrefix, Bool.xor_false]
      | d + 1, hd, acc => by
        have hjm : j * m + m ≤ b * m := Nat.succ_mul j m ▸ Nat.mul_le_mul_right m hjb
        have hget? := List.getElem?_eq_getElem (by omega : p + (j * m + d) < N)
        have hacc := Bool.toNat_le acc
        have hih := (show ((acc ^^ w[p + (j * m + d)]) ^^ blockParPrefix p m w j d) =
            (acc ^^ blockParPrefix p m w j (d + 1)) by
          rw [blockParPrefix, List.getD_eq_getElem?_getD, hget?, Option.getD_some,
            Bool.xor_assoc, Bool.xor_comm w[p + (j * m + d)]]) ▸
          hinner j idx hjb hidx d (by omega) (acc ^^ w[p + (j * m + d)])
        iterate 2 cp_step [Nat.add_sub_cancel]
        cases hbit : w[p + (j * m + d)]
        · simp only [hbit, Bool.xor_false] at hih
          cp_step [hget?, hbit]
        · simp only [hbit] at hih
          cp_step [hget?, hbit]
          cp_step [show 1 - acc.toNat = (acc ^^ true).toNat by cases acc <;> rfl]
    let rec houter : ∀ d ≤ b, ∀ acc r7, acc < 2 ^ (b - d) → r7 ≤ 1 →
        ∃ r7' ≤ 1, R ⟨9, [N, b, p, m, d, acc, 0, r7]⟩
          ⟨18, [N, b, p, m, 0, acc * 2 ^ d + idxPrefix b m w d, 0, r7']⟩
      | 0, _, acc, r7, hacc, hr7 => by
        have : acc ≤ p := hacc.le.trans (Nat.pow_le_pow_right two_pos (Nat.sub_le b 0))
        exact ⟨r7, hr7, by cp_step [pow_zero, mul_one, idxPrefix, add_zero]⟩
      | d + 1, hd, acc, r7, hacc, hr7 => by
        have hacc_le : acc ≤ p := hacc.le.trans (Nat.pow_le_pow_right two_pos (Nat.sub_le b _))
        have hpar := Bool.toNat_le (blockParPrefix p m w d m)
        have hpow := (pow_succ' 2 (b - (d + 1))).symm.trans
          (congrArg (2 ^ ·) (by omega : b - (d + 1) + 1 = b - d))
        have hacc' : 2 * acc + (blockParPrefix p m w d m).toNat < 2 ^ (b - d) := by omega
        have := hacc'.le.trans (Nat.pow_le_pow_right two_pos (Nat.sub_le b d))
        obtain ⟨r7', hr7', hih⟩ := houter d (by omega) _ _ hacc' hpar
        refine ⟨r7', hr7', ?_⟩
        iterate 4 cp_step [Nat.add_sub_cancel]
        refine (by simpa only [Bool.false_xor, Bool.toNat_false] using
          (hinner d acc (by omega) hacc_le m le_rfl false) : R _ _).trans ?_
        cp_step [← show (2 * acc + (blockParPrefix p m w d m).toNat) * 2 ^ d + idxPrefix b m w d =
          acc * 2 ^ (d + 1) + idxPrefix b m w (d + 1) by grind [idxPrefix, pow_succ']]
    obtain ⟨r7', hr7', houter0⟩ := houter b le_rfl 0 0 (by simp) (Nat.zero_le _)
    set idx := idxPrefix b m w b
    have hidx_lt : idx < N := (idxPrefix_lt_two_pow b m w b).trans_le (by omega)
    simp only [zero_mul, zero_add] at houter0
    refine ⟨⟨if w[idx] then 19 else 20, [N, b, p, m, 0, idx, 0, r7']⟩, ?_, ?_, by simp; omega⟩
    · refine (by simpa only [Nat.sub_self] using hscan N le_rfl : R _ _).trans ?_
      iterate 2 cp_step [hlt8]
      refine (by simpa only [Nat.sub_self, pow_zero] using hlogLoop b le_rfl : R _ _).trans ?_
      iterate 2 cp_step
      refine houter0.trans ?_
      cases hbit : w[idx] <;> cp_step [List.getElem?_eq_getElem hidx_lt, hbit, Bool.false_eq_true]
    · rw [andreevWordEval, ite_eq_right hlt8]
      dsimp only
      rw [andreev, andreevTableIndex, Fin.val_castAdd, ← idxPrefix_eq_equivFin b m w,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      cases w[idx] <;> rfl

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
