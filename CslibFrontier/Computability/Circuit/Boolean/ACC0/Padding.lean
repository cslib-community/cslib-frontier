/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Padding.Language
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Complexity.Classes.Padding.NondeterministicExponential

/-!
# Constant-depth classes and `ACC⁰` are closed under unpadding

The slice of a language `A` at length `n` is a projection (`Cslib.Circuits.Boolean.substitute`) of
the slice of the polynomially padded language `Cslib.Complexity.polynomialPadded A k` at length
`2 * n + 1 + (n + 1) ^ k`, and any constant-depth class `ConstDepth I` over a basis containing
unbounded fan-in `AC⁰` is closed under projections to polynomially many inputs
(`Cslib.Circuits.Boolean.ConstDepth.of_substitute`): the framed word
`delimit x ++ 1 ^ ((n + 1) ^ k)` reads each bit of `x` once and every other input is a constant.
Hence every such `ConstDepth I` (in particular `ACC⁰` and `TC⁰`) is closed under unpadding
(`Cslib.Circuits.Boolean.ConstDepth.of_polynomialPadded_mem`,
`Cslib.Circuits.Boolean.mem_ACC0_of_polynomialPadded_mem`).

Composing with `Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow_nthRoot` lifts
`NTIME (2 ^ Nat.nthRoot t n) ⊆ ConstDepth I` to `NEXP ⊆ ConstDepth I`
(`Cslib.Circuits.Boolean.NEXP_subset_constDepth_of_NTIME_two_pow_nthRoot_subset`), and
specializing to `ACC⁰` and `t = 1` gives
`Cslib.Circuits.Boolean.NEXP_subset_ACC0_of_NTIME_two_pow_subset_ACC0` ([Williams2014],
Theorem 1.1).

## Main results

* `Cslib.Circuits.Boolean.ConstDepth.of_polynomialPadded_mem`: any `ConstDepth I` extending
  unbounded `AC⁰` is closed under polynomial unpadding.
* `Cslib.Circuits.Boolean.NEXP_subset_constDepth_of_NTIME_two_pow_nthRoot_subset`:
  `NTIME (2 ^ Nat.nthRoot t n) ⊆ ConstDepth I` implies `NEXP ⊆ ConstDepth I`.
* `Cslib.Circuits.Boolean.mem_ACC0_of_polynomialPadded_mem`: if the padded language of `A` is in
  `ACC⁰`, then `A` is in `ACC⁰`.
* `Cslib.Circuits.Boolean.NEXP_subset_ACC0_of_NTIME_two_pow_subset_ACC0`: if
  `NTIME (2 ^ n) ⊆ ACC⁰`, then `NEXP ⊆ ACC⁰`.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version, Theorem 1.1]
  [Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Unpadding -/

/-- The projection feeding the padded word `delimit x ++ 1 ^ L` from `x`: the markers and the
terminator of the frame and the padding are constants, and the odd positions below `2 * n` read the
bits of `x`. It is `frameWiring n L` followed by fixing the last `L` inputs to `true`. -/
private def paddingSubstitution (n L : ℕ) : Fin (2 * n + 1 + L) → Fin n ⊕ Bool := fun j =>
  (frameWiring n L j).elim (appendInputs fun _ => true) .inr

private theorem ofFn_substitute_paddingSubstitution (n L : ℕ) (x : Fin n → Bool) :
    List.ofFn (substitute (paddingSubstitution n L) x) =
      delimit (List.ofFn x) ++ List.replicate L true := by
  unfold paddingSubstitution
  rw [substitute_bind, substitute_appendInputs, ofFn_substitute_frameWiring, List.ofFn_const]

/-- **Any `ConstDepth I` extending unbounded `AC⁰` is closed under polynomial unpadding.** If the
polynomially padded language of `A` lies in `ConstDepth I`, then so does `A`: the slice of `A` at
length `n` is obtained from the padded slice at length `2 * n + 1 + (n + 1) ^ k` via
`ConstDepth.of_substitute`. -/
theorem ConstDepth.of_polynomialPadded_mem {σ : Signature} (φ : Unbounded.signature.Hom σ)
    {I : Interpretation σ Bool} [φ.Preserves Unbounded.interpretation I]
    {A : Language Bool} {k : ℕ}
    (h : (polynomialPadded (A : Set (List Bool)) k : Language Bool) ∈ ConstDepth I) :
    A ∈ ConstDepth I := by
  refine ConstDepth.of_substitute φ
    (N := fun n => 2 * n + 1 + (n + 1) ^ k) (by fun_prop)
    (fun n => paddingSubstitution n ((n + 1) ^ k)) (fun n x => ?_) h
  rw [Bool.eq_iff_iff]
  refine Language.slice_eq_true_iff.trans (Iff.trans ?_ Language.slice_eq_true_iff.symm)
  rw [ofFn_substitute_paddingSubstitution]
  exact (delimit_append_replicate_mem_polynomialPadded_iff (by simp)).symm

/-- **`NTIME (2 ^ Nat.nthRoot t n) ⊆ ConstDepth I` implies `NEXP ⊆ ConstDepth I`** for any
`t ≥ 1` and any constant-depth basis extending unbounded `AC⁰`. -/
theorem NEXP_subset_constDepth_of_NTIME_two_pow_nthRoot_subset {σ : Signature}
    (φ : Unbounded.signature.Hom σ) {I : Interpretation σ Bool}
    [φ.Preserves Unbounded.interpretation I] {t : ℕ} (ht : 1 ≤ t)
    (h : ∀ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) → L ∈ ConstDepth I) :
    ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ ConstDepth I := by
  intro L hL
  obtain ⟨k, hk⟩ := mem_NEXP_iff.1 hL
  have hk' : (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ n ^ (k + 1)) :=
    NTIME_mono_of_le_mul_add (C := 2) (fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : 2 ^ 0 ^ k ≤ 2 := by
          rcases Nat.eq_zero_or_pos k with rfl | hk0 <;> simp [*]
        omega
      · have : 2 ^ n ^ k ≤ 2 ^ n ^ (k + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hn (by omega))
        omega) hk
  exact ConstDepth.of_polynomialPadded_mem φ
    (h _ (polynomialPadded_mem_NTIME_two_pow_nthRoot (by omega) ht hk'))

/-- **`ACC⁰` is closed under unpadding.** If the polynomially padded language of `A` is in `ACC⁰`,
then so is `A`. -/
theorem mem_ACC0_of_polynomialPadded_mem {A : Language Bool} {k : ℕ}
    (h : (polynomialPadded (A : Set (List Bool)) k : Language Bool) ∈ ACC0) : A ∈ ACC0 := by
  obtain ⟨q, hq, hM⟩ := mem_ACC0_iff.1 h
  exact mem_ACC0_iff.2 ⟨q, hq, ConstDepth.of_polynomialPadded_mem Unbounded.toExt hM⟩

/-- **`NTIME (2 ^ n) ⊆ ACC⁰` implies `NEXP ⊆ ACC⁰`.** A language `L` in `NEXP` is in
`NTIME (2 ^ (n ^ (k + 1)))` for some `k`; its padded language with exponent `k + 2` is in
`NTIME (2 ^ n)` (`polynomialPadded_mem_NTIME_two_pow`), hence in `ACC⁰`, and so is `L`
(`mem_ACC0_of_polynomialPadded_mem`). -/
theorem NEXP_subset_ACC0_of_NTIME_two_pow_subset_ACC0
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ n) → L ∈ ACC0) :
    ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ ACC0 := by
  intro L hL
  obtain ⟨k, hk⟩ := mem_NEXP_iff.1 hL
  have hk' : (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ n ^ (k + 1)) :=
    NTIME_mono_of_le_mul_add (C := 2) (fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : 2 ^ 0 ^ k ≤ 2 := by
          rcases Nat.eq_zero_or_pos k with rfl | hk0 <;> simp [*]
        omega
      · have : 2 ^ n ^ k ≤ 2 ^ n ^ (k + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hn (by omega))
        omega) hk
  exact mem_ACC0_of_polynomialPadded_mem
    (h _ (polynomialPadded_mem_NTIME_two_pow (by omega) hk'))

end Cslib.Circuits.Boolean
