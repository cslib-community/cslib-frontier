/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.ParityHalvingAC0.AC0Ceiling
public import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat
public import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `QNC⁰/qpoly` and 2-round `QNC⁰` vs. `AC⁰` separation via Parity Halving

This module formalizes an unconditional separation between shallow quantum circuits (`QNC⁰/qpoly`
with a `GHZ` advice state, and 2-round advice-free `QNC⁰` using the depth-3 1D poor man's cat
state, accepting with exact probability `1`) and classical constant-depth polynomial-size
unbounded-fan-in circuits (`AC⁰` / `RAC⁰`, achieving average winning probability at most `1 / 2 + ε`
for every constant depth `d`, polynomially bounded size `S`, and fixed `ε > 0`) for the **Parity
Halving** search problem [WattsKothariSchaefferTal2019], [GrierSchaeffer2020]: given an even-weight
input `x : BitString n` supported on a subset `I ⊆ Fin n`, output `y : BitString n` whose parity
equals `(weight x / 2) % 2`.

## Proof outline

The core `m`-bit `AC⁰` average-case ceiling (`parityHalving_mbit_ac0_avg_win_le`) and Stage 3
affine ceiling (`card_agree_affine_parityHalving_le`) live in
`CslibFrontier.Computability.Circuit.Quantum.ParityHalvingAC0.AC0Ceiling` (backed by the Stage 2–3
read-once restriction and Fourier helpers in
`CslibFrontier.Computability.Circuit.Quantum.ParityHalvingAC0.Internal.ReadOnceRestriction`). This
module completes the separation in three stages:

1. **Subset domains and finite/randomized `AC⁰` ceilings**: restricting any `n`-input `AC⁰` circuit
   to `I ⊆ Fin n` yields `parityHalving_ac0_avg_win_le` and
   `parityHalving_randomized_ac0_avg_win_le`.
2. **Asymptotic `AC⁰` ceiling and exact-circuit impossibility**: instantiating
   `parityHalving_ac0_avg_win_le` with `s = (log₂ n)² + 2` and `B = 2^(3 ⌊log₂ n / 4⌋)` gives
   `parityHalving_ac0_asymptotic_ceiling` (`≤ 1 / 2 + ε` on any subset `I` with `2 * #I ≥ n`) and
   `parityHalving_ac0_not_exact`.
3. **Shallow quantum upper bounds & headline separations**: instantiating `PoorMansCat` at `p = 2`
   with `parityHalvingPhase = (1, i)` gives exact acceptance probability `1` for both `QNC⁰/qpoly`
   (depth `2`, arity `≤ 2`, `pGHzState 2 n`) and 2-round advice-free `QNC⁰` (Round 1 depth `3`,
   arity `≤ 2`; Round 2 depth `2`, arity `≤ 2`, `n ≤ 2 * #(I z)`), yielding the unconditional
   separations `parityHalving_qnc0QPoly_vs_ac0` and `parityHalving_twoRoundQNC0_vs_twoRoundAC0`.

## Main results

* `Cslib.Quantum.parityHalving_ac0_avg_win_le` and
  `Cslib.Quantum.parityHalving_randomized_ac0_avg_win_le`: finite and randomized `AC⁰` ceilings on
  subsets `I ⊆ Fin n`.
* `Cslib.Quantum.parityHalving_ac0_asymptotic_ceiling`: asymptotic `1 / 2 + ε` ceiling for `AC⁰`
  circuits on subsets of size `≥ n / 2`.
* `Cslib.Quantum.parityHalving_ac0_not_exact`: no constant-depth polynomial-size `AC⁰` family
  solves Parity Halving exactly on subsets of size `≥ n / 2`.
* `Cslib.Quantum.parityHalving_qnc0QPoly_accepts_eq_one` and
  `Cslib.Quantum.parityHalving_twoRoundQNC0_accepts_eq_one`: exact probability-`1` shallow quantum
  protocols.
* `Cslib.Quantum.parityHalving_qnc0QPoly_vs_ac0` and
  `Cslib.Quantum.parityHalving_twoRoundQNC0_vs_twoRoundAC0`: unconditional `QNC⁰/qpoly` vs. `AC⁰`
  and 2-round `QNC⁰` vs. 2-round `AC⁰` separations.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [A. B. Watts, R. Kothari, L. Schaeffer, A. Tal, *Exponential separation between shallow quantum
  circuits and unbounded fan-in shallow classical circuits*][WattsKothariSchaefferTal2019]
* [D. Grier, L. Schaeffer, *Interactive shallow Clifford circuits: quantum advantage against NC¹
  and beyond*][GrierSchaeffer2020]
-/

public section

namespace Cslib.Quantum

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### 1. Subset support, circuit restriction, and finite/randomized `AC⁰` ceilings -/

/-- The even-weight bit strings of length `n` supported on `I : Finset (Fin n)`. -/
@[expose] def evenSupported {n : ℕ} (I : Finset (Fin n)) : Finset (BitString n) :=
  Finset.univ.filter fun x => supportedOn I x ∧ parity n x = false

/-- There are `2 ^ (I.card - 1)` even-weight bit strings supported on any nonempty `I`. -/
theorem card_evenSupported {n : ℕ} {I : Finset (Fin n)} (hI : 1 ≤ I.card) :
    (evenSupported I).card = 2 ^ (I.card - 1) := by
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  rw [← card_filter_parity_eq_false hI]
  refine Finset.card_nbij' (fun x => fun j : Fin I.card => x (e j).val) (embedSupport I e)
    (fun x hx => ?_) (fun w hw => ?_) (fun x hx => ?_) (fun w _ => ?_)
  · obtain ⟨hsup, hpar⟩ := (Finset.mem_filter.1 hx).2
    have hback : embedSupport I e (fun j => x (e j).val) = x := by
      funext i
      by_cases hi : i ∈ I
      · simp only [embedSupport, dite_eq_left hi, Equiv.apply_symm_apply]
      · simp only [embedSupport, dite_eq_right hi]
        cases hxi : x i
        · rfl
        · exact absurd (hsup i hxi) hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← parity_embedSupport I e, hback, hpar]
  · have hpar := (Finset.mem_filter.1 hw).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, supportedOn_embedSupport I e w,
      (parity_embedSupport I e w).trans hpar⟩
  · obtain ⟨hsup, -⟩ := (Finset.mem_filter.1 hx).2
    funext i
    by_cases hi : i ∈ I
    · simp only [embedSupport, dite_eq_left hi, Equiv.apply_symm_apply]
    · simp only [embedSupport, dite_eq_right hi]
      cases hxi : x i
      · rfl
      · exact absurd (hsup i hxi) hi
  · funext j
    simp only [embedSupport, dite_eq_left (e j).property, Subtype.eta, Equiv.symm_apply_apply]

/-- Average-case winning probability of `f : BitString n → BitString n` on Parity Halving over
uniform even-weight inputs supported on `I`. -/
@[expose] noncomputable def parityHalvingAvgWin {n : ℕ} (I : Finset (Fin n))
    (f : BitString n → BitString n) : ℝ :=
  (((evenSupported I).filter fun x => parityHalvingAccepts n x (f x)).card : ℝ) /
    ((evenSupported I).card : ℝ)

/-- `parityHalvingAvgWin` is always at most `1`. -/
theorem parityHalvingAvgWin_le_one {n : ℕ} (I : Finset (Fin n))
    (f : BitString n → BitString n) : parityHalvingAvgWin I f ≤ 1 := by
  unfold parityHalvingAvgWin
  rcases Nat.eq_zero_or_pos (evenSupported I).card with h0 | hpos
  · simp only [h0, Nat.cast_zero, div_zero, zero_le_one]
  · rw [div_le_one (Nat.cast_pos.2 hpos)]
    exact Nat.cast_le.2 (Finset.card_filter_le _ _)

/-- Restrict an `n`-input unbounded fan-in circuit `C` to the coordinates in `I` (enumerated by
`e : Fin I.card ≃ I`), hardwiring all coordinates outside `I` to `false` via a single constant
gate. -/
private def restrictUnboundedCircuitToSubset {n r : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (C : Cslib.Circuits.Circuit Unbounded.signature n r) :
    Cslib.Circuits.Circuit Unbounded.signature I.card r :=
  let sel : Fin n → Fin (I.card + 1) := fun i =>
    if h : i ∈ I then Fin.castAdd 1 (e.symm ⟨i, h⟩) else Fin.last I.card
  let prep : Cslib.Circuits.Circuit Unbounded.signature I.card (I.card + 1) :=
    (Cslib.Circuits.Circuit.wiring Unbounded.signature id).append
      (Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) false)
  C.comp ((Cslib.Circuits.Circuit.wiring Unbounded.signature sel).comp prep)

private theorem eval_restrictUnboundedCircuitToSubset {n r : ℕ} (I : Finset (Fin n))
    (e : Fin I.card ≃ I)
    (C : Cslib.Circuits.Circuit Unbounded.signature n r) (w : BitString I.card) :
    (restrictUnboundedCircuitToSubset I e C).eval Unbounded.interpretation w =
      C.eval Unbounded.interpretation (embedSupport I e w) := by
  unfold restrictUnboundedCircuitToSubset
  simp only [Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring,
    Cslib.Circuits.Circuit.eval_append]
  congr 1
  funext i
  by_cases hi : i ∈ I
  · simp only [Function.comp_apply, dite_eq_left hi, Fin.append_left, id_eq, embedSupport]
  · simp only [Function.comp_apply, dite_eq_right hi, embedSupport]
    have hlast : Fin.last I.card = Fin.natAdd I.card (0 : Fin 1) := Fin.ext (by simp)
    rw [hlast, Fin.append_right, Unbounded.eval_constCircuit]

private theorem size_restrictUnboundedCircuitToSubset {n r : ℕ} (I : Finset (Fin n))
    (e : Fin I.card ≃ I) (C : Cslib.Circuits.Circuit Unbounded.signature n r) :
    (restrictUnboundedCircuitToSubset I e C).size = C.size + 1 := by
  unfold restrictUnboundedCircuitToSubset
  simp only [Cslib.Circuits.Circuit.size_comp, Cslib.Circuits.Circuit.size_wiring,
    Cslib.Circuits.Circuit.size_append, Unbounded.size_constCircuit, zero_add]
  omega

private theorem depth_restrictUnboundedCircuitToSubset_le {n r : ℕ} (I : Finset (Fin n))
    (e : Fin I.card ≃ I) (C : Cslib.Circuits.Circuit Unbounded.signature n r) :
    (restrictUnboundedCircuitToSubset I e C).depth ≤ C.depth + 1 := by
  unfold restrictUnboundedCircuitToSubset
  refine (Cslib.Circuits.Circuit.depth_comp_le _ _).trans ?_
  have h1 := Cslib.Circuits.Circuit.depth_comp_le
    (Cslib.Circuits.Circuit.wiring Unbounded.signature
      (fun i : Fin n => if h : i ∈ I then Fin.castAdd 1 (e.symm ⟨i, h⟩) else Fin.last I.card))
    ((Cslib.Circuits.Circuit.wiring Unbounded.signature id).append
      (Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) false))
  have h2 := Cslib.Circuits.Circuit.depth_append_le
    (Cslib.Circuits.Circuit.wiring Unbounded.signature (inputCount := I.card) id)
    (Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) false)
  have h3 := Unbounded.depth_constCircuit_le (n := I.card)
    (φ := Signature.Hom.id Unbounded.signature) false
  rw [Cslib.Circuits.Circuit.depth_wiring] at h1 h2
  omega

private theorem card_filter_evenSupported_eq {n : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (f : BitString n → BitString n) :
    ((evenSupported I).filter fun x => parityHalvingAccepts n x (f x)).card =
      (Finset.univ.filter fun w : BitString I.card =>
        parity I.card w = false ∧
        parity n (f (embedSupport I e w)) = decide ((BitString.weight w / 2) % 2 = 1)).card := by
  refine Finset.card_nbij' (fun x => fun j : Fin I.card => x (e j).val) (embedSupport I e)
    (fun x hx => ?_) (fun w hw => ?_) (fun x hx => ?_) (fun w _ => ?_)
  · obtain ⟨hxE, hacc⟩ := Finset.mem_filter.1 hx
    obtain ⟨hsup, hpar⟩ := (Finset.mem_filter.1 hxE).2
    have hback : embedSupport I e (fun j => x (e j).val) = x := by
      funext i
      by_cases hi : i ∈ I
      · simp only [embedSupport, dite_eq_left hi, Equiv.apply_symm_apply]
      · simp only [embedSupport, dite_eq_right hi]
        cases hxi : x i
        · rfl
        · exact absurd (hsup i hxi) hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← parity_embedSupport I e, hback, hpar]
    · rw [hback, ← weight_embedSupport I e, hback]
      exact hacc
  · obtain ⟨hpar, hacc⟩ := (Finset.mem_filter.1 hw).2
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      supportedOn_embedSupport I e w, (parity_embedSupport I e w).trans hpar⟩, ?_⟩
    unfold parityHalvingAccepts
    rw [weight_embedSupport I e w]
    exact hacc
  · obtain ⟨hxE, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨hsup, -⟩ := (Finset.mem_filter.1 hxE).2
    funext i
    by_cases hi : i ∈ I
    · simp only [embedSupport, dite_eq_left hi, Equiv.apply_symm_apply]
    · simp only [embedSupport, dite_eq_right hi]
      cases hxi : x i
      · rfl
      · exact absurd (hsup i hxi) hi
  · funext j
    simp only [embedSupport, dite_eq_left (e j).property, Subtype.eta, Equiv.symm_apply_apply]

/-- **Finite average-case ceiling for `AC⁰` on Parity Halving over any subset `I ⊆ Fin n`**:
for any unbounded fan-in circuit `C` of size `C.size` and depth `C.depth`, any subset `I` of size
`m = I.card`, and parameters `s ≥ 2`, `B ≥ 2`, `K ≥ 1` with `s * (16 * s + 1) ^ (C.depth + 1) ≤ m`
and `2 * B * K ≤ m / (16 * s + 1) ^ (C.depth + 1)`, the uniform average winning probability on
`evenSupported I` is bounded explicitly. -/
theorem parityHalving_ac0_avg_win_le {n s B K : ℕ}
    (I : Finset (Fin n)) (C : Cslib.Circuits.Circuit Unbounded.signature n n)
    (hs : 2 ≤ s) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hm : s * (16 * s + 1) ^ (C.depth + 1) ≤ I.card)
    (hBK : 2 * B * K ≤ I.card / (16 * s + 1) ^ (C.depth + 1)) :
    parityHalvingAvgWin I (C.eval Unbounded.interpretation) ≤
      1 / 2 + (Real.sqrt 2)⁻¹ ^ K + ((C.size + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s +
        (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
        4 * (B : ℝ) / ((I.card / (16 * s + 1) ^ (C.depth + 1) : ℕ) : ℝ) := by
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let C' := restrictUnboundedCircuitToSubset I e C
  have hI1 : 1 ≤ I.card := by
    have : 1 ≤ (16 * s + 1) ^ (C.depth + 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hd : C'.depth ≤ C.depth + 1 := depth_restrictUnboundedCircuitToSubset_le I e C
  have hsize : C'.size = C.size + 1 := size_restrictUnboundedCircuitToSubset I e C
  have hm' : s * (16 * s + 1) ^ C'.depth ≤ I.card :=
    (Nat.mul_le_mul_left s (Nat.pow_le_pow_right (by omega) hd)).trans hm
  have hdiv_le : I.card / (16 * s + 1) ^ (C.depth + 1) ≤ I.card / (16 * s + 1) ^ C'.depth :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) hd) (Nat.pow_pos (by omega))
  have hBK' : 2 * B * K ≤ I.card / (16 * s + 1) ^ C'.depth := hBK.trans hdiv_le
  have hmain := parityHalving_mbit_ac0_avg_win_le C' hs hB hK hm' hBK'
  have heval_eq : parityHalvingAvgWin I (C.eval Unbounded.interpretation) =
      ((Finset.univ.filter fun w : BitString I.card =>
        parity I.card w = false ∧
        parity n (C'.eval Unbounded.interpretation w) =
          decide ((BitString.weight w / 2) % 2 = 1)).card : ℝ) / (2 ^ (I.card - 1) : ℝ) := by
    unfold parityHalvingAvgWin
    rw [card_evenSupported hI1, card_filter_evenSupported_eq I e]
    simp only [C', eval_restrictUnboundedCircuitToSubset, Nat.cast_pow, Nat.cast_ofNat]
  rw [heval_eq]
  refine hmain.trans ?_
  rw [hsize]
  have hpos_div : 0 < I.card / (16 * s + 1) ^ (C.depth + 1) := by nlinarith
  have hdiv_inv : 4 * (B : ℝ) / ((I.card / (16 * s + 1) ^ C'.depth : ℕ) : ℝ) ≤
      4 * (B : ℝ) / ((I.card / (16 * s + 1) ^ (C.depth + 1) : ℕ) : ℝ) := by
    gcongr
  linarith

/-- **Randomized / 2-round `AC⁰` convex-mixture averaging**: if every outcome `ω : Ω` selects a
subset `I ω ⊆ Fin n` of size at least `m` and an `AC⁰` circuit `C ω` of depth `≤ d` and size `≤ S`,
then any convex mixture of their Parity Halving win probabilities obeys the same finite ceiling.
This covers both 1-round randomized `AC⁰` and 2-round randomized `AC⁰` (where Round 1 selects a
monochromatic subset `I ω` of size `≥ m`). -/
theorem parityHalving_randomized_ac0_avg_win_le {Ω : Type*} [Fintype Ω] {n m d S s B K : ℕ}
    (w : Ω → ℝ) (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1)
    (I : Ω → Finset (Fin n)) (hI : ∀ ω, m ≤ (I ω).card)
    (C : Ω → Cslib.Circuits.Circuit Unbounded.signature n n)
    (hdepth : ∀ ω, (C ω).depth ≤ d) (hsize : ∀ ω, (C ω).size ≤ S)
    (hs : 2 ≤ s) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hm : s * (16 * s + 1) ^ (d + 1) ≤ m)
    (hBK : 2 * B * K ≤ m / (16 * s + 1) ^ (d + 1)) :
    ∑ ω, w ω * parityHalvingAvgWin (I ω) ((C ω).eval Unbounded.interpretation) ≤
      1 / 2 + (Real.sqrt 2)⁻¹ ^ K + ((S + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s +
        (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
        4 * (B : ℝ) / ((m / (16 * s + 1) ^ (d + 1) : ℕ) : ℝ) := by
  set ceiling := 1 / 2 + (Real.sqrt 2)⁻¹ ^ K + ((S + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s +
    (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 +
    4 * (B : ℝ) / ((m / (16 * s + 1) ^ (d + 1) : ℕ) : ℝ)
  have hpoint (ω : Ω) :
      parityHalvingAvgWin (I ω) ((C ω).eval Unbounded.interpretation) ≤ ceiling := by
    have hd_pow : (16 * s + 1) ^ ((C ω).depth + 1) ≤ (16 * s + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (hdepth ω) 1)
    have hmω : s * (16 * s + 1) ^ ((C ω).depth + 1) ≤ (I ω).card :=
      ((Nat.mul_le_mul_left s hd_pow).trans hm).trans (hI ω)
    have hdiv_le : m / (16 * s + 1) ^ (d + 1) ≤ (I ω).card / (16 * s + 1) ^ ((C ω).depth + 1) :=
      (Nat.div_le_div_right (hI ω)).trans (Nat.div_le_div_left hd_pow (Nat.pow_pos (by omega)))
    have hBKω : 2 * B * K ≤ (I ω).card / (16 * s + 1) ^ ((C ω).depth + 1) := hBK.trans hdiv_le
    have h1 := parityHalving_ac0_avg_win_le (I ω) (C ω) hs hB hK hmω hBKω
    have hsz : (((C ω).size + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s ≤ ((S + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s := by
      gcongr
      exact hsize ω
    have hpos_div : 0 < m / (16 * s + 1) ^ (d + 1) := by nlinarith
    have hdiv_inv : 4 * (B : ℝ) / (((I ω).card / (16 * s + 1) ^ ((C ω).depth + 1) : ℕ) : ℝ) ≤
        4 * (B : ℝ) / ((m / (16 * s + 1) ^ (d + 1) : ℕ) : ℝ) := by
      gcongr
    dsimp only [ceiling]
    linarith
  calc ∑ ω, w ω * parityHalvingAvgWin (I ω) ((C ω).eval Unbounded.interpretation)
      ≤ ∑ ω, w ω * ceiling :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) (hw_nonneg ω)
    _ = ceiling := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-! ### 2. Asymptotic `AC⁰` / randomized `AC⁰` ceiling and exact-circuit impossibility -/

private theorem exists_pow_inv_sqrt_two_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ (Real.sqrt 2)⁻¹ ^ K < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (ε⁻¹)
  refine ⟨2 * (M + 1), by omega, ?_⟩
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hpow : ((Real.sqrt 2)⁻¹ : ℝ) ^ (2 * (M + 1)) = ((2 : ℝ) ^ (M + 1))⁻¹ := by
    rw [pow_mul, hsq, inv_pow]
  rw [hpow, inv_lt_comm₀ (by positivity) hε]
  have h2M : (M : ℝ) < (2 : ℝ) ^ (M + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := M)).trans
      (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self M))
  linarith

private theorem exists_nat_two_pow_inv_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, (1 : ℝ) / (2 : ℝ) ^ M < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (ε⁻¹)
  refine ⟨M, ?_⟩
  rw [one_div, inv_lt_comm₀ (by positivity) hε]
  have h2M : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self (n := M)
  linarith

private theorem div_lt_quarter_of_mul_le {a b Cε : ℕ} {ε : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hCε : 4 / ε < (Cε : ℝ))
    (hle : (Cε + 1) * a ≤ b) :
    (a : ℝ) / (b : ℝ) < ε / 4 := by
  have hb : 0 < b := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos Cε) ha) hle
  have hR : ((Cε : ℝ) + 1) * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
  have hlt : (4 / ε) * (a : ℝ) < (b : ℝ) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (Nat.cast_pos.2 ha)) hR
  rw [div_lt_iff₀ (Nat.cast_pos.2 hb)]
  have h := mul_lt_mul_of_pos_left hlt hε
  rw [← mul_assoc, mul_div_cancel₀ _ hε.ne'] at h
  linarith

/-- **Asymptotic `AC⁰` / `RAC⁰` / 2-round `AC⁰` ceiling for Parity Halving**: for any constant
depth `d`, any polynomially bounded size function `S`, and any `ε > 0`, there exists `n₀` such that
for every `n ≥ n₀`, every subset `I ⊆ Fin n` with `2 * I.card ≥ n`, and every `AC⁰` circuit `C` of
depth `≤ d` and size `≤ S n`, `parityHalvingAvgWin I (C.eval Unbounded.interpretation) ≤ 1 / 2 + ε`
(and hence the same holds for any convex mixture / randomized / 2-round `AC⁰` protocol). -/
theorem parityHalving_ac0_asymptotic_ceiling (d : ℕ) {S : ℕ → ℕ} (hS : PolynomiallyBounded S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (I : Finset (Fin n)), n ≤ 2 * I.card →
      ∀ (C : Cslib.Circuits.Circuit Unbounded.signature n n), C.depth ≤ d → C.size ≤ S n →
        parityHalvingAvgWin I (C.eval Unbounded.interpretation) ≤ 1 / 2 + ε := by
  obtain ⟨K, hK1, hKlt⟩ := exists_pow_inv_sqrt_two_lt (by linarith : (0 : ℝ) < ε / 4)
  obtain ⟨M, hMlt⟩ := exists_nat_two_pow_inv_lt (by linarith : (0 : ℝ) < ε / 4)
  obtain ⟨C₀, r, hSbound⟩ := polynomiallyBounded_iff_le.1 hS
  obtain ⟨Cε, hCε⟩ := exists_nat_gt (4 / ε)
  have hpoly : PolynomiallyBounded fun u =>
      (2 * (4 * u + 3) ^ 2 + 16 * (K + Cε + 1)) * (16 * ((4 * u + 3) ^ 2 + 2) + 1) ^ (d + 1) +
        (Cε + 1) * ((4 * u + 3) ^ 2 + 2) ^ 2 := by fun_prop
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hpoly.eventually_lt_two_pow
  set t₀ := max (max (4 * u₀ + 4) (C₀ + r + M + 4)) 16
  refine ⟨2 ^ t₀, fun n hn I hI C hCd hCs => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos t₀) hn
  set t := Nat.log 2 n
  have ht_ge : t₀ ≤ t := by
    simpa only [Nat.log_pow (by omega : 1 < 2)] using Nat.log_mono_right (b := 2) hn
  have h2t_le : 2 ^ t ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hn_lt : n < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by omega) n
  set u := t / 4
  set s := t ^ 2 + 2
  set B := 2 ^ (3 * u)
  set Q := (16 * s + 1) ^ (d + 1)
  have hs_le_u : s ≤ (4 * u + 3) ^ 2 + 2 :=
    Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) 2
  have hQ_le : Q ≤ (16 * ((4 * u + 3) ^ 2 + 2) + 1) ^ (d + 1) :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hs_le_u) 1) (d + 1)
  have hpu : (2 * (4 * u + 3) ^ 2 + 16 * (K + Cε + 1)) * Q + (Cε + 1) * s ^ 2 < 2 ^ u :=
    (Nat.add_le_add (Nat.mul_le_mul_left _ hQ_le)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs_le_u 2))).trans_lt (hu₀ u (by omega))
  have h2m_ge : 2 ^ (4 * u) ≤ 2 * I.card :=
    ((Nat.pow_le_pow_right (by omega) (by omega : 4 * u ≤ t)).trans h2t_le).trans hI
  have hI_div_ge : 8 * (K + Cε + 1) * B ≤ I.card / Q := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))]
    have h4u : 2 ^ (4 * u) = 2 ^ u * B :=
      (congrArg (2 ^ ·) (by omega : 4 * u = u + 3 * u)).trans (pow_add 2 u (3 * u))
    have h16Q : 16 * (K + Cε + 1) * Q ≤ 2 ^ u :=
      (Nat.mul_le_mul_right Q (by omega)).trans (Nat.le_of_lt (Nat.lt_of_add_right_lt hpu))
    exact Nat.le_of_mul_le_mul_left
      (((show 2 * (8 * (K + Cε + 1) * B * Q) = 16 * (K + Cε + 1) * Q * B by ring).trans_le
        (Nat.mul_le_mul_right B h16Q)).trans (h4u ▸ h2m_ge)) (by omega)
  have hs_le_m : s * Q ≤ I.card := by
    have h9 : 9 ≤ (4 * u + 3) ^ 2 := Nat.pow_le_pow_left (by omega : 3 ≤ 4 * u + 3) 2
    have hsQ : s * Q ≤ 2 ^ u :=
      (Nat.mul_le_mul_right Q (by omega)).trans (Nat.le_of_lt (Nat.lt_of_add_right_lt hpu))
    have h2u : 2 * 2 ^ u ≤ 2 ^ (4 * u) :=
      (pow_succ' 2 u).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_left 2 hsQ).trans (h2u.trans h2m_ge)) (by omega)
  have hd_pow : (16 * s + 1) ^ (C.depth + 1) ≤ Q :=
    Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hCd 1)
  have hdiv_C : I.card / Q ≤ I.card / (16 * s + 1) ^ (C.depth + 1) :=
    Nat.div_le_div_left hd_pow (Nat.pow_pos (by omega))
  have hBK : 2 * B * K ≤ I.card / Q :=
    ((show 2 * B * K = 2 * K * B by ring).trans_le
      (Nat.mul_le_mul_right B (by omega))).trans hI_div_ge
  have hB2 : 2 ≤ B :=
    (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ 3 * u))
  have hmain := parityHalving_ac0_avg_win_le I C (by omega) hB2 hK1
    ((Nat.mul_le_mul_left s hd_pow).trans hs_le_m) (hBK.trans hdiv_C)
  have hterm2 : ((C.size + 1 : ℕ) : ℝ) / (2 : ℝ) ^ s < ε / 4 := by
    have hSn : C.size + 1 ≤ (C₀ + 1) * (n + 1) ^ r := by
      rw [add_mul, one_mul]
      exact Nat.add_le_add (hCs.trans (hSbound n)) (Nat.one_le_pow r (n + 1) (by omega))
    have hpow_le : (C.size + 1) * 2 ^ M ≤ 2 ^ s := by
      have htC : C₀ + r + M + 4 ≤ t :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht_ge
      have htr : t * (r + 1) ≤ t * t := Nat.mul_le_mul_left t (by omega)
      calc (C.size + 1) * 2 ^ M
          ≤ (C₀ + 1) * (n + 1) ^ r * 2 ^ M := Nat.mul_le_mul_right _ hSn
        _ ≤ 2 ^ (C₀ + 1) * (2 ^ (t + 1)) ^ r * 2 ^ M :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul Nat.lt_two_pow_self.le
              (Nat.pow_le_pow_left hn_lt r))
        _ = 2 ^ (C₀ + 1 + (t + 1) * r + M) := by rw [← pow_mul, ← pow_add, ← pow_add]
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega)
            (by linarith [htr, show s = t * t + 2 from congrArg (· + 2) (sq t)])
    refine lt_of_le_of_lt ?_ hMlt
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hpow_le
  have hterm3 : (n * s ^ 2 : ℝ) / (B : ℝ) ^ 2 < ε / 4 := by
    have hprod : (Cε + 1) * (n * s ^ 2) ≤ B ^ 2 := by
      have hB2_eq : B ^ 2 = 2 ^ (5 * u) * 2 ^ u :=
        (pow_mul 2 (3 * u) 2).symm.trans
          ((congrArg (2 ^ ·) (by omega : 3 * u * 2 = 5 * u + u)).trans (pow_add 2 (5 * u) u))
      rw [hB2_eq]
      calc (Cε + 1) * (n * s ^ 2) = n * ((Cε + 1) * s ^ 2) := by ring
        _ ≤ 2 ^ (5 * u) * 2 ^ u := Nat.mul_le_mul
            (hn_lt.le.trans (Nat.pow_le_pow_right (by omega) (by omega : t + 1 ≤ 5 * u))) (by omega)
    simpa only [Nat.cast_mul, Nat.cast_pow] using
      div_lt_quarter_of_mul_le hε (Nat.mul_pos hn_pos (Nat.pow_pos (by omega))) hCε hprod
  have hterm4 : 4 * (B : ℝ) / ((I.card / (16 * s + 1) ^ (C.depth + 1) : ℕ) : ℝ) < ε / 4 := by
    have hposQ : 0 < I.card / Q :=
      lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hI_div_ge
    have hle_nat : (Cε + 1) * (4 * B) ≤ I.card / Q :=
      ((show (Cε + 1) * (4 * B) = 4 * (Cε + 1) * B by ring).trans_le
        (Nat.mul_le_mul_right B (by omega))).trans hI_div_ge
    refine (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.2 hposQ)
      (Nat.cast_le.2 hdiv_C)).trans_lt ?_
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      div_lt_quarter_of_mul_le hε (by omega) hCε hle_nat
  linarith

/-- **Exact-circuit impossibility corollary**: no constant-depth, polynomially bounded `AC⁰`
circuit family solves Parity Halving with probability `1` on subsets of size `≥ n / 2` for all
sufficiently large `n`. -/
theorem parityHalving_ac0_not_exact (d : ℕ) {S : ℕ → ℕ} (hS : PolynomiallyBounded S) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (I : Finset (Fin n)), n ≤ 2 * I.card →
      ∀ (C : Cslib.Circuits.Circuit Unbounded.signature n n), C.depth ≤ d → C.size ≤ S n →
        ∃ x ∈ evenSupported I, ¬ parityHalvingAccepts n x (C.eval Unbounded.interpretation x) := by
  obtain ⟨n₀, hn₀⟩ := parityHalving_ac0_asymptotic_ceiling d hS (ε := 1 / 4) (by norm_num)
  refine ⟨max n₀ 2, fun n hn I hI C hCd hCs => ?_⟩
  have hwin := hn₀ n (le_trans (le_max_left _ _) hn) I hI C hCd hCs
  have hI1 : 1 ≤ I.card := by omega
  by_contra hall
  push Not at hall
  have hfilt : (evenSupported I).filter (fun x =>
      parityHalvingAccepts n x (C.eval Unbounded.interpretation x)) = evenSupported I :=
    Finset.filter_true_of_mem hall
  have hpos : (0 : ℝ) < ((evenSupported I).card : ℝ) := by
    rw [card_evenSupported hI1]
    positivity
  have heq1 : parityHalvingAvgWin I (C.eval Unbounded.interpretation) = 1 := by
    unfold parityHalvingAvgWin
    rw [hfilt, div_self hpos.ne']
  linarith

/-! ### 3. Shallow quantum upper bounds (`QNC⁰/qpoly` & 2-round `QNC⁰`) and separations -/

/-- Phase table `0 ↦ 1, 1 ↦ i` (the controlled-`S` phase) used by the shallow quantum Parity
Halving circuit. -/
private noncomputable def parityHalvingPhase : Fin 2 → ℂ :=
  fun a => if a = 0 then 1 else Complex.I

private theorem norm_parityHalvingPhase (a : Fin 2) : ‖parityHalvingPhase a‖ = 1 := by
  fin_cases a
  · change ‖if (0 : Fin 2) = 0 then (1 : ℂ) else Complex.I‖ = 1
    simp only [↓reduceIte, norm_one]
  · change ‖if (1 : Fin 2) = 0 then (1 : ℂ) else Complex.I‖ = 1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right h10, Complex.norm_I]

/-- Depth-2, arity-`≤ 2`, input-independent coherent Round-2 circuit for `n`-bit Parity Halving
(controlled-`S` layer followed by `H` layer on the `n` data qubits). -/
noncomputable def parityHalvingRound2LayeredCircuit (n : ℕ) :
    List (List (PlacedGate (n + n * Nat.clog 2 2))) :=
  catPhaseQftLayeredCircuit 2 n (by omega) parityHalvingPhase norm_parityHalvingPhase

/-- Flattened Round-2 circuit for `n`-bit Parity Halving. -/
noncomputable abbrev parityHalvingRound2Circuit (n : ℕ) :
    Circuit (n + n * Nat.clog 2 2) :=
  (parityHalvingRound2LayeredCircuit n).flatten

/-- Extract the `n`-bit Parity Halving output string from the `n` data qubits of Round 2. -/
@[expose] def parityHalvingOutput (n : ℕ) (u : Fin (n + n * Nat.clog 2 2) → Bool) : BitString n :=
  fun i =>
    (u ∘ round2DataEmb 2 n) (regEmb n (Nat.clog 2 2) i ⟨0, by
      rw [clog_two_two]
      omega⟩)

/-- The Round-2 Parity Halving circuit has depth `2`. -/
theorem parityHalvingRound2LayeredCircuit_depth (n : ℕ) :
    (parityHalvingRound2LayeredCircuit n).length = 2 :=
  catPhaseQftLayeredCircuit_depth 2 n (by omega) parityHalvingPhase norm_parityHalvingPhase

/-- Every layer of the Round-2 Parity Halving circuit acts on disjoint wires. -/
theorem parityHalvingRound2LayeredCircuit_disjoint (n : ℕ) :
    ∀ L ∈ parityHalvingRound2LayeredCircuit n, IsDisjointLayer L :=
  catPhaseQftLayeredCircuit_disjoint 2 n (by omega) parityHalvingPhase norm_parityHalvingPhase

/-- Every gate of the Round-2 Parity Halving circuit has arity at most `2`. -/
theorem parityHalvingRound2LayeredCircuit_arity (n : ℕ) :
    ∀ L ∈ parityHalvingRound2LayeredCircuit n, ∀ g ∈ L, g.arity ≤ 2 := by
  intro L hL g hg
  have h := catPhaseQftLayeredCircuit_arity 2 n (by omega) parityHalvingPhase
    norm_parityHalvingPhase L hL g hg
  exact h.trans (by rw [clog_two_two])

/-- Monochromatic subset `I(z) ⊆ Fin n` of size `≥ n / 2` determined by Round-1 bond outcomes
`z : Fin (n - 1) → Fin 2`. -/
noncomputable def parityHalvingMonoSubset (n : ℕ) (z : Fin (n - 1) → Fin 2) : Finset (Fin n) :=
  let c := (exists_monochromatic_subset (prefixSum 2 n (by omega) z)).choose
  Finset.univ.filter fun i => prefixSum 2 n (by omega) z i = c

/-- The monochromatic subset `parityHalvingMonoSubset n z` contains at least half of all `n`
coordinates. -/
theorem card_parityHalvingMonoSubset (n : ℕ) (z : Fin (n - 1) → Fin 2) :
    n ≤ 2 * (parityHalvingMonoSubset n z).card := by
  unfold parityHalvingMonoSubset
  have h := (exists_monochromatic_subset (prefixSum 2 n (by omega) z)).choose_spec
  simpa only [Fintype.card_fin] using h

private theorem parityHalving_shiftedCat_accepts_eq_one {n : ℕ} (hn : 1 ≤ n)
    (s : Fin n → Fin 2) (c : Fin 2) (x : BitString n)
    (hx_sup : ∀ i, x i = true → s i = c) (hx_even : parity n x = false) :
    measureProb
      (Circuit.eval (parityHalvingRound2Circuit n) (tensorInputState x (shiftedCatState 2 n s)))
      (Finset.univ.filter fun u => parityHalvingAccepts n x (parityHalvingOutput n u)) = 1 := by
  let b : Bool := decide ((BitString.weight x / 2) % 2 = 1)
  have hmeas := catPhaseQft_two_measure_parity n hn parityHalvingPhase norm_parityHalvingPhase
    s c x hx_sup b
  have hfilt : (Finset.univ.filter fun u => parityHalvingAccepts n x (parityHalvingOutput n u)) =
      Finset.univ.filter fun u =>
        parity n (fun i => (u ∘ round2DataEmb 2 n)
          (regEmb n (Nat.clog 2 2) i ⟨0, by
            rw [clog_two_two]
            omega⟩)) = b := rfl
  rw [hfilt, show parityHalvingRound2Circuit n =
    catPhaseQftCircuit 2 n (by omega) parityHalvingPhase norm_parityHalvingPhase from rfl, hmeas]
  have hpar0 : BitString.weight x % 2 = 0 := by
    have : decide (BitString.weight x % 2 = 1) = false := hx_even
    rw [decide_eq_false_iff_not] at this
    omega
  have hw2 : BitString.weight x = 2 * (BitString.weight x / 2) := by omega
  have hIpow : (parityHalvingPhase 1) ^ (BitString.weight x) =
      if b = true then (-1 : ℂ) else 1 := by
    have hp1 : parityHalvingPhase 1 = Complex.I := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [parityHalvingPhase, ite_eq_right h10]
    rw [hp1, hw2, pow_mul, Complex.I_sq]
    rcases Nat.mod_two_eq_zero_or_one (BitString.weight x / 2) with h0 | h1
    · have hb : b = false := by
        simp only [b, h0, decide_eq_false_iff_not]
        omega
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Even.neg_one_pow (Nat.even_iff.2 h0)
    · have hb : b = true := by simp only [b, h1, decide_eq_true_eq]
      rw [hb]
      simp only [↓reduceIte]
      exact Odd.neg_one_pow (Nat.odd_iff.2 h1)
  have hp0 : parityHalvingPhase 0 = 1 := by simp only [parityHalvingPhase, ↓reduceIte]
  rw [hp0, one_pow, hIpow]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · norm_num
  · have h2 : (1 : ℂ) + -1 * -1 = (2 : ℂ) := by ring
    rw [h2]
    norm_num

/-- **Exact `QNC⁰/qpoly` upper bound for Parity Halving**: starting from `|x⟩ ⊗ |GHZ_n⟩`, the
single input-independent depth-2 arity-`≤ 2` coherent circuit `parityHalvingRound2LayeredCircuit n`
accepts every even-weight `x : BitString n` (`1 ≤ n`) with exact probability `1`. -/
theorem parityHalving_qnc0QPoly_accepts_eq_one {n : ℕ} (hn : 1 ≤ n)
    (x : BitString n) (hx_even : parity n x = false) :
    measureProb
      (Circuit.eval (parityHalvingRound2Circuit n)
        (tensorInputState x (pGHzState 2 n (by omega))))
      (Finset.univ.filter fun u => parityHalvingAccepts n x (parityHalvingOutput n u)) = 1 :=
  parityHalving_shiftedCat_accepts_eq_one hn (fun _ => 0) 0 x (fun _ _ => rfl) hx_even

/-- **Exact 2-round advice-free `QNC⁰` upper bound for Parity Halving**: starting from `|0⟩`,
Round 1 (`poorMansCatLayeredCircuit 2 n`, depth `3`, arity `≤ 2`, disjoint) produces every bond
outcome `z : Fin (n - 1) → Fin 2` with exact uniform probability `2^{-(n-1)}` and normalized
post-measurement state `shiftedCatState 2 n (prefixSum 2 n (by omega) z)`; on the monochromatic
subset `parityHalvingMonoSubset n z` (size `≥ n / 2`), Round 2
(`parityHalvingRound2LayeredCircuit n`, depth `2`, arity `≤ 2`, disjoint) accepts EVERY
`x ∈ evenSupported (parityHalvingMonoSubset n z)` with exact probability `1`. -/
theorem parityHalving_twoRoundQNC0_accepts_eq_one {n : ℕ} (hn : 1 ≤ n)
    (z : Fin (n - 1) → Fin 2) :
    measureProb (Circuit.run (poorMansCatCircuit 2 n (by omega)) (fun _ => false))
        (Finset.univ.filter fun u =>
          u ∘ catBondEmb 2 n = encodeRegs (n - 1) (Nat.clog 2 2) fun j => (z j).val) =
        ((2 : ℝ) ^ (n - 1))⁻¹ ∧
      ((Real.sqrt ((2 : ℝ) ^ (n - 1)) : ℂ)) •
        postDataState 2 n (Circuit.run (poorMansCatCircuit 2 n (by omega)) (fun _ => false))
          (encodeRegs (n - 1) (Nat.clog 2 2) fun j => (z j).val) =
        shiftedCatState 2 n (prefixSum 2 n (by omega) z) ∧
      n ≤ 2 * (parityHalvingMonoSubset n z).card ∧
      ∀ x ∈ evenSupported (parityHalvingMonoSubset n z),
        measureProb
          (Circuit.eval (parityHalvingRound2Circuit n)
            (tensorInputState x (shiftedCatState 2 n (prefixSum 2 n (by omega) z))))
          (Finset.univ.filter fun u => parityHalvingAccepts n x (parityHalvingOutput n u)) = 1 := by
  refine ⟨poorMansCat_bondProb_eq 2 n (by omega) hn z,
    poorMansCat_postDataState 2 n (by omega) hn z,
    card_parityHalvingMonoSubset n z, fun x hx => ?_⟩
  obtain ⟨hsup, heven⟩ := (Finset.mem_filter.1 hx).2
  let c := (exists_monochromatic_subset (prefixSum 2 n (by omega) z)).choose
  exact parityHalving_shiftedCat_accepts_eq_one hn (prefixSum 2 n (by omega) z) c x
    (fun i hxi => (Finset.mem_filter.1 (hsup i hxi)).2) heven

/-- **Headline Separation (`QNC⁰/qpoly` vs. `AC⁰` / `RAC⁰`, Parity Halving)**: for every classical
depth `d`, polynomially bounded size `S`, and `ε > 0`, for all sufficiently large `n`:
1. The single input-independent depth-2, arity-`≤ 2`, wire-disjoint `QNC⁰/qpoly` circuit
   `parityHalvingRound2LayeredCircuit n` with unit-norm `n`-qubit advice `pGHzState 2 n` accepts
   every even-weight input `x : BitString n` with exact probability `1`;
2. Every deterministic or randomized `AC⁰` circuit of depth `≤ d` and size `≤ S n` achieves average
   winning probability at most `1 / 2 + ε` over uniform even-weight inputs. -/
theorem parityHalving_qnc0QPoly_vs_ac0 (d : ℕ) {S : ℕ → ℕ} (hS : PolynomiallyBounded S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      ((parityHalvingRound2LayeredCircuit n).length = 2 ∧
        (∀ L ∈ parityHalvingRound2LayeredCircuit n, IsDisjointLayer L) ∧
        (∀ L ∈ parityHalvingRound2LayeredCircuit n, ∀ g ∈ L, g.arity ≤ 2) ∧
        ‖pGHzState 2 n (by omega)‖ = 1 ∧
        ∀ x ∈ evenSupported (Finset.univ : Finset (Fin n)),
          measureProb
            (Circuit.eval (parityHalvingRound2Circuit n)
              (tensorInputState x (pGHzState 2 n (by omega))))
            (Finset.univ.filter fun u =>
              parityHalvingAccepts n x (parityHalvingOutput n u)) = 1) ∧
      (∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ),
        (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
        ∀ (C : Ω → Cslib.Circuits.Circuit Unbounded.signature n n),
        (∀ ω, (C ω).depth ≤ d) → (∀ ω, (C ω).size ≤ S n) →
          ∑ ω, w ω * parityHalvingAvgWin (Finset.univ : Finset (Fin n))
            ((C ω).eval Unbounded.interpretation) ≤ 1 / 2 + ε) := by
  obtain ⟨n₀, hn₀⟩ := parityHalving_ac0_asymptotic_ceiling d hS hε
  refine ⟨max n₀ 1, le_max_right _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  refine ⟨⟨parityHalvingRound2LayeredCircuit_depth n,
    parityHalvingRound2LayeredCircuit_disjoint n,
    parityHalvingRound2LayeredCircuit_arity n,
    norm_pGHzState 2 n (by omega) hn1,
    fun x hx => parityHalving_qnc0QPoly_accepts_eq_one hn1 x (Finset.mem_filter.1 hx).2.2⟩,
    fun w hw_nn hw_sum C hCd hCs => ?_⟩
  have huniv : n ≤ 2 * (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  calc ∑ ω, w ω * parityHalvingAvgWin (Finset.univ : Finset (Fin n))
          ((C ω).eval Unbounded.interpretation)
      ≤ ∑ ω, w ω * (1 / 2 + ε) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hn₀ n hn0 Finset.univ huniv (C ω) (hCd ω) (hCs ω)) (hw_nn ω)
    _ = 1 / 2 + ε := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- **Headline Separation (2-Round Advice-Free `QNC⁰` vs. 2-Round `AC⁰` / `RAC⁰`, Parity Halving)**:
for every classical depth `d`, polynomially bounded size `S`, and `ε > 0`, for all sufficiently
large `n`:
1. The 2-round advice-free `QNC⁰` protocol starting from `|0⟩` (Round 1 depth `3`, arity `≤ 2`;
   Round 2 depth `2`, arity `≤ 2`, all layers disjoint) prepares on every bond outcome `z` (uniform
   probability `2^{-(n-1)}`) a monochromatic subset `parityHalvingMonoSubset n z` of size `≥ n / 2`
   and accepts every even-weight input supported on it with exact probability `1`;
2. Every 2-round deterministic or randomized `AC⁰` protocol (any mixture of depth-`≤ d`,
   size-`≤ S n` circuits on subsets of size `≥ n / 2`) achieves expected winning probability at
   most `1 / 2 + ε`. -/
theorem parityHalving_twoRoundQNC0_vs_twoRoundAC0 (d : ℕ) {S : ℕ → ℕ}
    (hS : PolynomiallyBounded S) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      ((poorMansCatLayeredCircuit 2 n (by omega)).length = 3 ∧
        (∀ L ∈ poorMansCatLayeredCircuit 2 n (by omega), IsDisjointLayer L) ∧
        (∀ L ∈ poorMansCatLayeredCircuit 2 n (by omega), ∀ g ∈ L, g.arity ≤ 2) ∧
        (parityHalvingRound2LayeredCircuit n).length = 2 ∧
        (∀ L ∈ parityHalvingRound2LayeredCircuit n, IsDisjointLayer L) ∧
        (∀ L ∈ parityHalvingRound2LayeredCircuit n, ∀ g ∈ L, g.arity ≤ 2) ∧
        ∀ z : Fin (n - 1) → Fin 2,
          measureProb (Circuit.run (poorMansCatCircuit 2 n (by omega)) (fun _ => false))
              (Finset.univ.filter fun u =>
                u ∘ catBondEmb 2 n = encodeRegs (n - 1) (Nat.clog 2 2) fun j => (z j).val) =
              ((2 : ℝ) ^ (n - 1))⁻¹ ∧
            ((Real.sqrt ((2 : ℝ) ^ (n - 1)) : ℂ)) •
              postDataState 2 n
                (Circuit.run (poorMansCatCircuit 2 n (by omega)) (fun _ => false))
                (encodeRegs (n - 1) (Nat.clog 2 2) fun j => (z j).val) =
              shiftedCatState 2 n (prefixSum 2 n (by omega) z) ∧
            n ≤ 2 * (parityHalvingMonoSubset n z).card ∧
            ∀ x ∈ evenSupported (parityHalvingMonoSubset n z),
              measureProb
                (Circuit.eval (parityHalvingRound2Circuit n)
                  (tensorInputState x (shiftedCatState 2 n (prefixSum 2 n (by omega) z))))
                (Finset.univ.filter fun u =>
                  parityHalvingAccepts n x (parityHalvingOutput n u)) = 1) ∧
      (∀ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ),
        (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
        ∀ (I : Ω → Finset (Fin n)), (∀ ω, n ≤ 2 * (I ω).card) →
        ∀ (C : Ω → Cslib.Circuits.Circuit Unbounded.signature n n),
        (∀ ω, (C ω).depth ≤ d) → (∀ ω, (C ω).size ≤ S n) →
          ∑ ω, w ω * parityHalvingAvgWin (I ω) ((C ω).eval Unbounded.interpretation) ≤
            1 / 2 + ε) := by
  obtain ⟨n₀, hn₀⟩ := parityHalving_ac0_asymptotic_ceiling d hS hε
  refine ⟨max n₀ 1, le_max_right _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  refine ⟨⟨poorMansCatLayeredCircuit_depth 2 n (by omega),
    poorMansCatLayeredCircuit_disjoint 2 n (by omega),
    fun L hL g hg => (poorMansCatLayeredCircuit_arity 2 n (by omega) L hL g hg).trans
      (by rw [clog_two_two]),
    parityHalvingRound2LayeredCircuit_depth n,
    parityHalvingRound2LayeredCircuit_disjoint n,
    parityHalvingRound2LayeredCircuit_arity n,
    fun z => parityHalving_twoRoundQNC0_accepts_eq_one hn1 z⟩,
    fun w hw_nn hw_sum I hI C hCd hCs => ?_⟩
  calc ∑ ω, w ω * parityHalvingAvgWin (I ω) ((C ω).eval Unbounded.interpretation)
      ≤ ∑ ω, w ω * (1 / 2 + ε) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hn₀ n hn0 (I ω) (hI ω) (C ω) (hCd ω) (hCs ω)) (hw_nn ω)
    _ = 1 / 2 + ε := by rw [← Finset.sum_mul, hw_sum, one_mul]

end Cslib.Quantum
