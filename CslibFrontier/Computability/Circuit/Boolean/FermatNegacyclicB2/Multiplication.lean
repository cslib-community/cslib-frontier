/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.GarnerCRT
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Nat.LogRpow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Schönhage–Strassen `B₂` Multiplication and `O(w log w log log w)` Bounds

This module assembles the self-similar recursive Schönhage–Strassen multiplier in
`ZMod (2 ^ (2 ^ N) + 1)` from the Fermat-ring negacyclic FFT, Kronecker-packed `mod 2 ^ (k + 2)`
convolution, and multiplier-free Garner CRT stages, and proves the unconditional
`O(w log₂ w log₂ log₂ w)` upper bound for `Cslib.Circuits.Boolean.mulBits w` strictly beating
Karatsuba's `O(w ^ (log₂ 3))` bound [SchonhageStrassen1971], [vonZurGathenGerhard2013],
[KaratsubaOfman1962].

## Main definitions

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.fermatButterflyGateBudget`: per-coordinate butterfly
  gate budget `40 * (m + 1)`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.ssFermatGates`: recursive `B₂` gate-budget
  recurrence for multiplication in `ZMod (2 ^ (2 ^ N) + 1)`.

## Main results

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_fermatMul`: non-uniform existential
  recursive `B₂` multiplier bound in `ZMod (2 ^ (2 ^ N) + 1)` (via `Synthesis`) with size
  `≤ ssFermatGates N + 16 * 2 ^ N + 20`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.ssFermatGates_le_mul_log`: closed-form
  `O(2 ^ N * N * log₂ N)` bound on `ssFermatGates N`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.exists_b2Circuit_mulBits_nlogn_loglogn`,
  `Cslib.Circuits.Boolean.FermatNegacyclicB2.complexity_mulBits_b2_le_nlogn_loglogn`: non-uniform
  existential `O(w log₂ w log₂ log₂ w)` `B₂` circuit-size upper bounds for `2w`-bit unsigned
  multiplication `mulBits w`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.b2_mulBits_strictly_beats_karatsuba_asymptotically`:
  unconditional asymptotic separation `complexity B2Interp (mulBits w) < ε * w ^ log₂ 3` for every
  `ε > 0` and sufficiently large `w`.

## Implementation notes

* The base cases `N < 4` fold a Karatsuba `(2 * (W + 1))`-bit wide product via `P₀ - P₁ + P₂`
  (`FermatFoldSpec`), avoiding anonymous conjunction projections.
* The gate bound `ssFermatGates_le_shifted` uses the exact shifted-halving invariant
  `subFermatExp - 2 = (N - 2) / 2` so that `Nat.log 2 ((N - 2) / 2) + 1 = Nat.log 2 (N - 2)`
  absorbs all non-recursive stage costs into a single additive constant factor.

## References

* [A. Schönhage and V. Strassen, *Schnelle Multiplikation großer Zahlen*][SchonhageStrassen1971]
* [J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*][vonZurGathenGerhard2013]
* [A. A. Karatsuba and Y. Ofman, *Multiplication of Many-Digital Numbers by Automatic
  Computers*][KaratsubaOfman1962]
-/

public section

namespace Cslib.Circuits.Boolean.FermatNegacyclicB2

open Cslib.Circuits Cslib.Circuits.Boolean

/-! ### 1. Recursive gate recurrence and base-case 3-limb Fermat folding -/

/-- Per-coordinate `B₂` butterfly gate budget (`40 * (m + 1)`). -/
@[expose] def fermatButterflyGateBudget (m : ℕ) : ℕ :=
  40 * (m + 1)

/-- Recursive `B₂` gate-budget recurrence `ssFermatGates N` for self-similar recursive
Schönhage–Strassen multiplication in `ZMod (2 ^ (2 ^ N) + 1)`. Base cases `N < 4` use
`Karatsuba.gates (2 ^ N + 1)` plus linear Fermat folding; recursive stages `N ≥ 4` combine
length-`2 ^ ((N + 1) / 2)` negacyclic Fermat FFTs, Kronecker-packed `mod 2 ^ (k + 2)` Karatsuba
convolution, and multiplier-free Garner CRT reconstruction. -/
@[expose] def ssFermatGates : ℕ → ℕ
  | 0 => Karatsuba.gates 2 + 62
  | 1 => Karatsuba.gates 3 + 89
  | 2 => Karatsuba.gates 5 + 143
  | 3 => Karatsuba.gates 9 + 251
  | N + 4 =>
    let p := FermatStageParams.ofExp (N + 4)
    let R := 2 ^ p.fftLogLen
    let m := 2 ^ p.subFermatExp
    let packWidth := R * (3 * p.fftLogLen + 4)
    R * ssFermatGates p.subFermatExp +
      3 * p.fftLogLen * R * fermatButterflyGateBudget m +
      Karatsuba.gates packWidth +
      170 * (2 ^ (N + 4) + 1)
termination_by n => n
decreasing_by
  simp only [FermatStageParams.subFermatExp_ofExp]
  omega

/-- Wide `(2 * (W + 1))`-bit unsigned product of two canonical Fermat words. -/
private abbrev fermatWideProd (W : ℕ) (u v : ZMod (2 ^ W + 1)) : BitVec ((W + 1) + (W + 1)) :=
  (canonicalFermatWord W u).setWidth ((W + 1) + (W + 1)) *
    (canonicalFermatWord W v).setWidth ((W + 1) + (W + 1))

/-- Three-limb Fermat folding invariants for
`fermatWideProd W u v = P₀ + 2 ^ W * P₁ + 2 ^ (2 * W) * P₂`. -/
private structure FermatFoldSpec (W : ℕ) (u v : ZMod (2 ^ W + 1)) : Prop where
  /-- Ring identity `u * v = P₀ - P₁ + P₂` in `ZMod (2 ^ W + 1)`. -/
  fold_eq :
    u * v =
      ((((fermatWideProd W u v).setWidth W).setWidth (W + 1)).toNat : ZMod (2 ^ W + 1)) -
      (((((fermatWideProd W u v) >>> W).setWidth W).setWidth (W + 1)).toNat : ZMod (2 ^ W + 1)) +
      ((((fermatWideProd W u v) >>> (W + W)).setWidth (W + 1)).toNat : ZMod (2 ^ W + 1))
  /-- Canonical bound on limb `P₀`. -/
  p0_le : (((fermatWideProd W u v).setWidth W).setWidth (W + 1)).toNat ≤ 2 ^ W
  /-- Canonical bound on limb `P₁`. -/
  p1_le : ((((fermatWideProd W u v) >>> W).setWidth W).setWidth (W + 1)).toNat ≤ 2 ^ W
  /-- Canonical bound on limb `P₂`. -/
  p2_le : (((fermatWideProd W u v) >>> (W + W)).setWidth (W + 1)).toNat ≤ 2 ^ W

/-- Folding a `(2 * (W + 1))`-bit product `P = u.val * v.val` (`u, v : ZMod (2 ^ W + 1)`) modulo
`2 ^ W + 1` via `P₀ - P₁ + P₂`. -/
private theorem fermat_fold_wideMul (W : ℕ) (u v : ZMod (2 ^ W + 1)) :
    FermatFoldSpec W u v := by
  let P := fermatWideProd W u v
  let P0 : BitVec (W + 1) := (P.setWidth W).setWidth (W + 1)
  let P1 : BitVec (W + 1) := ((P >>> W).setWidth W).setWidth (W + 1)
  let P2 : BitVec (W + 1) := (P >>> (W + W)).setWidth (W + 1)
  have hu : u.val ≤ 2 ^ W := Nat.lt_succ_iff.mp u.val_lt
  have hv : v.val ≤ 2 ^ W := Nat.lt_succ_iff.mp v.val_lt
  have hpow1 : 2 ^ W + 1 ≤ 2 ^ (W + 1) := two_pow_add_one_le_two_pow_succ W
  have hP_val : P.toNat = u.val * v.val := by
    have huv : u.val * v.val < 2 ^ ((W + 1) + (W + 1)) :=
      mul_lt_two_pow_add (by omega) (by omega)
    have hw : 2 ^ (W + 1) ≤ 2 ^ ((W + 1) + (W + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    simp only [P, fermatWideProd, BitVec.toNat_mul, BitVec.toNat_setWidth,
      toNat_canonicalFermatWord]
    rw [Nat.mod_eq_of_lt (by omega : u.val < 2 ^ ((W + 1) + (W + 1))),
      Nat.mod_eq_of_lt (by omega : v.val < 2 ^ ((W + 1) + (W + 1))),
      Nat.mod_eq_of_lt huv]
  have hP_le : P.toNat ≤ 2 ^ (W + W) :=
    hP_val.symm ▸ pow_add 2 W W ▸ Nat.mul_le_mul hu hv
  have hP0_val : P0.toNat = P.toNat % 2 ^ W := by
    have hlt := Nat.mod_lt P.toNat (Nat.two_pow_pos W)
    simp only [P0, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hP1_val : P1.toNat = (P.toNat / 2 ^ W) % 2 ^ W := by
    have hlt := Nat.mod_lt (P.toNat / 2 ^ W) (Nat.two_pow_pos W)
    simp only [P1, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hP2_le : P.toNat / 2 ^ (W + W) ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos _)]
    have := Nat.two_pow_pos (W + W)
    omega
  have hP2_val : P2.toNat = P.toNat / 2 ^ (W + W) := by
    simp only [P2, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by
      have := Nat.one_le_two_pow (n := W)
      omega)
  have hP0_le : P0.toNat ≤ 2 ^ W := hP0_val ▸ (Nat.mod_lt _ (Nat.two_pow_pos W)).le
  have hP1_le : P1.toNat ≤ 2 ^ W := hP1_val ▸ (Nat.mod_lt _ (Nat.two_pow_pos W)).le
  have hP2_le' : P2.toNat ≤ 2 ^ W := hP2_val ▸ hP2_le.trans (Nat.one_le_two_pow (n := W))
  refine ⟨?_, hP0_le, hP1_le, hP2_le'⟩
  have hsplit : P.toNat = P0.toNat + 2 ^ W * P1.toNat + 2 ^ (W + W) * P2.toNat := by
    rw [hP0_val, hP1_val, hP2_val]
    have h1 := (Nat.mod_add_div P.toNat (2 ^ W)).symm
    have h2 := (Nat.mod_add_div (P.toNat / 2 ^ W) (2 ^ W)).symm
    rw [Nat.div_div_eq_div_mul, ← pow_add] at h2
    calc P.toNat = P.toNat % 2 ^ W + 2 ^ W * (P.toNat / 2 ^ W) := h1
      _ = P.toNat % 2 ^ W + 2 ^ W * ((P.toNat / 2 ^ W) % 2 ^ W +
            2 ^ W * (P.toNat / 2 ^ (W + W))) := by rw [← h2]
      _ = P.toNat % 2 ^ W + 2 ^ W * ((P.toNat / 2 ^ W) % 2 ^ W) +
            2 ^ (W + W) * (P.toNat / 2 ^ (W + W)) := by
          rw [pow_add]
          ring
  have hcast : (P.toNat : ZMod (2 ^ W + 1)) = u * v := by
    rw [hP_val, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  change u * v = (P0.toNat : ZMod (2 ^ W + 1)) - (P1.toNat : ZMod (2 ^ W + 1)) +
    (P2.toNat : ZMod (2 ^ W + 1))
  rw [← hcast, hsplit]
  push_cast
  rw [pow_add, two_pow_eq_neg_one_zmod]
  ring

/-- Base cases `N < 4` of recursive Fermat multiplication via Karatsuba wide product and 3-limb
Fermat folding. -/
private theorem synthesis_b2_fermatMul_base {N n : ℕ} (hN4 : N < 4)
    {s : Set (BooleanFunction n)} (u v : BitString n → ZMod (2 ^ (2 ^ N) + 1))
    (hu : wordWires (fun x => canonicalFermatWord (2 ^ N) (u x)) ⊆ s)
    (hv : wordWires (fun x => canonicalFermatWord (2 ^ N) (v x)) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (wordWires fun x => canonicalFermatWord (2 ^ N) (u x * v x)) (ssFermatGates N) := by
  let W := 2 ^ N
  let P : BitString n → BitVec ((W + 1) + (W + 1)) := fun x => fermatWideProd W (u x) (v x)
  have hMul := synthesis_b2_word_mul_karatsuba
    (fun x => canonicalFermatWord W (u x)) (fun x => canonicalFermatWord W (v x)) hu hv
  let s₁ := s ∪ wordWires P
  have hF₁ : (fun _ => false) ∈ s₁ := Set.mem_union_left _ hF
  have hT₁ : (fun _ => true) ∈ s₁ := Set.mem_union_left _ hT
  have hP₁ : wordWires P ⊆ s₁ := Set.subset_union_right
  let P0 : BitString n → BitVec (W + 1) := fun x => ((P x).setWidth W).setWidth (W + 1)
  let P1 : BitString n → BitVec (W + 1) := fun x => (((P x) >>> W).setWidth W).setWidth (W + 1)
  let P2 : BitString n → BitVec (W + 1) := fun x => ((P x) >>> (W + W)).setWidth (W + 1)
  let z0 : BitString n → ZMod (2 ^ W + 1) := fun x => ((P0 x).toNat : ZMod (2 ^ W + 1))
  let z1 : BitString n → ZMod (2 ^ W + 1) := fun x => ((P1 x).toNat : ZMod (2 ^ W + 1))
  let z2 : BitString n → ZMod (2 ^ W + 1) := fun x => ((P2 x).toNat : ZMod (2 ^ W + 1))
  have hc0 : ∀ x, canonicalFermatWord W (z0 x) = P0 x :=
    fun x => canonicalFermatWord_natCast_of_le (fermat_fold_wideMul W (u x) (v x)).p0_le
  have hc1 : ∀ x, canonicalFermatWord W (z1 x) = P1 x :=
    fun x => canonicalFermatWord_natCast_of_le (fermat_fold_wideMul W (u x) (v x)).p1_le
  have hc2 : ∀ x, canonicalFermatWord W (z2 x) = P2 x :=
    fun x => canonicalFermatWord_natCast_of_le (fermat_fold_wideMul W (u x) (v x)).p2_le
  have hw0 : wordWires (fun x => canonicalFermatWord W (z0 x)) ⊆ s₁ := by
    simp_rw [hc0]
    exact wordWires_setWidth_subset (wordWires_setWidth_subset hP₁ hF₁) hF₁
  have hw1 : wordWires (fun x => canonicalFermatWord W (z1 x)) ⊆ s₁ := by
    simp_rw [hc1]
    exact wordWires_setWidth_subset
      (wordWires_setWidth_subset (wordWires_ushiftRight_subset hP₁ hF₁) hF₁) hF₁
  have hw2 : wordWires (fun x => canonicalFermatWord W (z2 x)) ⊆ s₁ := by
    simp_rw [hc2]
    exact wordWires_setWidth_subset (wordWires_ushiftRight_subset hP₁ hF₁) hF₁
  have hSub := synthesis_b2_fermatSub z0 z1 hw0 hw1 hF₁ hT₁
  have hAdd := synthesis_b2_fermatAdd
    (s := s₁ ∪ wordWires fun x => canonicalFermatWord W (z0 x - z1 x))
    (fun x => z0 x - z1 x) z2 Set.subset_union_right (hw2.trans Set.subset_union_left)
    (Set.mem_union_left _ hF₁) (Set.mem_union_left _ hT₁)
  have heq : (fun x => canonicalFermatWord W (z0 x - z1 x + z2 x)) =
      fun x => canonicalFermatWord W (u x * v x) :=
    funext fun x => congrArg (canonicalFermatWord W)
      (fermat_fold_wideMul W (u x) (v x)).fold_eq.symm
  rw [heq] at hAdd
  refine (hMul.trans (hSub.trans hAdd)).mono Set.Subset.rfl Set.Subset.rfl ?_
  have hN_cases : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 := by omega
  rcases hN_cases with rfl | rfl | rfl | rfl <;>
    · rw [ssFermatGates]
      dsimp only [W]
      norm_num

/-! ### 2. Self-similar recursive `B₂` Schönhage–Strassen Fermat multiplier -/

/-- Self-similar recursive Schönhage–Strassen `B₂` synthesis in `ZMod (2 ^ (2 ^ N) + 1)` using at
most `ssFermatGates N` `B₂` gates (assuming `false, true ∈ s`). -/
private theorem synthesis_b2_fermatMul (N : ℕ) :
    ∀ {n : ℕ} {s : Set (BooleanFunction n)}
      (u v : BitString n → ZMod (2 ^ (2 ^ N) + 1)),
      wordWires (fun x => canonicalFermatWord (2 ^ N) (u x)) ⊆ s →
      wordWires (fun x => canonicalFermatWord (2 ^ N) (v x)) ⊆ s →
      (fun _ => false) ∈ s → (fun _ => true) ∈ s →
      Synthesis B2Interp s
        (wordWires fun x => canonicalFermatWord (2 ^ N) (u x * v x))
        (ssFermatGates N) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n s u v hu hv hF hT
  rcases Nat.lt_or_ge N 4 with hN4 | hN4
  · exact synthesis_b2_fermatMul_base hN4 u v hu hv hF hT
  · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 4 := ⟨N - 4, by omega⟩
    let p := FermatStageParams.ofExp (N' + 4)
    let k := p.fftLogLen
    let β := p.limbLogWidth
    let μ := p.subFermatExp
    let R := 2 ^ k
    let b := 2 ^ β
    let m := 2 ^ μ
    let W := 2 ^ (N' + 4)
    let d := k + 2
    -- Phase 1: stage parameter arithmetic (`R * b = W`, `m = 2 * b`, `2 ^ (μ - k) * R = m`).
    have hμ_lt : μ < N' + 4 := FermatStageParams.subFermatExp_lt (by omega)
    have hk_ge2 : 2 ≤ k := FermatStageParams.two_le_fftLogLen (by omega)
    have hβ_ge2 : 2 ≤ β := FermatStageParams.two_le_limbLogWidth (by omega)
    have hk_le_μ : k ≤ μ := FermatStageParams.fftLogLen_le_subFermatExp (N' + 4)
    have hRb : R * b = W := FermatStageParams.transformLen_mul_limbWidth (N' + 4)
    have hm_eq : m = 2 * b := by
      simp only [m, b, μ, β, p, FermatStageParams.subFermatExp_ofExp,
        FermatStageParams.limbLogWidth_ofExp, pow_succ']
    have he_eq : 2 ^ (μ - k) * R = m := by
      simp only [R, m, ← pow_add, Nat.sub_add_cancel hk_le_μ]
    have hd_le_m : d ≤ m :=
      FermatStageParams.modPowBits_le_subFermatWidth (N := N' + 4) (by omega)
    -- Phase 2: zero-gate limb slicing and the two CRT negacyclic convolution legs.
    let aLimb : Fin R → BitString n → BitVec b := fun i x => fermatLimbs R b W (u x) i
    let bLimb : Fin R → BitString n → BitVec b := fun j x => fermatLimbs R b W (v x) j
    obtain ⟨haLimb, haZ_w⟩ := vecFermatWires_limbs_subset (R := R) (b := b) (m := m) (by omega)
      u hu hF
    obtain ⟨hbLimb, hbZ_w⟩ := vecFermatWires_limbs_subset (R := R) (b := b) (m := m) (by omega)
      v hv hF
    let aZ : Fin R → BitString n → ZMod (2 ^ m + 1) :=
      fun i x => ((aLimb i x).toNat : ZMod (2 ^ m + 1))
    let bZ : Fin R → BitString n → ZMod (2 ^ m + 1) :=
      fun j x => ((bLimb j x).toNat : ZMod (2 ^ m + 1))
    let yVec : Fin R → BitString n → ZMod (2 ^ m + 1) :=
      fun r x => Cslib.negacyclicMul (fun i => aZ i x) (fun j => bZ j x) r
    let cInt : Fin R → BitString n → ℤ := fun r x =>
      Cslib.negacyclicMul (fun i => ((aLimb i x).toNat : ℤ)) (fun j => ((bLimb j x).toNat : ℤ)) r
    let zWord : Fin R → BitString n → BitVec d :=
      fun r x => BitVec.ofNat d ((cInt r x : ZMod (2 ^ d))).val
    have hFermatConv := synthesis_b2_fermatNegacyclicMul Nat.one_le_two_pow (by omega) (by omega)
      he_eq (fun u' v' hu' hv' hF' hT' => ih μ hμ_lt u' v' hu' hv' hF' hT') aZ bZ haZ_w hbZ_w hF hT
    have hMod2Conv := synthesis_b2_modPow2NegacyclicMul aLimb bLimb haLimb hbLimb hF hT
    -- Phase 3: multiplier-free Garner CRT signed-magnitude extraction.
    have hGarner := synthesis_b2_garnerStage
      (s := s ∪ (vecFermatWires yVec ∪ ⋃ r : Fin R, wordWires (zWord r))) yVec zWord
      (fun r => (Set.subset_iUnion (fun j => wordWires fun x => canonicalFermatWord m (yVec j x)) r)
        |>.trans (Set.subset_union_left.trans Set.subset_union_right))
      (fun r => (Set.subset_iUnion (fun j => wordWires (zWord j)) r)
        |>.trans (Set.subset_union_right.trans Set.subset_union_right))
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
    let posWord : Fin R → BitString n → BitVec d :=
      fun r x => garnerPos k (garnerDelta (zWord r x) (yVec r x))
    let negWord : Fin R → BitString n → BitVec d :=
      fun r x => garnerNeg k (garnerDelta (zWord r x) (yVec r x))
    -- Phase 4: radix-`2 ^ b` recombination and top-bit `-1` multiplexer.
    let s₂ := s ∪ ((vecFermatWires yVec ∪ ⋃ r : Fin R, wordWires (zWord r)) ∪
      ⋃ r : Fin R, wordWires (posWord r) ∪ wordWires (negWord r))
    have hC5 := synthesis_b2_fermatRecombine (s := s₂) hRb Nat.one_le_two_pow yVec posWord negWord
      (fun r => ((Set.subset_iUnion
          (fun j => wordWires fun x => canonicalFermatWord m (yVec j x)) r).trans
        Set.subset_union_left).trans (Set.subset_union_left.trans Set.subset_union_right))
      (fun r => (Set.subset_union_left.trans
        (Set.subset_iUnion (fun j => wordWires (posWord j) ∪ wordWires (negWord j)) r)).trans
        (Set.subset_union_right.trans Set.subset_union_right))
      (fun r => (Set.subset_union_right.trans
        (Set.subset_iUnion (fun j => wordWires (posWord j) ∪ wordWires (negWord j)) r)).trans
        (Set.subset_union_right.trans Set.subset_union_right))
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
    let recomb : BitString n → BitVec (W + 1) := fun x => canonicalFermatWord W
      (fermatRecombineVal hRb (fun r => yVec r x) (fun r => posWord r x) (fun r => negWord r x))
    have hTopMux := synthesis_b2_fermatTopMux (s := s₂ ∪ wordWires recomb) u v recomb
      ((hu.trans Set.subset_union_left).trans Set.subset_union_left)
      ((hv.trans Set.subset_union_left).trans Set.subset_union_left)
      Set.subset_union_right (Set.mem_union_left _ (Set.mem_union_left _ hF))
      (Set.mem_union_left _ (Set.mem_union_left _ hT))
      fun x hu_s hv_s => congrArg (canonicalFermatWord W) <|
        fermatRecombine_eq_mul hk_ge2
          (le_trans (by decide) (Nat.pow_le_pow_right (by decide) hβ_ge2)) hRb hm_eq
          (FermatStageParams.transformLen_lt_two_pow_limbWidth (by omega))
          (FermatStageParams.garner_fermat_mod_pow_two_eq_one (N := N' + 4) (by omega))
          (u x) (v x) hu_s hv_s
    -- Phase 5: match the combined gate count against `ssFermatGates (N' + 4)`.
    refine (((hFermatConv.union hMod2Conv).comp hGarner).trans (hC5.trans hTopMux)).mono
      Set.Subset.rfl Set.Subset.rfl ?_
    rw [ssFermatGates]
    simp only [fermatButterflyGateBudget]
    have hRd_le : 20 * R * d ≤ 40 * W := by
      have h1 : 20 * R * d ≤ 20 * R * (2 * b) := Nat.mul_le_mul_left _ (hm_eq ▸ hd_le_m)
      have h2 : 20 * R * (2 * b) = 40 * (R * b) := by ring
      rw [hRb] at h2
      omega
    have h120 : 120 * k * R * (m + 1) = 3 * k * R * (40 * (m + 1)) := by ring
    dsimp only [k, β, μ, R, b, m, W, d, p] at hRd_le h120 ⊢
    linarith [hRd_le, h120]

/-- Non-uniform existential `B₂` self-similar recursive Schönhage–Strassen gate-size bound (via
`Synthesis`) for multiplying arbitrary `(2 ^ N + 1)`-bit inputs in `ZMod (2 ^ (2 ^ N) + 1)` in at
most `ssFermatGates N + 16 * 2 ^ N + 20` gates (canonicalizing both inputs via
`synthesis_b2_fermatCanonRed` before applying the internal recursive Fermat multiplication
bound). -/
theorem exists_b2Circuit_fermatMul (N : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) ((2 ^ N + 1) + (2 ^ N + 1)) (2 ^ N + 1),
      c.Computes B2Interp
        (fun uv => canonicalFermatBits (2 ^ N)
          (fermatWordMod (2 ^ N) (BitString.fstBits uv) *
           fermatWordMod (2 ^ N) (BitString.sndBits uv))) ∧
      c.size ≤ ssFermatGates N + 16 * 2 ^ N + 20 := by
  let W := 2 ^ N
  let u : BitString ((W + 1) + (W + 1)) → ZMod (2 ^ W + 1) :=
    fun uv => fermatWordMod W (BitString.fstBits uv)
  let v : BitString ((W + 1) + (W + 1)) → ZMod (2 ^ W + 1) :=
    fun uv => fermatWordMod W (BitString.sndBits uv)
  have hMul := synthesis_b2_with_consts fun hin hF₀ hT₀ =>
    let hRedU := synthesis_b2_fermatCanonRed (W := W) Nat.one_le_two_pow BitString.fstBits
      (wordWires_fstBits_subset (W + 1) hin) hF₀ hT₀
    let hRedV := synthesis_b2_fermatCanonRed (W := W) Nat.one_le_two_pow BitString.sndBits
      (wordWires_sndBits_subset (W + 1) hin) hF₀ hT₀
    (hRedU.union hRedV).trans (synthesis_b2_fermatMul N u v
      (Set.subset_union_left.trans Set.subset_union_right)
      (Set.subset_union_right.trans Set.subset_union_right)
      (Set.mem_union_left _ hF₀) (Set.mem_union_left _ hT₀))
  have hOut : Synthesis B2Interp (inputs ((W + 1) + (W + 1)))
      (Set.range fun j : Fin (W + 1) => fun uv => canonicalFermatBits W (u uv * v uv) j)
      (ssFermatGates N + 16 * W + 20) := by
    refine hMul.mono Set.Subset.rfl ?_ (by omega)
    rintro _ ⟨j, rfl⟩
    exact ⟨j, funext fun uv => getLsbD_canonicalFermatWord W (u uv * v uv) j⟩
  exact hOut.exists_circuit_outputs (m := W + 1)

/-! ### 3. Closed-form `O(w log₂ w log₂ log₂ w)` gate bounds and Karatsuba separation -/

/-- Pure-`ℕ` exponential domination `8 * (3 * k + 4) ^ 2 * 3 ^ k ≤ 690 * 4 ^ k` for all `k : ℕ`. -/
private theorem kronecker_karatsuba_ratio (k : ℕ) :
    8 * (3 * k + 4) ^ 2 * 3 ^ k ≤ 690 * 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases Nat.lt_or_ge k 6 with hk6 | hk6
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have hstep : 3 * (3 * (k + 1) + 4) ^ 2 ≤ 4 * (3 * k + 4) ^ 2 := by nlinarith
      calc 8 * (3 * (k + 1) + 4) ^ 2 * 3 ^ (k + 1)
          = 8 * (3 * (3 * (k + 1) + 4) ^ 2) * 3 ^ k := by
              rw [pow_succ]
              ring
        _ ≤ 8 * (4 * (3 * k + 4) ^ 2) * 3 ^ k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hstep)
        _ = 4 * (8 * (3 * k + 4) ^ 2 * 3 ^ k) := by ring
        _ ≤ 4 * (690 * 4 ^ k) := Nat.mul_le_mul_left 4 ih
        _ = 690 * 4 ^ (k + 1) := by
            rw [pow_succ]
            ring

/-- Quadratic ceiling-log bound `3 ^ Nat.clog 2 y ≤ 4 * y ^ 2` for every positive `y`. -/
private theorem three_pow_clog_le_four_mul_sq {y : ℕ} (hy : 1 ≤ y) :
    3 ^ Nat.clog 2 y ≤ 4 * y ^ 2 := by
  have h4eq : (4 : ℕ) = 2 ^ 2 := by decide
  have h1 : 3 ^ Nat.clog 2 y ≤ 4 ^ Nat.clog 2 y := Nat.pow_le_pow_left (by decide) _
  have h2 : 4 ^ Nat.clog 2 y = (2 ^ Nat.clog 2 y) ^ 2 := by
    rw [h4eq, ← pow_mul, mul_comm, pow_mul]
  have h4 : (2 ^ Nat.clog 2 y) ^ 2 ≤ (2 * y) ^ 2 :=
    Nat.pow_le_pow_left (two_pow_clog_le_two_mul hy) 2
  nlinarith

/-- Bound on `Karatsuba.gates (2 ^ k * (3 * k + 4))` at stage `N`:
`Karatsuba.gates (2 ^ ((N + 1) / 2) * (3 * ((N + 1) / 2) + 4)) ≤ 289110 * 2 ^ N`. -/
private theorem karatsuba_packWidth_le (N : ℕ) :
    Karatsuba.gates (2 ^ ((N + 1) / 2) * (3 * ((N + 1) / 2) + 4)) ≤ 289110 * 2 ^ N := by
  set k := (N + 1) / 2
  set y := 3 * k + 4
  have hclog_mul : Nat.clog 2 (2 ^ k * y) ≤ k + Nat.clog 2 y :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 <|
      pow_add 2 k (Nat.clog 2 y) ▸ Nat.mul_le_mul_left (2 ^ k) (Nat.le_pow_clog (by decide) y)
  have h3_clog_y : 3 ^ Nat.clog 2 y ≤ 4 * y ^ 2 := three_pow_clog_le_four_mul_sq (by omega)
  have h4k_le : 4 ^ k ≤ 2 * 2 ^ N := by
    have h4eq : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4eq, ← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3pow : 3 ^ Nat.clog 2 (2 ^ k * y) ≤ 3 ^ k * (4 * y ^ 2) :=
    (Nat.pow_le_pow_right (by decide) hclog_mul).trans <|
      pow_add 3 k (Nat.clog 2 y) ▸ Nat.mul_le_mul_left (3 ^ k) h3_clog_y
  have h8 : 2 * (3 ^ k * (4 * y ^ 2)) ≤ 690 * (2 * 2 ^ N) := by
    calc 2 * (3 ^ k * (4 * y ^ 2)) = 8 * (3 * k + 4) ^ 2 * 3 ^ k := by ring
      _ ≤ 690 * 4 ^ k := kronecker_karatsuba_ratio k
      _ ≤ 690 * (2 * 2 ^ N) := Nat.mul_le_mul_left 690 h4k_le
  have h690 : 3 ^ Nat.clog 2 (2 ^ k * y) ≤ 690 * 2 ^ N := by omega
  calc Karatsuba.gates (2 ^ k * y) ≤ 419 * 3 ^ Nat.clog 2 (2 ^ k * y) :=
        Karatsuba.gates_le_pow_clog (2 ^ k * y)
    _ ≤ 419 * (690 * 2 ^ N) := Nat.mul_le_mul_left 419 h690
    _ = 289110 * 2 ^ N := by ring

/-- Butterfly stage gate bound at exponent `N' + 4`. -/
private theorem butterfly_stage_cost_le (N' : ℕ) :
    3 * (FermatStageParams.ofExp (N' + 4)).fftLogLen *
        2 ^ (FermatStageParams.ofExp (N' + 4)).fftLogLen *
        fermatButterflyGateBudget (2 ^ (FermatStageParams.ofExp (N' + 4)).subFermatExp) ≤
      960 * 2 ^ (N' + 4) * (N' + 4 - 2) := by
  let p := FermatStageParams.ofExp (N' + 4)
  let k := p.fftLogLen
  let R := 2 ^ k
  let m := 2 ^ p.subFermatExp
  have hRm : R * m = 2 * 2 ^ (N' + 4) :=
    FermatStageParams.transformLen_mul_subFermatWidth (N' + 4)
  have hm1 : m + 1 ≤ 2 * m := Nat.add_le_add_left Nat.one_le_two_pow m |>.trans_eq (two_mul m).symm
  have hk_le : k ≤ 2 * (N' + 4 - 2) := by
    simp only [k, p, FermatStageParams.fftLogLen_ofExp]
    omega
  calc 3 * k * R * fermatButterflyGateBudget m
      = 120 * k * (R * (m + 1)) := by
          simp only [fermatButterflyGateBudget]
          ring
    _ ≤ 120 * k * (R * (2 * m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left R hm1)
    _ = 240 * (R * m) * k := by ring
    _ = 480 * 2 ^ (N' + 4) * k := by
        rw [hRm]
        ring
    _ ≤ 480 * 2 ^ (N' + 4) * (2 * (N' + 4 - 2)) := Nat.mul_le_mul_left _ hk_le
    _ = 960 * 2 ^ (N' + 4) * (N' + 4 - 2) := by ring

/-- Exact shifted-halving inductive invariant for `N ≥ 3`:
`ssFermatGates N ≤ 150000 * 2 ^ N * (N - 2) * (Nat.log 2 (N - 2) + 1)`. -/
private theorem ssFermatGates_le_shifted {N : ℕ} (hN : 3 ≤ N) :
    ssFermatGates N ≤ 150000 * 2 ^ N * (N - 2) * (Nat.log 2 (N - 2) + 1) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_or_lt_of_le hN with rfl | hN4
  · -- Base case `N = 3`: `ssFermatGates 3 = Karatsuba.gates 9 + 251 ≤ 150000 * 8 * 1 * 1`.
    have hkar : Karatsuba.gates 9 ≤ 419 * 3 ^ Nat.clog 2 9 := Karatsuba.gates_le_pow_clog 9
    have hclog : Nat.clog 2 9 = 4 := by decide
    have h81 : 419 * 3 ^ 4 = 33939 := by decide
    have hsub3 : 3 - 2 = 1 := by decide
    have hlog1 : Nat.log 2 1 = 0 := by decide
    have hpow8 : (2 : ℕ) ^ 3 = 8 := by decide
    rw [hclog, h81] at hkar
    rw [ssFermatGates, hsub3, hlog1, hpow8]
    linarith
  · -- Recursive step `N = N' + 4`: halve `N - 2` and absorb butterfly, Karatsuba, and linear costs.
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 4 := ⟨N - 4, by omega⟩
    let p := FermatStageParams.ofExp (N' + 4)
    let k := p.fftLogLen
    let μ := p.subFermatExp
    let R := 2 ^ k
    let m := 2 ^ μ
    have hih := ih μ (FermatStageParams.subFermatExp_lt (by omega))
      (FermatStageParams.three_le_subFermatExp (by omega))
    have hμ_sub : μ - 2 = (N' + 4 - 2) / 2 :=
      FermatStageParams.subFermatExp_sub_two (N' + 4) (by omega)
    have hRm : R * m = 2 * 2 ^ (N' + 4) :=
      FermatStageParams.transformLen_mul_subFermatWidth (N' + 4)
    have hlog_step : Nat.log 2 ((N' + 4 - 2) / 2) + 1 = Nat.log 2 (N' + 4 - 2) := by
      rw [Nat.log_div_base]
      have hpos : 1 ≤ Nat.log 2 (N' + 4 - 2) :=
        (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by omega)
      omega
    have hrec : R * ssFermatGates μ ≤
        150000 * 2 ^ (N' + 4) * (N' + 4 - 2) * Nat.log 2 (N' + 4 - 2) := by
      have h1 : R * ssFermatGates μ ≤
          R * (150000 * m * (μ - 2) * (Nat.log 2 (μ - 2) + 1)) :=
        Nat.mul_le_mul_left R hih
      rw [hμ_sub, hlog_step] at h1
      have h2 : 2 * ((N' + 4 - 2) / 2) ≤ N' + 4 - 2 := by omega
      calc R * ssFermatGates μ
          ≤ 150000 * (R * m) * ((N' + 4 - 2) / 2) * Nat.log 2 (N' + 4 - 2) := by
            linarith only [h1, show R * (150000 * m * ((N' + 4 - 2) / 2) * Nat.log 2 (N' + 4 - 2)) =
              150000 * (R * m) * ((N' + 4 - 2) / 2) * Nat.log 2 (N' + 4 - 2) by ring]
        _ = 150000 * 2 ^ (N' + 4) * (2 * ((N' + 4 - 2) / 2)) * Nat.log 2 (N' + 4 - 2) := by
            rw [hRm]
            ring
        _ ≤ 150000 * 2 ^ (N' + 4) * (N' + 4 - 2) * Nat.log 2 (N' + 4 - 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    have hbutt : 3 * k * R * fermatButterflyGateBudget m ≤
        960 * 2 ^ (N' + 4) * (N' + 4 - 2) := butterfly_stage_cost_le N'
    have hkar : Karatsuba.gates (R * (3 * k + 4)) ≤ 144555 * 2 ^ (N' + 4) * (N' + 4 - 2) :=
      (karatsuba_packWidth_le (N' + 4)).trans <|
        (by ring : 289110 * 2 ^ (N' + 4) = 144555 * 2 ^ (N' + 4) * 2) ▸
          Nat.mul_le_mul_left _ (by omega : 2 ≤ N' + 4 - 2)
    have hlin : 170 * (2 ^ (N' + 4) + 1) ≤ 170 * 2 ^ (N' + 4) * (N' + 4 - 2) :=
      have hpow : 1 ≤ 2 ^ (N' + 4) := Nat.one_le_two_pow
      (by omega : 170 * (2 ^ (N' + 4) + 1) ≤ 170 * 2 ^ (N' + 4) * 2).trans <|
        Nat.mul_le_mul_left _ (by omega : 2 ≤ N' + 4 - 2)
    rw [ssFermatGates]
    calc R * ssFermatGates μ + 3 * k * R * fermatButterflyGateBudget m +
            Karatsuba.gates (R * (3 * k + 4)) + 170 * (2 ^ (N' + 4) + 1)
        ≤ 150000 * 2 ^ (N' + 4) * (N' + 4 - 2) * Nat.log 2 (N' + 4 - 2) +
            (960 + 144555 + 170) * 2 ^ (N' + 4) * (N' + 4 - 2) := by
          linarith only [hrec, hbutt, hkar, hlin]
      _ ≤ 150000 * 2 ^ (N' + 4) * (N' + 4 - 2) * Nat.log 2 (N' + 4 - 2) +
            150000 * 2 ^ (N' + 4) * (N' + 4 - 2) := by
          gcongr
          norm_num
      _ = 150000 * 2 ^ (N' + 4) * (N' + 4 - 2) * (Nat.log 2 (N' + 4 - 2) + 1) := by ring

/-- Small-case bound `ssFermatGates N ≤ 11460` for `N < 3`. -/
private theorem ssFermatGates_le_of_lt_three {N : ℕ} (hN3 : N < 3) :
    ssFermatGates N ≤ 11460 := by
  rcases (by omega : N = 0 ∨ N = 1 ∨ N = 2) with rfl | rfl | rfl
  · have h := Karatsuba.gates_le_pow_clog 2
    have hc : Nat.clog 2 2 = 1 := by decide
    rw [hc] at h
    rw [ssFermatGates]
    omega
  · have h := Karatsuba.gates_le_pow_clog 3
    have hc : Nat.clog 2 3 = 2 := by decide
    rw [hc] at h
    rw [ssFermatGates]
    omega
  · have h := Karatsuba.gates_le_pow_clog 5
    have hc : Nat.clog 2 5 = 3 := by decide
    rw [hc] at h
    rw [ssFermatGates]
    omega

/-- Closed-form `O(2 ^ N * N * log₂ N)` bound on `ssFermatGates N` for all `N : ℕ`. -/
theorem ssFermatGates_le_mul_log (N : ℕ) :
    ssFermatGates N ≤ 150000 * 2 ^ N * (N + 1) * (Nat.clog 2 (N + 1) + 1) := by
  rcases Nat.lt_or_ge N 3 with hN3 | hN3
  · have hsmall := ssFermatGates_le_of_lt_three hN3
    have hpow : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    have hprod : 1 ≤ 2 ^ N * (N + 1) * (Nat.clog 2 (N + 1) + 1) :=
      Nat.mul_pos (Nat.mul_pos hpow (Nat.succ_pos N)) (Nat.succ_pos _)
    calc ssFermatGates N ≤ 150000 * 1 := by omega
      _ ≤ 150000 * (2 ^ N * (N + 1) * (Nat.clog 2 (N + 1) + 1)) := Nat.mul_le_mul_left _ hprod
      _ = 150000 * 2 ^ N * (N + 1) * (Nat.clog 2 (N + 1) + 1) := by ring
  · have hsh := ssFermatGates_le_shifted hN3
    have hlog_le : Nat.log 2 (N - 2) ≤ Nat.clog 2 (N + 1) :=
      (Nat.log_le_clog 2 (N - 2)).trans (Nat.clog_mono_right 2 (by omega))
    calc ssFermatGates N ≤ 150000 * 2 ^ N * (N - 2) * (Nat.log 2 (N - 2) + 1) := hsh
      _ ≤ 150000 * 2 ^ N * (N + 1) * (Nat.clog 2 (N + 1) + 1) := by
          gcongr
          omega

/-- Pure-`ℕ` gate bound converting `2 + ssFermatGates (Nat.clog 2 (2 * max w 1))` to
`600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) * (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1)`. -/
private theorem ssFermatGates_mulBits_bound (w : ℕ) :
    2 + ssFermatGates (Nat.clog 2 (2 * max w 1)) ≤
      600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) *
        (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) := by
  let N := Nat.clog 2 (2 * max w 1)
  let W := 2 ^ N
  have hW_le : W ≤ 4 * (w + 1) :=
    (two_pow_clog_le_two_mul (by omega)).trans (by omega)
  have hN_le : N ≤ Nat.clog 2 (w + 2) + 1 :=
    (Nat.clog_mono_right 2 (by omega : 2 * max w 1 ≤ 2 * (w + 2))).trans <|
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 <|
        pow_succ' 2 _ ▸ Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) _)
  rcases Nat.lt_or_ge N 3 with hN3 | hN3
  · have hlog1 : 1 ≤ Nat.clog 2 (w + 2) := Nat.clog_pos (by decide) (by omega)
    have hlog2 : 2 ≤ Nat.clog 2 (Nat.clog 2 (w + 2) + 2) :=
      le_trans (by decide : 2 ≤ Nat.clog 2 3) (Nat.clog_mono_right 2 (by omega))
    have hss_small := ssFermatGates_le_of_lt_three hN3
    calc 2 + ssFermatGates N ≤ 11462 := by omega
      _ ≤ 600002 * 1 * (1 + 1) * (2 + 1) := by decide
      _ ≤ 600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) *
            (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) := by
          gcongr
          omega
  · have hsh := ssFermatGates_le_shifted hN3
    have hN2 : N - 2 ≤ Nat.clog 2 (w + 2) + 1 := by omega
    have hlog2 : Nat.log 2 (N - 2) ≤ Nat.clog 2 (Nat.clog 2 (w + 2) + 2) :=
      (Nat.log_le_clog 2 (N - 2)).trans (Nat.clog_mono_right 2 (by omega))
    have h1 : 1 ≤ (w + 1) * (Nat.clog 2 (w + 2) + 1) *
        (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos w) (Nat.succ_pos _)) (Nat.succ_pos _)
    calc 2 + ssFermatGates N
        ≤ 2 + 150000 * W * (N - 2) * (Nat.log 2 (N - 2) + 1) := Nat.add_le_add_left hsh 2
      _ ≤ 2 + 150000 * (4 * (w + 1)) * (Nat.clog 2 (w + 2) + 1) *
            (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) := by gcongr
      _ = 2 + 600000 * ((w + 1) * (Nat.clog 2 (w + 2) + 1) *
            (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1)) := by ring
      _ ≤ 600002 * ((w + 1) * (Nat.clog 2 (w + 2) + 1) *
            (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1)) := by omega
      _ = 600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) *
            (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) := by ring

/-- **Unconditional non-uniform `B₂` Schönhage–Strassen upper bound for `mulBits w`**
[SchonhageStrassen1971], [vonZurGathenGerhard2013]:
for every operand bit-width `w : ℕ`, proved via `Synthesis`, there exists a fan-in-2 circuit
`c : Circuit (fullSignature 2 Bool) (w + w) (w + w)` computing `Cslib.Circuits.Boolean.mulBits w`
in at most `600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) * (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1)`
`B₂` gates, strictly improving `Karatsuba.complexity_mulBits_le_rpow` (`O(w ^ log₂ 3)`)
asymptotically. -/
theorem exists_b2Circuit_mulBits_nlogn_loglogn (w : ℕ) :
    ∃ c : Circuit (fullSignature 2 Bool) (w + w) (w + w),
      c.Computes B2Interp (Cslib.Circuits.Boolean.mulBits w) ∧
      c.size ≤ 600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) *
        (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) := by
  let N := Nat.clog 2 (2 * max w 1)
  let W := 2 ^ N
  have h2w_le_W : 2 * w ≤ W :=
    (Nat.mul_le_mul_left 2 (le_max_left w 1)).trans (Nat.le_pow_clog (by decide) _)
  let A : BitString (w + w) → BitVec w := fun x => BitString.equivBitVec (BitString.fstBits x)
  let B : BitString (w + w) → BitVec w := fun x => BitString.equivBitVec (BitString.sndBits x)
  let uZ : BitString (w + w) → ZMod (2 ^ W + 1) := fun x => ((A x).toNat : ZMod (2 ^ W + 1))
  let vZ : BitString (w + w) → ZMod (2 ^ W + 1) := fun x => ((B x).toNat : ZMod (2 ^ W + 1))
  have hAcanon : ∀ x, canonicalFermatWord W (uZ x) = (A x).setWidth (W + 1) := fun x =>
    canonicalFermatWord_of_lt _
      (lt_of_lt_of_le (A x).isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  have hBcanon : ∀ x, canonicalFermatWord W (vZ x) = (B x).setWidth (W + 1) := fun x =>
    canonicalFermatWord_of_lt _
      (lt_of_lt_of_le (B x).isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  have hMul := synthesis_b2_with_consts (n := w + w) fun {s₀} hin hF₀ hT₀ => by
    have hu₀ : wordWires (fun x => canonicalFermatWord W (uZ x)) ⊆ s₀ := by
      simp_rw [hAcanon]
      exact wordWires_setWidth_subset (wordWires_fstBits_subset w hin) hF₀
    have hv₀ : wordWires (fun x => canonicalFermatWord W (vZ x)) ⊆ s₀ := by
      simp_rw [hBcanon]
      exact wordWires_setWidth_subset (wordWires_sndBits_subset w hin) hF₀
    exact synthesis_b2_fermatMul N uZ vZ hu₀ hv₀ hF₀ hT₀
  have hProj : Synthesis B2Interp (inputs (w + w))
      (Set.range fun j : Fin (w + w) => fun x => mulBits w x j) (2 + ssFermatGates N) := by
    refine hMul.mono Set.Subset.rfl ?_ le_rfl
    rintro _ ⟨j, rfl⟩
    refine ⟨⟨j.val, by omega⟩, funext fun x => ?_⟩
    have hprod_lt : (A x).toNat * (B x).toNat < 2 ^ W :=
      lt_of_lt_of_le (mul_lt_two_pow_add (A x).isLt (B x).isLt)
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hz_val : (uZ x * vZ x).val = (A x).toNat * (B x).toNat := by
      simp only [uZ, vZ, ← Nat.cast_mul, ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hprod_lt)
    dsimp only
    rw [← BitVec.testBit_toNat, toNat_canonicalFermatWord, hz_val]
    simp only [mulBits, A, B, BitString.toNat_equivBitVec_eq_equivFin]
  obtain ⟨c, hc, hsz⟩ := hProj.exists_circuit_outputs (m := w + w)
  exact ⟨c, hc, hsz.trans (ssFermatGates_mulBits_bound w)⟩

/-- Circuit complexity corollary over the canonical binary full basis `B₂`:
`complexity B2Interp (mulBits w) = O(w log₂ w log₂ log₂ w)`. -/
theorem complexity_mulBits_b2_le_nlogn_loglogn (w : ℕ) :
    complexity B2Interp (Cslib.Circuits.Boolean.mulBits w) ≤
      600002 * (w + 1) * (Nat.clog 2 (w + 2) + 1) *
        (Nat.clog 2 (Nat.clog 2 (w + 2) + 2) + 1) := by
  obtain ⟨c, hc, hsz⟩ := exists_b2Circuit_mulBits_nlogn_loglogn w
  exact (complexity_le_of_computes c hc).trans hsz

/-- Eventual square-root domination: for any `M : ℕ`, `(M * (clog₂ (w + 2) + 2)^2)^2 < w`
for all sufficiently large `w`. -/
private theorem exists_mul_clog_sq_lt_sqrt (M : ℕ) :
    ∃ w₀ : ℕ, 0 < w₀ ∧ ∀ w ≥ w₀, (M * (Nat.clog 2 (w + 2) + 2) ^ 2) ^ 2 < w := by
  obtain ⟨w₀, hw₀⟩ := Filter.eventually_atTop.mp <|
    Nat.eventually_mul_log_add_pow_le_rpow one_lt_two 2 3 4 (K := (M : ℝ) ^ 2 + 1)
      (by positivity) one_pos
  refine ⟨max w₀ 1, by omega, fun w hw => ?_⟩
  have hdom := hw₀ w (le_of_max_le_left hw)
  rw [Real.rpow_one, Nat.cast_ofNat] at hdom
  have hclog : Nat.clog 2 (w + 2) ≤ Nat.log 2 (w + 2) + 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (Nat.lt_pow_succ_log_self one_lt_two _).le
  have hbase : ((Nat.clog 2 (w + 2) + 2 : ℕ) : ℝ) ≤ (Nat.log 2 (w + 2) : ℝ) + 3 := by
    exact_mod_cast (by omega : Nat.clog 2 (w + 2) + 2 ≤ Nat.log 2 (w + 2) + 3)
  have hpow : ((Nat.clog 2 (w + 2) + 2 : ℕ) : ℝ) ^ 4 ≤ ((Nat.log 2 (w + 2) : ℝ) + 3) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hbase 4
  have hpos : (0 : ℝ) < ((Nat.log 2 (w + 2) : ℝ) + 3) ^ 4 := by positivity
  have hreal : (((M * (Nat.clog 2 (w + 2) + 2) ^ 2) ^ 2 : ℕ) : ℝ) < (w : ℝ) := by
    have hcast : (((M * (Nat.clog 2 (w + 2) + 2) ^ 2) ^ 2 : ℕ) : ℝ) =
        (M : ℝ) ^ 2 * ((Nat.clog 2 (w + 2) + 2 : ℕ) : ℝ) ^ 4 := by
      push_cast
      ring
    rw [hcast]
    linarith [mul_le_mul_of_nonneg_left hpow (sq_nonneg (M : ℝ)), hdom, hpos]
  exact_mod_cast hreal

/-- Lower bound `3 / 2 < log₂ 3` separating `O(w log² w)` from Karatsuba's `O(w ^ log₂ 3)`. -/
private theorem three_div_two_lt_logb_two_three : (3 / 2 : ℝ) < Real.logb 2 3 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)]
  have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

/-- Coarse `O(w (log₂ w)^2)` bound derived from `complexity_mulBits_b2_le_nlogn_loglogn`. -/
private theorem complexity_mulBits_le_sq_clog {w : ℕ} (hw : 0 < w) :
    complexity B2Interp (Cslib.Circuits.Boolean.mulBits w) ≤
      1200004 * w * (Nat.clog 2 (w + 2) + 2) ^ 2 := by
  set L := Nat.clog 2 (w + 2)
  have hclog2 : Nat.clog 2 (L + 2) + 1 ≤ L + 2 := by
    have hlt := Nat.lt_two_pow_self (n := L + 1)
    have hle : Nat.clog 2 (L + 2) ≤ L + 1 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (by omega)
    omega
  calc complexity B2Interp (mulBits w)
      ≤ 600002 * (w + 1) * (L + 1) * (Nat.clog 2 (L + 2) + 1) :=
        complexity_mulBits_b2_le_nlogn_loglogn w
    _ ≤ 600002 * (2 * w) * (L + 2) * (L + 2) := by
        gcongr <;> omega
    _ = 1200004 * w * (L + 2) ^ 2 := by ring

/-- **Unconditional asymptotic separation over Karatsuba (`O(w ^ log₂ 3)`):**
for every positive constant `ε > 0`, for all sufficiently large bit-widths `w`, the `B₂` circuit
complexity of `Cslib.Circuits.Boolean.mulBits w` is strictly less than `ε * w ^ (log₂ 3)`. -/
theorem b2_mulBits_strictly_beats_karatsuba_asymptotically {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀,
      (complexity B2Interp (Cslib.Circuits.Boolean.mulBits w) : ℝ) <
        ε * (w : ℝ) ^ Real.logb 2 3 := by
  -- Use `3 / 2 < log₂ 3` to compare `O(w (log₂ w)^2)` against `ε * w ^ (3 / 2)`.
  obtain ⟨M, hM⟩ := exists_nat_gt (1200004 / ε)
  obtain ⟨w₀, hw₀_pos, hdom⟩ := exists_mul_clog_sq_lt_sqrt M
  refine ⟨w₀, fun w hw => ?_⟩
  have hw_pos : 0 < w := lt_of_lt_of_le hw₀_pos hw
  have hw_real_pos : (0 : ℝ) < w := by exact_mod_cast hw_pos
  have hrpow : (w : ℝ) ^ (3 / 2 : ℝ) ≤ (w : ℝ) ^ Real.logb 2 3 :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hw_pos) three_div_two_lt_logb_two_three.le
  set L := Nat.clog 2 (w + 2)
  have hcomp_real : (complexity B2Interp (mulBits w) : ℝ) ≤
      1200004 * (w : ℝ) * ((L + 2 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast complexity_mulBits_le_sq_clog hw_pos
  have hsqrt : ((M * (L + 2) ^ 2 : ℕ) : ℝ) < (w : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq_r : (((M * (L + 2) ^ 2 : ℕ) : ℝ)) ^ (2 : ℕ) < (w : ℝ) := by exact_mod_cast hdom w hw
    have hw_half_sq : ((w : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = (w : ℝ) := by
      rw [← Real.rpow_natCast ((w : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hw_real_pos.le]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (hw_half_sq.symm ▸ hsq_r)
  have hM_mul : (1200004 : ℝ) < ε * (M : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hM
  have h32 : (w : ℝ) * (w : ℝ) ^ (1 / 2 : ℝ) = (w : ℝ) ^ (3 / 2 : ℝ) := by
    calc (w : ℝ) * (w : ℝ) ^ (1 / 2 : ℝ)
        = (w : ℝ) ^ (1 : ℝ) * (w : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = (w : ℝ) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hw_real_pos 1 (1 / 2)).symm
      _ = (w : ℝ) ^ (3 / 2 : ℝ) := by norm_num
  have hL2_pos : (0 : ℝ) < ((L + 2 : ℕ) : ℝ) ^ 2 := by positivity
  calc (complexity B2Interp (mulBits w) : ℝ)
      ≤ 1200004 * ((w : ℝ) * ((L + 2 : ℕ) : ℝ) ^ 2) := by linarith
    _ < (ε * (M : ℝ)) * ((w : ℝ) * ((L + 2 : ℕ) : ℝ) ^ 2) :=
        mul_lt_mul_of_pos_right hM_mul (mul_pos hw_real_pos hL2_pos)
    _ = (ε * (w : ℝ)) * ((M * (L + 2) ^ 2 : ℕ) : ℝ) := by
        push_cast
        ring
    _ < (ε * (w : ℝ)) * (w : ℝ) ^ (1 / 2 : ℝ) :=
        mul_lt_mul_of_pos_left hsqrt (mul_pos hε hw_real_pos)
    _ = ε * (w : ℝ) ^ (3 / 2 : ℝ) := by rw [mul_assoc, h32]
    _ ≤ ε * (w : ℝ) ^ Real.logb 2 3 := mul_le_mul_of_nonneg_left hrpow hε.le

end Cslib.Circuits.Boolean.FermatNegacyclicB2
