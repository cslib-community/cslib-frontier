/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Windowed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedBound
public import CslibFrontier.Init
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Complexity.Classes.Constructible.Pow2Clock
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Separation
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WindowedSpeedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.LinearClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedInit
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.Nat.SizePow
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Windowed virtual-padding contraction from `coNTIME(n^r)` to `Σ₂TIME(n^{1 + ε})`

Establishes the finite-step `S(a)-E` contraction engine for Williams-style `2 cos(π / 7)`
time–space lower bounds (tracked in
[#2896](https://github.com/cslib-community/cslib-frontier/issues/2896)), staying entirely inside
sequential binary multi-tape Turing machines (`MultiTapeTM`) and two-quantifier alternating time
(`Cslib.Complexity.SigmaTwoTIME`), with every intermediate verifier strictly superlinear in its
input length.

Given a `WindowedSlowdown cN sN cD` oracle (realized from `NTIME(n) ⊆ TISP(t, s)` in this module
via virtual zero-padding), any language `B` decided by a `WindowedVirtualInput` machine in time
`M^{t}` and small space `M^{s}` satisfies:
* **Base (`t + s < 2`):** `B ∈ Σ₂TIME(M^{1 + ε})` via `Universal.Windowed.sim` and
  `Cslib.Complexity.mem_SigmaTwoTIME_of_chain`.
* **Step (`t + s ≥ 2`):** Splitting `M^t` steps into `M^{1 - s - η}` blocks of
  `M^{t - 1 + s + η}` steps produces a linear-length existential witness `v` (`|v| = O(M)`) whose
  validity lies in `coNTIME(M^{t - 1 + s + 2η})` (`exists_coNTIME_of_chain`); applying
  `WindowedSlowdown` yields a new `WindowedVirtualInput` machine with time
  `M^{c · (t - 1 + s + 2η)}` and space `M^{δ · (t - 1 + s + 2η)}`, and merging the linear
  existential witness into `Σ₂TIME(M^{1 + ε})` (`exists_linear_mem_SigmaTwoTIME`) completes the
  induction.

Whenever `1 < c < 2`, `r < 1 / (c - 1)`, and `δ` is sufficiently small, iterating the contraction
step finitely many times proves `coNTIME(M^r) ⊆ Σ₂TIME(M^{1 + ε})`
(`Cslib.Complexity.coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_windowedSlowdown`), and composing with
`Cslib.Complexity.windowedSlowdown_of_NTIME_subset_TISP` yields the standalone implication from
`NTIME(n) ⊆ TISP(t, s)`
(`Cslib.Complexity.coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_NTIME_subset_TISP`).

## Main definitions

* `Cslib.Complexity.WindowedVirtualInput`: a deterministic `MultiTapeTM` deciding a language on a
  virtually supplied input word with an `O(|z| + B · polylog)` radius-`B` input-window builder.
* `Cslib.Complexity.WindowedSlowdown`: slowdown hypothesis mapping `NTIME(M^{E/D})` complements
  into `WindowedVirtualInput` machines.

## Main results

* `Cslib.Complexity.exists_linear_mem_SigmaTwoTIME`: merging a linear-length existential witness
  into `Σ₂TIME(n^{aN/aD})`.
* `Cslib.Complexity.coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_windowedSlowdown`: conditional
  finite-step `coNTIME(M^r) ⊆ Σ₂TIME(M^a)` contraction for `r < 1 / (c - 1)` and `a > 1` under
  `WindowedSlowdown`.
* `Cslib.Complexity.windowedSlowdown_of_NTIME_subset_TISP`: virtual zero-padding instantiation from
  `NTIME encBits id ⊆ TISP encBits t s`.
* `Cslib.Complexity.coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_NTIME_subset_TISP`: composed
  `NTIME(n) ⊆ TISP(t, s) → coNTIME(M^r) ⊆ Σ₂TIME(M^a)` contraction theorem.

## References

* [R. Williams, *Inductive Time-Space Lower Bounds for SAT and Related Problems*][Williams2006]
* [R. Williams, *Time-Space Tradeoffs for Counting NP Solutions Modulo Integers*][Williams2008]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open _root_.Turing.MultiTapeTM.Universal.Windowed
open _root_.Turing.MultiTapeTM.ComputableInO (bitsEq linPair linAppend)

/-! ### Part 1: Elementary arithmetic, power-of-two clocks, and linear existential merging -/

private lemma nthRoot_pow_ge_succ {aN aD : ℕ} (haD : 0 < aD) (haN : aD ≤ aN) (m : ℕ) :
    m + 1 ≤ Nat.nthRoot aD ((m + 1) ^ aN) + 1 :=
  (Nat.pow_le_pow_iff_left haD.ne').mp
    ((Nat.pow_le_pow_right (Nat.succ_pos m) haN).trans (Nat.lt_pow_nthRoot_add_one haD.ne' _).le)

private lemma pow2CeilClock_ge_succ {E D : ℕ} (hD : 0 < D) (hDE : D ≤ E) (n : ℕ) :
    n + 1 ≤ pow2CeilClock E D n :=
  (Nat.pow_le_pow_iff_left hD.ne').mp
    ((Nat.pow_le_pow_right (Nat.succ_pos n) hDE).trans (pow_le_pow2CeilClock_pow hD n))

private lemma nthRoot_le_pow2CeilClock {E D n m : ℕ} (hD : 0 < D) (hnm : n ≤ m) :
    Nat.nthRoot D ((n + 1) ^ E) ≤ pow2CeilClock E D m :=
  (Nat.pow_le_pow_iff_left hD.ne').mp
    ((Nat.pow_nthRoot_le (.inl hD.ne')).trans
      ((Nat.pow_le_pow_left (by omega : n + 1 ≤ m + 1) E).trans (pow_le_pow2CeilClock_pow hD m)))

private lemma pow2CeilClock_le_mul_nthRoot {E D : ℕ} (hD : 0 < D) (n : ℕ) :
    pow2CeilClock E D n ≤ (2 ^ (E + 2 * D) + 1) * (Nat.nthRoot D ((n + 1) ^ E) + 1) :=
  le_of_pow_le_mul_pow hD ((pow2CeilClock_pow_le E D n).trans
    (Nat.mul_le_mul_left _ (Nat.lt_pow_nthRoot_add_one hD.ne' _).le))

private lemma size_add_one_le_of_le_mul_pow {y c e n : ℕ} (h : y ≤ c * (n + 1) ^ e) :
    (y + 1).size + 1 ≤ (2 * (c + 1) + e + 4) * (n.size + 1) := by
  have h1 : y + 1 ≤ (c + 1) * (n + 1) ^ e + (c + 1) := by
    have := Nat.one_le_pow e (n + 1) (Nat.succ_pos n)
    nlinarith
  have h2 := (Nat.add_le_add_right (Nat.size_le_size h1) 1).trans (size_mul_pow_add_le (c + 1) e n)
  exact h2.trans (Nat.mul_le_mul_right _ (by omega))

private lemma scaled_succ_pow_le {x y c C D E : ℕ} (hx : x ^ D ≤ C * (y + 1) ^ E) :
    (c * (x + 1)) ^ D ≤ ((c * 2) ^ D * (C + 1)) * (y + 1) ^ E := by
  have h1 : 1 ^ D ≤ (y + 1) ^ E := by
    rw [one_pow]
    exact Nat.one_le_pow _ _ (Nat.succ_pos y)
  calc (c * (x + 1)) ^ D = c ^ D * (x + 1) ^ D := mul_pow _ _ _
    _ ≤ c ^ D * (2 ^ D * (x ^ D + 1 ^ D)) :=
        Nat.mul_le_mul_left _ (add_pow_le_two_pow_mul _ _ _)
    _ ≤ c ^ D * (2 ^ D * (C * (y + 1) ^ E + (y + 1) ^ E)) := by gcongr
    _ = ((c * 2) ^ D * (C + 1)) * (y + 1) ^ E := by
        rw [mul_pow]
        ring

/-- Affine unary clock `K * (pow2CeilClock E D |z| + 1) + K`, computable in time and space
`O(|z| + pow2CeilClock E D |z|)`. -/
private theorem affinePow2Clock_unary_inO (K E D : ℕ) :
    ComputableInO (fun z : List Bool => K * (pow2CeilClock E D z.length + 1) + K) encBits encUnary
      (fun z => z.length + pow2CeilClock E D z.length)
      (fun z => z.length + pow2CeilClock E D z.length) := by
  have haff : ComputableInO (fun z : List Bool => K * (z.length + 1) + K) encBits encUnary
      (fun z => z.length) (fun z => z.length) := by
    have hlin := ComputableInO.unaryLinearLen encBits K
    have hc := ComputableInO.const (encIn := encBits) (encMid := encUnary) K
    refine (hlin.append hc (encOut := encUnary) (g := fun z => K * (z.length + 1) + K) fun z => by
      simp only [encUnary_apply, encBits_apply, List.replicate_add]).mono (4 * (K + 1))
      (fun z => by
        simp only [encBits_apply]
        nlinarith)
      (fun z => by
        simp only [encBits_apply]
        nlinarith)
  have h := haff.comp ((ComputableInO.of_eq (encIn := encUnary) (encMid := encBits)
    fun _ => rfl).comp (pow2CeilClock_unary_inO E D))
  refine (h.of_enc_eq (g := fun z : List Bool => K * (pow2CeilClock E D z.length + 1) + K)
    fun z => by simp only [Function.comp_apply, List.length_replicate]).mono 8
    (fun z => by enc_len [Function.comp_apply]) (fun z => by enc_len [Function.comp_apply])

private lemma nthRoot_pow_linear_scale {aN aD : ℕ} (haD : 0 < aD) (C : ℕ) :
    ∃ K : ℕ, ∀ m : ℕ,
      Nat.nthRoot aD ((C * (m + 1) + C + 1) ^ aN) + 1 ≤
        K * (Nat.nthRoot aD ((m + 1) ^ aN) + 1) + K := by
  let K := (2 * C + 2) ^ aN + 1
  refine ⟨K, fun m => ?_⟩
  have hpow : (Nat.nthRoot aD ((C * (m + 1) + C + 1) ^ aN)) ^ aD ≤
      (K * (Nat.nthRoot aD ((m + 1) ^ aN) + 1)) ^ aD := by
    have h1 : C * (m + 1) + C + 1 ≤ (2 * C + 2) * (m + 1) := by nlinarith
    have h2 : (2 * C + 2) ^ aN ≤ K ^ aD :=
      (by
        dsimp only [K]
        omega : (2 * C + 2) ^ aN ≤ K).trans (Nat.le_self_pow haD.ne' _)
    calc (Nat.nthRoot aD ((C * (m + 1) + C + 1) ^ aN)) ^ aD
        ≤ (C * (m + 1) + C + 1) ^ aN := Nat.pow_nthRoot_le (.inl haD.ne')
      _ ≤ ((2 * C + 2) * (m + 1)) ^ aN := Nat.pow_le_pow_left h1 aN
      _ = (2 * C + 2) ^ aN * (m + 1) ^ aN := mul_pow _ _ _
      _ ≤ K ^ aD * (Nat.nthRoot aD ((m + 1) ^ aN) + 1) ^ aD :=
          Nat.mul_le_mul h2 (Nat.lt_pow_nthRoot_add_one haD.ne' _).le
      _ = (K * (Nat.nthRoot aD ((m + 1) ^ aN) + 1)) ^ aD := (mul_pow _ _ _).symm
  have hle := (Nat.pow_le_pow_iff_left haD.ne').mp hpow
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    omega
  omega

/-- **Merging a linear-length existential witness into `Σ₂TIME`.**
If `P ∈ Σ₂TIME(Nat.nthRoot aD ((n + 1) ^ aN) + 1)` with `aD ≤ aN` (`0 < aD`) and
`z ∈ B ↔ ∃ v, v.length = c_v * (z.length + 1) ∧ delimit z ++ v ∈ P`, then
`B ∈ Σ₂TIME(Nat.nthRoot aD ((n + 1) ^ aN) + 1)`. -/
theorem exists_linear_mem_SigmaTwoTIME {B P : Set (List Bool)} {aN aD c_v : ℕ}
    (haD : 0 < aD) (haN : aD ≤ aN)
    (hP : P ∈ SigmaTwoTIME encBits (fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1))
    (hB : ∀ z : List Bool, z ∈ B ↔ ∃ v : List Bool, v.length = c_v * (z.length + 1) ∧
      delimit z ++ v ∈ P) :
    B ∈ SigmaTwoTIME encBits (fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1) := by
  obtain ⟨V_in, c_in, hV_in, hc_in⟩ := mem_SigmaTwoTIME_iff.mp hP
  let τ (m : ℕ) : ℕ := Nat.nthRoot aD ((m + 1) ^ aN) + 1
  obtain ⟨K_sc, hK_sc⟩ := nthRoot_pow_linear_scale (aN := aN) haD (c_v + 4)
  have hτ_scale (z v : List Bool) (hv : v.length = c_v * (z.length + 1)) :
      τ (delimit z ++ v).length ≤ K_sc * τ z.length + K_sc := by
    have hlen : (delimit z ++ v).length + 1 ≤ (c_v + 4) * (z.length + 1) + (c_v + 4) + 1 := by
      rw [List.length_append, length_delimit, hv]
      nlinarith
    have hmono : Nat.nthRoot aD (((delimit z ++ v).length + 1) ^ aN) ≤
        Nat.nthRoot aD (((c_v + 4) * (z.length + 1) + (c_v + 4) + 1) ^ aN) :=
      (Nat.le_nthRoot_iff haD.ne').2
        ((Nat.pow_nthRoot_le (.inl haD.ne')).trans (Nat.pow_le_pow_left hlen aN))
    exact (Nat.add_le_add_right hmono 1).trans (hK_sc z.length)
  let V_out (x : List Bool × (List Bool × List Bool)) : Bool :=
    let v := undelimit x.2.1
    let w₁ := dropDelimited x.2.1
    decide (v.length = c_v * (x.1.length + 1)) &&
      (x.2.1.drop (w₁.length + w₁.length)).isEmpty &&
      (w₁.drop x.2.2.length).isEmpty &&
      V_in (delimit x.1 ++ v, (w₁, x.2.2.take w₁.length))
  have hV_out : ComputableInO V_out (encProd encBits (encProd encBits encBits)) encBool
      (fun x => (encProd encBits (encProd encBits encBits) x).length)
      (fun x => (encProd encBits (encProd encBits encBits) x).length) := by
    let eOut := encProd encBits (encProd encBits encBits)
    have hz := ComputableInO.fst encBits (encProd encBits encBits)
    have hU := (ComputableInO.fst encBits encBits).comp_linear (ComputableInO.snd encBits _)
    have hV := (ComputableInO.snd encBits encBits).comp_linear (ComputableInO.snd encBits _)
    have hv := hU.undelimit'
    have hw₁ := hU.dropDelimited'
    have hg1 : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
        decide ((undelimit x.2.1).length = c_v * (x.1.length + 1))) eOut encBool
        (fun x => (eOut x).length) (fun x => (eOut x).length) := by
      have h := linPair bitsEq
        ((ComputableInO.of_eq (encIn := encUnary) (encMid := encBits) fun _ => rfl).comp_linear
          (ComputableInO.lengthUnary.comp_linear hv))
        ((ComputableInO.of_eq (encIn := encUnary) (encMid := encBits) fun _ => rfl).comp_linear
          ((ComputableInO.unaryLinearLen encBits c_v).comp_linear hz))
      exact h.of_enc_eq fun x => congrArg encBool (by
        change decide ((undelimit x.2.1).length = c_v * (x.1.length + 1)) =
          decide (List.replicate (undelimit x.2.1).length true =
            List.replicate (c_v * (x.1.length + 1)) true)
        rw [decide_eq_decide]
        exact ⟨fun heq => by rw [heq], fun heq => by
          simpa only [List.length_replicate] using congrArg List.length heq⟩)
    have hw₁_u := ComputableInO.lengthUnary.comp_linear hw₁
    have h2w₁_u : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
        (dropDelimited x.2.1).length + (dropDelimited x.2.1).length) eOut encUnary
        (fun x => (eOut x).length) (fun x => (eOut x).length) :=
      (hw₁_u.append hw₁_u (encOut := encUnary)
        (g := fun x => (dropDelimited x.2.1).length + (dropDelimited x.2.1).length) fun x => by
        simp only [encUnary_apply, List.replicate_add]
        rfl).mono 4
        (fun _ => by
          dsimp only [eOut]
          omega)
        (fun _ => by
          dsimp only [eOut]
          omega)
    have hEmpty : ∀ {f : List Bool × (List Bool × List Bool) → List Bool},
        ComputableInO f eOut encBits (fun x => (eOut x).length) (fun x => (eOut x).length) →
        ComputableInO (fun x => (f x).isEmpty) eOut encBool
          (fun x => (eOut x).length) (fun x => (eOut x).length) :=
      fun hf => (linPair bitsEq hf (ComputableInO.const (encIn := eOut) (encMid := encBits) [])
        ).of_enc_eq fun x => congrArg encBool (by
          dsimp only [Function.comp_apply]
          rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq])
    have hg2 := hEmpty (linPair ComputableInDegree.bitsDrop.inO_one hU h2w₁_u)
    have hg3 := hEmpty (linPair ComputableInDegree.bitsDrop.inO_one hw₁
      (ComputableInO.lengthUnary.comp_linear hV))
    have hzv := linAppend hz.delimit' hv
    have hw₂ := linPair ComputableInDegree.bitsTake.inO_one hV hw₁_u
    have hvin := linPair hV_in hzv ((hw₁.prod hw₂).mono (T' := fun x => (eOut x).length)
      (S' := fun x => (eOut x).length) 2
      (fun _ => by
        dsimp only [eOut]
        omega)
      (fun _ => by
        dsimp only [eOut]
        omega))
    exact (((hg1.and' hg2).and' hg3).and' hvin).mono 8
      (fun _ => by
        dsimp only [eOut]
        omega)
      (fun _ => by
        dsimp only [eOut]
        omega)
  let c_out : ℕ := 4 * c_v + 2 * (c_in * K_sc + c_in) + 8
  refine mem_SigmaTwoTIME_iff.mpr ⟨V_out, c_out, hV_out, fun z L hL => ?_⟩
  have hL_split (v : List Bool) (hv : v.length = c_v * (z.length + 1)) :
      2 * (2 * v.length + 1) ≤ L ∧
      2 * (c_in * τ (delimit z ++ v).length + c_in) ≤ L := by
    have h1 : z.length + 1 ≤ τ z.length := nthRoot_pow_ge_succ haD haN z.length
    have h2 := hτ_scale z v hv
    have hL' : c_out * τ z.length + c_out ≤ L := hL
    have h3 : 2 * (2 * v.length + 1) ≤ 4 * c_v * τ z.length + 4 := by
      rw [hv]
      have := Nat.mul_le_mul_left c_v h1
      nlinarith
    have h4 : 2 * (c_in * τ (delimit z ++ v).length + c_in) ≤
        2 * (c_in * K_sc) * τ z.length + 2 * (c_in * K_sc + c_in) := by
      have := Nat.mul_le_mul_left c_in h2
      nlinarith
    have hc1 : 4 * c_v * τ z.length + 4 ≤ c_out * τ z.length + c_out := by
      have hle : 4 * c_v ≤ c_out := by
        dsimp only [c_out]
        omega
      have := Nat.mul_le_mul_right (τ z.length) hle
      dsimp only [c_out] at this ⊢
      omega
    have hc2 : 2 * (c_in * K_sc) * τ z.length + 2 * (c_in * K_sc + c_in) ≤
        c_out * τ z.length + c_out := by
      have hle : 2 * (c_in * K_sc) ≤ c_out := by
        dsimp only [c_out]
        omega
      have := Nat.mul_le_mul_right (τ z.length) hle
      dsimp only [c_out] at this ⊢
      omega
    exact ⟨h3.trans (hc1.trans hL'), h4.trans (hc2.trans hL')⟩
  rw [hB z]
  constructor
  · rintro ⟨v, hv, hfv⟩
    obtain ⟨hL1, hL2⟩ := hL_split v hv
    let L_in := L - (2 * v.length + 1)
    have hLin_ge : c_in * τ (encBits (delimit z ++ v)).length + c_in ≤ L_in := by
      simp only [encBits_apply, L_in]
      omega
    obtain ⟨w₁, hw₁_len, hw₁_ok⟩ := (hc_in (delimit z ++ v) L_in hLin_ge).mp hfv
    let U := delimit v ++ w₁
    have hU_len : U.length = L := by enc_len [U, hw₁_len, L_in]
    refine ⟨U, hU_len, fun V hV => ?_⟩
    have hg2 : (U.drop (w₁.length + w₁.length)).isEmpty = true := by
      rw [List.isEmpty_iff, List.drop_eq_nil_iff, hU_len, hw₁_len]
      omega
    have hg3 : (w₁.drop V.length).isEmpty = true := by
      rw [List.isEmpty_iff, List.drop_eq_nil_iff, hw₁_len, hV]
      omega
    have hv_take : (V.take w₁.length).length = L_in := by
      rw [List.length_take, hV, hw₁_len]
      omega
    dsimp only [V_out]
    rw [undelimit_delimit_append, dropDelimited_delimit_append, decide_eq_true hv, hg2, hg3]
    simpa only [Bool.and_self, Bool.true_and] using hw₁_ok (V.take w₁.length) hv_take
  · rintro ⟨U, hU, hV⟩
    let v := undelimit U
    let w₁ := dropDelimited U
    have hbase := hV (List.replicate L false) List.length_replicate
    simp only [V_out, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
      List.drop_eq_nil_iff] at hbase
    have hv_len : v.length = c_v * (z.length + 1) := hbase.1.1.1
    have hU_2w₁ : L ≤ w₁.length + w₁.length := hU ▸ hbase.1.1.2
    have hw₁_le_L : w₁.length ≤ L := hU ▸ length_dropDelimited_le U
    obtain ⟨_, hL2⟩ := hL_split v hv_len
    have hw₁_ge : c_in * τ (encBits (delimit z ++ v)).length + c_in ≤ w₁.length := by
      simp only [encBits_apply]
      omega
    refine ⟨v, hv_len, (hc_in (delimit z ++ v) w₁.length hw₁_ge).mpr ⟨w₁, rfl, fun w₂ hw₂ => ?_⟩⟩
    let V := w₂ ++ List.replicate (L - w₁.length) false
    have hV_len : V.length = L := by
      simp only [V, List.length_append, List.length_replicate, hw₂]
      omega
    have hok := hV V hV_len
    simp only [V_out, Bool.and_eq_true] at hok
    have hok2 : V_in (delimit z ++ v, (w₁, V.take w₁.length)) = true := hok.2
    rwa [List.take_left' hw₂] at hok2

/-! ### Part 2: Generic `exists_coNTIME_of_chain` (linear existential chain + `coNTIME` check) -/

private def wcRest (w₀ u v : List Bool) : List (List Bool) :=
  (w₀ :: frames (dropDelimited u)).drop (leadingTrues v)

/-- Chain check clocked by `repeatPow2 k_clk (true :: v)` (linear in `|z| + |v|`). -/
private def wcChainCheck (rF rG : List Bool × List Bool → List Bool) (k_clk : ℕ)
    (pb w₀ u v : List Bool) : Bool :=
  let clk := repeatPow2 k_clk (true :: v)
  let R := wcRest w₀ u v
  R.isEmpty ||
    (R.tail.isEmpty && decide (((rG (clk, delimit pb ++ R.headD [])).take 2) = [true])) ||
    (!R.tail.isEmpty &&
      decide ((((rF (clk, delimit pb ++ (delimit (R.headD []) ++ undelimit u))).drop
          (cvPos v)).take 1) =
        (((delimit (R.tail.headD []) ++ [true]).drop (cvPos v)).take 1)))

private lemma wcChainCheck_inO {rF rG : List Bool × List Bool → List Bool} (k_clk : ℕ)
    (w₀ : List Bool) (Pb : List Bool → List Bool)
    (hP : ComputableInO Pb encBits encBits (fun z => z.length) (fun z => z.length))
    (hrF : ComputableInO rF (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length) (fun p => (encProd encBits encBits p).length))
    (hrG : ComputableInO rG (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length) (fun p => (encProd encBits encBits p).length)) :
    ComputableInO (fun p : List Bool × List Bool =>
        wcChainCheck rF rG k_clk (Pb (undelimit p.1)) w₀ (undelimit (dropDelimited p.1)) p.2)
      (encProd encBits encBits) encBool
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) := by
  let eIn := encProd encBits encBits
  have hz := ComputableInO.fst encBits encBits
  have hv := ComputableInO.snd encBits encBits
  have hu := hz.dropDelimited'.undelimit'
  have hpb := (hP.comp_linear hz.undelimit').delimit'
  have hclk := (ComputableInO.repeatPow2 k_clk).comp_linear
    (linAppend (ComputableInO.const (encIn := eIn) (encMid := encBits) [true]) hv)
  have hi := leadingTrues_inO.comp_linear hv
  have hpos := leadingTrues_inO.comp_linear
    (linPair ComputableInDegree.bitsDrop.inO_one hv (ComputableInO.unarySucc'.comp_linear hi))
  have hchain := linPair (ComputableInO.cons' (enc := encBits))
    (ComputableInO.const (encIn := eIn) (encMid := encBits) w₀)
    (computableInDegree_frames.inO_one.comp_linear hu.dropDelimited')
  have hR := linPair (ComputableInDegree.dropUnary encBits).inO_one hchain hi
  have hRt := (ComputableInO.tail' (enc := encBits)).comp_linear hR
  have hR_empty := (ComputableInDegree.listIsEmpty encBits).inO_one.comp_linear hR
  have hRt_empty := (ComputableInDegree.listIsEmpty encBits).inO_one.comp_linear hRt
  have hw := (ComputableInO.headD' (enc := encBits) []).comp_linear hR
  have hw' := (ComputableInO.headD' (enc := encBits) []).comp_linear hRt
  have hgoal := linPair bitsEq
    (linPair ComputableInDegree.bitsTake.inO_one
      (linPair hrG hclk (linAppend hpb hw))
      (ComputableInO.const (encIn := eIn) (encMid := encUnary) 2))
    (ComputableInO.const (encIn := eIn) (encMid := encBits) [true])
  have hstepL := linPair ComputableInDegree.bitsTake.inO_one
    (linPair ComputableInDegree.bitsDrop.inO_one
      (linPair hrF hclk (linAppend hpb (linAppend hw.delimit' hu.undelimit'))) hpos)
    (ComputableInO.const (encIn := eIn) (encMid := encUnary) 1)
  have hstepR := linPair ComputableInDegree.bitsTake.inO_one
    (linPair ComputableInDegree.bitsDrop.inO_one
      (linAppend hw'.delimit' (ComputableInO.const (encIn := eIn) (encMid := encBits) [true]))
      hpos)
    (ComputableInO.const (encIn := eIn) (encMid := encUnary) 1)
  have hstep := linPair bitsEq hstepL hstepR
  exact (((hR_empty.or' (hRt_empty.and' hgoal)).or' ((hRt_empty.not').and' hstep)).mono 8
    (fun _ => by
      dsimp only [eIn]
      omega)
    (fun _ => by
      dsimp only [eIn]
      omega)).of_enc_eq fun _ => rfl

/-- If a family `f : ℕ → List Bool` consists solely of prefixes of `tgt` and agrees with `cand` at
every 1-bit slice `j ≤ cand.length`, then `cand` is a prefix of `tgt`. -/
private lemma prefix_of_forall_take_drop_prefix_wc {cand tgt : List Bool} {f : ℕ → List Bool}
    (hpre : ∀ j, f j <+: tgt)
    (heq : ∀ j ≤ cand.length, ((f j).drop j).take 1 = (cand.drop j).take 1) :
    cand <+: tgt := by
  have hlen_le : cand.length ≤ tgt.length := by
    by_contra hgt
    push Not at hgt
    have h0 := heq tgt.length hgt.le
    rw [List.drop_eq_nil_iff.mpr (hpre tgt.length).length_le, List.take_nil] at h0
    have hne : (cand.drop tgt.length).take 1 ≠ [] := by
      rw [ne_eq, List.take_eq_nil_iff, List.drop_eq_nil_iff]
      push Not
      exact ⟨Nat.one_ne_zero, hgt⟩
    exact hne h0.symm
  refine ⟨tgt.drop cand.length, ?_⟩
  conv_rhs => rw [← List.take_append_drop cand.length tgt]
  congr 1
  refine eq_of_forall_take_drop fun j hj => ?_
  have htake_len : (tgt.take cand.length).length = cand.length := List.length_take_of_le hlen_le
  by_cases hlt : j < cand.length
  · obtain ⟨t, ht⟩ := hpre j
    have h0 := heq j (by omega)
    have hge_j : j < (f j).length := by
      by_contra hle
      push Not at hle
      rw [List.drop_eq_nil_iff.mpr hle, List.take_nil] at h0
      have hne : (cand.drop j).take 1 ≠ [] := by
        rw [ne_eq, List.take_eq_nil_iff, List.drop_eq_nil_iff]
        push Not
        exact ⟨Nat.one_ne_zero, hlt⟩
      exact hne h0.symm
    rw [← h0]
    have hget1 :
        ((tgt.take cand.length).drop j).take 1 = [tgt[j]'(lt_of_lt_of_le hlt hlen_le)] := by
      rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero,
        List.getElem_take]
    have hget2 : ((f j).drop j).take 1 = [(f j)[j]'hge_j] := by
      rw [List.drop_eq_getElem_cons hge_j, List.take_succ_cons, List.take_zero]
    rw [hget1, hget2]
    congr 1
    have happ := congrArg (fun l => l[j]?) ht
    rw [List.getElem?_append_left hge_j, List.getElem?_eq_getElem hge_j,
      List.getElem?_eq_getElem (lt_of_lt_of_le hlt hlen_le)] at happ
    exact Option.some.inj happ
  · have heq_j : j = cand.length := by omega
    subst heq_j
    rw [List.drop_eq_nil_iff.mpr htake_len.le, List.drop_eq_nil_iff.mpr le_rfl]

/-- **One-step chain-to-`coNTIME` split:** given a chain `(P, s₀, next, goal)` where honest witness
lists have linear length `O(|z|)` and each step/goal costs `O(|z|^{bN/bD})` (`0 < bD ≤ bN`), there
exist a constant `c_v` and a language `P_good` such that:
1. `z ∈ A ↔ ∃ v, v.length = c_v * (z.length + 1) ∧ delimit z ++ v ∈ P_good`, and
2. `P_goodᶜ ∈ NTIME encBits (fun m => Nat.nthRoot bD ((m + 1) ^ bN) + 1)`. -/
private theorem exists_coNTIME_of_chain {π σ : Type} {eP : π ↪ List Bool} {eS : σ ↪ List Bool}
    {A : Set (List Bool)} {bN bD : ℕ} {P : List Bool → π} {s₀ : σ}
    {next : π × (σ × List Bool) → σ} {goal : π × σ → Bool}
    {Tn Sn : π × (σ × List Bool) → ℕ} {Tg Sg : π × σ → ℕ}
    (hbD : 0 < bD) (hbN : bD ≤ bN)
    (hP : ComputableInO P encBits eP (fun z => z.length) (fun z => z.length))
    (hnext : ComputableInO (fun x => (next x, true)) (encProd eP (encProd eS encBits))
      (encProd eS encBool) Tn Sn)
    (hgoal : ComputableInO goal (encProd eP eS) encBool Tg Sg)
    (hsound : ∀ z bw m, goal (P z, (fun s => next (P z, (s, bw)))^[m] s₀) = true → z ∈ A)
    (hcomplete : ∃ D_u D_t : ℕ, ∀ z ∈ A, ∃ bw m,
      goal (P z, (fun s => next (P z, (s, bw)))^[m] s₀) = true ∧
      (∀ i < m, Tn (P z, ((fun s => next (P z, (s, bw)))^[i] s₀, bw)) ≤
        D_t * (Nat.nthRoot bD ((z.length + 1) ^ bN) + 1) + D_t) ∧
      Tg (P z, (fun s => next (P z, (s, bw)))^[m] s₀) ≤
        D_t * (Nat.nthRoot bD ((z.length + 1) ^ bN) + 1) + D_t ∧
      (encProd encBits (encList eS) (bw, (List.range m).map
        fun i => (fun s => next (P z, (s, bw)))^[i + 1] s₀)).length ≤
        D_u * (z.length + 1)) :
    ∃ (c_v : ℕ) (P_good : Set (List Bool)),
      (∀ z : List Bool, z ∈ A ↔ ∃ v : List Bool, v.length = c_v * (z.length + 1) ∧
        delimit z ++ v ∈ P_good) ∧
      P_goodᶜ ∈ NTIME encBits (fun m => Nat.nthRoot bD ((m + 1) ^ bN) + 1) := by
  obtain ⟨D_u, D_t, hcomp⟩ := hcomplete
  obtain ⟨cF, rF, hrF, hpreF, heqF⟩ := exists_replay hnext
  obtain ⟨cG, rG, hrG, hpreG, heqG⟩ := exists_replay hgoal
  let c_v : ℕ := 2 * D_u + 8
  let k_clk : ℕ := (cF + cG + 1) * (2 * D_t + 4) + 8
  have hk_clk : (cF + cG + 1) * (2 * D_t + 4) + 8 ≤ 2 ^ k_clk :=
    (Nat.lt_two_pow_self (n := k_clk)).le
  let ℓ (w : List Bool) : ℕ := 4 * (pow2CeilClock bN bD w.length + 1) + 4
  let P_good : Set (List Bool) :=
    {w | ∀ v : List Bool, v.length = ℓ w →
      wcChainCheck rF rG k_clk (eP (P (undelimit w))) (eS s₀)
        (undelimit (dropDelimited w)) v = true}
  have hℓ_ge_len (w : List Bool) : 4 * (w.length + 1) + 4 ≤ ℓ w :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 4
      ((pow2CeilClock_ge_succ hbD hbN w.length).trans (Nat.le_succ _))) 4
  have hℓ_ge_root (w : List Bool) (n : ℕ) (hn : n ≤ w.length) :
      Nat.nthRoot bD ((n + 1) ^ bN) + 1 ≤ ℓ w :=
    (Nat.add_le_add_right (nthRoot_le_pow2CeilClock (E := bN) hbD hn) 1).trans
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 4)) (Nat.le_add_right _ 4))
  have hℓ_le_root (w : List Bool) :
      ℓ w ≤ (4 * 2 ^ (bN + 2 * bD) + 12) * (Nat.nthRoot bD ((w.length + 1) ^ bN) + 1) := by
    have hle := pow2CeilClock_le_mul_nthRoot (E := bN) hbD w.length
    have h1 : 1 ≤ Nat.nthRoot bD ((w.length + 1) ^ bN) + 1 := Nat.succ_pos _
    dsimp only [ℓ]
    nlinarith
  refine ⟨c_v, P_good, fun z => ⟨?_, ?_⟩, ?_⟩
  · -- Completeness
    intro hz
    obtain ⟨bw, m, hgoal_ok, hTn, hTg, hu_len⟩ := hcomp z hz
    let step (s : σ) : σ := next (P z, (s, bw))
    let u := encProd encBits (encList eS) (bw, (List.range m).map fun i => step^[i + 1] s₀)
    have h2u : 2 * u.length + 1 ≤ c_v * (z.length + 1) := by
      dsimp only [u, c_v] at hu_len ⊢
      nlinarith
    let v_wit := delimit u ++ List.replicate (c_v * (z.length + 1) - (2 * u.length + 1)) false
    have hv_len : v_wit.length = c_v * (z.length + 1) := by enc_len [v_wit]
    refine ⟨v_wit, hv_len, fun v hv => ?_⟩
    set w := delimit z ++ v_wit
    have hunf_w : undelimit w = z := undelimit_delimit_append _ _
    have hunf_df : undelimit (dropDelimited w) = u := by
      rw [show dropDelimited w = v_wit from dropDelimited_delimit_append _ _]
      exact undelimit_delimit_append _ _
    have hz_le_w : z.length ≤ w.length := by enc_len [w]
    have hclk_ge (X : ℕ) (hX : X ≤ D_t * (Nat.nthRoot bD ((z.length + 1) ^ bN) + 1) + D_t) :
        (cF + cG + 1) * (X + 1) ≤ (repeatPow2 k_clk (true :: v)).length := by
      rw [length_repeatPow2, List.length_cons, hv]
      have hrt := hℓ_ge_root w z.length hz_le_w
      have hX1 : X + 1 ≤ (2 * D_t + 4) * (ℓ w + 1) := by
        have := Nat.mul_le_mul_left D_t hrt
        have := Nat.le_mul_of_pos_right D_t (show 1 ≤ ℓ w by omega)
        nlinarith
      calc (cF + cG + 1) * (X + 1)
          ≤ ((cF + cG + 1) * (2 * D_t + 4)) * (ℓ w + 1) := by
              rw [Nat.mul_assoc]
              exact Nat.mul_le_mul_left _ hX1
        _ ≤ 2 ^ k_clk * (ℓ w + 1) := Nat.mul_le_mul_right _ (by omega)
    have hu_bw : undelimit u = bw := by
      simp only [u, encProd_apply, encBits_apply, undelimit_delimit_append]
    have hchain : eS s₀ :: frames (dropDelimited u) =
        (List.range (m + 1)).map (fun i => eS (step^[i] s₀)) := by
      have hu_df : dropDelimited u = encList eS ((List.range m).map fun i => step^[i + 1] s₀) := by
        simp only [u, encProd_apply, encBits_apply, dropDelimited_delimit_append]
      rw [hu_df, frames_encList, List.map_map, List.range_succ_eq_map, List.map_cons]
      simp only [List.map_map, Function.comp_def, Function.iterate_zero_apply]
    rw [hunf_w, hunf_df]
    set i := leadingTrues v
    by_cases him : i < m
    · have hR : wcRest (eS s₀) u v =
          eS (step^[i] s₀) :: eS (step^[i + 1] s₀) ::
            ((List.range (m + 1)).map (fun k => eS (step^[k] s₀))).drop (i + 2) := by
        rw [wcRest, show leadingTrues v = i from rfl, hchain,
          List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
        simp
      have hstep_eq : rF (repeatPow2 k_clk (true :: v),
          delimit (eP (P z)) ++ (delimit (eS (step^[i] s₀)) ++ bw)) =
          delimit (eS (step^[i + 1] s₀)) ++ [true] := by
        change rF (_, encProd eP (encProd eS encBits) (P z, (step^[i] s₀, bw))) = _
        rw [heqF _ _ ((Nat.mul_le_mul_right _ (by omega)).trans (hclk_ge _ (hTn i him)))]
        simp only [encProd_apply, encBool_apply, Function.iterate_succ_apply', step]
      simp only [wcChainCheck, hR, List.isEmpty_cons, List.tail_cons, Bool.false_or,
        Bool.false_and, Bool.not_false, Bool.true_and, List.headD_cons, hu_bw,
        hstep_eq, decide_true]
    · by_cases heq : i = m
      · have hR : wcRest (eS s₀) u v = [eS (step^[m] s₀)] := by
          rw [wcRest, hchain, show leadingTrues v = m from heq,
            List.drop_eq_getElem_cons (by simp)]
          simp
        have hgoal_eq : rG (repeatPow2 k_clk (true :: v),
            delimit (eP (P z)) ++ eS (step^[m] s₀)) = [true] := by
          change rG (_, encProd eP eS (P z, step^[m] s₀)) = _
          rw [heqG _ _ ((Nat.mul_le_mul_right _ (by omega)).trans (hclk_ge _ hTg)), hgoal_ok]
          rfl
        simp only [wcChainCheck, hR, List.isEmpty_cons, List.tail_cons, List.isEmpty_nil,
          Bool.false_or, Bool.true_and, List.headD_cons, hgoal_eq, List.take_succ_cons,
          List.take_nil, decide_true, Bool.true_or]
      · have hnil : wcRest (eS s₀) u v = [] := by
          rw [wcRest, hchain, List.drop_eq_nil_iff, List.length_map, List.length_range]
          omega
        simp only [wcChainCheck, hnil, List.isEmpty_nil, Bool.true_or]
  · -- Soundness
    rintro ⟨v_wit, _, hgood⟩
    set w := delimit z ++ v_wit
    have hunf_w : undelimit w = z := undelimit_delimit_append _ _
    let u := undelimit (dropDelimited w)
    let bw := undelimit u
    let E := dropDelimited u
    let step (s : σ) : σ := next (P z, (s, bw))
    have hE_le_w : E.length ≤ w.length := by
      have := length_undelimit_add_dropDelimited_le (dropDelimited w)
      have := length_dropDelimited_le w
      exact (length_dropDelimited_le u).trans (by
        dsimp only [u]
        omega)
    have hstep_ind : ∀ i ≤ (frames E).length,
        wcRest (eS s₀) u (pick i 0 (ℓ w)) = eS (step^[i] s₀) :: (frames E).drop i := by
      intro i hi
      induction i with
      | zero => simp [wcRest, leadingTrues_pick, E]
      | succ i ih =>
        have ihi := ih (by omega)
        obtain ⟨w', r, hwr⟩ : ∃ w' r, (frames E).drop i = w' :: r :=
          ⟨_, _, List.drop_eq_getElem_cons (by omega)⟩
        rw [hwr] at ihi
        have hiw'_len : i + 2 * w'.length ≤ E.length := add_two_mul_length_le_of_drop_frames hwr
        have hpref_eq : ∀ j ≤ (delimit w' ++ [true]).length,
            ((rF (repeatPow2 k_clk (true :: pick i j (ℓ w)),
              encProd eP (encProd eS encBits) (P z, (step^[i] s₀, bw)))).drop j).take 1 =
            ((delimit w' ++ [true]).drop j).take 1 := by
          intro j hj
          have hpick : i + j + 2 ≤ ℓ w := by
            have := hℓ_ge_len w
            simp only [List.length_append, length_delimit, List.length_singleton] at hj
            omega
          have hok := hgood (pick i j (ℓ w)) (length_pick hpick)
          rw [hunf_w] at hok
          have hR_ij : wcRest (eS s₀) u (pick i j (ℓ w)) = eS (step^[i] s₀) :: w' :: r := by
            simpa only [wcRest, leadingTrues_pick] using ihi
          change wcChainCheck rF rG k_clk (eP (P z)) (eS s₀) u (pick i j (ℓ w)) = true at hok
          simp only [wcChainCheck, hR_ij, List.isEmpty_cons, List.tail_cons,
            Bool.false_or, Bool.false_and, Bool.not_false, Bool.true_and, List.headD_cons,
            cvPos_pick, decide_eq_true_eq] at hok
          simpa only [encProd_apply, encBits_apply, bw] using hok
        have htarget : encProd eS encBool (next (P z, (step^[i] s₀, bw)), true) =
            delimit (eS (step^[i + 1] s₀)) ++ [true] := by
          simp only [encProd_apply, encBool_apply, Function.iterate_succ_apply', step]
        have hw'_eq : w' = eS (step^[i + 1] s₀) := eq_of_delimit_prefix <|
          prefix_of_forall_take_drop_prefix_wc
            (f := fun j => rF (repeatPow2 k_clk (true :: pick i j (ℓ w)),
              encProd eP (encProd eS encBits) (P z, (step^[i] s₀, bw))))
            (fun j => htarget ▸ hpreF _ (P z, (step^[i] s₀, bw))) hpref_eq
        rw [wcRest, leadingTrues_pick, ← List.tail_drop]
        have h1 : wcRest (eS s₀) u (pick i 0 (ℓ w)) = (eS s₀ :: frames E).drop i := by
          simp [wcRest, leadingTrues_pick, E]
        rw [← h1, ihi, List.tail_cons, hw'_eq, ← List.tail_drop, hwr, List.tail_cons]
    set m := (frames E).length
    have hm_le : m + 2 ≤ ℓ w := by
      have := length_frames_le E
      have := hℓ_ge_len w
      omega
    have hRm : wcRest (eS s₀) u (pick m 0 (ℓ w)) = [eS (step^[m] s₀)] := by
      rw [hstep_ind m le_rfl, List.drop_length]
    have hok := hgood (pick m 0 (ℓ w)) (length_pick (by omega))
    rw [hunf_w] at hok
    change wcChainCheck rF rG k_clk (eP (P z)) (eS s₀) u (pick m 0 (ℓ w)) = true at hok
    simp only [wcChainCheck, hRm, List.isEmpty_cons, List.tail_cons, List.isEmpty_nil,
      Bool.false_or, Bool.true_and, List.headD_cons, Bool.not_true, Bool.false_and,
      Bool.or_false, decide_eq_true_eq] at hok
    have hpre := hpreG (repeatPow2 k_clk (true :: pick m 0 (ℓ w))) (P z, step^[m] s₀)
    simp only [encProd_apply] at hpre
    refine hsound z bw m ?_
    cases hg : goal (P z, step^[m] s₀)
    · rw [hg, encBool_apply] at hpre
      obtain ⟨t, ht⟩ := hpre
      cases hval : rG (repeatPow2 k_clk (true :: pick m 0 (ℓ w)),
          delimit (eP (P z)) ++ eS (step^[m] s₀)) with
      | nil => simp [hval] at hok
      | cons b bs =>
        rw [hval, List.cons_append] at ht
        obtain rfl : b = false := (List.cons.inj ht).1
        simp [hval] at hok
    · rfl
  · -- `P_goodᶜ ∈ NTIME encBits (fun m => Nat.nthRoot bD ((m + 1) ^ bN) + 1)`
    have hV_not := (wcChainCheck_inO k_clk (eS s₀) (fun z => eP (P z))
      (hP.of_enc_eq fun _ => rfl) hrF hrG).not'
    have hNT := setOf_exists_mem_NTIME
      (t := fun m => Nat.nthRoot bD ((m + 1) ^ bN) + 1)
      (C := 20 * (4 * 2 ^ (bN + 2 * bD) + 12) + 20)
      (affinePow2Clock_unary_inO 4 bN bD) hV_not fun w v hv => by
        have h1 := hℓ_le_root w
        have h2 : w.length ≤ ℓ w := by
          have := hℓ_ge_len w
          omega
        have h3 : pow2CeilClock bN bD w.length ≤ ℓ w := by
          dsimp only [ℓ]
          omega
        simp only [encBits_apply, length_encProd, hv]
        nlinarith
    convert hNT using 1
    ext w
    simp only [Set.mem_compl_iff, P_good, Set.mem_ofPred_eq, not_forall, Bool.not_eq_true',
      Bool.not_eq_true, exists_prop]
    rfl

/-! ### Part 3: `WindowedVirtualInput`, `WindowedSlowdown`, and the `S(a)-E` contraction loop -/

/-- A deterministic `MultiTapeTM` deciding `A : Set (List Bool)` on a virtually supplied input
`ι z` in time `O(|z|^{E/D})` and space `O(|z|^{F/D})`, equipped with a radius-`B` coded
input-window builder `buildWin` running in time `O(|z| + (B + 1) · polylog(|z| + B))`. -/
structure WindowedVirtualInput (A : Set (List Bool)) (E F D : ℕ) where
  /-- Number of work tapes of the deterministic machine. -/
  numTapes : ℕ
  /-- Finite state space. -/
  State : Type
  /-- Fintype instance for `State`. -/
  [fintypeState : Fintype State]
  /-- State numbering. -/
  eS : State ↪ ℕ
  /-- Deterministic multi-tape machine deciding `A` on `ι z`. -/
  M : MultiTapeTM numTapes Bool State
  /-- Parameter type for the virtual input window builder. -/
  π : Type
  /-- Binary encoding of `π`. -/
  eP : π ↪ List Bool
  /-- Parameter map `z ↦ P z`. -/
  P : List Bool → π
  /-- Virtual input bitstring `ι z`. -/
  ι : List Bool → List Bool
  /-- Radius-`B` coded input-window builder around `pos`. -/
  buildWin : π × (ℕ × ℕ) → Tape
  /-- Polylogarithmic exponent in `buildWin`'s runtime. -/
  dLog : ℕ
  /-- Uniform constant factor. -/
  c0 : ℕ
  /-- Polynomial exponent bounding `|ι z|`. -/
  eLen : ℕ
  /-- Per-instance time bound of `M` on `ι z`. -/
  tA : List Bool → ℕ
  /-- Per-instance space bound of `M` on `ι z`. -/
  sA : List Bool → ℕ
  /-- Linear-time parameter map. -/
  hP_inO : ComputableInO P encBits eP (fun z => z.length) (fun z => z.length)
  /-- Linear parameter length bound. -/
  hP_len : ∀ z, (eP (P z)).length ≤ c0 * (z.length + 1)
  /-- Time and space bound function of `buildWin`. -/
  tWin : π × (ℕ × ℕ) → ℕ
  /-- Time and space complexity of `buildWin`. -/
  hbuildWin_inO : ComputableInO buildWin (encProd eP (encProd encNat encNat)) eTape tWin tWin
  /-- Honest input-window runtime bound `O(|z| + (B + 1) · polylog(|z| + B))`. -/
  hT_win_honest : ∀ z pos, pos ≤ (ι z).length + 1 → ∀ B,
    tWin (P z, pos, B) ≤
      c0 * ((z.length + 1) + (B + 1) * ((z.length + B + 2).size + 1) ^ dLog)
  /-- Unconditional structural bounds on `buildWin` (for `WInv`). -/
  hbuildWin_cells : ∀ p pos B,
    (buildWin (p, pos, B)).head = 0 ∧
    cells (buildWin (p, pos, B)) ≤ 2 * B + 1 ∧
    ∀ o ∈ (buildWin (p, pos, B)).left ++ (buildWin (p, pos, B)).right, o.getD 0 ≤ 2
  /-- Exact agreement of `buildWin` with `inCell ((ι z).map eBit)` on honest inputs. -/
  hbuildWin_spec : ∀ z pos, pos ≤ (ι z).length + 1 → ∀ B,
    let t := buildWin (P z, pos, B)
    t.left.length = B ∧
    ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B → cellAt t i = inCell ((ι z).map eBit) (pos + i)
  /-- Polynomial bound on virtual input length. -/
  hι_len : ∀ z, (ι z).length ≤ c0 * (z.length + 1) ^ eLen
  /-- Correctness and time/space bounds of `M` on `ι z`. -/
  hM : ∀ z, M.ComputesInTimeAndSpace (ι z) [indicator A z] (tA z) (sA z)
  /-- Rational time exponent bound `(tA z)^D ≤ c0 * (|z| + 1)^E`. -/
  hT_a : ∀ z, (tA z) ^ D ≤ c0 * (z.length + 1) ^ E
  /-- Rational space exponent bound `(sA z)^D ≤ c0 * (|z| + 1)^F`. -/
  hS_a : ∀ z, (sA z) ^ D ≤ c0 * (z.length + 1) ^ F

attribute [instance] WindowedVirtualInput.fintypeState

/-- **Windowed slowdown hypothesis:** every `A ∈ NTIME(M^{E/D})` (`0 < D ≤ E`) has its complement
`Aᶜ` decided by a `WindowedVirtualInput` machine in time `M^{E * cN / (D * cD)}` and space
`M^{E * sN / (D * cD)}`. -/
abbrev WindowedSlowdown (cN sN cD : ℕ) : Prop :=
  ∀ {A : Set (List Bool)} {E D : ℕ}, 0 < D → D ≤ E →
    A ∈ NTIME encBits (fun m => Nat.nthRoot D ((m + 1) ^ E) + 1) →
    Nonempty (WindowedVirtualInput Aᶜ (E * cN) (E * sN) (D * cD))

/-- Soundness + completeness core shared between the base case (`mem_SigmaTwoTIME_of_chain`) and
the contraction step (`exists_coNTIME_of_chain`) for a `WindowedVirtualInput` split into
`m(z) = Nat.nthRoot mD ((|z| + 1) ^ mN) + 1` blocks of `B(z) = T_a z / m(z) + 1` steps. -/
private lemma windowedVirtualInput_chain_bounds {A : Set (List Bool)} {E F D bN bD mN mD : ℕ}
    (W : WindowedVirtualInput A E F D)
    (hD : 0 < D) (hbD : 0 < bD) (hmD : 0 < mD)
    (hm_space : mN * D + F * mD < mD * D)
    (hB_time : E * mD * bD < (mN * bD + bN * mD) * D)
    (hbN_ge : bD ≤ bN) :
    let d := desc W.eS eBit W.M
    let next := winBlockStep d W.buildWin
    let goal : W.π × (SCfg × List ℕ) → Bool := fun x => let (_, (_, out)) := x; decide ([1] = out)
    (∀ z bw m, goal (W.P z, (fun s => next (W.P z, (s, bw)))^[m] (init d, [])) = true → z ∈ A) ∧
    ∃ D_u D_t : ℕ, ∀ z ∈ A, ∃ bw m,
      goal (W.P z, (fun s => next (W.P z, (s, bw)))^[m] (init d, [])) = true ∧
      (∀ i < m,
        let s_i := (fun s => next (W.P z, (s, bw)))^[i] (init d, [])
        let eInB := encProd W.eP (encProd eCfgOut encBits)
        (eInB (W.P z, (s_i, bw))).length + ((encNat s_i.1.inputPos).length + 1) ^ 2 +
          W.tWin (W.P z, s_i.1.inputPos, ofBits bw) +
          (2 * descLen d + winBlockMaxVal d W.buildWin (W.P z, (s_i, bw)) + 2) ^ 6 *
            ((ofBits bw + 1) * (Nat.log 2 (ofBits bw + 1) + 1)) ≤
          D_t * (Nat.nthRoot bD ((z.length + 1) ^ bN) + 1) + D_t) ∧
      (encProd W.eP eCfgOut
        (W.P z, (fun s => next (W.P z, (s, bw)))^[m] (init d, []))).length ≤
          D_t * (Nat.nthRoot bD ((z.length + 1) ^ bN) + 1) + D_t ∧
      (encProd encBits (encList eCfgOut) (bw, (List.range m).map
        fun i => (fun s => next (W.P z, (s, bw)))^[i + 1] (init d, []))).length ≤
          D_u * (z.length + 1) := by
  set d := desc W.eS eBit W.M
  set Dd := descLen d
  let next := winBlockStep d W.buildWin
  let goal : W.π × (SCfg × List ℕ) → Bool := fun x => let (_, (_, out)) := x; decide ([1] = out)
  have hspec (z : List Bool) : ∀ pos ≤ (W.ι z).length + 1, ∀ B,
      let t := W.buildWin (W.P z, pos, B)
      t.left.length = B ∧ (∀ o ∈ t.left ++ t.right, o.getD 0 ≤ 2) ∧
      ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B → cellAt t i = inCell ((W.ι z).map eBit) (pos + i) :=
    fun pos hpos B => let ⟨hL, hin⟩ := W.hbuildWin_spec z pos hpos B
      ⟨hL, (W.hbuildWin_cells (W.P z) pos B).2.2, hin⟩
  refine ⟨fun z bw m hacc => ?_, ?_⟩
  · have hout : ((stepOut d ((W.ι z).map eBit))^[ofBits bw * m] (init d, [])).2 = [1] :=
      (winBlockStep_iterate_output d W.buildWin (W.P z) (W.ι z) (hspec z) bw m).symm.trans
        (of_decide_eq_true hacc).symm
    have hsim := congrArg Prod.fst (simulate_desc W.eS eBit W.M (W.ι z) (ofBits bw * m))
    have hpre := (W.hM z).output_runFrom_prefix (ofBits bw * m)
    change ((stepOut d ((W.ι z).map eBit))^[ofBits bw * m] (init d, [])).2 =
      (W.M.runFrom (W.M.initCfg (W.ι z)) (ofBits bw * m)).output.map eBit at hsim
    rw [hout] at hsim
    obtain ⟨_, hr⟩ : [1] <+: [indicator A z].map eBit := hsim ▸ hpre.map eBit
    simp only [List.map_cons, List.map_nil, List.cons_append] at hr
    have hind : indicator A z = true := eBit.injective (List.cons.inj hr).1.symm
    by_contra hnot
    simp [indicator, hnot] at hind
  let K_cfg := 40 * Dd ^ 2 + 200 * Dd + 100
  let K_sz := 2 * (W.c0 + 1) + W.eLen + 5
  have hι_sz (z : List Bool) : (W.ι z).length.size + 2 ≤ K_sz * (z.length.size + 1) := by
    have h1 := size_add_one_le_of_le_mul_pow (W.hι_len z)
    have h2 : (W.ι z).length.size ≤ ((W.ι z).length + 1).size := Nat.size_le_size (Nat.le_succ _)
    have h3 : (2 * (W.c0 + 1) + W.eLen + 4) * (z.length.size + 1) + 1 ≤
        K_sz * (z.length.size + 1) := by
      have := Nat.mul_le_mul_right (z.length.size + 1) (show 2 * (W.c0 + 1) + W.eLen + 5 ≤ K_sz by
        dsimp only [K_sz]
        omega)
      nlinarith
    omega
  have hmD_pos : 0 < mD * D := Nat.mul_pos hmD hD
  obtain ⟨C_sz1, hC_sz1⟩ := Nat.size_pow_le_const_mul (mD * D)
  let C_mS : ℕ :=
    (2 ^ mD * 2) ^ D * ((W.c0 + 1) ^ mD + K_sz ^ (mD * D) * (C_sz1 + 1)) * 2 ^ (mD * D) + 2
  have hmS_bound (z : List Bool) :
      (Nat.nthRoot mD ((z.length + 1) ^ mN) + 1) * (W.sA z + (W.ι z).length.size + 2) ≤
        (C_mS + 1) * (z.length + 1) := by
    set n := z.length
    set m := Nat.nthRoot mD ((n + 1) ^ mN) + 1
    refine le_of_pow_le_mul_pow hmD_pos ?_
    have hm_pow : m ^ (mD * D) ≤ (2 ^ mD * 2) ^ D * (n + 1) ^ (mN * D) := by
      rw [pow_mul]
      calc (m ^ mD) ^ D ≤ (2 ^ mD * 2 * (n + 1) ^ mN) ^ D :=
            Nat.pow_le_pow_left
              (Nat.nthRoot_add_one_pow_le hmD.ne' (Nat.pow_pos (Nat.succ_pos n))) D
        _ = (2 ^ mD * 2) ^ D * (n + 1) ^ (mN * D) := by rw [mul_pow, ← pow_mul]
    have hS_pow : (W.sA z) ^ (mD * D) ≤ (W.c0 + 1) ^ mD * (n + 1) ^ (F * mD + 1) := by
      rw [Nat.mul_comm mD D, pow_mul]
      calc ((W.sA z) ^ D) ^ mD ≤ ((W.c0 + 1) * (n + 1) ^ F) ^ mD :=
            Nat.pow_le_pow_left ((W.hS_a z).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) mD
        _ = (W.c0 + 1) ^ mD * (n + 1) ^ (F * mD) := by rw [mul_pow, ← pow_mul]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ _))
    have hsz_pow : ((W.ι z).length.size + 2) ^ (mD * D) ≤
        K_sz ^ (mD * D) * (C_sz1 + 1) * (n + 1) ^ (F * mD + 1) := by
      calc ((W.ι z).length.size + 2) ^ (mD * D)
          ≤ K_sz ^ (mD * D) * (n.size + 1) ^ (mD * D) :=
            (Nat.pow_le_pow_left (hι_sz z) _).trans_eq (mul_pow _ _ _)
        _ ≤ K_sz ^ (mD * D) * ((C_sz1 + 1) * (n + 1) ^ 1) := by
            rw [pow_one]
            exact Nat.mul_le_mul_left _ ((hC_sz1 n).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
        _ ≤ K_sz ^ (mD * D) * (C_sz1 + 1) * (n + 1) ^ (F * mD + 1) := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
    have hsum_pow : (W.sA z + ((W.ι z).length.size + 2)) ^ (mD * D) ≤
        2 ^ (mD * D) * ((W.c0 + 1) ^ mD + K_sz ^ (mD * D) * (C_sz1 + 1)) *
          (n + 1) ^ (F * mD + 1) :=
      (add_pow_le_two_pow_mul _ _ _).trans <|
        (Nat.mul_le_mul_left _ (Nat.add_le_add hS_pow hsz_pow)).trans_eq (by ring)
    rw [mul_pow, Nat.add_assoc (W.sA z)]
    calc m ^ (mD * D) * (W.sA z + ((W.ι z).length.size + 2)) ^ (mD * D)
        ≤ ((2 ^ mD * 2) ^ D * ((W.c0 + 1) ^ mD + K_sz ^ (mD * D) * (C_sz1 + 1)) * 2 ^ (mD * D)) *
            (n + 1) ^ (mN * D + (F * mD + 1)) :=
          (Nat.mul_le_mul hm_pow hsum_pow).trans_eq (by
            rw [pow_add]
            ring)
      _ ≤ C_mS * (n + 1) ^ (mD * D) :=
          Nat.mul_le_mul (by
            dsimp only [C_mS]
            omega) (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
  let C_Bpow : ℕ := 2 ^ (mD * D) * ((W.c0 + 1) ^ mD + 2 ^ (mD * D)) + 2
  have hB_pow (z : List Bool) :
      let m := Nat.nthRoot mD ((z.length + 1) ^ mN) + 1
      (W.tA z / m + 1 + 1) ^ (mD * D) ≤ C_Bpow * (z.length + 1) ^ (E * mD - mN * D) := by
    intro m
    set n := z.length
    have hTa_pow : (W.tA z) ^ (mD * D) ≤ (W.c0 + 1) ^ mD * (n + 1) ^ (E * mD) := by
      rw [Nat.mul_comm mD D, pow_mul]
      exact (Nat.pow_le_pow_left ((W.hT_a z).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) mD
        ).trans_eq (by rw [mul_pow, ← pow_mul])
    have hm_lb : (n + 1) ^ (mN * D) < m ^ (mD * D) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_nthRoot_add_one hmD.ne' _) hD.ne'
    have hdiv_pow : (W.tA z / m) ^ (mD * D) ≤ (W.c0 + 1) ^ mD * (n + 1) ^ (E * mD - mN * D) := by
      have hmul : (W.tA z / m) ^ (mD * D) * (n + 1) ^ (mN * D) ≤
          (W.c0 + 1) ^ mD * (n + 1) ^ (E * mD) := by
        calc (W.tA z / m) ^ (mD * D) * (n + 1) ^ (mN * D)
            ≤ (W.tA z / m) ^ (mD * D) * m ^ (mD * D) := Nat.mul_le_mul_left _ hm_lb.le
          _ = (W.tA z / m * m) ^ (mD * D) := (mul_pow _ _ _).symm
          _ ≤ (W.tA z) ^ (mD * D) := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _
          _ ≤ _ := hTa_pow
      by_cases hEm : mN * D ≤ E * mD
      · refine Nat.le_of_mul_le_mul_right (hmul.trans_eq ?_) (Nat.pow_pos (Nat.succ_pos n))
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hEm]
      · have hle : (W.tA z / m) ^ (mD * D) * (n + 1) ^ (mN * D) ≤
            (W.c0 + 1) ^ mD * (n + 1) ^ (mN * D) :=
          hmul.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
        exact (Nat.le_of_mul_le_mul_right hle (Nat.pow_pos (Nat.succ_pos n))).trans
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos n)))
    have h2pow : 2 ^ (mD * D) ≤ 2 ^ (mD * D) * (n + 1) ^ (E * mD - mN * D) :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos n))
    calc (W.tA z / m + 1 + 1) ^ (mD * D) = (W.tA z / m + 2) ^ (mD * D) := rfl
      _ ≤ 2 ^ (mD * D) * ((W.tA z / m) ^ (mD * D) + 2 ^ (mD * D)) := add_pow_le_two_pow_mul _ _ _
      _ ≤ 2 ^ (mD * D) * ((W.c0 + 1) ^ mD + 2 ^ (mD * D)) * (n + 1) ^ (E * mD - mN * D) :=
          (Nat.mul_le_mul_left _ (Nat.add_le_add hdiv_pow h2pow)).trans_eq (by ring)
      _ ≤ C_Bpow * (n + 1) ^ (E * mD - mN * D) :=
          Nat.mul_le_mul_right _ (by
            dsimp only [C_Bpow]
            omega)
  have hB_crude (z : List Bool) :
      W.tA z / (Nat.nthRoot mD ((z.length + 1) ^ mN) + 1) + 1 + 1 ≤
        (C_Bpow + 1) * (z.length + 1) ^ E := by
    refine le_of_pow_le_mul_pow hmD_pos ((hB_pow z).trans ?_)
    have hexp : E * mD - mN * D ≤ E * (mD * D) := by
      have : E * mD ≤ E * mD * D := Nat.le_mul_of_pos_right _ hD
      rw [← mul_assoc]
      omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hexp)).trans_eq
      (by rw [pow_mul])
  have hgap_B : (E * mD - mN * D) * bD + 1 ≤ bN * (mD * D) := by
    by_cases hEm : mN * D ≤ E * mD
    · have h1 : (E * mD - mN * D) * bD + mN * D * bD = E * mD * bD := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hEm]
      have h2 : (mN * bD + bN * mD) * D = bN * (mD * D) + mN * D * bD := by ring
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega), zero_mul, zero_add]
      exact Nat.mul_pos (lt_of_lt_of_le hbD hbN_ge) hmD_pos
  obtain ⟨C_plog, hC_plog⟩ := Nat.size_pow_le_const_mul ((W.dLog + 2) * (mD * D * bD))
  let C_Bf : ℕ := C_Bpow ^ bD * (C_plog + 1) + 2
  have hCBf (z : List Bool) :
      let m := Nat.nthRoot mD ((z.length + 1) ^ mN) + 1
      (W.tA z / m + 1 + 1) * (z.length.size + 1) ^ (W.dLog + 2) ≤
        (C_Bf + 1) * (Nat.nthRoot bD ((z.length + 1) ^ bN) + 1) := by
    intro m
    set n := z.length
    refine le_of_pow_le_mul_pow (Nat.mul_pos hmD_pos hbD) ?_
    have h1 : (W.tA z / m + 1 + 1) ^ (mD * D * bD) ≤
        C_Bpow ^ bD * (n + 1) ^ ((E * mD - mN * D) * bD) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (hB_pow z) bD).trans_eq (by rw [mul_pow, ← pow_mul])
    have h2 : ((n.size + 1) ^ (W.dLog + 2)) ^ (mD * D * bD) ≤ (C_plog + 1) * (n + 1) := by
      rw [← pow_mul]
      exact (hC_plog n).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hrt : (n + 1) ^ (bN * (mD * D)) ≤
        (Nat.nthRoot bD ((n + 1) ^ bN) + 1) ^ (mD * D * bD) := by
      calc (n + 1) ^ (bN * (mD * D)) = ((n + 1) ^ bN) ^ (mD * D) := pow_mul _ _ _
        _ ≤ ((Nat.nthRoot bD ((n + 1) ^ bN) + 1) ^ bD) ^ (mD * D) :=
            Nat.pow_le_pow_left (Nat.lt_pow_nthRoot_add_one hbD.ne' _).le _
        _ = _ := by rw [← pow_mul, show bD * (mD * D) = mD * D * bD by ring]
    rw [mul_pow]
    calc _ ≤ (C_Bpow ^ bD * (C_plog + 1)) * (n + 1) ^ ((E * mD - mN * D) * bD + 1) :=
            (Nat.mul_le_mul h1 h2).trans_eq (by
              rw [pow_succ]
              ring)
      _ ≤ C_Bf * (n + 1) ^ (bN * (mD * D)) :=
          Nat.mul_le_mul (by
            dsimp only [C_Bf]
            omega) (Nat.pow_le_pow_right (Nat.succ_pos n) hgap_B)
      _ ≤ _ := Nat.mul_le_mul_left _ hrt
  let K_szB := 2 * (C_Bpow + 2) + E + 4
  let K_sz_in := 2 * (C_Bpow + 3) + (E + 1) + 4
  let D_u := 8 * K_cfg * (C_mS + 1) + 4 * K_szB + 16
  obtain ⟨D_t, hDt_eq⟩ : ∃ D_t : ℕ, D_t =
      64 * (W.c0 + K_cfg * (C_mS + 1) + K_szB + 1) + 16 * K_sz ^ 2 +
      W.c0 * K_sz_in ^ (W.dLog + 2) * (C_Bf + 1) + (3 * Dd + 8) ^ 6 * K_szB * (C_Bf + 1) + 100 :=
    ⟨_, rfl⟩
  refine ⟨D_u, D_t, fun z hz => ?_⟩
  set n := z.length
  set m := Nat.nthRoot mD ((n + 1) ^ mN) + 1
  set B := W.tA z / m + 1
  let bw := B.bits
  have hbw_val : ofBits bw = B := Nat.foldr_bit_bits B
  have hBm_ge : W.tA z ≤ B * m := by
    have hdiv := Nat.div_add_mod (W.tA z) m
    have hmod : W.tA z % m < m := Nat.mod_lt _ (Nat.succ_pos _)
    have hmul : (W.tA z / m + 1) * m = m * (W.tA z / m) + m := by ring
    dsimp only [B]
    omega
  have hhon (i : ℕ) :=
    winBlockStep_iterate_honest W.eS W.M W.buildWin (W.P z) (W.hM z) (hspec z) bw i
  have hcfg_le (i : ℕ) : (eCfgOut ((fun s => next (W.P z, (s, bw)))^[i] (init d, []))).length ≤
      K_cfg * (W.sA z + (W.ι z).length.size + 2) := (hhon i).2.2.1
  have hcfg_lin (i : ℕ) : (eCfgOut ((fun s => next (W.P z, (s, bw)))^[i] (init d, []))).length ≤
      K_cfg * (C_mS + 1) * (n + 1) := by
    have hS := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (hmS_bound z)
    exact (hcfg_le i).trans ((Nat.mul_le_mul_left K_cfg hS).trans_eq (mul_assoc _ _ _).symm)
  have hB_size : (B + 1).size + 1 ≤ K_szB * (n.size + 1) := by
    have h1 := size_add_one_le_of_le_mul_pow ((Nat.le_succ B).trans (hB_crude z))
    exact h1.trans (Nat.mul_le_mul_right _ (by
      dsimp only [K_szB]
      omega))
  have hbw_lin : bw.length ≤ K_szB * (n + 1) := by
    have h1 : bw.length ≤ (B + 1).size :=
      (Nat.size_eq_bits_len B).symm ▸ Nat.size_le_size (Nat.le_succ B)
    have h2 : n.size + 1 ≤ n + 1 := by
      have := Nat.size_le_self n
      omega
    exact (h1.trans (by omega : (B + 1).size ≤ K_szB * (n.size + 1))).trans
      (Nat.mul_le_mul_left K_szB h2)
  have hlogB : Nat.log 2 (B + 1) + 1 ≤ K_szB * (n.size + 1) := by
    have h1 : Nat.log 2 (B + 1) ≤ (B + 1).size :=
      (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) (Nat.lt_size_self (B + 1))).le
    omega
  have hrt_n : n + 1 ≤ Nat.nthRoot bD ((n + 1) ^ bN) + 1 := nthRoot_pow_ge_succ hbD hbN_ge n
  refine ⟨bw, m, ?_, ?_, ?_, ?_⟩
  · dsimp only [goal]
    rw [decide_eq_true_eq, (hhon m).2.1, hbw_val]
    have hsim := congrArg Prod.fst (simulate_desc W.eS eBit W.M (W.ι z) (B * m))
    change ((stepOut d ((W.ι z).map eBit))^[B * m] (init d, [])).2 = _ at hsim
    rw [hsim, ((W.hM z).runFrom_of_le hBm_ge).2]
    simp only [indicator, hz, ↓reduceIte, List.map_cons, List.map_nil]
    decide
  · intro i _
    set s_i := (fun s => next (W.P z, (s, bw)))^[i] (init d, [])
    set eInB := encProd W.eP (encProd eCfgOut encBits)
    have hP_l := W.hP_len z
    have hcfg_i := hcfg_lin i
    have hp_hon : s_i.1.inputPos ≤ (W.ι z).length + 1 := (hhon i).1
    have h1_bound : (eInB (W.P z, (s_i, bw))).length + W.c0 * (n + 1) ≤
        64 * (W.c0 + K_cfg * (C_mS + 1) + K_szB + 1) * (Nat.nthRoot bD ((n + 1) ^ bN) + 1) := by
      have he : (eInB (W.P z, (s_i, bw))).length + W.c0 * (n + 1) ≤
          (3 * W.c0 + 4 * (K_cfg * (C_mS + 1)) + K_szB + 4) * (n + 1) := by
        have hlen : (eInB (W.P z, (s_i, bw))).length =
            2 * (W.eP (W.P z)).length + 2 * (eCfgOut s_i).length + bw.length + 2 := by
          dsimp only [eInB]
          enc_len
        nlinarith
      exact he.trans (Nat.mul_le_mul (by omega) hrt_n)
    have h2_bound : ((encNat s_i.1.inputPos).length + 1) ^ 2 ≤
        16 * K_sz ^ 2 * (Nat.nthRoot bD ((n + 1) ^ bN) + 1) := by
      have hpos_sz : (encNat s_i.1.inputPos).length + 1 ≤ K_sz * (n.size + 1) := by
        have hlt := (length_encNat_mono hp_hon).trans (length_encNat_add_le (W.ι z).length 1)
        rw [length_encNat_eq_size (W.ι z).length] at hlt
        have h2 : (W.ι z).length.size + 2 ≤ K_sz * (n.size + 1) := hι_sz z
        omega
      calc ((encNat s_i.1.inputPos).length + 1) ^ 2
          ≤ K_sz ^ 2 * (n.size + 1) ^ 2 := (Nat.pow_le_pow_left hpos_sz 2).trans_eq (mul_pow _ _ _)
        _ ≤ K_sz ^ 2 * (8 * (n + 1)) := Nat.mul_le_mul_left _ (size_succ_sq_le_linear n)
        _ = 8 * K_sz ^ 2 * (n + 1) := by ring
        _ ≤ 16 * K_sz ^ 2 * (Nat.nthRoot bD ((n + 1) ^ bN) + 1) :=
            Nat.mul_le_mul (by omega) hrt_n
    have hbig_sz : (n + B + 2).size + 1 ≤ K_sz_in * (n.size + 1) := by
      have hle : n + B + 1 ≤ (C_Bpow + 2) * (n + 1) ^ (E + 1) := by
        have hn1 : n + 1 ≤ (n + 1) ^ (E + 1) := Nat.le_self_pow (Nat.succ_ne_zero E) _
        have hB1 : B + 1 ≤ (C_Bpow + 1) * (n + 1) ^ (E + 1) :=
          (hB_crude z).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ E)))
        have hsum : (C_Bpow + 2) * (n + 1) ^ (E + 1) =
            (C_Bpow + 1) * (n + 1) ^ (E + 1) + (n + 1) ^ (E + 1) := by ring
        omega
      exact size_add_one_le_of_le_mul_pow hle
    have hBlog_z := hCBf z
    have hterm3 : W.tWin (W.P z, s_i.1.inputPos, B) ≤ W.c0 * (n + 1) +
        W.c0 * K_sz_in ^ (W.dLog + 2) * (C_Bf + 1) * (Nat.nthRoot bD ((n + 1) ^ bN) + 1) := by
      have hpow_sz : ((n + B + 2).size + 1) ^ W.dLog ≤
          K_sz_in ^ (W.dLog + 2) * (n.size + 1) ^ (W.dLog + 2) :=
        ((Nat.pow_le_pow_left hbig_sz W.dLog).trans_eq (mul_pow _ _ _)).trans <|
          Nat.mul_le_mul (Nat.pow_le_pow_right (by
            dsimp only [K_sz_in]
            omega) (by omega)) (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      calc W.tWin (W.P z, s_i.1.inputPos, B)
          ≤ W.c0 * ((n + 1) + (B + 1) * ((n + B + 2).size + 1) ^ W.dLog) :=
            W.hT_win_honest z s_i.1.inputPos hp_hon B
        _ ≤ W.c0 * (n + 1) +
            W.c0 * K_sz_in ^ (W.dLog + 2) * ((B + 1) * (n.size + 1) ^ (W.dLog + 2)) := by
            have := Nat.mul_le_mul_left (B + 1) hpow_sz
            have := Nat.mul_le_mul_left W.c0 (Nat.add_le_add_left this (n + 1))
            linarith
        _ ≤ _ := Nat.add_le_add_left
            ((Nat.mul_le_mul_left _ hBlog_z).trans_eq (mul_assoc _ _ _).symm) _
    have h4_bound : (2 * Dd + winBlockMaxVal d W.buildWin (W.P z, (s_i, bw)) + 2) ^ 6 *
        ((B + 1) * (Nat.log 2 (B + 1) + 1)) ≤
        (3 * Dd + 8) ^ 6 * K_szB * (C_Bf + 1) * (Nat.nthRoot bD ((n + 1) ^ bN) + 1) := by
      have h1 : 2 * Dd + winBlockMaxVal d W.buildWin (W.P z, (s_i, bw)) + 2 ≤ 3 * Dd + 8 := by
        have hmax : winBlockMaxVal d W.buildWin (W.P z, (s_i, bw)) ≤ Dd + 2 := (hhon i).2.2.2
        omega
      have h2 : Nat.log 2 (B + 1) + 1 ≤ K_szB * (n.size + 1) ^ (W.dLog + 2) :=
        hlogB.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _))
      calc _ ≤ (3 * Dd + 8) ^ 6 * K_szB * ((B + 1) * (n.size + 1) ^ (W.dLog + 2)) :=
            (Nat.mul_le_mul (Nat.pow_le_pow_left h1 6) (Nat.mul_le_mul_left _ h2)).trans_eq
              (by ring)
        _ ≤ _ := (Nat.mul_le_mul_left _ hBlog_z).trans_eq (mul_assoc _ _ _).symm
    have hDt_exp : D_t * (Nat.nthRoot bD ((n + 1) ^ bN) + 1) =
        64 * (W.c0 + K_cfg * (C_mS + 1) + K_szB + 1) * (Nat.nthRoot bD ((n + 1) ^ bN) + 1) +
        16 * K_sz ^ 2 * (Nat.nthRoot bD ((n + 1) ^ bN) + 1) +
        W.c0 * K_sz_in ^ (W.dLog + 2) * (C_Bf + 1) * (Nat.nthRoot bD ((n + 1) ^ bN) + 1) +
        (3 * Dd + 8) ^ 6 * K_szB * (C_Bf + 1) * (Nat.nthRoot bD ((n + 1) ^ bN) + 1) +
        100 * (Nat.nthRoot bD ((n + 1) ^ bN) + 1) := by
      rw [hDt_eq, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    rw [hbw_val]
    linarith only [h1_bound, h2_bound, hterm3, h4_bound, hDt_exp]
  · have hP_l := W.hP_len z
    have hcfg_m := hcfg_lin m
    have hlen : (encProd W.eP eCfgOut
        (W.P z, (fun s => next (W.P z, (s, bw)))^[m] (init d, []))).length ≤
        (2 * W.c0 + K_cfg * (C_mS + 1) + 1) * (n + 1) := by
      rw [length_encProd]
      dsimp only
      nlinarith
    have hDt : 2 * W.c0 + K_cfg * (C_mS + 1) + 1 ≤ D_t := by
      rw [hDt_eq]
      omega
    exact (hlen.trans (Nat.mul_le_mul hDt hrt_n)).trans (Nat.le_add_right _ _)
  · have hlist := length_encList_le eCfgOut
      ((List.range m).map fun i => (fun s => next (W.P z, (s, bw)))^[i + 1] (init d, []))
      (b := K_cfg * (W.sA z + (W.ι z).length.size + 2)) fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact hcfg_le (i + 1)
    rw [List.length_map, List.length_range] at hlist
    have hlist_lin : (encList eCfgOut ((List.range m).map fun i =>
        (fun s => next (W.P z, (s, bw)))^[i + 1] (init d, []))).length ≤
        3 * K_cfg * (C_mS + 1) * (n + 1) := by
      have hpos : 1 ≤ K_cfg * (W.sA z + (W.ι z).length.size + 2) :=
        Nat.mul_pos (by
          dsimp only [K_cfg]
          omega) (by omega)
      have h1 : 2 * (K_cfg * (W.sA z + (W.ι z).length.size + 2)) + 1 ≤
          3 * K_cfg * (W.sA z + (W.ι z).length.size + 2) := by
        have h3 : 3 * K_cfg * (W.sA z + (W.ι z).length.size + 2) =
            3 * (K_cfg * (W.sA z + (W.ι z).length.size + 2)) := by ring
        omega
      calc _ ≤ 3 * K_cfg * (m * (W.sA z + (W.ι z).length.size + 2)) :=
            (hlist.trans (Nat.mul_le_mul_left m h1)).trans_eq (by ring)
        _ ≤ _ := (Nat.mul_le_mul_left _ (hmS_bound z)).trans_eq (by ring)
    rw [length_encProd (enc₁ := encBits), encBits_apply]
    dsimp only [D_u, next] at hlist_lin ⊢
    have hDu : (8 * K_cfg * (C_mS + 1) + 4 * K_szB + 16) * (n + 1) =
        8 * (K_cfg * (C_mS + 1) * (n + 1)) + 4 * (K_szB * (n + 1)) + 16 * (n + 1) := by ring
    have h3 : 3 * K_cfg * (C_mS + 1) * (n + 1) = 3 * (K_cfg * (C_mS + 1) * (n + 1)) := by ring
    omega

private lemma wcChainNext_inO {A : Set (List Bool)} {E F D : ℕ}
    (W : WindowedVirtualInput A E F D) :
    let d := desc W.eS eBit W.M
    ComputableInO (fun x => (winBlockStep d W.buildWin x, true))
      (encProd W.eP (encProd eCfgOut encBits))
      (encProd eCfgOut encBool)
      (fun q =>
        let eInB := encProd W.eP (encProd eCfgOut encBits)
        (eInB q).length + ((encNat q.2.1.1.inputPos).length + 1) ^ 2 +
          W.tWin (q.1, q.2.1.1.inputPos, ofBits q.2.2) +
          (2 * descLen d + winBlockMaxVal d W.buildWin q + 2) ^ 6 *
            ((ofBits q.2.2 + 1) * (Nat.log 2 (ofBits q.2.2 + 1) + 1)))
      (fun q =>
        let eInB := encProd W.eP (encProd eCfgOut encBits)
        (eInB q).length + ((encNat q.2.1.1.inputPos).length + 1) ^ 2 +
          W.tWin (q.1, q.2.1.1.inputPos, ofBits q.2.2) +
          (2 * descLen d + winBlockMaxVal d W.buildWin q + 2) ^ 6 *
            ((ofBits q.2.2 + 1) * (Nat.log 2 (ofBits q.2.2 + 1) + 1))) :=
  ((winBlockStep_inO (desc W.eS eBit W.M) W.buildWin W.tWin W.hbuildWin_inO
    fun p pos B => ⟨(W.hbuildWin_cells p pos B).1, (W.hbuildWin_cells p pos B).2.1⟩).prod
    (ComputableInO.const (encMid := encBool) true)).mono 2
    (fun ⟨_, ⟨_, _⟩, _⟩ => by
      dsimp only
      omega)
    (fun ⟨_, ⟨_, _⟩, _⟩ => by
      dsimp only
      omega)

/-- **Base case (`E + F < 2 * D`):** a `WindowedVirtualInput` machine with `E/D + F/D < 2` and
`F < D` places `A` into `Σ₂TIME(n^{aN/aD})` for ANY `aN / aD > 1`. -/
private theorem mem_SigmaTwoTIME_of_windowedVirtualInput_base {A : Set (List Bool)}
    {E F D aN aD : ℕ} (W : WindowedVirtualInput A E F D)
    (hD : 0 < D) (haD : 0 < aD) (haN : aD < aN) (hFD : F < D) (hEF : E + F < 2 * D) :
    A ∈ SigmaTwoTIME encBits (fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1) := by
  let mN : ℕ := 2 * (D - F) - 1
  let mD : ℕ := 2 * D
  have hmD : 0 < mD := by
    dsimp only [mD]
    omega
  have hm_space : mN * D + F * mD < mD * D := by
    have : mN + 2 * F + 1 = 2 * D := by
      dsimp only [mN]
      omega
    dsimp only [mD]
    nlinarith
  have hB_time : E * mD * aD < (mN * aD + aN * mD) * D := by
    have : mN + 2 * F + 1 = 2 * D := by
      dsimp only [mN]
      omega
    have h6 : (2 * E) * aD < mN * aD + 2 * aN * D := by nlinarith
    have h7 := Nat.mul_lt_mul_of_pos_right h6 hD
    dsimp only [mD]
    linarith
  obtain ⟨hsound, D_u, D_t, hcomp⟩ :=
    windowedVirtualInput_chain_bounds W hD haD hmD hm_space hB_time haN.le
  set d := desc W.eS eBit W.M
  refine mem_SigmaTwoTIME_of_chain (eS := eCfgOut)
    (t := fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1) (s₀ := (init d, []))
    (next := winBlockStep d W.buildWin) W.hP_inO (wcChainNext_inO W)
    (winBlockGoal_inO (eP := W.eP)) hsound
    ⟨4 * (D_t + D_u + 1), fun z hz => ?_⟩
  obtain ⟨bw, m, hacc, hTn, hTg, hu⟩ := hcomp z hz
  refine ⟨bw, m, hacc, fun i hi => ?_, ?_, ?_⟩
  · exact (hTn i hi).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega))
  · exact hTg.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega))
  · exact (hu.trans (Nat.mul_le_mul_left D_u (nthRoot_pow_ge_succ haD haN.le z.length))).trans
      ((Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ _))

/-- **One contraction step:** given `W : WindowedVirtualInput A E F D` with `F < D` and any rational
`bN / bD ≥ 1` with `E/D + F/D < 1 + bN/bD`, produces `c_v` and `P_good` such that
`z ∈ A ↔ ∃ v, |v| = c_v * (|z| + 1) ∧ delimit z ++ v ∈ P_good` and
`P_goodᶜ ∈ NTIME(M^{bN / bD})`. -/
private theorem exists_coNTIME_of_windowedVirtualInput_step {A : Set (List Bool)}
    {E F D bN bD : ℕ} (W : WindowedVirtualInput A E F D)
    (hD : 0 < D) (hbD : 0 < bD) (hbN : bD ≤ bN) (hFD : F < D)
    (hstep : (E + F) * bD < (bD + bN) * D) :
    ∃ (c_v : ℕ) (P_good : Set (List Bool)),
      (∀ z : List Bool, z ∈ A ↔ ∃ v : List Bool, v.length = c_v * (z.length + 1) ∧
        delimit z ++ v ∈ P_good) ∧
      P_goodᶜ ∈ NTIME encBits (fun m => Nat.nthRoot bD ((m + 1) ^ bN) + 1) := by
  let mD : ℕ := 2 * bD * D
  let mN : ℕ := 2 * bD * (D - F) - 1
  have hmD : 0 < mD := by
    dsimp only [mD]
    positivity
  have h1 : mN + 1 = 2 * bD * (D - F) := by
    have : 1 ≤ 2 * bD * (D - F) := Nat.mul_pos (by omega) (by omega)
    dsimp only [mN]
    omega
  have h2 : 2 * bD * (D - F) + 2 * bD * F = 2 * bD * D := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hFD.le]
  have hm_space : mN * D + F * mD < mD * D := by
    dsimp only [mD]
    nlinarith
  have hB_time : E * mD * bD < (mN * bD + bN * mD) * D := by
    have hmul : 2 * bD * ((E + F) * bD) + 2 * bD ≤ 2 * bD * ((bD + bN) * D) := by
      have := Nat.mul_le_mul_left (2 * bD) (hstep : (E + F) * bD + 1 ≤ (bD + bN) * D)
      nlinarith
    have h5 : 2 * bD * (D - F) * bD + 2 * bD * (F * bD) = 2 * bD * D * bD := by
      have := congrArg (· * bD) h2
      linarith
    have h7 : 2 * bD * (E * bD) + bD < (2 * bD * (D - F)) * bD + bN * (2 * bD * D) := by
      have : bD < 2 * bD := by omega
      nlinarith
    have h8 := Nat.mul_lt_mul_of_pos_right h7 hD
    dsimp only [mD]
    nlinarith
  obtain ⟨hsound, D_u, D_t, hcomp⟩ :=
    windowedVirtualInput_chain_bounds W hD hbD hmD hm_space hB_time hbN
  exact exists_coNTIME_of_chain hbD hbN W.hP_inO (wcChainNext_inO W)
    (winBlockGoal_inO (eP := W.eP)) hsound
    ⟨D_u, 4 * D_t + 4, fun z hz => by
      obtain ⟨bw, m, hacc, hTn, hTg, hu⟩ := hcomp z hz
      exact ⟨bw, m, hacc,
        fun i hi => (hTn i hi).trans
          (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)),
        hTg.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)), hu⟩⟩

/-- **Clean real-parameterized `J`-step `S(a)-E` contraction:**
if `W : WindowedVirtualInput B E F D` has `F < D` and `(E + F) / D` satisfies the `J`-step
contraction bound under `WindowedSlowdown cN sN cD`, then `B ∈ Σ₂TIME(M^{aN/aD})`. -/
private theorem mem_SigmaTwoTIME_of_windowedVirtualInput_of_gap {cN sN cD aN aD : ℕ}
    (hcD : 0 < cD) (hcN_gt : cD < cN) (haD : 0 < aD) (haN : aD < aN)
    (hSlow : WindowedSlowdown cN sN cD) :
    ∀ (J : ℕ) {B : Set (List Bool)} {E F D : ℕ},
      0 < D → F < D →
      WindowedVirtualInput B E F D →
      ((cN + sN : ℝ) / cD) ^ J *
          (((cN + sN : ℝ) / cD) / ((cN + sN : ℝ) / cD - 1) - ((E + F : ℝ) / D)) >
        ((cN + sN : ℝ) / cD) / ((cN + sN : ℝ) / cD - 1) - 2 →
      B ∈ SigmaTwoTIME encBits (fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1) := by
  set lam : ℝ := (cN + sN : ℝ) / cD
  have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast hcD
  have hlam_gt1 : 1 < lam := by
    dsimp only [lam]
    rw [one_lt_div hcD_pos]
    exact_mod_cast (by omega : cD < cN + sN)
  have hlam1_pos : 0 < lam - 1 := sub_pos.mpr hlam_gt1
  have hlam_pos : 0 < lam := by linarith
  set xstar : ℝ := lam / (lam - 1)
  have hxstar_eq : lam * (xstar - 1) = xstar := by
    dsimp only [xstar]
    field_simp [hlam1_pos.ne']
    ring
  intro J
  induction J with
  | zero =>
    intro B E F D hD hFD W hgap
    simp only [pow_zero, one_mul] at hgap
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
    have hEF_nat : E + F < 2 * D := by
      exact_mod_cast (div_lt_iff₀ hD_pos).mp (show ((E + F : ℝ) / D) < 2 by linarith)
    exact mem_SigmaTwoTIME_of_windowedVirtualInput_base W hD haD haN hFD hEF_nat
  | succ J ih =>
    intro B E F D hD hFD W hgap
    by_cases hEF : E + F < 2 * D
    · exact mem_SigmaTwoTIME_of_windowedVirtualInput_base W hD haD haN hFD hEF
    · push Not at hEF
      have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
      set x : ℝ := (E + F : ℝ) / D
      have hx_ge2 : 2 ≤ x := by
        dsimp only [x]
        rw [le_div_iff₀ hD_pos]
        exact_mod_cast hEF
      have hstep_gap : lam ^ J * (xstar - lam * (x - 1)) > xstar - 2 := by
        have hrew : xstar - lam * (x - 1) = lam * (xstar - x) := by
          calc xstar - lam * (x - 1) = lam * (xstar - 1) - lam * (x - 1) := by rw [hxstar_eq]
            _ = lam * (xstar - x) := by ring
        rw [hrew, show lam ^ J * (lam * (xstar - x)) = lam ^ (J + 1) * (xstar - x) by
          rw [pow_succ]
          ring]
        linarith
      set δ_gap : ℝ := (lam ^ J * (xstar - lam * (x - 1)) - (xstar - 2)) / (2 * lam ^ (J + 1))
      have hδ_pos : 0 < δ_gap := div_pos (sub_pos.mpr hstep_gap) (by positivity)
      have hx_lt_xstar : x < xstar := by
        rcases le_or_gt (xstar - 2) 0 with hle | hpos
        · have hpow1 : (1 : ℝ) ≤ lam ^ (J + 1) := one_le_pow₀ hlam_gt1.le
          nlinarith
        · have hpow_pos : (0 : ℝ) < lam ^ (J + 1) := by positivity
          nlinarith
      have hx1_sp : (sN : ℝ) * (x - 1) < cD := by
        have h1 : x - 1 < xstar - 1 := by linarith
        have hlam1_eq : lam - 1 = ((cN + sN - cD : ℕ) : ℝ) / cD := by
          dsimp only [lam]
          rw [Nat.cast_sub (by omega : cD ≤ cN + sN)]
          push_cast
          field_simp
        have hdenom_pos : (0 : ℝ) < (cN + sN - cD : ℕ) := by
          exact_mod_cast (by omega : 0 < cN + sN - cD)
        have hx1_eq : xstar - 1 = 1 / (lam - 1) := by
          dsimp only [xstar]
          field_simp [hlam1_pos.ne']
          ring
        have hx1' : xstar - 1 = (cD : ℝ) / ((cN + sN - cD : ℕ) : ℝ) := by
          rw [hx1_eq, hlam1_eq, one_div_div]
        have hs_lt_denom : (sN : ℝ) < ((cN + sN - cD : ℕ) : ℝ) := by
          exact_mod_cast (by omega : sN < cN + sN - cD)
        have hmul : (sN : ℝ) * (xstar - 1) ≤ cD := by
          rw [hx1', mul_div_assoc', div_le_iff₀ hdenom_pos]
          nlinarith [hs_lt_denom]
        rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) sN) with hs0 | hspos
        · rw [← hs0, zero_mul]
          exact hcD_pos
        · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h1 hspos) hmul
      set δ_sp : ℝ := (cD - (sN : ℝ) * (x - 1)) / (2 * (sN + 1))
      have hδsp_pos : 0 < δ_sp := div_pos (sub_pos.mpr hx1_sp) (by positivity)
      set δ := min δ_gap δ_sp
      have hδ : 0 < δ := lt_min hδ_pos hδsp_pos
      obtain ⟨bD, hbD_gt⟩ := exists_nat_gt (2 / δ)
      have hbD : 0 < bD := by exact_mod_cast lt_trans (by positivity : (0 : ℝ) < 2 / δ) hbD_gt
      have hbD_pos : (0 : ℝ) < bD := by exact_mod_cast hbD
      set bN : ℕ := ⌊(x - 1) * bD⌋₊ + 1
      have hbN_gt : (x - 1) * bD < bN := by exact_mod_cast Nat.lt_floor_add_one ((x - 1) * bD)
      have hbN_le : (bN : ℝ) ≤ (x - 1) * bD + 1 := by
        dsimp only [bN]
        push_cast
        linarith [Nat.floor_le (show (0 : ℝ) ≤ (x - 1) * bD by nlinarith)]
      have hbN_ge : bD ≤ bN := by
        exact_mod_cast (lt_of_le_of_lt (by nlinarith : (bD : ℝ) ≤ (x - 1) * bD) hbN_gt).le
      have hstep_nat : (E + F) * bD < (bD + bN) * D := by
        suffices ((E + F : ℝ) * bD) < ((bD + bN : ℝ) * D) from by exact_mod_cast this
        have hEFx : (E + F : ℝ) = x * D := by
          dsimp only [x]
          field_simp [hD_pos.ne']
        rw [hEFx]
        nlinarith
      have hb_ratio_lt : (bN : ℝ) / bD < (x - 1) + δ := by
        rw [div_lt_iff₀ hbD_pos]
        have := (div_lt_iff₀ hδ).mp hbD_gt
        linarith
      obtain ⟨c_v, P_good, hB_iff, hP_NTIME⟩ :=
        exists_coNTIME_of_windowedVirtualInput_step W hD hbD hbN_ge hFD hstep_nat
      obtain ⟨W'⟩ := hSlow hbD hbN_ge hP_NTIME
      have hW'_space : bN * sN < bD * cD := by
        suffices (bN : ℝ) * sN < bD * cD from by exact_mod_cast this
        have h1 : (bN : ℝ) / bD < (x - 1) + δ_sp :=
          hb_ratio_lt.trans_le (by linarith [min_le_right δ_gap δ_sp])
        have h2 : (sN : ℝ) * ((bN : ℝ) / bD) < cD := by
          rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) sN) with hs0 | hspos
          · rw [← hs0, zero_mul]
            exact hcD_pos
          · have hden : 0 ≤ δ_sp := hδsp_pos.le
            have h4 : ((sN : ℝ) + 1) * δ_sp = (cD - (sN : ℝ) * (x - 1)) / 2 := by
              dsimp only [δ_sp]
              field_simp
            have h3 : (sN : ℝ) * δ_sp ≤ ((sN : ℝ) + 1) * δ_sp :=
              mul_le_mul_of_nonneg_right (by linarith) hden
            nlinarith [mul_lt_mul_of_pos_left h1 hspos]
        linarith [(div_lt_iff₀ hbD_pos).mp (by rwa [mul_div_assoc'] at h2)]
      have hW'_gap :
          lam ^ J * (xstar - ((bN * cN + bN * sN : ℝ) / (bD * cD : ℕ))) > xstar - 2 := by
        have hrew : ((bN * cN + bN * sN : ℝ) / (bD * cD : ℕ)) = lam * ((bN : ℝ) / bD) := by
          dsimp only [lam]
          push_cast
          field_simp
        rw [hrew]
        have h1 : (bN : ℝ) / bD < (x - 1) + δ_gap :=
          hb_ratio_lt.trans_le (by linarith [min_le_left δ_gap δ_sp])
        have hpos : (0 : ℝ) < lam ^ (J + 1) := by positivity
        have h3 : lam ^ (J + 1) * δ_gap =
            (lam ^ J * (xstar - lam * (x - 1)) - (xstar - 2)) / 2 := by
          dsimp only [δ_gap]
          field_simp [hpos.ne']
        have hpow : lam ^ J * lam = lam ^ (J + 1) := by rw [pow_succ]
        nlinarith [mul_lt_mul_of_pos_left h1 hpos]
      have hW'' : WindowedVirtualInput P_good (bN * cN) (bN * sN) (bD * cD) := by
        simpa only [compl_compl] using W'
      have hP_S2 := ih (Nat.mul_pos hbD hcD) hW'_space hW''
        (by simpa only [Nat.cast_mul, Nat.cast_add] using hW'_gap)
      exact exists_linear_mem_SigmaTwoTIME haD haN.le hP_S2 hB_iff

/-- **Conditional `coNTIME(M^r) ⊆ Σ₂TIME(M^a)` contraction under `WindowedSlowdown`:**
with `1 < c = cN / cD` and `r = rN / rD ≥ 1`, whenever `(c + δ) · r < (c + δ) / (c + δ - 1)` —
i.e., `rN * (cN + sN - cD) < rD * cD` — and `δ = sN / cD` satisfies `sN * rN < cD * rD`, every
`L ∈ NTIME(M^{rN / rD})` satisfies `Lᶜ ∈ Σ₂TIME(M^{aN / aD})` for every `aN / aD > 1`. -/
theorem coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_windowedSlowdown {cN sN cD rN rD aN aD : ℕ}
    (hcD : 0 < cD) (hcN_gt : cD < cN)
    (hrD : 0 < rD) (hrN : rD ≤ rN)
    (haD : 0 < aD) (haN : aD < aN)
    (hSlow : WindowedSlowdown cN sN cD)
    (hr_space : sN * rN < cD * rD)
    (hr_lt : rN * (cN + sN - cD) < rD * cD) :
    ∀ {L : Set (List Bool)},
      L ∈ NTIME encBits (fun m => Nat.nthRoot rD ((m + 1) ^ rN) + 1) →
      Lᶜ ∈ SigmaTwoTIME encBits (fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1) := by
  intro L hL
  obtain ⟨W⟩ := hSlow hrD hrN hL
  have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast hcD
  have hrD_pos : (0 : ℝ) < rD := by exact_mod_cast hrD
  set lam : ℝ := (cN + sN : ℝ) / cD
  have hlam_gt1 : 1 < lam := by
    dsimp only [lam]
    rw [one_lt_div hcD_pos]
    exact_mod_cast (by omega : cD < cN + sN)
  have hlam1_pos : 0 < lam - 1 := sub_pos.mpr hlam_gt1
  set xstar : ℝ := lam / (lam - 1)
  set x0 : ℝ := ((rN * cN + rN * sN : ℕ) : ℝ) / ((rD * cD : ℕ) : ℝ)
  have hx0_lt : x0 < xstar := by
    have hx0_eq : x0 = lam * ((rN : ℝ) / rD) := by
      dsimp only [x0, lam]
      push_cast
      field_simp
    have hxstar_eq : xstar = lam * (1 / (lam - 1)) := by
      dsimp only [xstar]
      ring
    rw [hx0_eq, hxstar_eq]
    refine mul_lt_mul_of_pos_left ?_ (by linarith)
    have hlam1_eq : lam - 1 = ((cN + sN - cD : ℕ) : ℝ) / cD := by
      dsimp only [lam]
      rw [Nat.cast_sub (by omega : cD ≤ cN + sN)]
      push_cast
      field_simp
    rw [lt_div_iff₀ hlam1_pos, hlam1_eq, div_mul_div_comm, div_lt_one (by positivity)]
    exact_mod_cast hr_lt
  have hgap_pos : 0 < xstar - x0 := sub_pos.mpr hx0_lt
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hlam_gt1).eventually_gt_atTop ((xstar - 2) / (xstar - x0)))
  have hJ_ineq : lam ^ J * (xstar - x0) > xstar - 2 := (div_lt_iff₀ hgap_pos).mp (hJ J le_rfl)
  have hF_lt : rN * sN < rD * cD := by rwa [Nat.mul_comm rN sN, Nat.mul_comm rD cD]
  exact mem_SigmaTwoTIME_of_windowedVirtualInput_of_gap hcD hcN_gt haD haN hSlow J
    (Nat.mul_pos hrD hcD) hF_lt W (by simpa only [x0, Nat.cast_add, Nat.cast_mul] using hJ_ineq)

/-! ### Part 4: Virtual zero-padding `WindowedSlowdown` from `NTIME(n) ⊆ TISP(t, s)` -/

/-- `n ↦ List.replicate n (some 1)` in `encList eSym` in linear time. -/
private lemma wcRepSomeOne_inO :
    ComputableInO (fun n : ℕ => List.replicate n (some 1)) encUnary (encList eSym)
      (fun n => n) (fun n => n) := by
  have hrep : ComputableInO (fun n : ℕ => List.replicate n false) encUnary encBits
      (fun n => n) (fun n => n) :=
    ComputableInDegree.replicateFalse.inO_one.mono 1
      (fun _ => by simp [encUnary_apply]) (fun _ => by simp [encUnary_apply])
  exact ((codeBits_inO.comp hrep).of_enc_eq
    (g := fun n : ℕ => List.replicate n (some 1)) fun n => congrArg (encList eSym) (by
      simp only [Function.comp_apply, List.map_replicate, eBit]
      rfl)).mono 4
    (fun n => by
      simp only [List.length_replicate]
      omega)
    (fun n => by
      simp only [List.length_replicate]
      omega)

private lemma natIteLe_inO {f g h : ℕ × ℕ → ℕ}
    (hf : ComputableInO f (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) (fun p => (encProd encNat encNat p).length))
    (hg : ComputableInO g (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) (fun p => (encProd encNat encNat p).length))
    (heq : ∀ p : ℕ × ℕ, h p = if decide (p.1 ≤ p.2) then f p else g p) :
    ComputableInO h (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) (fun p => (encProd encNat encNat p).length) := by
  refine (((ComputableInO.of_linear ComputableInDegree.natLe).ite hf hg).of_enc_eq
    fun p => congrArg encNat (heq p)).mono 4 (fun p => ?_) (fun p => ?_) <;>
    · by_cases hle : p.1 ≤ p.2
      · simp only [hle, decide_true, ↓reduceIte]
        omega
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega

private lemma natMin_inO :
    ComputableInO (fun p : ℕ × ℕ => min p.1 p.2) (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) (fun p => (encProd encNat encNat p).length) :=
  natIteLe_inO (ComputableInO.fst encNat encNat) (ComputableInO.snd encNat encNat) fun p => by
    by_cases hle : p.1 ≤ p.2
    · simp [hle]
    · simp [hle]
      omega

private lemma natMax_inO :
    ComputableInO (fun p : ℕ × ℕ => max p.1 p.2) (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) (fun p => (encProd encNat encNat p).length) :=
  natIteLe_inO (ComputableInO.snd encNat encNat) (ComputableInO.fst encNat encNat) fun p => by
    by_cases hle : p.1 ≤ p.2
    · simp [hle]
    · simp [hle]
      omega

/-- Parameter for a virtually zero-padded bitstring `delimit z ++ List.replicate padLen false`. -/
private structure VPadWinParam where
  framedBits : List Bool
  totalLen : ℕ

private enc_structure encVPadWinParam : VPadWinParam where
  framedBits : encBits,
  totalLen : encNat

/-- Radius-`B` coded input-window builder for `fy ++ List.replicate (tot - fy.length) false` around
`pos`, running in linear time `O(|fy| + (|encNat pos| + 1)^2 + B)` (independent of `tot`!). -/
private def buildVPadWin (q : VPadWinParam × (ℕ × ℕ)) : Tape :=
  let fy := q.1.framedBits
  let tot := q.1.totalLen
  let pos := q.2.1
  let B := q.2.2
  let f1 := fy.length + 1
  let fwd : List (Option ℕ) := some 0 :: fy.map fun b => some (eBit b + 1)
  let rev : List (Option ℕ) := (fy.reverse.map fun b => some (eBit b + 1)) ++ [some 0]
  let p_cl := min pos f1
  let r1 := (fwd.drop p_cl).take (B + 1)
  let r2_cnt := min (pos + B + 1) (tot + 1) - max pos f1
  let right := (r1 ++ List.replicate r2_cnt (some 1)).take (B + 1)
  let l0_cnt := min B (pos - (tot + 1))
  let l1_cnt := min (B - l0_cnt) (min pos (tot + 1) - f1)
  let l2 := (rev.drop (f1 - p_cl)).take B
  let left := (List.replicate l0_cnt none ++ List.replicate l1_cnt (some 1) ++ l2 ++
    List.replicate B none).take B
  ⟨0, left, right⟩

private lemma buildVPadWin_cells (p : VPadWinParam) (pos B : ℕ) :
    (buildVPadWin (p, pos, B)).head = 0 ∧
    cells (buildVPadWin (p, pos, B)) ≤ 2 * B + 1 ∧
    ∀ o ∈ (buildVPadWin (p, pos, B)).left ++ (buildVPadWin (p, pos, B)).right, o.getD 0 ≤ 2 := by
  have hval_bits : ∀ (l : List Bool) (o : Option ℕ),
      o ∈ l.map (fun b => some (eBit b + 1)) → o.getD 0 ≤ 2 := by
    intro l o ho
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ho
    cases b <;> decide
  refine ⟨rfl, ?_, fun o ho => ?_⟩
  · simp only [cells, buildVPadWin, List.length_take]
    omega
  · simp only [buildVPadWin, List.mem_append] at ho
    rcases ho with ho | ho
    · have h1 := List.mem_of_mem_take ho
      simp only [List.mem_append] at h1
      rcases h1 with ((h1 | h1) | h1) | h1
      · obtain rfl := List.eq_of_mem_replicate h1
        decide
      · obtain rfl := List.eq_of_mem_replicate h1
        decide
      · have h2 := List.mem_of_mem_drop (List.mem_of_mem_take h1)
        simp only [List.mem_append, List.mem_singleton] at h2
        rcases h2 with h2 | rfl
        · exact hval_bits _ o h2
        · decide
      · obtain rfl := List.eq_of_mem_replicate h1
        decide
    · have h1 := List.mem_of_mem_take ho
      simp only [List.mem_append] at h1
      rcases h1 with h1 | h1
      · have h2 := List.mem_of_mem_drop (List.mem_of_mem_take h1)
        simp only [List.mem_cons] at h2
        rcases h2 with rfl | h2
        · decide
        · exact hval_bits _ o h2
      · obtain rfl := List.eq_of_mem_replicate h1
        decide

private lemma inCell_vpad_eq (fy : List Bool) (padLen : ℕ) (z : ℤ) :
    inCell ((fy ++ List.replicate padLen false).map eBit) z =
      if z < 0 then none
      else if z = 0 then some 0
      else if z ≤ fy.length then (fy[z.toNat - 1]?).map (fun b => eBit b + 1)
      else if z ≤ fy.length + padLen then some 1
      else none := by
  unfold inCell
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · by_cases hlt : z < 0
    · simp only [hz0, ↓reduceIte, hlt, show ¬ (0 : ℤ) < z by omega]
    · have hpos : 0 < z := by omega
      simp only [hz0, ↓reduceIte, hlt, hpos, List.map_append, List.map_replicate,
        List.getElem?_append, List.length_map, show (z - 1).toNat = z.toNat - 1 by omega]
      by_cases hle1 : z ≤ fy.length
      · have hlt1 : z.toNat - 1 < fy.length := by omega
        simp only [hle1, ↓reduceIte, hlt1, List.getElem?_map, Option.map_map]
        rfl
      · have hge1 : ¬ z.toNat - 1 < fy.length := by omega
        simp only [hle1, ↓reduceIte, hge1, List.getElem?_replicate]
        by_cases hle2 : z ≤ fy.length + padLen
        · simp only [hle2, ↓reduceIte, show z.toNat - 1 - fy.length < padLen by omega]
          rfl
        · simp only [hle2, ↓reduceIte, show ¬ z.toNat - 1 - fy.length < padLen by omega]
          rfl

private lemma buildVPadWin_spec (fy : List Bool) (padLen pos B : ℕ) :
    let t := buildVPadWin (⟨fy, fy.length + padLen⟩, pos, B)
    t.left.length = B ∧
    ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B →
      cellAt t i = inCell ((fy ++ List.replicate padLen false).map eBit) (pos + i) := by
  dsimp only
  set f1 := fy.length + 1
  set tot := fy.length + padLen
  set fwd : List (Option ℕ) := some 0 :: fy.map fun b => some (eBit b + 1)
  set rev : List (Option ℕ) := (fy.reverse.map fun b => some (eBit b + 1)) ++ [some 0]
  have hfwd_len : fwd.length = f1 := by simp [fwd, f1]
  have hrev_eq : rev = fwd.reverse := by simp [rev, fwd, List.map_reverse]
  have hrev_len : rev.length = f1 := by rw [hrev_eq, List.length_reverse, hfwd_len]
  have hfwd_get (k : ℕ) (hk : k < f1) :
      fwd[k]? = some (if k = 0 then some 0 else (fy[k - 1]?).map fun b => eBit b + 1) := by
    rcases k with _ | k
    · simp [fwd]
    · have hk' : k < fy.length := by
        dsimp only [f1] at hk
        omega
      simp only [fwd, List.getElem?_cons_succ, List.getElem?_map, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, List.getElem?_eq_getElem hk', Option.map_some]
  refine ⟨by
      simp only [buildVPadWin, List.length_take, List.length_append, List.length_replicate]
      omega,
    fun i hlo hhi => ?_⟩
  rw [inCell_vpad_eq]
  by_cases hi : 0 ≤ i
  · simp only [cellAt, ite_eq_left hi, buildVPadWin]
    set k := i.toNat
    have hkB : k < B + 1 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hkB,
      show (pos : ℤ) + i = ((pos + k : ℕ) : ℤ) by omega]
    simp only [show ¬ ((pos + k : ℕ) : ℤ) < 0 by omega, ↓reduceIte]
    set p_cl := min pos f1
    set r1 := (fwd.drop p_cl).take (B + 1)
    set r2_cnt := min (pos + B + 1) (tot + 1) - max pos f1
    have hr1_len : r1.length = min (B + 1) (f1 - p_cl) := by
      simp only [r1, List.length_take, List.length_drop, hfwd_len]
    by_cases hlt1 : pos + k < f1
    · have hp_eq : p_cl = pos := Nat.min_eq_left (by omega)
      rw [List.getElem?_append_left (by
        rw [hr1_len, hp_eq]
        omega)]
      simp only [r1, List.getElem?_take_of_lt hkB, List.getElem?_drop, hp_eq,
        hfwd_get (pos + k) hlt1, Option.getD_some]
      by_cases hpk0 : pos + k = 0
      · simp only [hpk0, Nat.cast_zero, ↓reduceIte]
      · have hne : ((pos + k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpk0
        have hle : ((pos + k : ℕ) : ℤ) ≤ fy.length := by
          dsimp only [f1] at hlt1
          omega
        simp only [hpk0, hne, hle, ↓reduceIte, Int.toNat_natCast]
    · have hk_ge : r1.length ≤ k := by
        rw [hr1_len]
        dsimp only [p_cl]
        omega
      simp only [show ((pos + k : ℕ) : ℤ) ≠ 0 by
          dsimp only [f1] at hlt1
          omega,
        show ¬ ((pos + k : ℕ) : ℤ) ≤ fy.length by
          dsimp only [f1] at hlt1
          omega,
        ↓reduceIte]
      rw [List.getElem?_append_right hk_ge, List.getElem?_replicate]
      have hr1_exact : pos + r1.length = max pos f1 := by
        rw [hr1_len]
        dsimp only [p_cl]
        omega
      by_cases hle2 : ((pos + k : ℕ) : ℤ) ≤ fy.length + padLen
      · simp only [hle2, ↓reduceIte,
          show k - r1.length < r2_cnt by
            dsimp only [r2_cnt, tot]
            omega,
          Option.getD_some]
      · simp only [hle2, ↓reduceIte,
          show ¬ k - r1.length < r2_cnt by
            dsimp only [r2_cnt, tot]
            omega,
          Option.getD_none]
  · simp only [cellAt, ite_eq_right hi, buildVPadWin]
    set k := (-i - 1).toNat
    have hkB : k < B := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hkB,
      show (pos : ℤ) + i = (pos : ℤ) - 1 - k by omega]
    set p_cl := min pos f1
    set l0_cnt := min B (pos - (tot + 1))
    set l1_cnt := min (B - l0_cnt) (min pos (tot + 1) - f1)
    set l2 := (rev.drop (f1 - p_cl)).take B
    have hl2_len : l2.length = min B p_cl := by
      simp only [l2, List.length_take, List.length_drop, hrev_len]
      dsimp only [p_cl]
      omega
    by_cases hneg : (pos : ℤ) - 1 - k < 0
    · simp only [hneg, ↓reduceIte]
      have hk_ge : (List.replicate l0_cnt (none : Option ℕ) ++ List.replicate l1_cnt (some 1) ++
          l2).length ≤ k := by
        simp only [List.length_append, List.length_replicate, hl2_len]
        dsimp only [l0_cnt, l1_cnt, p_cl, f1, tot]
        omega
      rw [List.getElem?_append_right hk_ge, List.getElem?_replicate]
      split_ifs <;> rfl
    · set j := pos - 1 - k
      rw [show (pos : ℤ) - 1 - k = (j : ℤ) by omega]
      simp only [show ¬ (j : ℤ) < 0 by omega, ↓reduceIte]
      by_cases hgt_tot : tot < j
      · simp only [show (j : ℤ) ≠ 0 by omega,
          show ¬ (j : ℤ) ≤ fy.length by
            dsimp only [tot] at hgt_tot
            omega,
          show ¬ (j : ℤ) ≤ fy.length + padLen by
            dsimp only [tot] at hgt_tot
            omega,
          ↓reduceIte]
        have hk_l0 : k < l0_cnt := by
          dsimp only [l0_cnt, j]
          omega
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left hk_l0]
        rfl
      · by_cases hge_f1 : f1 ≤ j
        · simp only [show (j : ℤ) ≠ 0 by
              dsimp only [f1] at hge_f1
              omega,
            show ¬ (j : ℤ) ≤ fy.length by
              dsimp only [f1] at hge_f1
              omega,
            show (j : ℤ) ≤ fy.length + padLen by
              dsimp only [tot] at hgt_tot
              omega,
            ↓reduceIte]
          have hk_ge_l0 : l0_cnt ≤ k := by
            dsimp only [l0_cnt, j]
            omega
          have hk_l1 : k - l0_cnt < l1_cnt := by
            dsimp only [l1_cnt, l0_cnt, j, tot]
            omega
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp; omega), List.length_replicate,
            List.getElem?_replicate, ite_eq_left hk_l1]
          rfl
        · have hj_lt : j < f1 := by omega
          have hl01 : l0_cnt + l1_cnt = pos - p_cl := by
            dsimp only [l0_cnt, l1_cnt, p_cl, f1, tot, j] at hneg hge_f1 ⊢
            omega
          have hk_l2 : k - (l0_cnt + l1_cnt) < l2.length := by
            rw [hl2_len]
            dsimp only [p_cl, j]
            omega
          have hlt_pre : k < (List.replicate l0_cnt (none : Option ℕ) ++
              List.replicate l1_cnt (some 1) ++ l2).length := by
            simp only [List.length_append, List.length_replicate]
            omega
          have hge_l01 : (List.replicate l0_cnt (none : Option ℕ) ++
              List.replicate l1_cnt (some 1)).length ≤ k := by
            simp only [List.length_append, List.length_replicate]
            dsimp only [p_cl, j] at hl01 ⊢
            omega
          rw [List.getElem?_append_left hlt_pre, List.getElem?_append_right hge_l01]
          simp only [List.length_append, List.length_replicate]
          have hrev_idx : f1 - p_cl + (k - (l0_cnt + l1_cnt)) < fwd.length := by
            rw [hfwd_len]
            dsimp only [p_cl, j] at hl01 ⊢
            omega
          simp only [l2, List.getElem?_take_of_lt (by omega : k - (l0_cnt + l1_cnt) < B),
            List.getElem?_drop, hrev_eq]
          rw [List.getElem?_reverse hrev_idx,
            show fwd.length - 1 - (f1 - p_cl + (k - (l0_cnt + l1_cnt))) = j by
              rw [hfwd_len]
              dsimp only [p_cl, j] at hl01 ⊢
              omega,
            hfwd_get j hj_lt, Option.getD_some]
          by_cases hj0 : j = 0
          · simp only [hj0, Nat.cast_zero, ↓reduceIte]
          · have hne0 : (j : ℤ) ≠ 0 := by exact_mod_cast hj0
            have hle1 : (j : ℤ) ≤ fy.length := by
              dsimp only [f1] at hj_lt
              omega
            simp only [hj0, hne0, hle1, ↓reduceIte, Int.toNat_natCast]

private def vpadWinTime (q : VPadWinParam × (ℕ × ℕ)) : ℕ :=
  let eQ := encProd encVPadWinParam (encProd encNat encNat)
  (eQ q).length +
    ((encNat q.1.totalLen).length + (encNat q.2.1).length + (encNat q.2.2).length +
      (encNat q.1.framedBits.length).length + 2) ^ 2 + q.2.2 + 1

private lemma buildVPadWin_inO :
    ComputableInO buildVPadWin (encProd encVPadWinParam (encProd encNat encNat)) eTape
      vpadWinTime vpadWinTime := by
  let Q := VPadWinParam × (ℕ × ℕ)
  let eQ := encProd encVPadWinParam (encProd encNat encNat)
  let Lnum (q : Q) : ℕ :=
    (encNat q.1.totalLen).length + (encNat q.2.1).length + (encNat q.2.2).length +
      (encNat q.1.framedBits.length).length + 2
  have hQB (q : Q) : (eQ q).length ≤ vpadWinTime q ∧ q.2.2 ≤ vpadWinTime q ∧
      1 ≤ vpadWinTime q ∧ Lnum q ≤ vpadWinTime q := by
    have hsq : Lnum q ≤ (Lnum q) ^ 2 := Nat.le_self_pow two_ne_zero _
    dsimp only [vpadWinTime, eQ, Lnum] at hsq ⊢
    omega
  have hfy_le (q : Q) : q.1.framedBits.length ≤ (eQ q).length := by
    have := encVPadWinParam_framedBits_length_le q.1
    enc_len [eQ] at this ⊢
  let NatOk (f : Q → ℕ) : Prop :=
    ComputableInO f eQ encNat vpadWinTime vpadWinTime ∧ ∀ q, (encNat (f q)).length ≤ 2 * Lnum q
  let ListOk (f : Q → List (Option ℕ)) : Prop :=
    ComputableInO f eQ (encList eSym) vpadWinTime vpadWinTime ∧
      ∃ K, ∀ q, (encList eSym (f q)).length ≤ K * vpadWinTime q
  let UnaryOk (k : Q → ℕ) : Prop :=
    ComputableInO k eQ encUnary vpadWinTime vpadWinTime ∧ ∀ q, k q ≤ 3 * vpadWinTime q
  have liftE : ∀ {β : Type} {eβ : β ↪ List Bool} {f : Q → β},
      ComputableInO f eQ eβ (fun q => (eQ q).length) (fun q => (eQ q).length) →
      ComputableInO f eQ eβ vpadWinTime vpadWinTime :=
    fun hf => hf.mono 1 (fun q => (hQB q).1.trans (by omega)) (fun q => (hQB q).1.trans (by omega))
  have natBin : ∀ {op : ℕ × ℕ → ℕ} {f g : Q → ℕ},
      ComputableInO op (encProd encNat encNat) encNat
        (fun p => (encProd encNat encNat p).length) (fun p => (encProd encNat encNat p).length) →
      NatOk f → NatOk g → (∀ q, (encNat (op (f q, g q))).length ≤ 2 * Lnum q) →
      NatOk (fun q => op (f q, g q)) := by
    intro op f g hop hf hg hbd
    refine ⟨(hop.comp (hf.1.prod hg.1)).mono 16 (fun q => ?_) (fun q => ?_), hbd⟩ <;>
      · have := hf.2 q
        have := hg.2 q
        have := (hQB q).2.2.2
        simp only [length_encProd]
        nlinarith
  have toUnary : ∀ {f : Q → ℕ}, NatOk f → (∀ q, f q ≤ (eQ q).length + q.2.2 + 1) → UnaryOk f := by
    intro f hf hbd
    refine ⟨(ComputableInO.natToUnary.comp hf.1).mono 4 (fun q => ?_) (fun q => ?_), fun q => ?_⟩
    · obtain ⟨h1, h2, h3, _⟩ := hQB q
      have := hbd q
      omega
    · obtain ⟨h1, h2, h3, _⟩ := hQB q
      have := hbd q
      omega
    · obtain ⟨h1, h2, h3, _⟩ := hQB q
      have := hbd q
      omega
  have hfy := encVPadWinParam_framedBits_inO.comp_linear
    (ComputableInO.fst encVPadWinParam (encProd encNat encNat))
  have htot := encVPadWinParam_totalLen_inO.comp_linear
    (ComputableInO.fst encVPadWinParam (encProd encNat encNat))
  have hpos := (ComputableInO.snd encVPadWinParam (encProd encNat encNat)).fst'
  have hB := (ComputableInO.snd encVPadWinParam (encProd encNat encNat)).snd'
  have natSuccOk : ∀ {f : Q → ℕ},
      ComputableInO f eQ encNat (fun q => (eQ q).length) (fun q => (eQ q).length) →
      (∀ q, (encNat (f q)).length ≤ Lnum q) → NatOk (fun q => f q + 1) :=
    fun hf hbd =>
      ⟨liftE ((ComputableInO.of_linear ComputableInDegree.natSucc).comp_linear hf),
       fun q => (length_encNat_add_le _ 1).trans (by
         have := hbd q
         dsimp only [Lnum] at this ⊢
         omega)⟩
  have hN_pos : NatOk (fun q => q.2.1) :=
    ⟨liftE hpos, fun q => by
      dsimp only [Lnum]
      omega⟩
  have hN_B : NatOk (fun q => q.2.2) :=
    ⟨liftE hB, fun q => by
      dsimp only [Lnum]
      omega⟩
  have hN_f1 : NatOk (fun q => q.1.framedBits.length + 1) :=
    natSuccOk (ComputableInO.lengthNat.comp_linear hfy) fun q => by
      dsimp only [Lnum, Function.comp_apply]
      omega
  have hN_tot1 : NatOk (fun q => q.1.totalLen + 1) :=
    natSuccOk htot fun q => by
      dsimp only [Lnum, Function.comp_apply]
      omega
  have hN_B1 : NatOk (fun q => q.2.2 + 1) :=
    natSuccOk hB fun q => by
      dsimp only [Lnum, Function.comp_apply]
      omega
  have hN_posB1 : NatOk (fun q => q.2.1 + q.2.2 + 1) := by
    have hadd := natBin (ComputableInO.of_linear ComputableInDegree.natAdd) hN_pos hN_B1 fun q => by
      have h1 : (encNat (q.2.1 + (q.2.2 + 1))).length ≤
          max (encNat q.2.1).length (encNat (q.2.2 + 1)).length + 1 := by
        simpa only [length_encNat_eq_size] using Nat.size_add_le_max q.2.1 (q.2.2 + 1)
      have := length_encNat_add_le q.2.2 1
      dsimp only [Lnum]
      omega
    exact ⟨hadd.1.of_enc_eq fun _ => by simp only [Nat.add_assoc], fun q => by
      simpa only [Nat.add_assoc] using hadd.2 q⟩
  have hnatSub := ComputableInO.of_linear ComputableInDegree.natSub
  have hmin_ok : ∀ {f g : Q → ℕ}, NatOk f → NatOk g → NatOk (fun q => min (f q) (g q)) :=
    fun hf hg => natBin natMin_inO hf hg fun q =>
      (length_encNat_mono (Nat.min_le_left _ _)).trans (hf.2 q)
  have hsub_ok : ∀ {f g : Q → ℕ}, NatOk f → NatOk g → NatOk (fun q => f q - g q) :=
    fun hf hg => natBin hnatSub hf hg fun q =>
      (length_encNat_mono (Nat.sub_le _ _)).trans (hf.2 q)
  have hmax_ok : ∀ {f g : Q → ℕ}, NatOk f → NatOk g → NatOk (fun q => max (f q) (g q)) := by
    intro f g hf hg
    refine natBin natMax_inO hf hg fun q => ?_
    rcases le_total (f q) (g q) with h | h
    · rw [Nat.max_eq_right h]
      exact hg.2 q
    · rw [Nat.max_eq_left h]
      exact hf.2 q
  have hp_cl := hmin_ok hN_pos hN_f1
  have hp_cl_u := toUnary hp_cl fun q =>
    (Nat.min_le_right _ _).trans (by
      have := hfy_le q
      omega)
  have hf1_sub_p_u := toUnary (hsub_ok hN_f1 hp_cl) fun q => by
    have := hfy_le q
    omega
  have hBU := toUnary hN_B fun _ => by omega
  have hB1U := toUnary hN_B1 fun _ => by omega
  have hr2_u := toUnary (hsub_ok (hmin_ok hN_posB1 hN_tot1) (hmax_ok hN_pos hN_f1))
    fun _ => by omega
  have hl0 := hmin_ok hN_B (hsub_ok hN_pos hN_tot1)
  have hl0_u := toUnary hl0 fun _ => by omega
  have hl1_u := toUnary (hmin_ok (hsub_ok hN_B hl0) (hsub_ok (hmin_ok hN_pos hN_tot1) hN_f1))
    fun _ => by omega
  have hcode_len (l : List Bool) :
      (encList eSym (l.map fun b => some (eBit b + 1))).length ≤ 15 * l.length := by
    have h := length_encList_eSym_le (B := 2) (l := l.map fun b => some (eBit b + 1)) fun o ho => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ho
      cases b <;> decide
    rw [List.length_map] at h
    omega
  have hsome0_len : (encList eSym [some 0]).length = 3 := by decide
  have h2e (q : Q) : (eQ q).length + (eQ q).length ≤ 4 * (vpadWinTime q + 1) := by
    have := (hQB q).1
    omega
  have hfwd : ListOk (fun q => (some 0 :: q.1.framedBits.map fun b => some (eBit b + 1))) :=
    ⟨(((ComputableInO.const (encIn := eQ) (encMid := encList eSym) [some 0]).listAppend'
        (codeBits_inO.comp_linear hfy)).of_enc_eq fun _ => rfl).mono 4 h2e h2e,
     ⟨20, fun q => by
       have h3 : (encList eSym ([some 0] ++ q.1.framedBits.map fun b => some (eBit b + 1))).length =
           (encList eSym [some 0]).length +
             (encList eSym (q.1.framedBits.map fun b => some (eBit b + 1))).length := by
         simp only [encList_append, List.length_append]
       rw [List.singleton_append, hsome0_len] at h3
       dsimp only
       rw [h3]
       have h1 := hcode_len q.1.framedBits
       have h2 := hfy_le q
       obtain ⟨hq, _, h1t, _⟩ := hQB q
       omega⟩⟩
  have hrev :
      ListOk (fun q => (q.1.framedBits.reverse.map fun b => some (eBit b + 1)) ++ [some 0]) :=
    ⟨(((codeBits_inO.comp_linear (ComputableInDegree.bitsReverse.inO_one.comp_linear hfy)
        ).listAppend'
        (ComputableInO.const (encIn := eQ) (encMid := encList eSym) [some 0])).of_enc_eq
        fun _ => rfl).mono 4 h2e h2e,
     ⟨20, fun q => by
       have h1 := hcode_len q.1.framedBits.reverse
       rw [List.length_reverse] at h1
       have h2 := hfy_le q
       obtain ⟨hq, _, h1t, _⟩ := hQB q
       rw [encList_append, List.length_append, hsome0_len]
       omega⟩⟩
  have listApp : ∀ {f g : Q → List (Option ℕ)},
      ListOk f → ListOk g → ListOk (fun q => f q ++ g q) := by
    intro f g ⟨hf, Kf, hKf⟩ ⟨hg, Kg, hKg⟩
    refine ⟨(hf.listAppend' hg).mono (4 * (Kf + Kg) + 8) (fun q => ?_) (fun q => ?_),
      ⟨Kf + Kg, fun q => by
        rw [encList_append, List.length_append]
        have := hKf q
        have := hKg q
        nlinarith⟩⟩ <;>
      · have := hKf q
        have := hKg q
        nlinarith
  have listSlice : ∀ {op : List (Option ℕ) × ℕ → List (Option ℕ)} {f : Q → List (Option ℕ)}
      {k : Q → ℕ},
      ComputableInO op (encProd (encList eSym) encUnary) (encList eSym)
        (fun p => (encProd (encList eSym) encUnary p).length)
        (fun p => (encProd (encList eSym) encUnary p).length) →
      (∀ l n, (encList eSym (op (l, n))).length ≤ (encList eSym l).length) →
      ListOk f → UnaryOk k → ListOk (fun q => op (f q, k q)) := by
    intro op f k hop hmono ⟨hf, Kf, hKf⟩ ⟨hk, hkl⟩
    refine ⟨(hop.comp (hf.prod hk)).mono (8 * (Kf + 3) + 8) (fun q => ?_) (fun q => ?_),
      ⟨Kf, fun q => (hmono _ _).trans (hKf q)⟩⟩ <;>
      · have := hKf q
        have := hkl q
        simp only [length_encProd, encUnary_apply, List.length_replicate]
        nlinarith
  have listDrop : ∀ {f : Q → List (Option ℕ)} {k : Q → ℕ}, ListOk f → UnaryOk k →
      ListOk (fun q => (f q).drop (k q)) :=
    fun hf hk => listSlice (ComputableInDegree.dropUnary eSym).inO_one
      (fun l n => length_encList_sublist eSym (List.drop_sublist n l)) hf hk
  have listTake : ∀ {f : Q → List (Option ℕ)} {k : Q → ℕ}, ListOk f → UnaryOk k →
      ListOk (fun q => (f q).take (k q)) :=
    fun hf hk => listSlice (ComputableInDegree.takeUnary eSym).inO_one
      (fun l n => length_encList_take_le eSym l n) hf hk
  have listRep : ∀ {v : Option ℕ} {k : Q → ℕ}, v.getD 0 ≤ 2 →
      ComputableInO (fun n => List.replicate n v) encUnary (encList eSym) id id →
      UnaryOk k → ListOk (fun q => List.replicate (k q) v) := by
    intro v k hv hop ⟨hk, hkl⟩
    refine ⟨(hop.comp hk).mono 6 (fun q => ?_) (fun q => ?_),
      ⟨45, fun q => by
        have h := length_encList_eSym_le (B := 2) (l := List.replicate (k q) v) fun o ho => by
          obtain rfl := List.eq_of_mem_replicate ho
          exact hv
        rw [List.length_replicate] at h
        have := hkl q
        nlinarith⟩⟩ <;>
      · have := hkl q
        dsimp only [id]
        omega
  have hr1 := listTake (listDrop hfwd hp_cl_u) hB1U
  have hr2 := listRep (v := some 1) (by decide) wcRepSomeOne_inO hr2_u
  have hright := listTake (listApp hr1 hr2) hB1U
  have hl0_r := listRep (v := none) (by decide) repNone_inO hl0_u
  have hl1_r := listRep (v := some 1) (by decide) wcRepSomeOne_inO hl1_u
  have hl2 := listTake (listDrop hrev hf1_sub_p_u) hBU
  have hlB_r := listRep (v := none) (by decide) repNone_inO hBU
  have hleft := listTake (listApp (listApp (listApp hl0_r hl1_r) hl2) hlB_r) hBU
  have h0 := liftE (ComputableInO.const (encIn := eQ) (encMid := encIntUnary) (0 : ℤ))
  exact ((h0.prod (hleft.1.prod hright.1)).of_enc_eq (encOut := eTape) (g := buildVPadWin)
    fun _ => rfl).mono 8 (fun _ => by omega) (fun _ => by omega)

private lemma natMulTwoPow_inO (k : ℕ) :
    ComputableInO (fun n : ℕ => 2 ^ k * n) encNat encNat
      (fun n => (encNat n).length) (fun n => (encNat n).length) := by
  induction k with
  | zero =>
    exact (ComputableInO.of_eq (encIn := encNat) (encMid := encNat) fun n => by simp).mono 1
      (fun _ => by omega) (fun _ => by omega)
  | succ k ih =>
    have h := (ComputableInO.of_linear ComputableInDegree.natAdd).comp (ih.prod ih)
    have hlen (n : ℕ) : (encNat (2 ^ k * n)).length ≤ (encNat n).length + k := by
      rw [length_encNat_eq_size, length_encNat_eq_size, Nat.size_le, pow_add,
        Nat.mul_comm (2 ^ n.size)]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self n) (Nat.two_pow_pos k)
    refine (h.of_enc_eq (g := fun n : ℕ => 2 ^ (k + 1) * n) fun n => congrArg encNat (by
      simp only [Function.comp_apply, pow_succ]
      ring)).mono (8 * k + 16)
      (fun n => ?_) (fun n => ?_) <;>
      · have := hlen n
        simp only [length_encProd]
        nlinarith

/-- **Virtual zero-padding `WindowedSlowdown` from `NTIME(n) ⊆ TISP(t, s)`.** -/
theorem windowedSlowdown_of_NTIME_subset_TISP {t s : ℕ → ℕ} {p r_sp q C : ℕ}
    (hNTISP : NTIME encBits id ⊆ TISP encBits t s)
    (ht : ∀ m, t m ^ q ≤ C * (m + 1) ^ p)
    (hs : ∀ m, s m ^ q ≤ C * (m + 1) ^ r_sp) :
    WindowedSlowdown p r_sp q := by
  intro A E D hD hDE hA
  obtain ⟨V, c_V, hV_inO, hV_iff⟩ := exists_verifier_of_mem_NTIME hA
  let A_pad : Set (List Bool) :=
    {x | ∃ w : List Bool, w.length = x.length ∧ V (undelimit x, w) = true}
  have hApad_NT : A_pad ∈ NTIME encBits id := by
    have hV_pad := hV_inO.comp_linear (((ComputableInO.fst encBits encBits).undelimit'.prod
      (ComputableInO.snd encBits encBits)).mono
      (T' := fun p => (encProd encBits encBits p).length)
      (S' := fun p => (encProd encBits encBits p).length) 2
      (fun _ => by omega) (fun _ => by omega))
    exact setOf_exists_mem_NTIME (t := id) (C := 8) ComputableInO.lengthUnary hV_pad
      fun x w hw => by
        simp only [encBits_apply, length_encProd, hw, id_eq]
        omega
  obtain ⟨c_M, ⟨k, State, hfin, M, hM_comp⟩, -⟩ :=
    mem_TISP_iff_computableInO.mp (compl_mem_TISP (hNTISP hApad_NT))
  have hFintype : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let k_pad : ℕ := 4 * (c_V + 1) + 4
  have hk_pad : 4 * (c_V + 1) ≤ 2 ^ k_pad := by
    have := Nat.lt_two_pow_self (n := k_pad)
    dsimp only [k_pad] at this ⊢
    omega
  let padLen (z : List Bool) : ℕ := 2 ^ k_pad * pow2CeilClock E D z.length
  let ι (z : List Bool) : List Bool := delimit z ++ List.replicate (padLen z) false
  let P (z : List Bool) : VPadWinParam := ⟨delimit z, (delimit z).length + padLen z⟩
  have hpad_ge (z : List Bool) :
      c_V * (Nat.nthRoot D ((z.length + 1) ^ E) + 1) + c_V ≤ (ι z).length := by
    have h1 := nthRoot_le_pow2CeilClock (E := E) hD (le_refl z.length)
    have h2 : 1 ≤ pow2CeilClock E D z.length := by
      have := pow2CeilClock_ge_succ hD hDE z.length
      omega
    have h3 : (ι z).length = (delimit z).length + 2 ^ k_pad * pow2CeilClock E D z.length := by
      simp only [ι, padLen, List.length_append, List.length_replicate]
    have h4 := Nat.mul_le_mul_right (pow2CeilClock E D z.length) hk_pad
    have h8 := Nat.mul_le_mul_left c_V h1
    have h9 := Nat.le_mul_of_pos_right c_V h2
    nlinarith
  have hind_eq (z : List Bool) : indicator A_padᶜ (ι z) = indicator Aᶜ z := by
    have hmem : ι z ∈ A_pad ↔ z ∈ A := by
      simp only [A_pad, Set.mem_ofPred_eq,
        show undelimit (ι z) = z from undelimit_delimit_append _ _]
      exact (hV_iff z (ι z).length (hpad_ge z)).symm
    by_cases hz : z ∈ A
    · simp [indicator, hz, hmem.mpr hz]
    · simp [indicator, hz, show ι z ∉ A_pad from fun h => hz (hmem.mp h)]
  have hP_inO : ComputableInO P encBits encVPadWinParam
      (fun z => z.length) (fun z => z.length) := by
    have hfr := ComputableInO.delimit' (ComputableInO.of_eq (encIn := encBits) (encMid := encBits)
      fun _ => rfl)
    have htot := (ComputableInO.of_linear ComputableInDegree.natAdd).comp
      ((ComputableInO.lengthNat.comp_linear hfr).prod
        ((natMulTwoPow_inO k_pad).comp_linear (pow2CeilClock_inO E D)))
    have htot_lin : ComputableInO (fun z : List Bool => (delimit z).length + padLen z)
        encBits encNat (fun z => z.length) (fun z => z.length) := by
      refine htot.mono (8 * (E + k_pad + 4)) (fun z => ?_) (fun z => ?_) <;>
        · have h1 : (encNat (delimit z).length).length ≤ 2 * z.length + 1 := by
            rw [length_encNat_eq_size, length_delimit]
            exact Nat.size_le_self _
          have h2 : (encNat (padLen z)).length ≤
              (encNat (pow2CeilClock E D z.length)).length + k_pad := by
            rw [length_encNat_eq_size, length_encNat_eq_size, Nat.size_le, pow_add, Nat.mul_comm]
            exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (Nat.two_pow_pos k_pad)
          have h3 : (encNat (pow2CeilClock E D z.length)).length ≤ E * (z.length + 1) + 3 := by
            have ha : (encNat (pow2CeilClock E D z.length)).length ≤
                (E * (z.length + 1).size + D - 1) / D + 2 := by
              rw [length_encNat_eq_size, pow2CeilClock, Nat.size_le]
              exact Nat.pow_lt_pow_right (by omega) (by omega)
            have hb : (E * (z.length + 1).size + D - 1) / D ≤ E * (z.length + 1).size + 1 := by
              refine Nat.div_le_of_le_mul ?_
              have hmul : 1 * (E * (z.length + 1).size) ≤ D * (E * (z.length + 1).size) :=
                Nat.mul_le_mul_right _ hD
              rw [Nat.one_mul] at hmul
              rw [Nat.mul_add, Nat.mul_one]
              omega
            have hc := Nat.mul_le_mul_left E (Nat.size_le_self (z.length + 1))
            omega
          change z.length + z.length +
              (encProd encNat encNat ((delimit z).length, padLen z)).length ≤ _
          rw [length_encProd]
          nlinarith
    exact (encVPadWinParam_mk_inO hfr htot_lin).mono 4
      (fun _ => by
        simp only [encBits_apply]
        omega)
      (fun _ => by
        simp only [encBits_apply]
        omega)
  have hι_pow (z : List Bool) :
      ((ι z).length + 1) ^ D ≤ (2 ^ k_pad + 4) ^ D * 2 ^ (E + 2 * D) * (z.length + 1) ^ E := by
    have hlen : (ι z).length + 1 ≤ (2 ^ k_pad + 4) * pow2CeilClock E D z.length := by
      have := pow2CeilClock_ge_succ hD hDE z.length
      simp only [ι, padLen, List.length_append, length_delimit, List.length_replicate]
      nlinarith
    calc ((ι z).length + 1) ^ D
        ≤ (2 ^ k_pad + 4) ^ D * (pow2CeilClock E D z.length) ^ D :=
          (Nat.pow_le_pow_left hlen D).trans_eq (mul_pow _ _ _)
      _ ≤ _ := (Nat.mul_le_mul_left _ (pow2CeilClock_pow_le E D z.length)).trans_eq (by ring)
  let C_ι : ℕ := (2 ^ k_pad + 4) ^ D * 2 ^ (E + 2 * D) + 1
  have hι_len (z : List Bool) : (ι z).length ≤ C_ι * (z.length + 1) ^ E := by
    have h1 := (Nat.le_self_pow hD.ne' ((ι z).length + 1)).trans (hι_pow z)
    dsimp only [C_ι]
    nlinarith [Nat.one_le_pow E (z.length + 1) (Nat.succ_pos z.length)]
  let C_T : ℕ := ((c_M * 2) ^ q * (C + 1)) ^ D * C_ι ^ p + 1
  let C_S : ℕ := ((c_M * 2) ^ q * (C + 1)) ^ D * C_ι ^ r_sp + 1
  have hPow (f : ℕ → ℕ) (exp : ℕ) (hf : ∀ m, f m ^ q ≤ C * (m + 1) ^ exp) (z : List Bool) :
      (c_M * (f (ι z).length + 1)) ^ (D * q) ≤
        (((c_M * 2) ^ q * (C + 1)) ^ D * C_ι ^ exp + 1) * (z.length + 1) ^ (E * exp) := by
    rw [Nat.mul_comm D q, pow_mul]
    calc ((c_M * (f (ι z).length + 1)) ^ q) ^ D
        ≤ ((c_M * 2) ^ q * (C + 1)) ^ D * (((ι z).length + 1) ^ D) ^ exp :=
          (Nat.pow_le_pow_left (scaled_succ_pow_le (hf (ι z).length)) D).trans_eq
            (by rw [mul_pow, ← pow_mul, Nat.mul_comm exp D, pow_mul])
      _ ≤ ((c_M * 2) ^ q * (C + 1)) ^ D * C_ι ^ exp * (z.length + 1) ^ (E * exp) :=
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            ((hι_pow z).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) exp)
          ).trans_eq (by rw [mul_pow C_ι, ← pow_mul, ← mul_assoc])
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  let K_sz : ℕ := 2 * (C_ι + 1) + E + 4
  have htot_sz (z : List Bool) : ((ι z).length + 1).size ≤ K_sz * (z.length.size + 1) :=
    (Nat.le_succ _).trans (size_add_one_le_of_le_mul_pow (hι_len z))
  let C_0 : ℕ := max (max (max C_ι C_T) C_S) (64 * (K_sz + 4) ^ 2 + 64)
  have hC_ge : 64 * (K_sz + 4) ^ 2 + 64 ≤ C_0 := le_max_right _ _
  refine ⟨{
    numTapes := k, State := State, fintypeState := hFintype, eS := eS, M := M,
    π := VPadWinParam, eP := encVPadWinParam, P := P, ι := ι, buildWin := buildVPadWin,
    dLog := 2, c0 := C_0, eLen := E,
    tA := fun z => c_M * (t (ι z).length + 1), sA := fun z => c_M * (s (ι z).length + 1),
    tWin := vpadWinTime, hP_inO := hP_inO, hbuildWin_inO := buildVPadWin_inO,
    hbuildWin_cells := buildVPadWin_cells,
    hbuildWin_spec := fun z pos _ B => buildVPadWin_spec (delimit z) (padLen z) pos B,
    hP_len := fun z => by
      have h1 : (encNat ((delimit z).length + padLen z)).length ≤ K_sz * (z.length + 1) := by
        rw [show (delimit z).length + padLen z = (ι z).length by
          simp only [ι, List.length_append, List.length_replicate], length_encNat_eq_size]
        exact ((Nat.size_le_size (Nat.le_succ _)).trans (htot_sz z)).trans
          (Nat.mul_le_mul_left _ (by
            have := Nat.size_le_self z.length
            omega))
      have hsq : K_sz + 4 ≤ (K_sz + 4) ^ 2 := Nat.le_self_pow two_ne_zero _
      rw [length_delimit] at h1
      simp only [encVPadWinParam_apply, encVPadWinParamFields, P, length_encProd, encBits_apply,
        length_delimit]
      nlinarith
    hT_win_honest := fun z pos hpos B => by
      set S := (z.length + B + 2).size + 1
      have hsz_mono : z.length.size + 1 ≤ S :=
        Nat.add_le_add_right (Nat.size_le_size (by omega)) 1
      have hB_sz : (encNat B).length ≤ S := by
        rw [length_encNat_eq_size]
        exact (Nat.size_le_size (by omega)).trans (Nat.le_succ _)
      have hfy_sz : (encNat (P z).framedBits.length).length ≤ 2 * S := by
        rw [show (P z).framedBits.length = 2 * z.length + 1 by simp only [P, length_delimit],
          length_encNat_eq_size]
        have : (2 * z.length + 1).size ≤ z.length.size + 2 := by
          rw [Nat.size_le, pow_add]
          have := Nat.lt_size_self z.length
          omega
        omega
      have htot_e : (encNat (P z).totalLen).length ≤ K_sz * S := by
        rw [show (P z).totalLen = (ι z).length by
          simp only [P, ι, List.length_append, List.length_replicate], length_encNat_eq_size]
        exact ((Nat.size_le_size (Nat.le_succ _)).trans (htot_sz z)).trans
          (Nat.mul_le_mul_left _ hsz_mono)
      have hpos_e : (encNat pos).length ≤ K_sz * S := by
        rw [length_encNat_eq_size]
        exact ((Nat.size_le_size hpos).trans (htot_sz z)).trans (Nat.mul_le_mul_left _ hsz_mono)
      have hL_sq : ((encNat (P z).totalLen).length + (encNat pos).length + (encNat B).length +
          (encNat (P z).framedBits.length).length + 2) ^ 2 ≤ (2 * K_sz + 5) ^ 2 * S ^ 2 :=
        (Nat.pow_le_pow_left (by nlinarith) 2).trans_eq (mul_pow _ _ _)
      have hsq1 : S ≤ S ^ 2 := Nat.le_self_pow two_ne_zero _
      have heQ_le : (encProd encVPadWinParam (encProd encNat encNat) (P z, pos, B)).length ≤
          16 * (z.length + 1) + (4 * K_sz + 8) * S ^ 2 := by
        have hlen : (encProd encVPadWinParam (encProd encNat encNat) (P z, pos, B)).length =
            4 * (P z).framedBits.length + 2 * (encNat (P z).totalLen).length +
              2 * (encNat pos).length + (encNat B).length + 4 := by
          enc_len [encVPadWinParam_apply, encVPadWinParamFields]
        have hfy1 : (P z).framedBits.length = 2 * z.length + 1 := by simp only [P, length_delimit]
        have := Nat.mul_le_mul_left K_sz hsq1
        have : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
      dsimp only [vpadWinTime]
      have : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have : S ^ 2 ≤ (B + 1) * S ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos B)
      have : B + 1 ≤ (B + 1) * S ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    hι_len := fun z => (hι_len z).trans (Nat.mul_le_mul_right _
      ((le_max_left C_ι C_T).trans ((le_max_left _ C_S).trans (le_max_left _ _))))
    hM := fun z => by
      have h := hM_comp (ι z)
      simp only [encBits_apply, encBool_apply, hind_eq z] at h
      exact h
    hT_a := fun z => (hPow t p ht z).trans (Nat.mul_le_mul_right _
      ((le_max_right C_ι C_T).trans ((le_max_left _ C_S).trans (le_max_left _ _))))
    hS_a := fun z => (hPow s r_sp hs z).trans (Nat.mul_le_mul_right _
      ((le_max_right _ C_S).trans (le_max_left _ _)))
  }⟩

/-- **Conditional Williams-style `coNTIME ⊆ Σ₂TIME` contraction from `NTIME(n) ⊆ TISP(t, s)`:**
composing `windowedSlowdown_of_NTIME_subset_TISP` with
`coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_windowedSlowdown`, if `NTIME(n) ⊆ TISP(t, s)` with
`t m ^ q ≤ C * (m + 1) ^ p`, `s m ^ q ≤ C * (m + 1) ^ r_sp`, `q < p`, `r_sp * rN < q * rD`,
and `rN * (p + r_sp - q) < rD * q`, then every `L ∈ NTIME(M^{rN / rD})` satisfies
`Lᶜ ∈ Σ₂TIME(M^{aN / aD})` for every `aN / aD > 1`. -/
theorem coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_NTIME_subset_TISP
    {t s : ℕ → ℕ} {p r_sp q C rN rD aN aD : ℕ}
    (hq : 0 < q) (hp : q < p)
    (hrD : 0 < rD) (hrN : rD ≤ rN)
    (haD : 0 < aD) (haN : aD < aN)
    (hNTISP : NTIME encBits id ⊆ TISP encBits t s)
    (ht : ∀ m, t m ^ q ≤ C * (m + 1) ^ p)
    (hs : ∀ m, s m ^ q ≤ C * (m + 1) ^ r_sp)
    (hr_space : r_sp * rN < q * rD)
    (hr_lt : rN * (p + r_sp - q) < rD * q) :
    ∀ {L : Set (List Bool)},
      L ∈ NTIME encBits (fun m => Nat.nthRoot rD ((m + 1) ^ rN) + 1) →
      Lᶜ ∈ SigmaTwoTIME encBits (fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1) :=
  coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_windowedSlowdown hq hp hrD hrN haD haN
    (windowedSlowdown_of_NTIME_subset_TISP hNTISP ht hs) hr_space hr_lt

end Cslib.Complexity
