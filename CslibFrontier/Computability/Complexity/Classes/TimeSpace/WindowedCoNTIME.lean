/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Constructible.Pow2Clock
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.SigmaTwoBlock
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Windowed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedBound
public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Separation
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedInit
import CslibFrontier.Foundations.Data.Nat.BinarySize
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
via virtual zero-padding, and extensible to SAT-based streaming-clause instantiations in follow-up
layers under #2896), any language `B` decided by a `WindowedVirtualInput` machine in time `M^{t}`
and small space `M^{s}` satisfies:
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
(`Cslib.Complexity.coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_windowedSlowdown`).

## Main definitions

* `Cslib.Complexity.WindowedVirtualInput`: a deterministic `MultiTapeTM` deciding a language on a
  virtually supplied input word with an `O(|z| + B · polylog)` radius-`B` input-window builder.
* `Cslib.Complexity.WindowedSlowdown`: slowdown hypothesis mapping `NTIME(M^{E/D})` complements
  into `WindowedVirtualInput` machines.

## Main results

* `Cslib.Complexity.coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_windowedSlowdown`: conditional
  finite-step `coNTIME(M^r) ⊆ Σ₂TIME(M^a)` contraction for `r < 1 / (c - 1)` and `a > 1` under
  `WindowedSlowdown`.
* `Cslib.Complexity.windowedSlowdown_of_NTIME_subset_TISP`: virtual zero-padding instantiation from
  `NTIME encBits id ⊆ TISP encBits t s`.

## References

* [R. Williams, *Inductive Time-Space Lower Bounds for SAT and Related Problems*][Williams2006]
* [R. Williams, *Time-Space Tradeoffs for Counting NP Solutions Modulo Integers*][Williams2008]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open _root_.Turing.MultiTapeTM.Universal.Windowed

/-! ### Part 1: Elementary arithmetic, power-of-two clocks, and linear existential merging -/

/-- For every degree `d`, `(n.size + 1) ^ d = O(n + 1)`. -/
private lemma size_pow_le_linear_wc (d : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, (n.size + 1) ^ d ≤ C * (n + 1) := by
  obtain ⟨C, hC⟩ := Nat.size_pow_le_const_mul d
  exact ⟨C + 1, Nat.succ_pos _, fun n => (hC n).trans (Nat.mul_le_mul_right _ (Nat.le_succ C))⟩

/-- Affine unary clock `K * (pow2CeilClock E D |z| + 1) + K`, computable in time and space
`O(|z| + pow2CeilClock E D |z|)`. -/
theorem affinePow2Clock_unary_inO (K E D : ℕ) :
    ComputableInO (fun z : List Bool => K * (pow2CeilClock E D z.length + 1) + K) encBits encUnary
      (fun z => z.length + pow2CeilClock E D z.length)
      (fun z => z.length + pow2CeilClock E D z.length) := by
  have h := (unaryAffineLen_inO K K).comp
    ((ComputableInO.of_eq (encIn := encUnary) (encMid := encBits) fun _ => rfl).comp
      (pow2CeilClock_unary_inO E D))
  refine (h.of_enc_eq (g := fun z : List Bool => K * (pow2CeilClock E D z.length + 1) + K)
    fun z => by simp only [Function.comp_apply, List.length_replicate]).mono 8
    (fun z => ?_) (fun z => ?_) <;>
    · simp only [Function.comp_apply, encUnary_apply, List.length_replicate]; omega

private lemma powRootFloor_linear_scale {aN aD : ℕ} (haD : 0 < aD) (C : ℕ) :
    ∃ K : ℕ, ∀ m : ℕ,
      powRootFloor aN aD (C * (m + 1) + C + 1) + 1 ≤ K * (powRootFloor aN aD (m + 1) + 1) + K := by
  let K := (2 * C + 2) ^ aN + 1
  refine ⟨K, fun m => ?_⟩
  have hpow : (powRootFloor aN aD (C * (m + 1) + C + 1)) ^ aD ≤
      (K * (powRootFloor aN aD (m + 1) + 1)) ^ aD := by
    have h1 : C * (m + 1) + C + 1 ≤ (2 * C + 2) * (m + 1) := by nlinarith
    have h2 : (2 * C + 2) ^ aN ≤ K ^ aD :=
      (by dsimp only [K]; omega : (2 * C + 2) ^ aN ≤ K).trans (Nat.le_self_pow haD.ne' _)
    calc (powRootFloor aN aD (C * (m + 1) + C + 1)) ^ aD
        ≤ (C * (m + 1) + C + 1) ^ aN := powRootFloor_pow_le haD
      _ ≤ ((2 * C + 2) * (m + 1)) ^ aN := Nat.pow_le_pow_left h1 aN
      _ = (2 * C + 2) ^ aN * (m + 1) ^ aN := mul_pow _ _ _
      _ ≤ K ^ aD * (powRootFloor aN aD (m + 1) + 1) ^ aD :=
          Nat.mul_le_mul h2 (lt_powRootFloor_succ_pow haD).le
      _ = (K * (powRootFloor aN aD (m + 1) + 1)) ^ aD := (mul_pow _ _ _).symm
  have hle := (Nat.pow_le_pow_iff_left haD.ne').mp hpow
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  omega

/-- **Merging a linear-length existential witness into `Σ₂TIME`.**
If `P ∈ Σ₂TIME(powRootFloor aN aD (n + 1) + 1)` with `aD ≤ aN` (`0 < aD`) and
`z ∈ B ↔ ∃ v, v.length = c_v * (z.length + 1) ∧ frame z ++ v ∈ P`, then
`B ∈ Σ₂TIME(powRootFloor aN aD (n + 1) + 1)`. -/
theorem exists_linear_mem_SigmaTwoTIME {B P : Set (List Bool)} {aN aD c_v : ℕ}
    (haD : 0 < aD) (haN : aD ≤ aN)
    (hP : P ∈ SigmaTwoTIME encBits (fun m => powRootFloor aN aD (m + 1) + 1))
    (hB : ∀ z : List Bool, z ∈ B ↔ ∃ v : List Bool, v.length = c_v * (z.length + 1) ∧
      delimit z ++ v ∈ P) :
    B ∈ SigmaTwoTIME encBits (fun m => powRootFloor aN aD (m + 1) + 1) := by
  obtain ⟨V_in, c_in, hV_in, hc_in⟩ := mem_SigmaTwoTIME_iff.mp hP
  let τ (m : ℕ) : ℕ := powRootFloor aN aD (m + 1) + 1
  have hτ_lin (m : ℕ) : m + 1 ≤ τ m := by
    have h1 : (m + 1) ^ aD ≤ (m + 1) ^ aN := Nat.pow_le_pow_right (Nat.succ_pos m) haN
    exact (Nat.pow_le_pow_iff_left haD.ne').mp (h1.trans (lt_powRootFloor_succ_pow haD).le)
  obtain ⟨K_sc, hK_sc⟩ := powRootFloor_linear_scale (aN := aN) haD (c_v + 4)
  have hτ_scale (z v : List Bool) (hv : v.length = c_v * (z.length + 1)) :
      τ (delimit z ++ v).length ≤ K_sc * τ z.length + K_sc := by
    have hlen : (delimit z ++ v).length + 1 ≤ (c_v + 4) * (z.length + 1) + (c_v + 4) + 1 := by
      rw [List.length_append, length_delimit, hv]; nlinarith
    have hmono : powRootFloor aN aD ((delimit z ++ v).length + 1) ≤
        powRootFloor aN aD ((c_v + 4) * (z.length + 1) + (c_v + 4) + 1) :=
      le_powRootFloor_of_pow_le haD ((powRootFloor_pow_le haD).trans (Nat.pow_le_pow_left hlen aN))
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
    have hv_u := ComputableInO.lengthUnary.comp_linear hv
    have hcv_u := (unaryAffineLen_inO c_v 0).comp_linear hz
    have hg1 : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
        decide ((undelimit x.2.1).length = c_v * (x.1.length + 1))) eOut encBool
        (fun x => (eOut x).length) (fun x => (eOut x).length) := by
      have h := linPair bitsEq_inO
        ((ComputableInO.of_eq (encIn := encUnary) (encMid := encBits) fun _ => rfl).comp_linear
          hv_u)
        ((ComputableInO.of_eq (encIn := encUnary) (encMid := encBits) fun _ => rfl).comp_linear
          hcv_u)
      exact h.of_enc_eq fun x => congrArg encBool (by
        simp only [Function.comp_apply, add_zero]
        rw [decide_eq_decide]
        constructor
        · intro heq; rw [heq]
        · intro heq; have := congrArg List.length heq
          simpa only [List.length_replicate] using this)
    have hw₁_u := ComputableInO.lengthUnary.comp_linear hw₁
    have h2w₁_u : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
        (dropDelimited x.2.1).length + (dropDelimited x.2.1).length) eOut encUnary
        (fun x => (eOut x).length) (fun x => (eOut x).length) :=
      (hw₁_u.append hw₁_u (encOut := encUnary) (g := fun x =>
        (dropDelimited x.2.1).length + (dropDelimited x.2.1).length) fun x => by
        simp only [encUnary_apply, List.replicate_add]; rfl).mono 4
        (fun _ => by dsimp only [eOut]; omega) (fun _ => by dsimp only [eOut]; omega)
    have hV_u := ComputableInO.lengthUnary.comp_linear hV
    have hg2 : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
        (x.2.1.drop ((dropDelimited x.2.1).length + (dropDelimited x.2.1).length)).isEmpty)
        eOut encBool (fun x => (eOut x).length) (fun x => (eOut x).length) :=
      (linPair bitsEq_inO (linPair ComputableInDegree.bitsDrop.inO_one hU h2w₁_u)
        (ComputableInO.const (encIn := eOut) (encMid := encBits) [])).of_enc_eq fun x =>
        congrArg encBool (by
          dsimp only [Function.comp_apply]
          rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq])
    have hg3 : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
        ((dropDelimited x.2.1).drop x.2.2.length).isEmpty) eOut encBool
        (fun x => (eOut x).length) (fun x => (eOut x).length) :=
      (linPair bitsEq_inO (linPair ComputableInDegree.bitsDrop.inO_one hw₁ hV_u)
        (ComputableInO.const (encIn := eOut) (encMid := encBits) [])).of_enc_eq fun x =>
        congrArg encBool (by
          dsimp only [Function.comp_apply]
          rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq])
    have hzv : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
        delimit x.1 ++ undelimit x.2.1) eOut encBits
        (fun x => (eOut x).length) (fun x => (eOut x).length) :=
      (hz.delimit'.bitsAppend' hv).mono 4 (fun _ => by dsimp only [eOut]; omega)
        (fun _ => by dsimp only [eOut]; omega)
    have hw₂ := linPair ComputableInDegree.bitsTake.inO_one hV hw₁_u
    have hvin : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
        V_in (delimit x.1 ++ undelimit x.2.1,
          (dropDelimited x.2.1, x.2.2.take (dropDelimited x.2.1).length)))
        eOut encBool (fun x => (eOut x).length) (fun x => (eOut x).length) :=
      linPair hV_in hzv ((hw₁.prod hw₂).mono (T' := fun x => (eOut x).length)
        (S' := fun x => (eOut x).length) 2 (fun _ => by dsimp only [eOut]; omega)
        (fun _ => by dsimp only [eOut]; omega))
    exact (((hg1.and' hg2).and' hg3).and' hvin).mono 8 (fun _ => by dsimp only [eOut]; omega)
      (fun _ => by dsimp only [eOut]; omega)
  let c_out : ℕ := 4 * c_v + 2 * (c_in * K_sc + c_in) + 8
  refine mem_SigmaTwoTIME_iff.mpr ⟨V_out, c_out, hV_out, fun z L hL => ?_⟩
  have hL_split (v : List Bool) (hv : v.length = c_v * (z.length + 1)) :
      2 * (2 * v.length + 1) ≤ L ∧
      2 * (c_in * τ (delimit z ++ v).length + c_in) ≤ L := by
    have h1 := hτ_lin z.length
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
      have : 4 * c_v ≤ c_out := by dsimp only [c_out]; omega
      have := Nat.mul_le_mul_right (τ z.length) this
      dsimp only [c_out] at this ⊢; omega
    have hc2 : 2 * (c_in * K_sc) * τ z.length + 2 * (c_in * K_sc + c_in) ≤
        c_out * τ z.length + c_out := by
      have : 2 * (c_in * K_sc) ≤ c_out := by dsimp only [c_out]; omega
      have := Nat.mul_le_mul_right (τ z.length) this
      dsimp only [c_out] at this ⊢; omega
    exact ⟨h3.trans (hc1.trans hL'), h4.trans (hc2.trans hL')⟩
  rw [hB z]
  constructor
  · rintro ⟨v, hv, hfv⟩
    obtain ⟨hL1, hL2⟩ := hL_split v hv
    let L_in := L - (2 * v.length + 1)
    have hLin_ge : c_in * τ (encBits (delimit z ++ v)).length + c_in ≤ L_in := by
      simp only [encBits_apply]; omega
    obtain ⟨w₁, hw₁_len, hw₁_ok⟩ := (hc_in (delimit z ++ v) L_in hLin_ge).mp hfv
    let U := delimit v ++ w₁
    have hU_len : U.length = L := by
      simp only [U, List.length_append, length_delimit, hw₁_len, L_in]; omega
    refine ⟨U, hU_len, fun V hV => ?_⟩
    have hU_v : undelimit U = v := undelimit_delimit_append _ _
    have hU_w₁ : dropDelimited U = w₁ := dropDelimited_delimit_append _ _
    have hg2 : (U.drop (w₁.length + w₁.length)).isEmpty = true := by
      rw [List.isEmpty_iff, List.drop_eq_nil_iff, hU_len, hw₁_len]; omega
    have hg3 : (w₁.drop V.length).isEmpty = true := by
      rw [List.isEmpty_iff, List.drop_eq_nil_iff, hw₁_len, hV]; omega
    have hv_take : (V.take w₁.length).length = L_in := by
      rw [List.length_take, hV, hw₁_len]; omega
    dsimp only [V_out]
    rw [hU_v, hU_w₁, decide_eq_true hv, hg2, hg3]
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
      simp only [encBits_apply]; omega
    refine ⟨v, hv_len, (hc_in (delimit z ++ v) w₁.length hw₁_ge).mpr ⟨w₁, rfl, fun w₂ hw₂ => ?_⟩⟩
    let V := w₂ ++ List.replicate (L - w₁.length) false
    have hV_len : V.length = L := by
      simp only [V, List.length_append, List.length_replicate, hw₂]; omega
    have hV_take : V.take w₁.length = w₂ := List.take_left' hw₂
    have hok := hV V hV_len
    simp only [V_out, Bool.and_eq_true] at hok
    have hok2 : V_in (delimit z ++ v, (w₁, V.take w₁.length)) = true := hok.2
    rwa [hV_take] at hok2

/-! ### Part 2: Generic `exists_coNTIME_of_chain` (linear existential chain + `coNTIME` check) -/

private def universalPos (v : List Bool) : ℕ := leadingTrues (v.drop (leadingTrues v + 1))

private def universalPick (i j L : ℕ) : List Bool :=
  List.replicate i true ++ false :: (List.replicate j true ++ false ::
    List.replicate (L - (i + j + 2)) false)

private theorem length_universalPick {i j L : ℕ} (h : i + j + 2 ≤ L) :
    (universalPick i j L).length = L := by
  enc_len [universalPick]

private theorem leadingTrues_universalPick (i j L : ℕ) : leadingTrues (universalPick i j L) = i :=
  leadingTrues_replicate_append _ _

private theorem drop_replicate_append (i : ℕ) (r : List Bool) :
    (List.replicate i true ++ false :: r).drop (i + 1) = r := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [List.replicate_succ] using ih

private theorem universalPos_universalPick (i j L : ℕ) :
    universalPos (universalPick i j L) = j := by
  rw [universalPos, leadingTrues_universalPick, universalPick, drop_replicate_append,
    leadingTrues_replicate_append]

private theorem add_two_mul_length_le_of_drop_frames {E : List Bool} {i : ℕ} {w : List Bool}
    {r : List (List Bool)} (h : (frames E).drop i = w :: r) : i + 2 * w.length ≤ E.length := by
  induction i generalizing E with
  | zero =>
    have hE : E ≠ [] := by rintro rfl; simp at h
    rw [List.drop_zero, frames_of_ne_nil hE, List.cons.injEq] at h
    have := h.1 ▸ length_undelimit_add_dropDelimited_le E
    omega
  | succ i ih =>
    have hE : E ≠ [] := by rintro rfl; simp at h
    rw [frames_of_ne_nil hE, List.drop_succ_cons] at h
    have := ih h
    have := length_dropDelimited_lt hE
    omega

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
          (universalPos v)).take 1) =
        (((delimit (R.tail.headD []) ++ [true]).drop (universalPos v)).take 1)))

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
  have hclk : ComputableInO (fun p : List Bool × List Bool => repeatPow2 k_clk (true :: p.2))
      eIn encBits (fun p => (eIn p).length) (fun p => (eIn p).length) :=
    (repeatPow2_inO k_clk).comp_linear
      (linAppend (ComputableInO.const (encIn := eIn) (encMid := encBits) [true]) hv)
  have hi := leadingTrues_inO.comp_linear hv
  have hi1 := ComputableInO.unarySucc'.comp_linear hi
  have hpos := leadingTrues_inO.comp_linear (linPair ComputableInDegree.bitsDrop.inO_one hv hi1)
  have hchain : ComputableInO (fun p : List Bool × List Bool =>
      w₀ :: frames (dropDelimited (undelimit (dropDelimited p.1))))
      eIn (encList encBits) (fun p => (eIn p).length) (fun p => (eIn p).length) :=
    linPair (ComputableInO.cons' (enc := encBits))
      (ComputableInO.const (encIn := eIn) (encMid := encBits) w₀)
      (computableInDegree_frames.inO_one.comp_linear hu.dropDelimited')
  have hR := linPair (ComputableInDegree.dropUnary encBits).inO_one hchain hi
  have hRt := (ComputableInO.tail' (enc := encBits)).comp_linear hR
  have hR_empty := (ComputableInDegree.listIsEmpty encBits).inO_one.comp_linear hR
  have hRt_empty := (ComputableInDegree.listIsEmpty encBits).inO_one.comp_linear hRt
  have hw := (ComputableInO.headD' (enc := encBits) []).comp_linear hR
  have hw' := (ComputableInO.headD' (enc := encBits) []).comp_linear hRt
  have hgoal : ComputableInO (fun p : List Bool × List Bool =>
      decide (((rG (repeatPow2 k_clk (true :: p.2),
        delimit (Pb (undelimit p.1)) ++
          (wcRest w₀ (undelimit (dropDelimited p.1)) p.2).headD [])).take 2) =
        [true])) eIn encBool (fun p => (eIn p).length) (fun p => (eIn p).length) :=
    linPair bitsEq_inO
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
  have hstep : ComputableInO (fun p : List Bool × List Bool =>
      decide ((((rF (repeatPow2 k_clk (true :: p.2),
        delimit (Pb (undelimit p.1)) ++
          (delimit ((wcRest w₀ (undelimit (dropDelimited p.1)) p.2).headD []) ++
          undelimit (undelimit (dropDelimited p.1))))).drop (universalPos p.2)).take 1) =
        (((delimit ((wcRest w₀ (undelimit (dropDelimited p.1)) p.2).tail.headD []) ++ [true]).drop
          (universalPos p.2)).take 1)))
      eIn encBool (fun p => (eIn p).length) (fun p => (eIn p).length) :=
    linPair bitsEq_inO hstepL hstepR
  exact (((hR_empty.or' (hRt_empty.and' hgoal)).or' ((hRt_empty.not').and' hstep)).mono 8
    (fun _ => by dsimp only [eIn]; omega) (fun _ => by dsimp only [eIn]; omega)).of_enc_eq
    fun _ => rfl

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
    have hdrop_nil : (f tgt.length).drop tgt.length = [] :=
      List.drop_eq_nil_iff.mpr (hpre tgt.length).length_le
    rw [hdrop_nil, List.take_nil] at h0
    have hne : (cand.drop tgt.length).take 1 ≠ [] := by
      rw [ne_eq, List.take_eq_nil_iff, List.drop_eq_nil_iff]
      push Not; exact ⟨Nat.one_ne_zero, hgt⟩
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
        push Not; exact ⟨Nat.one_ne_zero, hlt⟩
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
1. `z ∈ A ↔ ∃ v, v.length = c_v * (z.length + 1) ∧ frame z ++ v ∈ P_good`, and
2. `P_goodᶜ ∈ NTIME encBits (fun m => powRootFloor bN bD (m + 1) + 1)`. -/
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
        D_t * (powRootFloor bN bD (z.length + 1) + 1) + D_t) ∧
      Tg (P z, (fun s => next (P z, (s, bw)))^[m] s₀) ≤
        D_t * (powRootFloor bN bD (z.length + 1) + 1) + D_t ∧
      (encProd encBits (encList eS) (bw, (List.range m).map
        fun i => (fun s => next (P z, (s, bw)))^[i + 1] s₀)).length ≤
        D_u * (z.length + 1)) :
    ∃ (c_v : ℕ) (P_good : Set (List Bool)),
      (∀ z : List Bool, z ∈ A ↔ ∃ v : List Bool, v.length = c_v * (z.length + 1) ∧
        delimit z ++ v ∈ P_good) ∧
      P_goodᶜ ∈ NTIME encBits (fun m => powRootFloor bN bD (m + 1) + 1) := by
  obtain ⟨D_u, D_t, hcomp⟩ := hcomplete
  obtain ⟨cF, ⟨_, _, _, MF, hMF⟩, -⟩ := hnext
  obtain ⟨cG, ⟨_, _, _, MG, hMG⟩, -⟩ := hgoal
  let rF : List Bool × List Bool → List Bool := fun p =>
    (MultiTapePTM.ofDeterministic MF).runClosedCoins p.1 p.2
  let rG : List Bool × List Bool → List Bool := fun p =>
    (MultiTapePTM.ofDeterministic MG).runClosedCoins p.1 p.2
  have hrF : ComputableInO rF (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length) (fun p => (encProd encBits encBits p).length) :=
    (MultiTapePTM.computableInDegree_runClosedCoins (MultiTapePTM.ofDeterministic MF)).inO_one
  have hrG : ComputableInO rG (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length) (fun p => (encProd encBits encBits p).length) :=
    (MultiTapePTM.computableInDegree_runClosedCoins (MultiTapePTM.ofDeterministic MG)).inO_one
  have hpreF (clk : List Bool) (x : π × (σ × List Bool)) :
      rF (clk, encProd eP (encProd eS encBits) x) <+: encProd eS encBool (next x, true) := by
    simpa only [rF, MultiTapePTM.runClosedCoins_ofDeterministic] using
      (hMF x).output_runFrom_prefix _
  have heqF (clk : List Bool) (x : π × (σ × List Bool)) (hclk : cF * (Tn x + 1) ≤ clk.length) :
      rF (clk, encProd eP (encProd eS encBits) x) = encProd eS encBool (next x, true) := by
    simpa only [rF, MultiTapePTM.runClosedCoins_ofDeterministic] using
      ((hMF x).runFrom_of_le hclk).2
  have hpreG (clk : List Bool) (x : π × σ) :
      rG (clk, encProd eP eS x) <+: encBool (goal x) := by
    simpa only [rG, MultiTapePTM.runClosedCoins_ofDeterministic] using
      (hMG x).output_runFrom_prefix _
  have heqG (clk : List Bool) (x : π × σ) (hclk : cG * (Tg x + 1) ≤ clk.length) :
      rG (clk, encProd eP eS x) = encBool (goal x) := by
    simpa only [rG, MultiTapePTM.runClosedCoins_ofDeterministic] using
      ((hMG x).runFrom_of_le hclk).2
  let c_v : ℕ := 2 * D_u + 8
  let k_clk : ℕ := (cF + cG + 1) * (2 * D_t + 4) + 8
  have hk_clk : (cF + cG + 1) * (2 * D_t + 4) + 8 ≤ 2 ^ k_clk :=
    (Nat.lt_two_pow_self (n := k_clk)).le
  let ℓ (w : List Bool) : ℕ := 4 * (pow2CeilClock bN bD w.length + 1) + 4
  let P_good : Set (List Bool) :=
    {w | ∀ v : List Bool, v.length = ℓ w →
      wcChainCheck rF rG k_clk (eP (P (undelimit w))) (eS s₀)
        (undelimit (dropDelimited w)) v = true}
  have hℓ_ge_len (w : List Bool) : 4 * (w.length + 1) + 4 ≤ ℓ w := by
    have h1 : (w.length + 1) ^ bD ≤ (pow2CeilClock bN bD w.length) ^ bD :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) hbN).trans (pow_le_pow2CeilClock_pow hbD w.length)
    have h2 : w.length + 1 ≤ pow2CeilClock bN bD w.length :=
      (Nat.pow_le_pow_iff_left hbD.ne').mp h1
    dsimp only [ℓ]; omega
  have hℓ_ge_root (w : List Bool) (n : ℕ) (hn : n ≤ w.length) :
      powRootFloor bN bD (n + 1) + 1 ≤ ℓ w := by
    have h1 : (powRootFloor bN bD (n + 1)) ^ bD ≤ (pow2CeilClock bN bD w.length) ^ bD :=
      (powRootFloor_pow_le hbD).trans
        ((Nat.pow_le_pow_left (by omega : n + 1 ≤ w.length + 1) bN).trans
          (pow_le_pow2CeilClock_pow hbD w.length))
    have h2 : powRootFloor bN bD (n + 1) ≤ pow2CeilClock bN bD w.length :=
      (Nat.pow_le_pow_iff_left hbD.ne').mp h1
    dsimp only [ℓ]; omega
  have hℓ_le_root (w : List Bool) :
      ℓ w ≤ (4 * 2 ^ (bN + 2 * bD) + 12) * (powRootFloor bN bD (w.length + 1) + 1) := by
    have hpow : (pow2CeilClock bN bD w.length) ^ bD ≤
        2 ^ (bN + 2 * bD) * (powRootFloor bN bD (w.length + 1) + 1) ^ bD :=
      (pow2CeilClock_pow_le bN bD w.length).trans
        (Nat.mul_le_mul_left _ (lt_powRootFloor_succ_pow hbD).le)
    have hle := le_of_pow_le_mul_pow hbD hpow
    have h1 : 1 ≤ powRootFloor bN bD (w.length + 1) + 1 := Nat.succ_pos _
    dsimp only [ℓ]; nlinarith
  refine ⟨c_v, P_good, fun z => ?_, ?_⟩
  · constructor
    · -- Completeness
      intro hz
      obtain ⟨bw, m, hgoal_ok, hTn, hTg, hu_len⟩ := hcomp z hz
      let step (s : σ) : σ := next (P z, (s, bw))
      let u := encProd encBits (encList eS) (bw, (List.range m).map fun i => step^[i + 1] s₀)
      have h2u : 2 * u.length + 1 ≤ c_v * (z.length + 1) := by
        dsimp only [u, c_v] at hu_len ⊢; nlinarith
      let v_wit := delimit u ++ List.replicate (c_v * (z.length + 1) - (2 * u.length + 1)) false
      have hv_len : v_wit.length = c_v * (z.length + 1) := by
        simp only [v_wit, List.length_append, length_delimit, List.length_replicate]; omega
      refine ⟨v_wit, hv_len, fun v hv => ?_⟩
      set w := delimit z ++ v_wit
      have hunf_w : undelimit w = z := undelimit_delimit_append _ _
      have hdf_w : dropDelimited w = v_wit := dropDelimited_delimit_append _ _
      have hunf_df : undelimit (dropDelimited w) = u := by
        rw [hdf_w]; exact undelimit_delimit_append _ _
      have hz_le_w : z.length ≤ w.length := by
        simp only [w, List.length_append, length_delimit]; omega
      have hclk_ge (X : ℕ) (hX : X ≤ D_t * (powRootFloor bN bD (z.length + 1) + 1) + D_t) :
          (cF + cG + 1) * (X + 1) ≤ (repeatPow2 k_clk (true :: v)).length := by
        rw [length_repeatPow2, List.length_cons, hv]
        have hrt := hℓ_ge_root w z.length hz_le_w
        have hpos : 1 ≤ ℓ w := by omega
        have hX1 : X + 1 ≤ (2 * D_t + 4) * (ℓ w + 1) := by
          have : D_t * (powRootFloor bN bD (z.length + 1) + 1) ≤ D_t * ℓ w :=
            Nat.mul_le_mul_left D_t hrt
          have : D_t ≤ D_t * ℓ w := Nat.le_mul_of_pos_right D_t hpos
          nlinarith
        calc (cF + cG + 1) * (X + 1)
            ≤ (cF + cG + 1) * ((2 * D_t + 4) * (ℓ w + 1)) := Nat.mul_le_mul_left _ hX1
          _ = ((cF + cG + 1) * (2 * D_t + 4)) * (ℓ w + 1) := by ring
          _ ≤ 2 ^ k_clk * (ℓ w + 1) := Nat.mul_le_mul_right _ (by omega)
      have hu_bw : undelimit u = bw := by
        simp only [u, encProd_apply, encBits_apply, undelimit_delimit_append]
      have hu_df : dropDelimited u = encList eS ((List.range m).map fun i => step^[i + 1] s₀) := by
        simp only [u, encProd_apply, encBits_apply, dropDelimited_delimit_append]
      have hchain : eS s₀ :: frames (dropDelimited u) =
          (List.range (m + 1)).map (fun i => eS (step^[i] s₀)) := by
        rw [hu_df, frames_encList, List.map_map, List.range_succ_eq_map, List.map_cons]
        simp only [List.map_map, Function.comp_def, Function.iterate_zero_apply]
      rw [hunf_w, hunf_df]
      set i := leadingTrues v
      by_cases him : i < m
      · have hR : wcRest (eS s₀) u v =
            eS (step^[i] s₀) :: eS (step^[i + 1] s₀) ::
              ((List.range (m + 1)).map (fun k => eS (step^[k] s₀))).drop (i + 2) := by
          have hi : leadingTrues v = i := rfl
          rw [wcRest, hi, hchain, List.drop_eq_getElem_cons (by simp; omega),
            List.drop_eq_getElem_cons (by simp; omega)]
          simp
        have hstep_eq : rF (repeatPow2 k_clk (true :: v),
            delimit (eP (P z)) ++ (delimit (eS (step^[i] s₀)) ++ bw)) =
            delimit (eS (step^[i + 1] s₀)) ++ [true] := by
          have hpair : delimit (eP (P z)) ++ (delimit (eS (step^[i] s₀)) ++ bw) =
              encProd eP (encProd eS encBits) (P z, (step^[i] s₀, bw)) := by
            simp only [encProd_apply, encBits_apply]
          rw [hpair, heqF _ _ (by
            have := hclk_ge _ (hTn i him)
            have hle : cF * (Tn (P z, (step^[i] s₀, bw)) + 1) ≤
                (cF + cG + 1) * (Tn (P z, (step^[i] s₀, bw)) + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            exact hle.trans this)]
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
            have hpair : delimit (eP (P z)) ++ eS (step^[m] s₀) =
                encProd eP eS (P z, step^[m] s₀) := rfl
            rw [hpair, heqG _ _ (by
              have := hclk_ge _ hTg
              have hle : cG * (Tg (P z, step^[m] s₀) + 1) ≤
                  (cF + cG + 1) * (Tg (P z, step^[m] s₀) + 1) :=
                Nat.mul_le_mul_right _ (by omega)
              exact hle.trans this), hgoal_ok]
            rfl
          simp only [wcChainCheck, hR, List.isEmpty_cons, List.tail_cons, List.isEmpty_nil,
            Bool.false_or, Bool.true_and, List.headD_cons, hgoal_eq, List.take_succ_cons,
            List.take_nil, decide_true, Bool.true_or]
        · have hnil : wcRest (eS s₀) u v = [] := by
            rw [wcRest, hchain, List.drop_eq_nil_iff, List.length_map, List.length_range]; omega
          simp only [wcChainCheck, hnil, List.isEmpty_nil, Bool.true_or]
    · -- Soundness
      rintro ⟨v_wit, _, hgood⟩
      set w := delimit z ++ v_wit
      have hunf_w : undelimit w = z := undelimit_delimit_append _ _
      let u := undelimit (dropDelimited w)
      let bw := undelimit u
      let E := dropDelimited u
      let step (s : σ) : σ := next (P z, (s, bw))
      have hu_le_w : u.length ≤ w.length := by
        have := length_undelimit_add_dropDelimited_le (dropDelimited w)
        have := length_dropDelimited_le w
        dsimp only [u]; omega
      have hE_le_w : E.length ≤ w.length := (length_dropDelimited_le u).trans hu_le_w
      have hstep_ind : ∀ i ≤ (frames E).length,
          wcRest (eS s₀) u (universalPick i 0 (ℓ w)) = eS (step^[i] s₀) :: (frames E).drop i := by
        intro i hi
        induction i with
        | zero => simp [wcRest, leadingTrues_universalPick, E]
        | succ i ih =>
          have ihi := ih (by omega)
          obtain ⟨w', r, hwr⟩ : ∃ w' r, (frames E).drop i = w' :: r :=
            ⟨_, _, List.drop_eq_getElem_cons (by omega)⟩
          rw [hwr] at ihi
          have hiw'_len : i + 2 * w'.length ≤ E.length :=
            add_two_mul_length_le_of_drop_frames hwr
          have hpick_all : ∀ j ≤ (delimit w' ++ [true]).length,
              i + j + 2 ≤ ℓ w := by
            intro j hj
            have h1 : (delimit w' ++ [true]).length = 2 * w'.length + 2 := by
              simp only [List.length_append, length_delimit, List.length_singleton]
            have h2 := hℓ_ge_len w
            have h3 := hiw'_len
            have h4 := hE_le_w
            omega
          have hpref_eq : ∀ j ≤ (delimit w' ++ [true]).length,
              ((rF (repeatPow2 k_clk (true :: universalPick i j (ℓ w)),
                encProd eP (encProd eS encBits) (P z, (step^[i] s₀, bw)))).drop j).take 1 =
              ((delimit w' ++ [true]).drop j).take 1 := by
            intro j hj
            have hL_pick := length_universalPick (hpick_all j hj)
            have hok := hgood (universalPick i j (ℓ w)) hL_pick
            rw [hunf_w] at hok
            have hR_ij : wcRest (eS s₀) u (universalPick i j (ℓ w)) =
                eS (step^[i] s₀) :: w' :: r := by
              simpa only [wcRest, leadingTrues_universalPick] using ihi
            change wcChainCheck rF rG k_clk (eP (P z)) (eS s₀) u
              (universalPick i j (ℓ w)) = true at hok
            simp only [wcChainCheck, hR_ij, List.isEmpty_cons, List.tail_cons,
              Bool.false_or, Bool.false_and, Bool.not_false, Bool.true_and, List.headD_cons,
              universalPos_universalPick, decide_eq_true_eq] at hok
            simpa only [encProd_apply, encBits_apply, bw] using hok
          have htarget : encProd eS encBool (next (P z, (step^[i] s₀, bw)), true) =
              delimit (eS (step^[i + 1] s₀)) ++ [true] := by
            simp only [encProd_apply, encBool_apply, Function.iterate_succ_apply', step]
          have hpref : delimit w' ++ [true] <+: delimit (eS (step^[i + 1] s₀)) ++ [true] :=
            prefix_of_forall_take_drop_prefix_wc
              (f := fun j => rF (repeatPow2 k_clk (true :: universalPick i j (ℓ w)),
                encProd eP (encProd eS encBits) (P z, (step^[i] s₀, bw))))
              (fun j => htarget ▸ hpreF _ (P z, (step^[i] s₀, bw))) hpref_eq
          have hw'_eq : w' = eS (step^[i + 1] s₀) := eq_of_delimit_prefix hpref
          rw [wcRest, leadingTrues_universalPick, ← List.tail_drop]
          have h1 : wcRest (eS s₀) u (universalPick i 0 (ℓ w)) =
              (eS s₀ :: frames E).drop i := by simp [wcRest, leadingTrues_universalPick, E]
          rw [← h1, ihi, List.tail_cons, hw'_eq, ← List.tail_drop, hwr, List.tail_cons]
      set m := (frames E).length
      have hm_le : m + 2 ≤ ℓ w := by
        have h1 : m ≤ E.length := length_frames_le E
        have h2 := hℓ_ge_len w
        omega
      have hRm : wcRest (eS s₀) u (universalPick m 0 (ℓ w)) = [eS (step^[m] s₀)] := by
        rw [hstep_ind m le_rfl, List.drop_length]
      have hok := hgood (universalPick m 0 (ℓ w)) (length_universalPick (by omega))
      rw [hunf_w] at hok
      change wcChainCheck rF rG k_clk (eP (P z)) (eS s₀) u
        (universalPick m 0 (ℓ w)) = true at hok
      simp only [wcChainCheck, hRm, List.isEmpty_cons, List.tail_cons, List.isEmpty_nil,
        Bool.false_or, Bool.true_and, List.headD_cons, Bool.not_true, Bool.false_and,
        Bool.or_false, decide_eq_true_eq] at hok
      have hpre := hpreG (repeatPow2 k_clk (true :: universalPick m 0 (ℓ w))) (P z, step^[m] s₀)
      simp only [encProd_apply] at hpre
      have hgoal_true : goal (P z, step^[m] s₀) = true := by
        generalize houtG : rG (repeatPow2 k_clk (true :: universalPick m 0 (ℓ w)),
          delimit (eP (P z)) ++ eS (step^[m] s₀)) = outG at hok hpre
        cases hg : goal (P z, step^[m] s₀)
        · rw [hg] at hpre
          simp only [encBool_apply] at hpre
          obtain ⟨t, ht⟩ := hpre
          cases outG with
          | nil => simp at hok
          | cons b bs =>
            rw [List.cons_append] at ht
            have hb : b = false := (List.cons.inj ht).1
            subst hb; simp at hok
        · rfl
      exact hsound z bw m hgoal_true
  · -- `P_goodᶜ ∈ NTIME encBits (fun m => powRootFloor bN bD (m + 1) + 1)`
    have hV_not := (wcChainCheck_inO k_clk (eS s₀) (fun z => eP (P z))
      (hP.of_enc_eq fun _ => rfl) hrF hrG).not'
    have hℓ_inO := affinePow2Clock_unary_inO 4 bN bD
    have hNT := setOf_exists_mem_NTIME
      (t := fun m => powRootFloor bN bD (m + 1) + 1)
      (C := 20 * (4 * 2 ^ (bN + 2 * bD) + 12) + 20)
      hℓ_inO hV_not fun w v hv => by
        have h1 := hℓ_le_root w
        have h2 : w.length ≤ ℓ w := by have := hℓ_ge_len w; omega
        have h3 : pow2CeilClock bN bD w.length ≤ ℓ w := by dsimp only [ℓ]; omega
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
    A ∈ NTIME encBits (fun m => powRootFloor E D (m + 1) + 1) →
    Nonempty (WindowedVirtualInput Aᶜ (E * cN) (E * sN) (D * cD))

/-- Soundness + completeness core shared between the base case (`mem_SigmaTwoTIME_of_chain`) and
the contraction step (`exists_coNTIME_of_chain`) for a `WindowedVirtualInput` split into
`m(z) = powRootFloor mN mD (|z| + 1) + 1` blocks of `B(z) = T_a z / m(z) + 1` steps. -/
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
          D_t * (powRootFloor bN bD (z.length + 1) + 1) + D_t) ∧
      (encProd W.eP eCfgOut
        (W.P z, (fun s => next (W.P z, (s, bw)))^[m] (init d, []))).length ≤
          D_t * (powRootFloor bN bD (z.length + 1) + 1) + D_t ∧
      (encProd encBits (encList eCfgOut) (bw, (List.range m).map
        fun i => (fun s => next (W.P z, (s, bw)))^[i + 1] (init d, []))).length ≤
          D_u * (z.length + 1) := by
  set d := desc W.eS eBit W.M
  set Dd := descLen d
  let next := winBlockStep d W.buildWin
  let goal : W.π × (SCfg × List ℕ) → Bool := fun x => let (_, (_, out)) := x; decide ([1] = out)
  have hsound : ∀ z bw m, goal (W.P z, (fun s => next (W.P z, (s, bw)))^[m] (init d, [])) = true →
      z ∈ A := by
    intro z bw m hacc
    have hhon_out := winBlockStep_iterate_output d W.buildWin (W.P z) (W.ι z)
      (fun pos hpos B =>
        let ⟨hL, hinA⟩ := W.hbuildWin_spec z pos hpos B
        ⟨hL, (W.hbuildWin_cells (W.P z) pos B).2.2, hinA⟩) bw m
    have hout : ((stepOut d ((W.ι z).map eBit))^[ofBits bw * m] (init d, [])).2 = [1] :=
      hhon_out.symm.trans (of_decide_eq_true hacc).symm
    have hsim := congrArg Prod.fst (simulate_desc W.eS eBit W.M (W.ι z) (ofBits bw * m))
    have hpre := (W.hM z).output_runFrom_prefix (ofBits bw * m)
    change ((stepOut d ((W.ι z).map eBit))^[ofBits bw * m] (init d, [])).2 =
      (W.M.runFrom (W.M.initCfg (W.ι z)) (ofBits bw * m)).output.map eBit at hsim
    rw [hout] at hsim
    have hmap : [1] <+: [indicator A z].map eBit := by rw [hsim]; exact hpre.map eBit
    obtain ⟨_, hr⟩ := hmap
    simp only [List.map_cons, List.map_nil, List.cons_append] at hr
    have h1 : eBit (indicator A z) = 1 := (List.cons.inj hr).1.symm
    have hind : indicator A z = true := eBit.injective h1
    by_contra hnot
    simp [indicator, hnot] at hind
  refine ⟨hsound, ?_⟩
  -- Quantitative bounds for `m(z) = powRootFloor mN mD (|z| + 1) + 1`, `B(z) = T_a z / m(z) + 1`.
  let K_cfg := 40 * Dd ^ 2 + 200 * Dd + 100
  let K_sz := 2 * (W.c0 + 1) + W.eLen + 4
  have hι_sz (z : List Bool) : (W.ι z).length.size + 2 ≤ K_sz * (z.length.size + 1) := by
    have h1 : (W.ι z).length ≤ (W.c0 + 1) * (z.length + 1) ^ W.eLen + (W.c0 + 1) :=
      (W.hι_len z).trans (by nlinarith [Nat.one_le_pow W.eLen (z.length + 1) (Nat.succ_pos _)])
    have h2 := (Nat.add_le_add_right (Nat.size_le_size h1) 1).trans
      (size_mul_pow_add_le (W.c0 + 1) W.eLen z.length)
    have h3 : (2 * (W.c0 + 1) + W.eLen + 2) * (z.length.size + 1) + 1 ≤
        K_sz * (z.length.size + 1) := by
      have hmul : (2 * (W.c0 + 1) + W.eLen + 3) * (z.length.size + 1) ≤
          K_sz * (z.length.size + 1) :=
        Nat.mul_le_mul_right _ (by dsimp only [K_sz]; omega)
      nlinarith
    omega
  -- Bound `(m(z) + 1) * (S_a z + |z|.size + 1) ≤ C_mS * (|z| + 1)` using
  -- `mN * D + F * mD < mD * D`.
  obtain ⟨C_sz1, _, hC_sz1⟩ := size_pow_le_linear_wc (mD * D)
  let C_mS : ℕ :=
    ((2 ^ mD * 2) ^ D * ((W.c0 + 1) ^ mD + K_sz ^ (mD * D) * C_sz1) * 2 ^ (mD * D) + 2)
  have hmS_bound (z : List Bool) :
      let m := powRootFloor mN mD (z.length + 1) + 1
      m * (W.sA z + (W.ι z).length.size + 2) ≤ (C_mS + 1) * (z.length + 1) := by
    intro m
    set n := z.length
    have hmD_pos : 0 < mD * D := Nat.mul_pos hmD hD
    refine le_of_pow_le_mul_pow hmD_pos ?_
    have hm_pow : m ^ (mD * D) ≤ (2 ^ mD * 2) ^ D * (n + 1) ^ (mN * D) := by
      rw [pow_mul]
      calc (m ^ mD) ^ D ≤ (2 ^ mD * 2 * (n + 1) ^ mN) ^ D :=
            Nat.pow_le_pow_left (powRootFloor_succ_pow_le hmD) D
        _ = (2 ^ mD * 2) ^ D * (n + 1) ^ (mN * D) := by rw [mul_pow, ← pow_mul]
    have hS_pow : (W.sA z) ^ (mD * D) ≤ (W.c0 + 1) ^ mD * (n + 1) ^ (F * mD) := by
      rw [Nat.mul_comm mD D, pow_mul]
      calc ((W.sA z) ^ D) ^ mD ≤ ((W.c0 + 1) * (n + 1) ^ F) ^ mD :=
            Nat.pow_le_pow_left ((W.hS_a z).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) mD
        _ = (W.c0 + 1) ^ mD * (n + 1) ^ (F * mD) := by rw [mul_pow, ← pow_mul]
    have hsz_pow : ((W.ι z).length.size + 2) ^ (mD * D) ≤
        K_sz ^ (mD * D) * C_sz1 * (n + 1) ^ (F * mD + 1) := by
      calc ((W.ι z).length.size + 2) ^ (mD * D)
          ≤ (K_sz * (n.size + 1)) ^ (mD * D) := Nat.pow_le_pow_left (hι_sz z) _
        _ = K_sz ^ (mD * D) * (n.size + 1) ^ (mD * D) := mul_pow _ _ _
        _ ≤ K_sz ^ (mD * D) * (C_sz1 * (n + 1)) := Nat.mul_le_mul_left _ (hC_sz1 n)
        _ = K_sz ^ (mD * D) * C_sz1 * (n + 1) ^ 1 := by
            rw [pow_one]
            ring
        _ ≤ K_sz ^ (mD * D) * C_sz1 * (n + 1) ^ (F * mD + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
    have hsum_pow : (W.sA z + ((W.ι z).length.size + 2)) ^ (mD * D) ≤
        2 ^ (mD * D) * ((W.c0 + 1) ^ mD + K_sz ^ (mD * D) * C_sz1) * (n + 1) ^ (F * mD + 1) := by
      have hS' : (W.sA z) ^ (mD * D) ≤ (W.c0 + 1) ^ mD * (n + 1) ^ (F * mD + 1) :=
        hS_pow.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ _)))
      calc _ ≤ 2 ^ (mD * D) * ((W.sA z) ^ (mD * D) + ((W.ι z).length.size + 2) ^ (mD * D)) :=
            add_pow_le_two_pow_mul _ _ _
        _ ≤ 2 ^ (mD * D) * ((W.c0 + 1) ^ mD * (n + 1) ^ (F * mD + 1) +
              K_sz ^ (mD * D) * C_sz1 * (n + 1) ^ (F * mD + 1)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add hS' hsz_pow)
        _ = _ := by ring
    have hexp : mN * D + (F * mD + 1) ≤ mD * D := by omega
    rw [mul_pow, show W.sA z + (W.ι z).length.size + 2 = W.sA z + ((W.ι z).length.size + 2) by
      omega]
    calc m ^ (mD * D) * (W.sA z + ((W.ι z).length.size + 2)) ^ (mD * D)
        ≤ ((2 ^ mD * 2) ^ D * (n + 1) ^ (mN * D)) *
            (2 ^ (mD * D) * ((W.c0 + 1) ^ mD + K_sz ^ (mD * D) * C_sz1) *
              (n + 1) ^ (F * mD + 1)) := Nat.mul_le_mul hm_pow hsum_pow
      _ = ((2 ^ mD * 2) ^ D * ((W.c0 + 1) ^ mD + K_sz ^ (mD * D) * C_sz1) * 2 ^ (mD * D)) *
            (n + 1) ^ (mN * D + (F * mD + 1)) := by
            rw [pow_add]
            ring
      _ ≤ C_mS * (n + 1) ^ (mD * D) :=
            Nat.mul_le_mul (by dsimp only [C_mS]; omega)
              (Nat.pow_le_pow_right (Nat.succ_pos n) hexp)
  -- Bound `(B(z) + 1) ^ (mD * D) ≤ C_Bpow * (|z| + 1) ^ (E * mD - mN * D)`.
  have hB_pow_exists : ∃ C_Bpow : ℕ, 1 ≤ C_Bpow ∧ ∀ z : List Bool,
      let m := powRootFloor mN mD (z.length + 1) + 1
      let B := W.tA z / m + 1
      (B + 1) ^ (mD * D) ≤ C_Bpow * (z.length + 1) ^ (E * mD - mN * D) := by
    let C_Bpow := 2 ^ (mD * D) * ((W.c0 + 1) ^ mD + 2 ^ (mD * D) * (2 ^ mD * 2) ^ D) +
      2 ^ (mD * D) * ((W.c0 + 1) ^ mD + 2 ^ (mD * D)) + 2
    refine ⟨C_Bpow, by dsimp only [C_Bpow]; omega, fun z => ?_⟩
    intro m B
    set n := z.length
    have hBm : (B + 1) * m ≤ W.tA z + 2 * m := by
      have h1 : W.tA z / m * m ≤ W.tA z := Nat.div_mul_le_self _ _
      have h2 : (W.tA z / m + 1 + 1) * m = W.tA z / m * m + 2 * m := by ring
      dsimp only [B]
      omega
    have hTa_pow : (W.tA z) ^ (mD * D) ≤ (W.c0 + 1) ^ mD * (n + 1) ^ (E * mD) := by
      rw [Nat.mul_comm mD D, pow_mul]
      calc ((W.tA z) ^ D) ^ mD ≤ ((W.c0 + 1) * (n + 1) ^ E) ^ mD :=
            Nat.pow_le_pow_left ((W.hT_a z).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) mD
        _ = (W.c0 + 1) ^ mD * (n + 1) ^ (E * mD) := by rw [mul_pow, ← pow_mul]
    have hm_lb : (n + 1) ^ (mN * D) < m ^ (mD * D) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left (lt_powRootFloor_succ_pow hmD) hD.ne'
    have hm_ub : m ^ (mD * D) ≤ (2 ^ mD * 2) ^ D * (n + 1) ^ (mN * D) := by
      rw [pow_mul]
      calc (m ^ mD) ^ D ≤ (2 ^ mD * 2 * (n + 1) ^ mN) ^ D :=
            Nat.pow_le_pow_left (powRootFloor_succ_pow_le hmD) D
        _ = (2 ^ mD * 2) ^ D * (n + 1) ^ (mN * D) := by rw [mul_pow, ← pow_mul]
    by_cases hEm : mN * D ≤ E * mD
    · have h2m_pow : (2 * m) ^ (mD * D) ≤ 2 ^ (mD * D) * (2 ^ mD * 2) ^ D * (n + 1) ^ (E * mD) := by
        rw [mul_pow]
        calc 2 ^ (mD * D) * m ^ (mD * D)
            ≤ 2 ^ (mD * D) * ((2 ^ mD * 2) ^ D * (n + 1) ^ (mN * D)) := Nat.mul_le_mul_left _ hm_ub
          _ ≤ 2 ^ (mD * D) * ((2 ^ mD * 2) ^ D * (n + 1) ^ (E * mD)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (Nat.succ_pos n) hEm))
          _ = _ := by ring
      have hprod : (B + 1) ^ (mD * D) * (n + 1) ^ (mN * D) ≤
          C_Bpow * (n + 1) ^ (E * mD - mN * D) * (n + 1) ^ (mN * D) := by
        have hsum_exp : (E * mD - mN * D) + mN * D = E * mD := Nat.sub_add_cancel hEm
        calc (B + 1) ^ (mD * D) * (n + 1) ^ (mN * D)
            ≤ (B + 1) ^ (mD * D) * m ^ (mD * D) := Nat.mul_le_mul_left _ hm_lb.le
          _ = ((B + 1) * m) ^ (mD * D) := (mul_pow _ _ _).symm
          _ ≤ (W.tA z + 2 * m) ^ (mD * D) := Nat.pow_le_pow_left hBm _
          _ ≤ 2 ^ (mD * D) * ((W.tA z) ^ (mD * D) + (2 * m) ^ (mD * D)) :=
              add_pow_le_two_pow_mul _ _ _
          _ ≤ 2 ^ (mD * D) * ((W.c0 + 1) ^ mD * (n + 1) ^ (E * mD) +
                2 ^ (mD * D) * (2 ^ mD * 2) ^ D * (n + 1) ^ (E * mD)) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add hTa_pow h2m_pow)
          _ = (2 ^ (mD * D) * ((W.c0 + 1) ^ mD + 2 ^ (mD * D) * (2 ^ mD * 2) ^ D)) *
                (n + 1) ^ (E * mD) := by ring
          _ ≤ C_Bpow * (n + 1) ^ (E * mD) :=
              Nat.mul_le_mul_right _ (by dsimp only [C_Bpow]; omega)
          _ = C_Bpow * (n + 1) ^ (E * mD - mN * D) * (n + 1) ^ (mN * D) := by
              have hpow_add : (n + 1) ^ (E * mD) =
                  (n + 1) ^ (E * mD - mN * D) * (n + 1) ^ (mN * D) := by
                rw [← pow_add, hsum_exp]
              rw [hpow_add]
              ring
      exact Nat.le_of_mul_le_mul_right hprod (Nat.pow_pos (Nat.succ_pos n))
    · push Not at hEm
      have hTa_le_m : (W.tA z) ^ (mD * D) ≤ (W.c0 + 1) ^ mD * m ^ (mD * D) :=
        hTa_pow.trans (Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_right (Nat.succ_pos n) hEm.le).trans hm_lb.le))
      have hprod : (B + 1) ^ (mD * D) * m ^ (mD * D) ≤ C_Bpow * m ^ (mD * D) := by
        calc (B + 1) ^ (mD * D) * m ^ (mD * D)
            = ((B + 1) * m) ^ (mD * D) := (mul_pow _ _ _).symm
          _ ≤ (W.tA z + 2 * m) ^ (mD * D) := Nat.pow_le_pow_left hBm _
          _ ≤ 2 ^ (mD * D) * ((W.tA z) ^ (mD * D) + (2 * m) ^ (mD * D)) :=
              add_pow_le_two_pow_mul _ _ _
          _ ≤ 2 ^ (mD * D) * ((W.c0 + 1) ^ mD * m ^ (mD * D) + 2 ^ (mD * D) * m ^ (mD * D)) := by
              rw [mul_pow]
              exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hTa_le_m _)
          _ = (2 ^ (mD * D) * ((W.c0 + 1) ^ mD + 2 ^ (mD * D))) * m ^ (mD * D) := by ring
          _ ≤ C_Bpow * m ^ (mD * D) := Nat.mul_le_mul_right _ (by dsimp only [C_Bpow]; omega)
      have hB_const : (B + 1) ^ (mD * D) ≤ C_Bpow :=
        Nat.le_of_mul_le_mul_right hprod (Nat.pow_pos (Nat.succ_pos _))
      exact hB_const.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos n)))
  obtain ⟨C_Bpow, _, hB_pow⟩ := hB_pow_exists
  have hB_crude (z : List Bool) :
      let m := powRootFloor mN mD (z.length + 1) + 1
      let B := W.tA z / m + 1
      B + 1 ≤ (C_Bpow + 1) * (z.length + 1) ^ E := by
    intro m B
    have hmD_pos : 0 < mD * D := Nat.mul_pos hmD hD
    refine le_of_pow_le_mul_pow hmD_pos ?_
    have hexp : E * mD - mN * D ≤ E * (mD * D) := by
      have : E * mD ≤ E * mD * D := Nat.le_mul_of_pos_right _ hD
      have : E * mD * D = E * (mD * D) := by ring
      omega
    calc (B + 1) ^ (mD * D) ≤ C_Bpow * (z.length + 1) ^ (E * mD - mN * D) := hB_pow z
      _ ≤ C_Bpow * (z.length + 1) ^ (E * (mD * D)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hexp)
      _ = C_Bpow * ((z.length + 1) ^ E) ^ (mD * D) := by rw [pow_mul]
  have hgap_B : (E * mD - mN * D) * bD + 1 ≤ bN * (mD * D) := by
    by_cases hEm : mN * D ≤ E * mD
    · have h1 : (E * mD - mN * D) * bD + mN * D * bD = E * mD * bD := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hEm]
      have h2 : (mN * bD + bN * mD) * D = bN * (mD * D) + mN * D * bD := by ring
      omega
    · have hzero : E * mD - mN * D = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hzero, zero_mul, zero_add]
      have : 1 ≤ bN := lt_of_lt_of_le hbD hbN_ge
      exact Nat.mul_pos this (Nat.mul_pos hmD hD)
  let K_p := (W.dLog + 2) * (mD * D * bD)
  obtain ⟨C_plog, _, hC_plog⟩ := size_pow_le_linear_wc K_p
  have hBlog_bound : ∃ C_Bf : ℕ, ∀ z : List Bool,
      let m := powRootFloor mN mD (z.length + 1) + 1
      let B := W.tA z / m + 1
      (B + 1) * (z.length.size + 1) ^ (W.dLog + 2) ≤
        C_Bf * (powRootFloor bN bD (z.length + 1) + 1) := by
    let C_Bf := C_Bpow ^ bD * C_plog + 2
    refine ⟨C_Bf + 1, fun z => ?_⟩
    intro m B
    set n := z.length
    have hEpos : 0 < mD * D * bD := Nat.mul_pos (Nat.mul_pos hmD hD) hbD
    refine le_of_pow_le_mul_pow hEpos ?_
    have h1 : (B + 1) ^ (mD * D * bD) ≤ C_Bpow ^ bD * (n + 1) ^ ((E * mD - mN * D) * bD) := by
      rw [pow_mul]
      calc ((B + 1) ^ (mD * D)) ^ bD ≤ (C_Bpow * (n + 1) ^ (E * mD - mN * D)) ^ bD :=
            Nat.pow_le_pow_left (hB_pow z) bD
        _ = C_Bpow ^ bD * (n + 1) ^ ((E * mD - mN * D) * bD) := by rw [mul_pow, ← pow_mul]
    have h2 : ((n.size + 1) ^ (W.dLog + 2)) ^ (mD * D * bD) ≤ C_plog * (n + 1) := by
      rw [← pow_mul]
      exact hC_plog n
    have hrt : (n + 1) ^ (bN * (mD * D)) ≤
        (powRootFloor bN bD (n + 1) + 1) ^ (mD * D * bD) := by
      calc (n + 1) ^ (bN * (mD * D))
          = ((n + 1) ^ bN) ^ (mD * D) := pow_mul _ _ _
        _ ≤ ((powRootFloor bN bD (n + 1) + 1) ^ bD) ^ (mD * D) :=
            Nat.pow_le_pow_left (lt_powRootFloor_succ_pow hbD).le _
        _ = (powRootFloor bN bD (n + 1) + 1) ^ (mD * D * bD) := by
            rw [← pow_mul, show bD * (mD * D) = mD * D * bD by ring]
    rw [mul_pow]
    calc (B + 1) ^ (mD * D * bD) * ((n.size + 1) ^ (W.dLog + 2)) ^ (mD * D * bD)
        ≤ (C_Bpow ^ bD * (n + 1) ^ ((E * mD - mN * D) * bD)) * (C_plog * (n + 1)) :=
          Nat.mul_le_mul h1 h2
      _ = (C_Bpow ^ bD * C_plog) * (n + 1) ^ ((E * mD - mN * D) * bD + 1) := by
          rw [pow_succ]
          ring
      _ ≤ C_Bf * (n + 1) ^ (bN * (mD * D)) :=
          Nat.mul_le_mul (by dsimp only [C_Bf]; omega)
            (Nat.pow_le_pow_right (Nat.succ_pos n) hgap_B)
      _ ≤ C_Bf * (powRootFloor bN bD (n + 1) + 1) ^ (mD * D * bD) :=
          Nat.mul_le_mul_left _ hrt
  obtain ⟨C_Bf, hCBf⟩ := hBlog_bound
  have hlin_le_root (n : ℕ) : n + 1 ≤ powRootFloor bN bD (n + 1) + 1 := by
    have h1 : (n + 1) ^ bD ≤ (n + 1) ^ bN := Nat.pow_le_pow_right (Nat.succ_pos n) hbN_ge
    exact (Nat.pow_le_pow_iff_left hbD.ne').mp (h1.trans (lt_powRootFloor_succ_pow hbD).le)
  let K_szB := 2 * (C_Bpow + 1) + E + 4
  let A_in := C_Bpow + 4
  let K_sz_in := 2 * A_in + (E + 1) + 4
  let D_u := 8 * K_cfg * (C_mS + 1) + 4 * K_szB + 16
  obtain ⟨D_t, hDt_eq⟩ : ∃ D_t : ℕ, D_t =
      64 * (W.c0 + K_cfg * (C_mS + 1) + K_szB + 1) + 16 * K_sz ^ 2 +
      W.c0 * K_sz_in ^ (W.dLog + 2) * (C_Bf + 1) + (3 * Dd + 8) ^ 6 * K_szB * (C_Bf + 1) + 100 :=
    ⟨_, rfl⟩
  refine ⟨D_u, D_t, fun z hz => ?_⟩
  set n := z.length
  set m := powRootFloor mN mD (n + 1) + 1
  set B := W.tA z / m + 1
  let bw := B.bits
  have hbw_val : ofBits bw = B := Nat.foldr_bit_bits B
  have hBm_ge : W.tA z ≤ B * m := by
    have hdiv := Nat.div_add_mod (W.tA z) m
    have hmod : W.tA z % m < m := Nat.mod_lt (W.tA z) (Nat.succ_pos (powRootFloor mN mD (n + 1)))
    have hmul : (W.tA z / m + 1) * m = m * (W.tA z / m) + m := by ring
    dsimp only [B]
    omega
  have hhon (i : ℕ) := winBlockStep_iterate_honest W.eS W.M W.buildWin (W.P z) (W.hM z)
    (fun pos hpos B =>
      let ⟨hL, hinA⟩ := W.hbuildWin_spec z pos hpos B
      ⟨hL, (W.hbuildWin_cells (W.P z) pos B).2.2, hinA⟩) bw i
  have hcfg_le (i : ℕ) : (eCfgOut
      ((fun s => next (W.P z, (s, bw)))^[i] (init d, []))).length ≤
      K_cfg * (W.sA z + (W.ι z).length.size + 2) := (hhon i).2.2.1
  have hS_le_m : W.sA z + (W.ι z).length.size + 2 ≤ (C_mS + 1) * (n + 1) :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (hmS_bound z)
  have hcfg_lin (i : ℕ) : (eCfgOut
      ((fun s => next (W.P z, (s, bw)))^[i] (init d, []))).length ≤
      K_cfg * (C_mS + 1) * (n + 1) := by
    have := (hcfg_le i).trans (Nat.mul_le_mul_left K_cfg hS_le_m)
    linarith
  have hB_size : (B + 1).size + 1 ≤ K_szB * (n.size + 1) := by
    have h1 := (Nat.add_le_add_right (Nat.size_le_size
      ((hB_crude z).trans (Nat.le_add_right _ (C_Bpow + 1)))) 1).trans
      (size_mul_pow_add_le (C_Bpow + 1) E n)
    exact h1.trans (Nat.mul_le_mul_right _ (by dsimp only [K_szB]; omega))
  have hbw_len : bw.length ≤ K_szB * (n.size + 1) := by
    have : bw.length = B.size := Nat.size_eq_bits_len B
    have h1 : B.size ≤ (B + 1).size := Nat.size_le_size (Nat.le_succ B)
    omega
  have hnsz_le : n.size + 1 ≤ n + 1 := by have := Nat.size_le_self n; omega
  have hbw_lin : bw.length ≤ K_szB * (n + 1) := hbw_len.trans (Nat.mul_le_mul_left K_szB hnsz_le)
  have hlogB : Nat.log 2 (B + 1) + 1 ≤ K_szB * (n.size + 1) := by
    have h1 : Nat.log 2 (B + 1) ≤ (B + 1).size :=
      (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) (Nat.lt_size_self (B + 1))).le
    omega
  have hrt_n : n + 1 ≤ powRootFloor bN bD (n + 1) + 1 := hlin_le_root n
  have hrt_pos : 1 ≤ powRootFloor bN bD (n + 1) + 1 := Nat.succ_pos _
  refine ⟨bw, m, ?_, ?_, ?_, ?_⟩
  · -- Goal holds at step `m`
    dsimp only [goal]
    rw [decide_eq_true_eq, (hhon m).2.1, hbw_val]
    have hsim := congrArg Prod.fst (simulate_desc W.eS eBit W.M (W.ι z) (B * m))
    change ((stepOut d ((W.ι z).map eBit))^[B * m] (init d, [])).2 =
      (W.M.runFrom (W.M.initCfg (W.ι z)) (B * m)).output.map eBit at hsim
    rw [hsim, ((W.hM z).runFrom_of_le hBm_ge).2]
    simp only [indicator, hz, ↓reduceIte, List.map_cons, List.map_nil]
    decide
  · -- Per-step cost bound for every `i < m`
    intro i _
    set s_i := (fun s => next (W.P z, (s, bw)))^[i] (init d, [])
    set eInB := encProd W.eP (encProd eCfgOut encBits)
    have hP_l : (W.eP (W.P z)).length ≤ W.c0 * (n + 1) := W.hP_len z
    have hcfg_i : (eCfgOut s_i).length ≤ K_cfg * (C_mS + 1) * (n + 1) :=
      hcfg_lin i
    have heInB_le : (eInB (W.P z, (s_i, bw))).length ≤
        (2 * W.c0 + 4 * K_cfg * (C_mS + 1) + K_szB + 4) * (n + 1) := by
      have hp1 : (eInB (W.P z, (s_i, bw))).length =
          2 * (W.eP (W.P z)).length + 1 +
            (2 * (eCfgOut s_i).length + 1 + bw.length) := by
        simp only [eInB, length_encProd, encBits_apply]
      have hexp : (2 * W.c0 + 4 * K_cfg * (C_mS + 1) + K_szB + 4) * (n + 1) =
          2 * (W.c0 * (n + 1)) + 4 * (K_cfg * (C_mS + 1) * (n + 1)) +
            K_szB * (n + 1) + 4 * (n + 1) := by ring
      omega
    have hp_honest : s_i.1.inputPos ≤ (W.ι z).length + 1 := (hhon i).1
    have hpos_sz : (encNat s_i.1.inputPos).length + 1 ≤ K_sz * (n.size + 1) := by
      have h1 : (encNat s_i.1.inputPos).length ≤ (W.ι z).length.size + 1 := by
        have hlt := (length_encNat_mono hp_honest).trans (length_encNat_add_le (W.ι z).length 1)
        rwa [length_encNat_eq_size (W.ι z).length] at hlt
      have h2 := hι_sz z
      change (W.ι z).length.size + 2 ≤ K_sz * (n.size + 1) at h2
      omega
    have hbig_le : n + B + 2 ≤ A_in * (n + 1) ^ (E + 1) + A_in := by
      have hn1 : n + 1 ≤ (n + 1) ^ (E + 1) := Nat.le_self_pow (Nat.succ_ne_zero E) _
      have hB1 : B + 1 ≤ (C_Bpow + 1) * (n + 1) ^ (E + 1) :=
        (hB_crude z).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ E)))
      have hpos1 : 1 ≤ (n + 1) ^ (E + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hsum : n + B + 2 ≤ (C_Bpow + 2) * (n + 1) ^ (E + 1) := by
        have hmul : (C_Bpow + 2) * (n + 1) ^ (E + 1) =
            (C_Bpow + 1) * (n + 1) ^ (E + 1) + (n + 1) ^ (E + 1) := by ring
        omega
      have hA : C_Bpow + 2 ≤ A_in := by dsimp only [A_in]; omega
      exact (hsum.trans (Nat.mul_le_mul_right _ hA)).trans (Nat.le_add_right _ A_in)
    have hbig_sz : (n + B + 2).size + 1 ≤ K_sz_in * (n.size + 1) := by
      have h1 := (Nat.add_le_add_right (Nat.size_le_size hbig_le) 1).trans
        (size_mul_pow_add_le A_in (E + 1) n)
      exact h1.trans (Nat.mul_le_mul_right _ (by dsimp only [K_sz_in]; omega))
    have hterm3 : W.tWin (W.P z, s_i.1.inputPos, B) ≤
        W.c0 * (n + 1) +
        W.c0 * K_sz_in ^ (W.dLog + 2) * ((B + 1) * (n.size + 1) ^ (W.dLog + 2)) := by
      have hhon := W.hT_win_honest z s_i.1.inputPos hp_honest B
      have h1 : ((n + B + 2).size + 1) ^ W.dLog ≤ K_sz_in ^ W.dLog * (n.size + 1) ^ W.dLog :=
        (Nat.pow_le_pow_left hbig_sz W.dLog).trans_eq (mul_pow _ _ _)
      have h2 : K_sz_in ^ W.dLog ≤ K_sz_in ^ (W.dLog + 2) :=
        Nat.pow_le_pow_right (by dsimp only [K_sz_in]; omega) (by omega)
      have h3 : (n.size + 1) ^ W.dLog ≤ (n.size + 1) ^ (W.dLog + 2) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have h4 : (B + 1) * ((n + B + 2).size + 1) ^ W.dLog ≤
          K_sz_in ^ (W.dLog + 2) * ((B + 1) * (n.size + 1) ^ (W.dLog + 2)) := by
        calc _ ≤ (B + 1) * (K_sz_in ^ (W.dLog + 2) * (n.size + 1) ^ (W.dLog + 2)) :=
              Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul h2 h3))
          _ = _ := by ring
      calc W.tWin (W.P z, s_i.1.inputPos, B)
          ≤ W.c0 * ((n + 1) + (B + 1) * ((n + B + 2).size + 1) ^ W.dLog) := hhon
        _ ≤ W.c0 * ((n + 1) +
            K_sz_in ^ (W.dLog + 2) * ((B + 1) * (n.size + 1) ^ (W.dLog + 2))) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left h4 _)
        _ = _ := by ring
    have hmaxVal : winBlockMaxVal d W.buildWin (W.P z, (s_i, bw)) ≤ Dd + 2 := (hhon i).2.2.2
    have hterm4 :
        (2 * Dd + winBlockMaxVal d W.buildWin (W.P z, (s_i, bw)) + 2) ^ 6 *
        ((B + 1) * (Nat.log 2 (B + 1) + 1)) ≤
        (3 * Dd + 8) ^ 6 * K_szB * ((B + 1) * (n.size + 1) ^ (W.dLog + 2)) := by
      have h1 : 2 * Dd + winBlockMaxVal d W.buildWin (W.P z, (s_i, bw)) + 2 ≤
          3 * Dd + 8 := by omega
      have h2 : Nat.log 2 (B + 1) + 1 ≤ K_szB * (n.size + 1) ^ (W.dLog + 2) :=
        hlogB.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _))
      calc _ ≤ (3 * Dd + 8) ^ 6 * ((B + 1) * (K_szB * (n.size + 1) ^ (W.dLog + 2))) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h1 6) (Nat.mul_le_mul_left _ h2)
        _ = _ := by ring
    have hBlog_z : (B + 1) * (n.size + 1) ^ (W.dLog + 2) ≤
        C_Bf * (powRootFloor bN bD (n + 1) + 1) := hCBf z
    have h1_bound : (eInB (W.P z, (s_i, bw))).length + W.c0 * (n + 1) ≤
        64 * (W.c0 + K_cfg * (C_mS + 1) + K_szB + 1) * (powRootFloor bN bD (n + 1) + 1) := by
      have hcoef : (2 * W.c0 + 4 * K_cfg * (C_mS + 1) + K_szB + 4) + W.c0 ≤
          64 * (W.c0 + K_cfg * (C_mS + 1) + K_szB + 1) := by
        have hmul : 4 * K_cfg * (C_mS + 1) = 4 * (K_cfg * (C_mS + 1)) := by ring
        omega
      have hsum : (eInB (W.P z, (s_i, bw))).length + W.c0 * (n + 1) ≤
          ((2 * W.c0 + 4 * K_cfg * (C_mS + 1) + K_szB + 4) + W.c0) * (n + 1) := by
        have hadd : ((2 * W.c0 + 4 * K_cfg * (C_mS + 1) + K_szB + 4) + W.c0) * (n + 1) =
            (2 * W.c0 + 4 * K_cfg * (C_mS + 1) + K_szB + 4) * (n + 1) + W.c0 * (n + 1) := by ring
        omega
      exact hsum.trans (Nat.mul_le_mul hcoef hrt_n)
    have h2_bound' : ((encNat s_i.1.inputPos).length + 1) ^ 2 ≤
        16 * K_sz ^ 2 * (powRootFloor bN bD (n + 1) + 1) := by
      have h1 : ((encNat s_i.1.inputPos).length + 1) ^ 2 ≤ K_sz ^ 2 * (n.size + 1) ^ 2 :=
        (Nat.pow_le_pow_left hpos_sz 2).trans_eq (mul_pow _ _ _)
      have h2 := size_succ_sq_le_linear n
      have h3 : K_sz ^ 2 * (8 * (n + 1)) = 8 * K_sz ^ 2 * (n + 1) := by ring
      have h4 := Nat.mul_le_mul_left (8 * K_sz ^ 2) hrt_n
      have h5 : 8 * K_sz ^ 2 * (powRootFloor bN bD (n + 1) + 1) ≤
          16 * K_sz ^ 2 * (powRootFloor bN bD (n + 1) + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      exact (h1.trans ((Nat.mul_le_mul_left _ h2).trans_eq h3)).trans (h4.trans h5)
    have h3_bound : W.c0 * K_sz_in ^ (W.dLog + 2) * ((B + 1) * (n.size + 1) ^ (W.dLog + 2)) ≤
        W.c0 * K_sz_in ^ (W.dLog + 2) * (C_Bf + 1) * (powRootFloor bN bD (n + 1) + 1) := by
      have h1 := Nat.mul_le_mul_left (W.c0 * K_sz_in ^ (W.dLog + 2))
        (hBlog_z.trans (Nat.mul_le_mul_right _ (Nat.le_succ C_Bf)))
      exact h1.trans_eq (Nat.mul_assoc _ _ _).symm
    have h4_bound : (2 * Dd + winBlockMaxVal d W.buildWin (W.P z, (s_i, bw)) + 2) ^
        6 * ((B + 1) * (Nat.log 2 (B + 1) + 1)) ≤
        (3 * Dd + 8) ^ 6 * K_szB * (C_Bf + 1) * (powRootFloor bN bD (n + 1) + 1) := by
      have h1 := hterm4.trans (Nat.mul_le_mul_left _ (hBlog_z.trans
        (Nat.mul_le_mul_right _ (Nat.le_succ C_Bf))))
      exact h1.trans_eq (Nat.mul_assoc _ _ _).symm
    have hDt_exp : D_t * (powRootFloor bN bD (n + 1) + 1) =
        64 * (W.c0 + K_cfg * (C_mS + 1) + K_szB + 1) * (powRootFloor bN bD (n + 1) + 1) +
        16 * K_sz ^ 2 * (powRootFloor bN bD (n + 1) + 1) +
        W.c0 * K_sz_in ^ (W.dLog + 2) * (C_Bf + 1) * (powRootFloor bN bD (n + 1) + 1) +
        (3 * Dd + 8) ^ 6 * K_szB * (C_Bf + 1) * (powRootFloor bN bD (n + 1) + 1) +
        100 * (powRootFloor bN bD (n + 1) + 1) := by
      rw [hDt_eq, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    change (eInB (W.P z, (s_i, bw))).length + ((encNat s_i.1.inputPos).length + 1) ^ 2 +
        W.tWin (W.P z, s_i.1.inputPos, ofBits bw) +
        (2 * Dd + winBlockMaxVal d W.buildWin (W.P z, (s_i, bw)) + 2) ^ 6 *
          ((ofBits bw + 1) * (Nat.log 2 (ofBits bw + 1) + 1)) ≤
        D_t * (powRootFloor bN bD (n + 1) + 1) + D_t
    rw [hbw_val]
    linarith only [h1_bound, h2_bound', hterm3, h3_bound, h4_bound, hDt_exp]
  · -- Final goal test length
    have hP_l : (W.eP (W.P z)).length ≤ W.c0 * (n + 1) := W.hP_len z
    have hcfg_m := hcfg_lin m
    have hlen : (encProd W.eP eCfgOut
        (W.P z, (fun s => next (W.P z, (s, bw)))^[m] (init d, []))).length ≤
        (2 * W.c0 + K_cfg * (C_mS + 1) + 1) * (n + 1) := by
      rw [length_encProd]
      dsimp only
      have hexp : (2 * W.c0 + K_cfg * (C_mS + 1) + 1) * (n + 1) =
          2 * (W.c0 * (n + 1)) + K_cfg * (C_mS + 1) * (n + 1) + (n + 1) := by ring
      omega
    have hDt : 2 * W.c0 + K_cfg * (C_mS + 1) + 1 ≤ D_t := by
      rw [hDt_eq]
      have h1 : 2 * W.c0 + K_cfg * (C_mS + 1) + 1 ≤
          64 * (W.c0 + K_cfg * (C_mS + 1) + K_szB + 1) := by omega
      exact (((h1.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans
        (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    exact (hlen.trans (Nat.mul_le_mul hDt hrt_n)).trans (Nat.le_add_right _ _)
  · -- Existential chain certificate length `≤ D_u * (n + 1)`
    have hlist := length_encList_le eCfgOut
      ((List.range m).map fun i => (fun s => next (W.P z, (s, bw)))^[i + 1] (init d, []))
      (b := K_cfg * (W.sA z + (W.ι z).length.size + 2)) fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact hcfg_le (i + 1)
    rw [List.length_map, List.length_range] at hlist
    have hmS := hmS_bound z
    have hlist_lin : (encList eCfgOut
        ((List.range m).map fun i =>
          (fun s => next (W.P z, (s, bw)))^[i + 1] (init d, []))).length ≤
        3 * K_cfg * (C_mS + 1) * (n + 1) := by
      have h1 : 2 * (K_cfg * (W.sA z + (W.ι z).length.size + 2)) + 1 ≤
          3 * K_cfg * (W.sA z + (W.ι z).length.size + 2) := by
        have hpos : 1 ≤ K_cfg * (W.sA z + (W.ι z).length.size + 2) :=
          Nat.mul_pos (by dsimp only [K_cfg]; omega) (by omega)
        have h3 : 3 * K_cfg * (W.sA z + (W.ι z).length.size + 2) =
            3 * (K_cfg * (W.sA z + (W.ι z).length.size + 2)) := by ring
        omega
      calc _ ≤ m * (3 * K_cfg * (W.sA z + (W.ι z).length.size + 2)) :=
            hlist.trans (Nat.mul_le_mul_left m h1)
        _ = 3 * K_cfg * (m * (W.sA z + (W.ι z).length.size + 2)) := by ring
        _ ≤ 3 * K_cfg * ((C_mS + 1) * (n + 1)) := Nat.mul_le_mul_left _ hmS
        _ = _ := by ring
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
    (fun ⟨_, ⟨_, _⟩, _⟩ => by dsimp only; omega) (fun ⟨_, ⟨_, _⟩, _⟩ => by dsimp only; omega)

/-- **Base case (`E + F < 2 * D`):** a `WindowedVirtualInput` machine with `E/D + F/D < 2` and
`F < D` places `A` into `Σ₂TIME(n^{aN/aD})` for ANY `aN / aD > 1`. -/
private theorem mem_SigmaTwoTIME_of_windowedVirtualInput_base {A : Set (List Bool)}
    {E F D aN aD : ℕ} (W : WindowedVirtualInput A E F D)
    (hD : 0 < D) (haD : 0 < aD) (haN : aD < aN) (hFD : F < D) (hEF : E + F < 2 * D) :
    A ∈ SigmaTwoTIME encBits (fun m => powRootFloor aN aD (m + 1) + 1) := by
  -- Pick `mN = 2 * D - 2 * F - 1`, `mD = 2 * D`, so `mN/mD = 1 - F/D - 1/(2D) < 1 - F/D`
  -- and `E/D - mN/mD = (E + F)/D - 1 + 1/(2D) ≤ 1 - 1/(2D) < 1 < aN/aD`!
  let mN : ℕ := 2 * (D - F) - 1
  let mD : ℕ := 2 * D
  have hmD : 0 < mD := by dsimp only [mD]; omega
  have hm_space : mN * D + F * mD < mD * D := by
    have h1 : mN + 2 * F + 1 = 2 * D := by dsimp only [mN]; omega
    have h2 : mN * D + F * mD + D = mD * D := by dsimp only [mD]; nlinarith
    omega
  have hB_time : E * mD * aD < (mN * aD + aN * mD) * D := by
    have h1 : mN + 2 * F + 1 = 2 * D := by dsimp only [mN]; omega
    have h2 : E + F + 1 ≤ 2 * D := hEF
    have h3 : 2 * E ≤ mN + 2 * D - 1 := by omega
    have h4 : E * mD = (2 * E) * D := by dsimp only [mD]; ring
    have h5 : (mN * aD + aN * mD) * D = (mN * aD + 2 * aN * D) * D := by dsimp only [mD]; ring
    have h6 : (2 * E) * aD < mN * aD + 2 * aN * D := by nlinarith
    rw [h4, h5]
    have : 2 * E * D * aD = (2 * E * aD) * D := by ring
    rw [this]; exact Nat.mul_lt_mul_of_pos_right h6 hD
  obtain ⟨hsound, D_u, D_t, hcomp⟩ :=
    windowedVirtualInput_chain_bounds W hD haD hmD hm_space hB_time haN.le
  set d := desc W.eS eBit W.M
  have hlin_le_root (n : ℕ) : n + 1 ≤ powRootFloor aN aD (n + 1) + 1 := by
    have h1 : (n + 1) ^ aD ≤ (n + 1) ^ aN := Nat.pow_le_pow_right (Nat.succ_pos n) haN.le
    exact (Nat.pow_le_pow_iff_left haD.ne').mp (h1.trans (lt_powRootFloor_succ_pow haD).le)
  refine mem_SigmaTwoTIME_of_chain (eS := eCfgOut)
    (t := fun m => powRootFloor aN aD (m + 1) + 1) (s₀ := (init d, []))
    (next := winBlockStep d W.buildWin) W.hP_inO (wcChainNext_inO W)
    (winBlockGoal_inO (eP := W.eP)) hsound
    ⟨4 * (D_t + D_u + 1), fun z hz => ?_⟩
  obtain ⟨bw, m, hacc, hTn, hTg, hu⟩ := hcomp z hz
  refine ⟨bw, m, hacc, fun i hi => ?_, ?_, ?_⟩
  · exact (hTn i hi).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega))
  · exact hTg.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega))
  · exact (hu.trans (Nat.mul_le_mul_left D_u (hlin_le_root z.length))).trans
      ((Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ _))

/-- **One contraction step:** given `W : WindowedVirtualInput A E F D` with `F < D` and any rational
`bN / bD ≥ 1` with `E/D + F/D < 1 + bN/bD`, produces `c_v` and `P_good` such that
`z ∈ A ↔ ∃ v, |v| = c_v * (|z| + 1) ∧ frame z ++ v ∈ P_good` and
`P_goodᶜ ∈ NTIME(M^{bN / bD})`. -/
private theorem exists_coNTIME_of_windowedVirtualInput_step {A : Set (List Bool)}
    {E F D bN bD : ℕ} (W : WindowedVirtualInput A E F D)
    (hD : 0 < D) (hbD : 0 < bD) (hbN : bD ≤ bN) (hFD : F < D)
    (hstep : (E + F) * bD < (bD + bN) * D) :
    ∃ (c_v : ℕ) (P_good : Set (List Bool)),
      (∀ z : List Bool, z ∈ A ↔ ∃ v : List Bool, v.length = c_v * (z.length + 1) ∧
        delimit z ++ v ∈ P_good) ∧
      P_goodᶜ ∈ NTIME encBits (fun m => powRootFloor bN bD (m + 1) + 1) := by
  -- Pick `mD = 2 * bD * D` and `mN = 2 * bD * (D - F) - 1` so `mN/mD = 1 - F/D - 1/(2 bD D)`.
  let mD : ℕ := 2 * bD * D
  let mN : ℕ := 2 * bD * (D - F) - 1
  have hmD : 0 < mD := by dsimp only [mD]; positivity
  have hm_space : mN * D + F * mD < mD * D := by
    have h1 : mN + 1 = 2 * bD * (D - F) := by
      have : 1 ≤ 2 * bD * (D - F) := Nat.mul_pos (by omega) (by omega)
      dsimp only [mN]; omega
    have h2 : 2 * bD * (D - F) + 2 * bD * F = mD := by
      dsimp only [mD]; rw [← Nat.mul_add, Nat.sub_add_cancel hFD.le]
    have h3 : (mN + 1) * D + F * mD = mD * D := by
      rw [h1]; dsimp only [mD] at h2 ⊢; nlinarith
    nlinarith
  have hB_time : E * mD * bD < (mN * bD + bN * mD) * D := by
    have h1 : mN + 1 = 2 * bD * (D - F) := by
      have : 1 ≤ 2 * bD * (D - F) := Nat.mul_pos (by omega) (by omega)
      dsimp only [mN]; omega
    have h2 : 2 * bD * (D - F) + 2 * bD * F = 2 * bD * D := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hFD.le]
    have hgap : (E + F) * bD + 1 ≤ (bD + bN) * D := hstep
    have hmul : 2 * bD * ((E + F) * bD) + 2 * bD ≤ 2 * bD * ((bD + bN) * D) := by
      have := Nat.mul_le_mul_left (2 * bD) hgap; nlinarith
    have h3 : E * mD * bD = (2 * bD * (E * bD)) * D := by dsimp only [mD]; ring
    have h4 : (mN * bD + bN * mD) * D + bD * D =
        ((2 * bD * (D - F)) * bD + bN * (2 * bD * D)) * D := by
      dsimp only [mD]; rw [← h1]; ring
    have h5 : 2 * bD * (D - F) * bD + 2 * bD * (F * bD) = 2 * bD * D * bD := by
      have := congrArg (· * bD) h2; linarith
    have h6 : 2 * bD * (E * bD) + 2 * bD * (F * bD) = 2 * bD * ((E + F) * bD) := by ring
    have h7 : 2 * bD * (E * bD) + bD < (2 * bD * (D - F)) * bD + bN * (2 * bD * D) := by
      have : bD < 2 * bD := by omega
      nlinarith
    rw [h3]
    have h8 := Nat.mul_lt_mul_of_pos_right h7 hD
    linarith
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
      B ∈ SigmaTwoTIME encBits (fun m => powRootFloor aN aD (m + 1) + 1) := by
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
    have hEF_real : ((E + F : ℝ) / D) < 2 := by linarith
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
    have hEF_nat : E + F < 2 * D := by
      have h1 : (E + F : ℝ) < 2 * D := (div_lt_iff₀ hD_pos).mp hEF_real
      exact_mod_cast h1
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
        rw [hrew]
        have hpow : lam ^ J * (lam * (xstar - x)) = lam ^ (J + 1) * (xstar - x) := by
          rw [pow_succ]
          ring
        linarith
      set δ_gap : ℝ := (lam ^ J * (xstar - lam * (x - 1)) - (xstar - 2)) / (2 * lam ^ (J + 1))
      have hδ_pos : 0 < δ_gap := by
        apply div_pos (sub_pos.mpr hstep_gap)
        positivity
      have hx_lt_xstar : x < xstar := by
        have h1 : xstar - 2 ≤ 0 ∨ 0 < xstar - 2 := le_or_gt _ _
        rcases h1 with hle | hpos
        · have hle2 : xstar - x ≤ xstar - 2 := by linarith
          have hmul : lam ^ (J + 1) * (xstar - x) ≤ 1 * (xstar - x) := by
            have hpow1 : (1 : ℝ) ≤ lam ^ (J + 1) := one_le_pow₀ hlam_gt1.le
            nlinarith
          linarith
        · have : 0 < lam ^ (J + 1) * (xstar - x) := lt_trans hpos hgap
          have hpow_pos : (0 : ℝ) < lam ^ (J + 1) := by positivity
          nlinarith
      have hx1_sp : (sN : ℝ) * (x - 1) < cD := by
        have h1 : x - 1 < xstar - 1 := by linarith
        have hx1 : xstar - 1 = 1 / (lam - 1) := by
          dsimp only [xstar]
          field_simp [hlam1_pos.ne']
          ring
        have hlam1_eq : lam - 1 = ((cN + sN - cD : ℕ) : ℝ) / cD := by
          dsimp only [lam]
          rw [Nat.cast_sub (by omega : cD ≤ cN + sN)]
          push_cast
          field_simp
        have hdenom_pos : (0 : ℝ) < (cN + sN - cD : ℕ) := by
          exact_mod_cast (by omega : 0 < cN + sN - cD)
        have hx1' : xstar - 1 = (cD : ℝ) / ((cN + sN - cD : ℕ) : ℝ) := by
          rw [hx1, hlam1_eq, one_div_div]
        have hs_lt_denom : (sN : ℝ) < ((cN + sN - cD : ℕ) : ℝ) := by
          exact_mod_cast (by omega : sN < cN + sN - cD)
        have hmul : (sN : ℝ) * (xstar - 1) ≤ cD := by
          rw [hx1', mul_div_assoc', div_le_iff₀ hdenom_pos]
          nlinarith [hs_lt_denom]
        have hs_nn : (0 : ℝ) ≤ sN := Nat.cast_nonneg sN
        rcases eq_or_lt_of_le hs_nn with hs0 | hspos
        · rw [← hs0, zero_mul]
          exact hcD_pos
        · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h1 hspos) hmul
      set δ_sp : ℝ := (cD - (sN : ℝ) * (x - 1)) / (2 * (sN + 1))
      have hδsp_pos : 0 < δ_sp := div_pos (sub_pos.mpr hx1_sp) (by positivity)
      set δ := min δ_gap δ_sp
      have hδ : 0 < δ := lt_min hδ_pos hδsp_pos
      obtain ⟨bD, hbD_gt⟩ := exists_nat_gt (2 / δ)
      have hbD : 0 < bD := by
        have : (0 : ℝ) < bD := lt_trans (by positivity) hbD_gt
        exact_mod_cast this
      have hbD_pos : (0 : ℝ) < bD := by exact_mod_cast hbD
      set bN : ℕ := ⌊(x - 1) * bD⌋₊ + 1
      have hbN_gt : (x - 1) * bD < bN := by exact_mod_cast Nat.lt_floor_add_one ((x - 1) * bD)
      have hbN_le : (bN : ℝ) ≤ (x - 1) * bD + 1 := by
        dsimp only [bN]
        push_cast
        have hfl := Nat.floor_le (show (0 : ℝ) ≤ (x - 1) * bD by nlinarith)
        linarith
      have hbN_ge : bD ≤ bN := by
        have : (bD : ℝ) < bN := lt_of_le_of_lt (by nlinarith : (bD : ℝ) ≤ (x - 1) * bD) hbN_gt
        exact_mod_cast this.le
      have hstep_nat : (E + F) * bD < (bD + bN) * D := by
        suffices ((E + F : ℝ) * bD) < ((bD + bN : ℝ) * D) from by exact_mod_cast this
        have h1 : (E + F : ℝ) = x * D := by
          dsimp only [x]
          field_simp [hD_pos.ne']
        rw [h1]
        nlinarith
      have hb_ratio_lt : (bN : ℝ) / bD < (x - 1) + δ := by
        rw [div_lt_iff₀ hbD_pos]
        have h1 : 2 < δ * bD := by
          have := (div_lt_iff₀ hδ).mp hbD_gt
          linarith
        linarith
      obtain ⟨c_v, P_good, hB_iff, hP_NTIME⟩ :=
        exists_coNTIME_of_windowedVirtualInput_step W hD hbD hbN_ge hFD hstep_nat
      obtain ⟨W'⟩ := hSlow hbD hbN_ge hP_NTIME
      have hW'_space : bN * sN < bD * cD := by
        suffices (bN : ℝ) * sN < bD * cD from by exact_mod_cast this
        have h1 : (bN : ℝ) / bD < (x - 1) + δ_sp :=
          hb_ratio_lt.trans_le (by linarith [min_le_right δ_gap δ_sp])
        have h2 : (sN : ℝ) * ((bN : ℝ) / bD) < cD := by
          have hs_nn : (0 : ℝ) ≤ sN := Nat.cast_nonneg sN
          rcases eq_or_lt_of_le hs_nn with hs0 | hspos
          · rw [← hs0, zero_mul]
            exact hcD_pos
          · calc (sN : ℝ) * ((bN : ℝ) / bD)
                < (sN : ℝ) * ((x - 1) + δ_sp) := mul_lt_mul_of_pos_left h1 hspos
              _ = (sN : ℝ) * (x - 1) + (sN : ℝ) * δ_sp := by ring
              _ ≤ (sN : ℝ) * (x - 1) + (cD - (sN : ℝ) * (x - 1)) / 2 := by
                  have h3 : (sN : ℝ) ≤ sN + 1 := by linarith
                  dsimp only [δ_sp]
                  have hden : 0 ≤ (cD - (sN : ℝ) * (x - 1)) / (2 * (sN + 1)) :=
                    div_nonneg (sub_nonneg.mpr hx1_sp.le) (by positivity)
                  have : (sN : ℝ) * ((cD - (sN : ℝ) * (x - 1)) / (2 * (sN + 1))) ≤
                      ((sN : ℝ) + 1) * ((cD - (sN : ℝ) * (x - 1)) / (2 * (sN + 1))) :=
                    mul_le_mul_of_nonneg_right h3 hden
                  have h4 : ((sN : ℝ) + 1) * ((cD - (sN : ℝ) * (x - 1)) / (2 * (sN + 1))) =
                      (cD - (sN : ℝ) * (x - 1)) / 2 := by field_simp
                  linarith
              _ < cD := by linarith
        have h3 := (div_lt_iff₀ hbD_pos).mp (by rwa [mul_div_assoc'] at h2)
        linarith
      have hW'_gap :
          lam ^ J * (xstar - ((bN * cN + bN * sN : ℝ) / (bD * cD : ℕ))) > xstar - 2 := by
        have hrew : ((bN * cN + bN * sN : ℝ) / (bD * cD : ℕ)) = lam * ((bN : ℝ) / bD) := by
          dsimp only [lam]
          push_cast
          field_simp
        rw [hrew]
        have h1 : (bN : ℝ) / bD < (x - 1) + δ_gap :=
          hb_ratio_lt.trans_le (by linarith [min_le_left δ_gap δ_sp])
        have h2 : lam ^ J * (lam * ((bN : ℝ) / bD)) < lam ^ J * (lam * (x - 1)) +
            lam ^ (J + 1) * δ_gap := by
          have hpow : lam ^ J * lam = lam ^ (J + 1) := by rw [pow_succ]
          have : lam ^ J * (lam * ((bN : ℝ) / bD)) = lam ^ (J + 1) * ((bN : ℝ) / bD) := by
            rw [← mul_assoc, hpow]
          have : lam ^ J * (lam * (x - 1)) = lam ^ (J + 1) * (x - 1) := by
            rw [← mul_assoc, hpow]
          nlinarith [mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < lam ^ (J + 1) by positivity)]
        have h3 : lam ^ (J + 1) * δ_gap =
            (lam ^ J * (xstar - lam * (x - 1)) - (xstar - 2)) / 2 := by
          dsimp only [δ_gap]
          have hpos : (0 : ℝ) < lam ^ (J + 1) := by positivity
          field_simp [hpos.ne']
        have h4 : lam ^ J * (xstar - lam * ((bN : ℝ) / bD)) =
            lam ^ J * xstar - lam ^ J * (lam * ((bN : ℝ) / bD)) := by ring
        have h5 : lam ^ J * (xstar - lam * (x - 1)) =
            lam ^ J * xstar - lam ^ J * (lam * (x - 1)) := by ring
        linarith
      have hP_S2 : P_good ∈ SigmaTwoTIME encBits (fun m => powRootFloor aN aD (m + 1) + 1) := by
        have hW'' : WindowedVirtualInput P_good (bN * cN) (bN * sN) (bD * cD) := by
          simpa only [compl_compl] using W'
        exact ih (Nat.mul_pos hbD hcD) hW'_space hW'' (by
          simpa only [Nat.cast_mul, Nat.cast_add] using hW'_gap)
      exact exists_linear_mem_SigmaTwoTIME haD haN.le hP_S2 hB_iff

/-- **Main Part A conditional contraction theorem (`coNTIME(M^r) ⊆ Σ₂TIME(M^a)`):**
Under `WindowedSlowdown cN sN cD` with `1 < c = cN / cD` and `r = rN / rD ≥ 1`, whenever
`(c + δ) · r < (c + δ) / (c + δ - 1)` — i.e., `rN * (cN + sN - cD) < rD * cD` — and `δ = sN / cD`
satisfies `sN * rN < cD * rD`, every `L ∈ NTIME(M^{rN / rD})` satisfies
`Lᶜ ∈ Σ₂TIME(M^{aN / aD})` for every `aN / aD > 1`. -/
theorem coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_windowedSlowdown {cN sN cD rN rD aN aD : ℕ}
    (hcD : 0 < cD) (hcN_gt : cD < cN)
    (hrD : 0 < rD) (hrN : rD ≤ rN)
    (haD : 0 < aD) (haN : aD < aN)
    (hSlow : WindowedSlowdown cN sN cD)
    (hr_space : sN * rN < cD * rD)
    (hr_lt : rN * (cN + sN - cD) < rD * cD) :
    ∀ {L : Set (List Bool)},
      L ∈ NTIME encBits (fun m => powRootFloor rN rD (m + 1) + 1) →
      Lᶜ ∈ SigmaTwoTIME encBits (fun m => powRootFloor aN aD (m + 1) + 1) := by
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
  have hx0_eq : x0 = lam * ((rN : ℝ) / rD) := by
    dsimp only [x0, lam]
    push_cast
    field_simp
  have hx0_lt : x0 < xstar := by
    rw [hx0_eq]
    dsimp only [xstar]
    rw [show lam / (lam - 1) = lam * (1 / (lam - 1)) by ring]
    refine mul_lt_mul_of_pos_left ?_ (by linarith)
    rw [lt_div_iff₀ hlam1_pos]
    have hlam1_eq : lam - 1 = ((cN + sN - cD : ℕ) : ℝ) / cD := by
      dsimp only [lam]
      rw [Nat.cast_sub (by omega : cD ≤ cN + sN)]
      push_cast
      field_simp
    rw [hlam1_eq, div_mul_div_comm, div_lt_one (by positivity)]
    have : ((rN * (cN + sN - cD) : ℕ) : ℝ) < ((rD * cD : ℕ) : ℝ) := by exact_mod_cast hr_lt
    push_cast at this
    linarith
  have hgap_pos : 0 < xstar - x0 := sub_pos.mpr hx0_lt
  have htend := tendsto_pow_atTop_atTop_of_one_lt hlam_gt1
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
    (htend.eventually_gt_atTop ((xstar - 2) / (xstar - x0)))
  have hJ_ineq : lam ^ J * (xstar - x0) > xstar - 2 := by
    have h1 := hJ J le_rfl
    exact (div_lt_iff₀ hgap_pos).mp h1
  have hF_lt : rN * sN < rD * cD := by rwa [Nat.mul_comm rN sN, Nat.mul_comm rD cD]
  exact mem_SigmaTwoTIME_of_windowedVirtualInput_of_gap hcD hcN_gt haD haN hSlow J
    (Nat.mul_pos hrD hcD) hF_lt W (by simpa only [x0, Nat.cast_add, Nat.cast_mul] using hJ_ineq)

/-! ### Part 4: Virtual zero-padding `WindowedSlowdown` from `NTIME(n) ⊆ TISP(t, s)` -/

/-- Producing `n` copies of `false` from unary `n` in linear time and space. -/
theorem repFalse_inO :
    ComputableInO (fun n : ℕ => List.replicate n false) encUnary encBits
      (fun n => n) (fun n => n) := by
  let t : Transducer Bool Unit :=
    { q₀ := (), step := fun _ b => ((), if b then [false] else []), final := fun _ => [],
      length_step_le := fun _ b => by cases b <;> simp,
      length_final_le := fun _ => by simp }
  have ht_run (n : ℕ) : t.run () (encUnary n) = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [encUnary_apply, List.replicate_succ, Transducer.run_cons, t, ↓reduceIte,
        List.singleton_append]
      exact congrArg (false :: ·) ih
  exact ((ComputableInDegree.of_transducer t fun n => (ht_run n).symm).inO_one).mono 1
    (fun n => by simp [encUnary_apply]) (fun n => by simp [encUnary_apply])

/-- `n ↦ List.replicate n (some 1)` in `encList eSym` in linear time. -/
private lemma wcRepSomeOne_inO :
    ComputableInO (fun n : ℕ => List.replicate n (some 1)) encUnary (encList eSym)
      (fun n => n) (fun n => n) :=
  ((codeBits_inO.comp repFalse_inO).of_enc_eq
    (g := fun n : ℕ => List.replicate n (some 1)) fun n => congrArg (encList eSym) (by
      simp only [Function.comp_apply, List.map_replicate, eBit]; rfl)).mono 4
    (fun n => by simp only [List.length_replicate]; omega)
    (fun n => by simp only [List.length_replicate]; omega)

private lemma natMin_inO :
    ComputableInO (fun p : ℕ × ℕ => min p.1 p.2) (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) (fun p => (encProd encNat encNat p).length) := by
  have h := (ComputableInO.of_linear ComputableInDegree.natLe).ite
    (ComputableInO.fst encNat encNat) (ComputableInO.snd encNat encNat)
  refine (h.of_enc_eq fun p => congrArg encNat (by
    by_cases hle : p.1 ≤ p.2
    · simp [hle]
    · simp [hle]; omega)).mono 4 (fun p => ?_) (fun p => ?_) <;>
    · by_cases hle : p.1 ≤ p.2
      · simp only [hle, decide_true, ↓reduceIte]; omega
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private lemma natMax_inO :
    ComputableInO (fun p : ℕ × ℕ => max p.1 p.2) (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) (fun p => (encProd encNat encNat p).length) := by
  have h := (ComputableInO.of_linear ComputableInDegree.natLe).ite
    (ComputableInO.snd encNat encNat) (ComputableInO.fst encNat encNat)
  refine (h.of_enc_eq fun p => congrArg encNat (by
    by_cases hle : p.1 ≤ p.2
    · simp [hle]
    · simp [hle]; omega)).mono 4 (fun p => ?_) (fun p => ?_) <;>
    · by_cases hle : p.1 ≤ p.2
      · simp only [hle, decide_true, ↓reduceIte]; omega
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- Parameter for a virtually zero-padded bitstring `frame z ++ List.replicate padLen false`. -/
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
  refine ⟨rfl, ?_, ?_⟩
  · simp only [cells, buildVPadWin, List.length_take]
    omega
  · intro o ho
    simp only [buildVPadWin, List.mem_append] at ho
    rcases ho with ho | ho
    · have h1 := List.mem_of_mem_take ho
      simp only [List.mem_append] at h1
      rcases h1 with ((h1 | h1) | h1) | h1
      · obtain rfl := List.eq_of_mem_replicate h1; decide
      · obtain rfl := List.eq_of_mem_replicate h1; decide
      · have h2 := List.mem_of_mem_drop (List.mem_of_mem_take h1)
        simp only [List.mem_append, List.mem_singleton] at h2
        rcases h2 with h2 | rfl
        · exact hval_bits _ o h2
        · decide
      · obtain rfl := List.eq_of_mem_replicate h1; decide
    · have h1 := List.mem_of_mem_take ho
      simp only [List.mem_append] at h1
      rcases h1 with h1 | h1
      · have h2 := List.mem_of_mem_drop (List.mem_of_mem_take h1)
        simp only [List.mem_cons] at h2
        rcases h2 with rfl | h2
        · decide
        · exact hval_bits _ o h2
      · obtain rfl := List.eq_of_mem_replicate h1; decide

private lemma inCell_vpad_eq (fy : List Bool) (padLen : ℕ) (z : ℤ) :
    inCell ((fy ++ List.replicate padLen false).map eBit) z =
      if z < 0 then none
      else if z = 0 then some 0
      else if z ≤ fy.length then (fy[z.toNat - 1]?).map (fun b => eBit b + 1)
      else if z ≤ fy.length + padLen then some 1
      else none := by
  unfold inCell
  by_cases hz0 : z = 0
  · subst hz0; simp
  · by_cases hlt : z < 0
    · simp only [hz0, ↓reduceIte, hlt, show ¬ (0 : ℤ) < z by omega]
    · have hpos : 0 < z := by omega
      simp only [hz0, ↓reduceIte, hlt, hpos, List.map_append, List.map_replicate,
        List.getElem?_append, List.length_map]
      have hsub : (z - 1).toNat = z.toNat - 1 := by omega
      rw [hsub]
      by_cases hle1 : z ≤ fy.length
      · have hlt1 : z.toNat - 1 < fy.length := by omega
        simp only [hle1, ↓reduceIte, hlt1, List.getElem?_map, Option.map_map]
        rfl
      · have hge1 : ¬ z.toNat - 1 < fy.length := by omega
        simp only [hle1, ↓reduceIte, hge1, List.getElem?_replicate]
        by_cases hle2 : z ≤ fy.length + padLen
        · have hlt2 : z.toNat - 1 - fy.length < padLen := by omega
          simp only [hle2, ↓reduceIte, hlt2]; rfl
        · have hge2 : ¬ z.toNat - 1 - fy.length < padLen := by omega
          simp only [hle2, ↓reduceIte, hge2]; rfl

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
    · have hk' : k < fy.length := by dsimp only [f1] at hk; omega
      simp only [fwd, List.getElem?_cons_succ, List.getElem?_map, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, List.getElem?_eq_getElem hk', Option.map_some]
  constructor
  · simp only [buildVPadWin, List.length_take, List.length_append, List.length_replicate]
    omega
  · intro i hlo hhi
    rw [inCell_vpad_eq]
    by_cases hi : 0 ≤ i
    · -- Right half: `j := pos + i.toNat`
      simp only [cellAt, ite_eq_left hi, buildVPadWin]
      set k := i.toNat
      have hkB : k < B + 1 := by omega
      have hcast : (pos : ℤ) + i = ((pos + k : ℕ) : ℤ) := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hkB, hcast]
      have hnotneg : ¬ ((pos + k : ℕ) : ℤ) < 0 := by omega
      simp only [hnotneg, ↓reduceIte]
      set p_cl := min pos f1
      set r1 := (fwd.drop p_cl).take (B + 1)
      set r2_cnt := min (pos + B + 1) (tot + 1) - max pos f1
      have hr1_len : r1.length = min (B + 1) (f1 - p_cl) := by
        simp only [r1, List.length_take, List.length_drop, hfwd_len]
      by_cases hlt1 : pos + k < f1
      · have hp_eq : p_cl = pos := Nat.min_eq_left (by omega)
        have hk_r1 : k < r1.length := by rw [hr1_len, hp_eq]; omega
        rw [List.getElem?_append_left hk_r1]
        simp only [r1, List.getElem?_take_of_lt hkB, List.getElem?_drop, hp_eq,
          hfwd_get (pos + k) hlt1, Option.getD_some]
        by_cases hpk0 : pos + k = 0
        · simp only [hpk0, Nat.cast_zero, ↓reduceIte]
        · have hne : ((pos + k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpk0
          have hle : ((pos + k : ℕ) : ℤ) ≤ fy.length := by dsimp only [f1] at hlt1; omega
          simp only [hpk0, hne, hle, ↓reduceIte, Int.toNat_natCast]
      · have hk_ge : r1.length ≤ k := by rw [hr1_len]; dsimp only [p_cl]; omega
        have hne : ((pos + k : ℕ) : ℤ) ≠ 0 := by dsimp only [f1] at hlt1; omega
        have hnotle1 : ¬ ((pos + k : ℕ) : ℤ) ≤ fy.length := by dsimp only [f1] at hlt1; omega
        simp only [hne, hnotle1, ↓reduceIte]
        rw [List.getElem?_append_right hk_ge, List.getElem?_replicate]
        have hr1_exact : pos + r1.length = max pos f1 := by
          rw [hr1_len]; dsimp only [p_cl]; omega
        by_cases hle2 : ((pos + k : ℕ) : ℤ) ≤ fy.length + padLen
        · have hk_r2 : k - r1.length < r2_cnt := by dsimp only [r2_cnt, tot]; omega
          simp only [hle2, ↓reduceIte, hk_r2, Option.getD_some]
        · have hk_notr2 : ¬ k - r1.length < r2_cnt := by dsimp only [r2_cnt, tot]; omega
          simp only [hle2, ↓reduceIte, hk_notr2, Option.getD_none]
    · -- Left half: `k := (-i - 1).toNat < B`, coordinate is `(pos : ℤ) - 1 - k`
      simp only [cellAt, ite_eq_right hi, buildVPadWin]
      set k := (-i - 1).toNat
      have hkB : k < B := by omega
      have hcast : (pos : ℤ) + i = (pos : ℤ) - 1 - k := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hkB, hcast]
      set p_cl := min pos f1
      set l0_cnt := min B (pos - (tot + 1))
      set l1_cnt := min (B - l0_cnt) (min pos (tot + 1) - f1)
      set l2 := (rev.drop (f1 - p_cl)).take B
      have hl2_len : l2.length = min B p_cl := by
        simp only [l2, List.length_take, List.length_drop, hrev_len]; dsimp only [p_cl]; omega
      by_cases hneg : (pos : ℤ) - 1 - k < 0
      · -- Coordinate `< 0`: lands in trailing `List.replicate B none`
        simp only [hneg, ↓reduceIte]
        have hk_ge : (List.replicate l0_cnt (none : Option ℕ) ++ List.replicate l1_cnt (some 1) ++
            l2).length ≤ k := by
          simp only [List.length_append, List.length_replicate, hl2_len]
          dsimp only [l0_cnt, l1_cnt, p_cl, f1, tot]; omega
        rw [List.getElem?_append_right hk_ge, List.getElem?_replicate]
        split_ifs <;> rfl
      · -- Nonnegative coordinate `j := pos - 1 - k`
        set j := pos - 1 - k
        have hj_cast : (pos : ℤ) - 1 - k = (j : ℤ) := by omega
        rw [hj_cast]
        have hnotneg : ¬ (j : ℤ) < 0 := by omega
        simp only [hnotneg, ↓reduceIte]
        by_cases hgt_tot : tot < j
        · -- `j > tot`: lands in `List.replicate l0_cnt none`
          have hne0 : (j : ℤ) ≠ 0 := by omega
          have hnot1 : ¬ (j : ℤ) ≤ fy.length := by dsimp only [tot] at hgt_tot; omega
          have hnot2 : ¬ (j : ℤ) ≤ fy.length + padLen := by dsimp only [tot] at hgt_tot; omega
          simp only [hne0, hnot1, hnot2, ↓reduceIte]
          have hk_l0 : k < l0_cnt := by dsimp only [l0_cnt, j]; omega
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate, ite_eq_left hk_l0]
          rfl
        · by_cases hge_f1 : f1 ≤ j
          · -- `f1 ≤ j ≤ tot`: lands in `List.replicate l1_cnt (some 1)`
            have hne0 : (j : ℤ) ≠ 0 := by dsimp only [f1] at hge_f1; omega
            have hnot1 : ¬ (j : ℤ) ≤ fy.length := by dsimp only [f1] at hge_f1; omega
            have hle2 : (j : ℤ) ≤ fy.length + padLen := by dsimp only [tot] at hgt_tot; omega
            simp only [hne0, hnot1, hle2, ↓reduceIte]
            have hk_ge_l0 : l0_cnt ≤ k := by dsimp only [l0_cnt, j]; omega
            have hk_l1 : k - l0_cnt < l1_cnt := by dsimp only [l1_cnt, l0_cnt, j, tot]; omega
            rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp; omega),
              List.length_replicate, List.getElem?_replicate, ite_eq_left hk_l1]
            rfl
          · -- `0 ≤ j < f1`: lands in `l2`!
            have hj_lt : j < f1 := by omega
            have hl01 : l0_cnt + l1_cnt = pos - p_cl := by
              dsimp only [l0_cnt, l1_cnt, p_cl, f1, tot, j] at hneg hge_f1 ⊢; omega
            have hk_l2 : k - (l0_cnt + l1_cnt) < l2.length := by
              rw [hl2_len]; dsimp only [p_cl, j]; omega
            have hlt_pre : k < (List.replicate l0_cnt (none : Option ℕ) ++
                List.replicate l1_cnt (some 1) ++ l2).length := by
              simp only [List.length_append, List.length_replicate]; omega
            have hge_l01 : (List.replicate l0_cnt (none : Option ℕ) ++
                List.replicate l1_cnt (some 1)).length ≤ k := by
              simp only [List.length_append, List.length_replicate]
              dsimp only [p_cl, j] at hl01 ⊢
              omega
            rw [List.getElem?_append_left hlt_pre, List.getElem?_append_right hge_l01]
            simp only [List.length_append, List.length_replicate]
            have hk_sub_B : k - (l0_cnt + l1_cnt) < B := by omega
            have hrev_idx : f1 - p_cl + (k - (l0_cnt + l1_cnt)) < fwd.length := by
              rw [hfwd_len]; dsimp only [p_cl, j] at hl01 ⊢; omega
            simp only [l2, List.getElem?_take_of_lt hk_sub_B, List.getElem?_drop, hrev_eq]
            rw [List.getElem?_reverse hrev_idx]
            have hidx_eq : fwd.length - 1 - (f1 - p_cl + (k - (l0_cnt + l1_cnt))) = j := by
              rw [hfwd_len]; dsimp only [p_cl, j] at hl01 ⊢; omega
            rw [hidx_eq, hfwd_get j hj_lt, Option.getD_some]
            by_cases hj0 : j = 0
            · simp only [hj0, Nat.cast_zero, ↓reduceIte]
            · have hne0 : (j : ℤ) ≠ 0 := by exact_mod_cast hj0
              have hle1 : (j : ℤ) ≤ fy.length := by dsimp only [f1] at hj_lt; omega
              simp only [hj0, hne0, hle1, ↓reduceIte, Int.toNat_natCast]

private def vpadWinTime (q : VPadWinParam × (ℕ × ℕ)) : ℕ :=
  let eQ := encProd encVPadWinParam (encProd encNat encNat)
  (eQ q).length +
    ((encNat q.1.totalLen).length + (encNat q.2.1).length + (encNat q.2.2).length +
      (encNat q.1.framedBits.length).length + 2) ^ 2 + q.2.2 + 1

private lemma buildVPadWin_inO :
    ComputableInO buildVPadWin (encProd encVPadWinParam (encProd encNat encNat)) eTape
      vpadWinTime vpadWinTime := by
  let eQ := encProd encVPadWinParam (encProd encNat encNat)
  let Lnum (q : VPadWinParam × (ℕ × ℕ)) : ℕ :=
    (encNat q.1.totalLen).length + (encNat q.2.1).length + (encNat q.2.2).length +
      (encNat q.1.framedBits.length).length + 2
  have hQB (q : VPadWinParam × (ℕ × ℕ)) :
      (eQ q).length ≤ vpadWinTime q ∧ q.2.2 ≤ vpadWinTime q ∧ 1 ≤ vpadWinTime q ∧
      Lnum q ≤ vpadWinTime q := by
    have hsq : Lnum q ≤ (Lnum q) ^ 2 := Nat.le_self_pow two_ne_zero _
    dsimp only [vpadWinTime, eQ, Lnum] at hsq ⊢
    omega
  have hfy_le (q : VPadWinParam × (ℕ × ℕ)) : q.1.framedBits.length ≤ (eQ q).length := by
    have := encVPadWinParam_framedBits_length_le q.1
    simp only [eQ, length_encProd, encBits_apply] at this ⊢
    omega
  have hfy := encVPadWinParam_framedBits_inO.comp_linear
    (ComputableInO.fst encVPadWinParam (encProd encNat encNat))
  have htot := encVPadWinParam_totalLen_inO.comp_linear
    (ComputableInO.fst encVPadWinParam (encProd encNat encNat))
  have hpos := (ComputableInO.snd encVPadWinParam (encProd encNat encNat)).fst'
  have hB := (ComputableInO.snd encVPadWinParam (encProd encNat encNat)).snd'
  have hf1 : ComputableInO (fun q : VPadWinParam × (ℕ × ℕ) => q.1.framedBits.length + 1) eQ encNat
      (fun q => (eQ q).length) (fun q => (eQ q).length) :=
    (ComputableInO.of_linear ComputableInDegree.natSucc).comp_linear
      (ComputableInO.lengthNat.comp_linear hfy)
  have htot1 : ComputableInO (fun q : VPadWinParam × (ℕ × ℕ) => q.1.totalLen + 1) eQ encNat
      (fun q => (eQ q).length) (fun q => (eQ q).length) :=
    (ComputableInO.of_linear ComputableInDegree.natSucc).comp_linear htot
  have hB1 : ComputableInO (fun q : VPadWinParam × (ℕ × ℕ) => q.2.2 + 1) eQ encNat
      (fun q => (eQ q).length) (fun q => (eQ q).length) :=
    (ComputableInO.of_linear ComputableInDegree.natSucc).comp_linear hB
  have hposB1 : ComputableInO (fun q : VPadWinParam × (ℕ × ℕ) => q.2.1 + q.2.2 + 1) eQ encNat
      (fun q => (eQ q).length) (fun q => (eQ q).length) := by
    have h := (ComputableInO.of_linear ComputableInDegree.natAdd).comp (hpos.prod hB1)
    refine (h.of_enc_eq fun _ => by simp only [Function.comp_apply, Nat.add_assoc]).mono 8
      (fun q => ?_) (fun q => ?_) <;>
      · have h1 := length_encNat_add_le q.2.2 1
        have h2 : (encNat q.2.1).length ≤ (eQ q).length := by
          simp only [eQ, length_encProd]
          omega
        have h3 : (encNat q.2.2).length ≤ (eQ q).length := by
          simp only [eQ, length_encProd]
          omega
        change (eQ q).length + (eQ q).length +
            (encProd encNat encNat (q.2.1, q.2.2 + 1)).length ≤ 8 * ((eQ q).length + 1)
        simp only [length_encProd]
        omega
  have liftE : ∀ {β : Type} {eβ : β ↪ List Bool} {f : VPadWinParam × (ℕ × ℕ) → β},
      ComputableInO f eQ eβ (fun q => (eQ q).length) (fun q => (eQ q).length) →
      ComputableInO f eQ eβ vpadWinTime vpadWinTime :=
    fun hf => hf.mono 1
      (fun q => Nat.le_trans (hQB q).1 (by omega))
      (fun q => Nat.le_trans (hQB q).1 (by omega))
  have compNatBin : ∀ {op : ℕ × ℕ → ℕ} {f g : VPadWinParam × (ℕ × ℕ) → ℕ} {K : ℕ},
      ComputableInO op (encProd encNat encNat) encNat
        (fun p => (encProd encNat encNat p).length) (fun p => (encProd encNat encNat p).length) →
      ComputableInO f eQ encNat vpadWinTime vpadWinTime →
      ComputableInO g eQ encNat vpadWinTime vpadWinTime →
      (∀ q, (encNat (f q)).length ≤ K * Lnum q) →
      (∀ q, (encNat (g q)).length ≤ K * Lnum q) →
      ComputableInO (fun q => op (f q, g q)) eQ encNat vpadWinTime vpadWinTime := by
    intro op f g K hop hf hg hfl hgl
    refine (hop.comp (hf.prod hg)).mono (4 * K + 8) (fun q => ?_) (fun q => ?_) <;>
      · have h1 := hfl q
        have h2 := hgl q
        have h3 := (hQB q).2.2.2
        simp only [length_encProd]
        nlinarith
  have toUnary : ∀ {f : VPadWinParam × (ℕ × ℕ) → ℕ},
      ComputableInO f eQ encNat vpadWinTime vpadWinTime →
      (∀ q, f q ≤ (eQ q).length + q.2.2 + 1) →
      ComputableInO f eQ encUnary vpadWinTime vpadWinTime := by
    intro f hf hbd
    refine (ComputableInO.natToUnary.comp hf).mono 4 (fun q => ?_) (fun q => ?_) <;>
      · obtain ⟨h1, h2, h3, _⟩ := hQB q
        have := hbd q
        omega
  have hL_pos (q : VPadWinParam × (ℕ × ℕ)) : (encNat q.2.1).length ≤ 2 * Lnum q := by
    dsimp only [Lnum]
    omega
  have hL_B (q : VPadWinParam × (ℕ × ℕ)) : (encNat q.2.2).length ≤ 2 * Lnum q := by
    dsimp only [Lnum]
    omega
  have hL_f1 (q : VPadWinParam × (ℕ × ℕ)) :
      (encNat (q.1.framedBits.length + 1)).length ≤ 2 * Lnum q := by
    have := length_encNat_add_le q.1.framedBits.length 1
    dsimp only [Lnum]
    omega
  have hL_tot1 (q : VPadWinParam × (ℕ × ℕ)) :
      (encNat (q.1.totalLen + 1)).length ≤ 2 * Lnum q := by
    have := length_encNat_add_le q.1.totalLen 1
    dsimp only [Lnum]
    omega
  have hL_posB1 (q : VPadWinParam × (ℕ × ℕ)) :
      (encNat (q.2.1 + q.2.2 + 1)).length ≤ 2 * Lnum q := by
    have h1 : (encNat (q.2.1 + (q.2.2 + 1))).length ≤
        max (encNat q.2.1).length (encNat (q.2.2 + 1)).length + 1 := by
      simpa only [length_encNat_eq_size] using Nat.size_add_le_max q.2.1 (q.2.2 + 1)
    have h2 := length_encNat_add_le q.2.2 1
    rw [← Nat.add_assoc] at h1
    dsimp only [Lnum]
    omega
  have hnatSub := ComputableInO.of_linear ComputableInDegree.natSub
  have hp_cl_n := compNatBin (K := 2) natMin_inO (liftE hpos) (liftE hf1) hL_pos hL_f1
  have hp_cl_u := toUnary hp_cl_n fun q =>
    (Nat.min_le_right _ _).trans (Nat.add_le_add_right (hfy_le q) 1 |>.trans (by omega))
  have hf1_sub_p_n := compNatBin (K := 2) hnatSub (liftE hf1) hp_cl_n hL_f1 fun q =>
    (length_encNat_mono (Nat.min_le_right _ _)).trans (hL_f1 q)
  have hf1_sub_p_u := toUnary hf1_sub_p_n fun q => by
    have := hfy_le q
    omega
  have hBU := toUnary (liftE hB) fun _ => by omega
  have hB1U := toUnary (liftE hB1) fun _ => by omega
  have hr2_min := compNatBin (K := 2) natMin_inO (liftE hposB1) (liftE htot1) hL_posB1 hL_tot1
  have hr2_max := compNatBin (K := 2) natMax_inO (liftE hpos) (liftE hf1) hL_pos hL_f1
  have hr2_n := compNatBin (K := 2) hnatSub hr2_min hr2_max
    (fun q => (length_encNat_mono (Nat.min_le_left _ _)).trans (hL_posB1 q))
    (fun q => by
      by_cases h : q.2.1 ≤ q.1.framedBits.length + 1
      · rw [Nat.max_eq_right h]
        exact hL_f1 q
      · rw [Nat.max_eq_left (by omega)]
        exact hL_pos q)
  have hr2_u := toUnary hr2_n fun _ => by omega
  have hpos_sub_tot1 := compNatBin (K := 2) hnatSub (liftE hpos) (liftE htot1) hL_pos hL_tot1
  have hl0_n := compNatBin (K := 2) natMin_inO (liftE hB) hpos_sub_tot1 hL_B fun q =>
    (length_encNat_mono (Nat.sub_le _ _)).trans (hL_pos q)
  have hl0_u := toUnary hl0_n fun _ => by omega
  have hB_sub_l0 := compNatBin (K := 2) hnatSub (liftE hB) hl0_n hL_B fun q =>
    (length_encNat_mono (Nat.min_le_left _ _)).trans (hL_B q)
  have hmin_pt := compNatBin (K := 2) natMin_inO (liftE hpos) (liftE htot1) hL_pos hL_tot1
  have hpt_sub_f1 := compNatBin (K := 2) hnatSub hmin_pt (liftE hf1)
    (fun q => (length_encNat_mono (Nat.min_le_left _ _)).trans (hL_pos q)) hL_f1
  have hl1_n := compNatBin (K := 2) natMin_inO hB_sub_l0 hpt_sub_f1
    (fun q => (length_encNat_mono (Nat.sub_le _ _)).trans (hL_B q))
    (fun q => (length_encNat_mono (Nat.sub_le _ _)).trans
      ((length_encNat_mono (Nat.min_le_left _ _)).trans (hL_pos q)))
  have hl1_u := toUnary hl1_n fun _ => by omega
  have hcode_len (l : List Bool) :
      (encList eSym (l.map fun b => some (eBit b + 1))).length ≤ 15 * l.length := by
    have h := length_encList_eSym_le (B := 2) (l := l.map fun b => some (eBit b + 1)) fun o ho => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ho
      cases b <;> decide
    rw [List.length_map] at h
    omega
  have hrep_none_len (n : ℕ) :
      (encList eSym (List.replicate n (none : Option ℕ))).length ≤ 7 * n := by
    have h := length_encList_eSym_le (B := 0)
      (l := List.replicate n (none : Option ℕ)) fun o ho => by
      obtain rfl := List.eq_of_mem_replicate ho
      rfl
    rw [List.length_replicate] at h
    omega
  have hrep_one_len (n : ℕ) : (encList eSym (List.replicate n (some 1))).length ≤ 15 * n := by
    have h := length_encList_eSym_le (B := 2) (l := List.replicate n (some 1)) fun o ho => by
      obtain rfl := List.eq_of_mem_replicate ho
      decide
    rw [List.length_replicate] at h
    omega
  have hsome0_len : (encList eSym [some 0]).length = 3 := by decide
  have htake_drop_le (l : List (Option ℕ)) (a b : ℕ) :
      (encList eSym ((l.drop a).take b)).length ≤ (encList eSym l).length :=
    (length_encList_take_le eSym _ _).trans (length_encList_sublist eSym (List.drop_sublist _ _))
  have h2e (q : VPadWinParam × (ℕ × ℕ)) :
      (eQ q).length + (eQ q).length ≤ 4 * (vpadWinTime q + 1) := by
    have := (hQB q).1
    omega
  have hfwd : ComputableInO (fun q : VPadWinParam × (ℕ × ℕ) =>
      (some 0 :: q.1.framedBits.map fun b => some (eBit b + 1) : List (Option ℕ))) eQ (encList eSym)
      vpadWinTime vpadWinTime :=
    (((ComputableInO.const (encIn := eQ) (encMid := encList eSym) [some 0]).listAppend'
      (codeBits_inO.comp_linear hfy)).of_enc_eq fun _ => rfl).mono 4 h2e h2e
  have hrev : ComputableInO (fun q : VPadWinParam × (ℕ × ℕ) =>
      ((q.1.framedBits.reverse.map fun b => some (eBit b + 1)) ++ [some 0] : List (Option ℕ)))
      eQ (encList eSym) vpadWinTime vpadWinTime :=
    (((codeBits_inO.comp_linear
        (ComputableInDegree.bitsReverse.inO_one.comp_linear hfy)).listAppend'
      (ComputableInO.const (encIn := eQ) (encMid := encList eSym) [some 0])).of_enc_eq
      fun _ => rfl).mono 4 h2e h2e
  have hfwd_e (q : VPadWinParam × (ℕ × ℕ)) :
      (encList eSym (some 0 :: q.1.framedBits.map fun b => some (eBit b + 1))).length ≤
        20 * vpadWinTime q := by
    have h1 := hcode_len q.1.framedBits
    have h2 := hfy_le q
    obtain ⟨hq, _, h1t, _⟩ := hQB q
    have h3 : (encList eSym ([some 0] ++ q.1.framedBits.map fun b => some (eBit b + 1))).length =
        (encList eSym [some 0]).length +
          (encList eSym (q.1.framedBits.map fun b => some (eBit b + 1))).length := by
      simp only [encList_append, List.length_append]
    rw [List.singleton_append, hsome0_len] at h3
    omega
  have hrev_e (q : VPadWinParam × (ℕ × ℕ)) :
      (encList eSym ((q.1.framedBits.reverse.map fun b => some (eBit b + 1)) ++ [some 0])).length ≤
        20 * vpadWinTime q := by
    have h1 := hcode_len q.1.framedBits.reverse
    rw [List.length_reverse] at h1
    have h2 := hfy_le q
    obtain ⟨hq, _, h1t, _⟩ := hQB q
    rw [encList_append, List.length_append, hsome0_len]
    omega
  have listUnaryOp : ∀ {op : List (Option ℕ) × ℕ → List (Option ℕ)}
      {f : VPadWinParam × (ℕ × ℕ) → List (Option ℕ)} {k : VPadWinParam × (ℕ × ℕ) → ℕ} {K : ℕ},
      ComputableInO op (encProd (encList eSym) encUnary) (encList eSym)
        (fun p => (encProd (encList eSym) encUnary p).length)
        (fun p => (encProd (encList eSym) encUnary p).length) →
      ComputableInO f eQ (encList eSym) vpadWinTime vpadWinTime →
      ComputableInO k eQ encUnary vpadWinTime vpadWinTime →
      (∀ q, (encList eSym (f q)).length ≤ K * vpadWinTime q) →
      (∀ q, k q ≤ K * vpadWinTime q) →
      ComputableInO (fun q => op (f q, k q)) eQ (encList eSym) vpadWinTime vpadWinTime := by
    intro op f k K hop hf hk hfl hkl
    refine (hop.comp (hf.prod hk)).mono (8 * K + 8) (fun q => ?_) (fun q => ?_) <;>
      · have h1 := hfl q
        have h2 := hkl q
        simp only [length_encProd, encUnary_apply, List.length_replicate]
        nlinarith
  have listApp : ∀ {f g : VPadWinParam × (ℕ × ℕ) → List (Option ℕ)} {K : ℕ},
      ComputableInO f eQ (encList eSym) vpadWinTime vpadWinTime →
      ComputableInO g eQ (encList eSym) vpadWinTime vpadWinTime →
      (∀ q, (encList eSym (f q)).length ≤ K * vpadWinTime q) →
      (∀ q, (encList eSym (g q)).length ≤ K * vpadWinTime q) →
      ComputableInO (fun q => f q ++ g q) eQ (encList eSym) vpadWinTime vpadWinTime := by
    intro f g K hf hg hfl hgl
    refine (hf.listAppend' hg).mono (4 * K + 8) (fun q => ?_) (fun q => ?_) <;>
      · have h1 := hfl q
        have h2 := hgl q
        nlinarith
  have hdropOp := (ComputableInDegree.dropUnary eSym).inO_one
  have htakeOp := (ComputableInDegree.takeUnary eSym).inO_one
  have hB1_T (q : VPadWinParam × (ℕ × ℕ)) : q.2.2 + 1 ≤ 20 * vpadWinTime q := by
    obtain ⟨_, hB, h1t, _⟩ := hQB q
    omega
  have hB_T (q : VPadWinParam × (ℕ × ℕ)) : q.2.2 ≤ 20 * vpadWinTime q := by
    have := (hQB q).2.1
    omega
  have hB1_le (q : VPadWinParam × (ℕ × ℕ)) : q.2.2 + 1 ≤ 2 * vpadWinTime q := by
    obtain ⟨_, hB, h1t, _⟩ := hQB q
    omega
  have hrepComp : ∀ {op : ℕ → List (Option ℕ)} {k : VPadWinParam × (ℕ × ℕ) → ℕ},
      ComputableInO op encUnary (encList eSym) id id →
      ComputableInO k eQ encUnary vpadWinTime vpadWinTime →
      (∀ q, k q ≤ 2 * vpadWinTime q) →
      ComputableInO (fun q => op (k q)) eQ (encList eSym) vpadWinTime vpadWinTime := by
    intro op k hop hk hbd
    refine (hop.comp hk).mono 4 (fun q => ?_) (fun q => ?_) <;>
      · have := hbd q
        dsimp only [id]
        omega
  -- Build `right`
  have hr1_d := listUnaryOp (K := 20) hdropOp hfwd hp_cl_u hfwd_e fun q => by
    have := hfy_le q
    obtain ⟨hq, _, h1t, _⟩ := hQB q
    omega
  have hr1 := listUnaryOp (K := 20) htakeOp hr1_d hB1U
    (fun q => (length_encList_sublist eSym (List.drop_sublist _ _)).trans (hfwd_e q)) hB1_T
  have hr2_rep := hrepComp wcRepSomeOne_inO hr2_u fun q => by
    have := hB1_le q
    omega
  have hr1_e (q : VPadWinParam × (ℕ × ℕ)) :
      (encList eSym (((some 0 :: q.1.framedBits.map fun b => some (eBit b + 1)).drop
        (min q.2.1 (q.1.framedBits.length + 1))).take (q.2.2 + 1))).length ≤
        30 * vpadWinTime q :=
    (htake_drop_le _ _ _).trans ((hfwd_e q).trans (by omega))
  have hr2_e (q : VPadWinParam × (ℕ × ℕ)) :
      (encList eSym (List.replicate (min (q.2.1 + q.2.2 + 1) (q.1.totalLen + 1) -
        max q.2.1 (q.1.framedBits.length + 1)) (some 1))).length ≤ 30 * vpadWinTime q := by
    have h1 := hrep_one_len (min (q.2.1 + q.2.2 + 1) (q.1.totalLen + 1) -
      max q.2.1 (q.1.framedBits.length + 1))
    have h2 := hB1_le q
    omega
  have hright_pre := listApp (K := 30) hr1 hr2_rep hr1_e hr2_e
  have hright := listUnaryOp (K := 60) htakeOp hright_pre hB1U
    (fun q => by
      dsimp only
      rw [encList_append, List.length_append]
      have := hr1_e q
      have := hr2_e q
      omega)
    (fun q => (hB1_T q).trans (by omega))
  -- Build `left`
  have hl0_rep := hrepComp repNone_inO hl0_u fun q =>
    (Nat.min_le_left _ _).trans ((hQB q).2.1.trans (by omega))
  have hl1_rep := hrepComp wcRepSomeOne_inO hl1_u fun q =>
    ((Nat.min_le_left _ _).trans (Nat.sub_le _ _)).trans ((hQB q).2.1.trans (by omega))
  have hl2_d := listUnaryOp (K := 20) hdropOp hrev hf1_sub_p_u hrev_e fun q => by
    have := hfy_le q
    obtain ⟨hq, _, h1t, _⟩ := hQB q
    omega
  have hl2 := listUnaryOp (K := 20) htakeOp hl2_d hBU
    (fun q => (length_encList_sublist eSym (List.drop_sublist _ _)).trans (hrev_e q)) hB_T
  have hlB_rep := hrepComp repNone_inO hBU fun q => (hQB q).2.1.trans (by omega)
  have hl0_e (q : VPadWinParam × (ℕ × ℕ)) :
      (encList eSym (List.replicate (min q.2.2 (q.2.1 - (q.1.totalLen + 1)))
        (none : Option ℕ))).length ≤ 20 * vpadWinTime q :=
    (hrep_none_len _).trans (Nat.mul_le_mul_left 7 ((Nat.min_le_left _ _).trans (hQB q).2.1)
      |>.trans (by omega))
  have hl1_e (q : VPadWinParam × (ℕ × ℕ)) :
      (encList eSym (List.replicate (min (q.2.2 - min q.2.2 (q.2.1 - (q.1.totalLen + 1)))
        (min q.2.1 (q.1.totalLen + 1) - (q.1.framedBits.length + 1))) (some 1))).length ≤
        20 * vpadWinTime q :=
    (hrep_one_len _).trans (Nat.mul_le_mul_left 15
      (((Nat.min_le_left _ _).trans (Nat.sub_le _ _)).trans (hQB q).2.1) |>.trans (by omega))
  have hl2_e (q : VPadWinParam × (ℕ × ℕ)) :
      (encList eSym ((((q.1.framedBits.reverse.map fun b => some (eBit b + 1)) ++ [some 0]).drop
        (q.1.framedBits.length + 1 - min q.2.1 (q.1.framedBits.length + 1))).take q.2.2)).length ≤
        40 * vpadWinTime q :=
    (htake_drop_le _ _ _).trans ((hrev_e q).trans (by omega))
  have hlB_e (q : VPadWinParam × (ℕ × ℕ)) :
      (encList eSym (List.replicate q.2.2 (none : Option ℕ))).length ≤ 80 * vpadWinTime q :=
    (hrep_none_len _).trans (Nat.mul_le_mul_left 7 (hQB q).2.1 |>.trans (by omega))
  have hl01 := listApp (K := 20) hl0_rep hl1_rep hl0_e hl1_e
  have hl01_e (q : VPadWinParam × (ℕ × ℕ)) :
      (encList eSym (List.replicate (min q.2.2 (q.2.1 - (q.1.totalLen + 1))) (none : Option ℕ) ++
        List.replicate (min (q.2.2 - min q.2.2 (q.2.1 - (q.1.totalLen + 1)))
          (min q.2.1 (q.1.totalLen + 1) - (q.1.framedBits.length + 1))) (some 1))).length ≤
        40 * vpadWinTime q := by
    rw [encList_append, List.length_append]
    have := hl0_e q
    have := hl1_e q
    omega
  have hl012 := listApp (K := 40) hl01 hl2 hl01_e hl2_e
  have hl012_e (q : VPadWinParam × (ℕ × ℕ)) :
      (encList eSym (List.replicate (min q.2.2 (q.2.1 - (q.1.totalLen + 1))) (none : Option ℕ) ++
        List.replicate (min (q.2.2 - min q.2.2 (q.2.1 - (q.1.totalLen + 1)))
          (min q.2.1 (q.1.totalLen + 1) - (q.1.framedBits.length + 1))) (some 1) ++
        (((q.1.framedBits.reverse.map fun b => some (eBit b + 1)) ++ [some 0]).drop
          (q.1.framedBits.length + 1 - min q.2.1 (q.1.framedBits.length + 1))).take q.2.2)).length ≤
        80 * vpadWinTime q := by
    rw [encList_append, List.length_append]
    have := hl01_e q
    have := hl2_e q
    omega
  have hleft_pre := listApp (K := 80) hl012 hlB_rep hl012_e hlB_e
  have hleft := listUnaryOp (K := 160) htakeOp hleft_pre hBU
    (fun q => by
      dsimp only
      rw [encList_append, List.length_append]
      have := hl012_e q
      have := hlB_e q
      omega)
    (fun q => (hB_T q).trans (by omega))
  -- Assemble `Tape` `⟨0, left, right⟩`
  have h0 := liftE (ComputableInO.const (encIn := eQ) (encMid := encIntUnary) (0 : ℤ))
  have htape := (h0.prod (hleft.prod hright)).of_enc_eq (encOut := eTape) (g := buildVPadWin)
    fun _ => rfl
  exact htape.mono 8 (fun _ => by omega) (fun _ => by omega)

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
      simp only [Function.comp_apply, pow_succ]; ring)).mono (8 * k + 16)
      (fun n => ?_) (fun n => ?_) <;>
      · have := hlen n; simp only [length_encProd]; nlinarith

/-- Scaled binary clock `2 ^ k * pow2CeilClock E D |z|`, computable in linear time `O(|z|)`. -/
theorem pow2CeilClock_mul_twoPow_inO (k E D : ℕ) :
    ComputableInO (fun z : List Bool => 2 ^ k * pow2CeilClock E D z.length) encBits encNat
      (fun z => z.length) (fun z => z.length) :=
  (natMulTwoPow_inO k).comp_linear (pow2CeilClock_inO E D)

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
    have hV_pad : ComputableInO (fun p : List Bool × List Bool => V (undelimit p.1, p.2))
        (encProd encBits encBits) encBool
        (fun p => (encProd encBits encBits p).length)
        (fun p => (encProd encBits encBits p).length) :=
      hV_inO.comp_linear (((ComputableInO.fst encBits encBits).undelimit'.prod
        (ComputableInO.snd encBits encBits)).mono
        (T' := fun p => (encProd encBits encBits p).length)
        (S' := fun p => (encProd encBits encBits p).length) 2
        (fun _ => by omega) (fun _ => by omega))
    exact setOf_exists_mem_NTIME (t := id) (C := 8) ComputableInO.lengthUnary hV_pad
      fun x w hw => by simp only [encBits_apply, length_encProd, hw, id_eq]; omega
  have hApad_compl : A_padᶜ ∈ TISP encBits t s := compl_mem_TISP (hNTISP hApad_NT)
  obtain ⟨c_M, ⟨k, State, hfin, M, hM_comp⟩, -⟩ := mem_TISP_iff_computableInO.mp hApad_compl
  have hFintype : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let k_pad : ℕ := 4 * (c_V + 1) + 4
  have hk_pad : 4 * (c_V + 1) ≤ 2 ^ k_pad := by
    have h1 := Nat.lt_two_pow_self (n := k_pad)
    have h2 : k_pad = 4 * (c_V + 1) + 4 := rfl
    omega
  let padLen (z : List Bool) : ℕ := 2 ^ k_pad * pow2CeilClock E D z.length
  let ι (z : List Bool) : List Bool := delimit z ++ List.replicate (padLen z) false
  let P (z : List Bool) : VPadWinParam := ⟨delimit z, (delimit z).length + padLen z⟩
  have hclk_ge_len (n : ℕ) : n + 1 ≤ pow2CeilClock E D n := by
    have h1 : (n + 1) ^ D ≤ (pow2CeilClock E D n) ^ D :=
      (Nat.pow_le_pow_right (Nat.succ_pos n) hDE).trans (pow_le_pow2CeilClock_pow hD n)
    exact (Nat.pow_le_pow_iff_left hD.ne').mp h1
  have hclk_ge_root (n : ℕ) : powRootFloor E D (n + 1) ≤ pow2CeilClock E D n := by
    have h1 : (powRootFloor E D (n + 1)) ^ D ≤ (pow2CeilClock E D n) ^ D :=
      (powRootFloor_pow_le hD).trans (pow_le_pow2CeilClock_pow hD n)
    exact (Nat.pow_le_pow_iff_left hD.ne').mp h1
  have hclk_pos (n : ℕ) : 1 ≤ pow2CeilClock E D n := by
    have := hclk_ge_len n; omega
  have hpad_ge (z : List Bool) :
      c_V * (powRootFloor E D (z.length + 1) + 1) + c_V ≤ (ι z).length := by
    have h1 := hclk_ge_root z.length
    have h2 := hclk_pos z.length
    have h3 : (ι z).length = (delimit z).length + 2 ^ k_pad * pow2CeilClock E D z.length := by
      simp only [ι, padLen, List.length_append, List.length_replicate]
    have h4 : 4 * (c_V + 1) * pow2CeilClock E D z.length ≤ 2 ^ k_pad * pow2CeilClock E D z.length :=
      Nat.mul_le_mul_right _ hk_pad
    have h8 : c_V * powRootFloor E D (z.length + 1) ≤ c_V * pow2CeilClock E D z.length :=
      Nat.mul_le_mul_left c_V h1
    have h9 : c_V ≤ c_V * pow2CeilClock E D z.length := Nat.le_mul_of_pos_right c_V h2
    have h10 : 4 * (c_V + 1) * pow2CeilClock E D z.length =
        4 * (c_V * pow2CeilClock E D z.length) + 4 * pow2CeilClock E D z.length := by ring
    have h11 : c_V * (powRootFloor E D (z.length + 1) + 1) =
        c_V * powRootFloor E D (z.length + 1) + c_V := by ring
    omega
  have hind_eq (z : List Bool) : indicator A_padᶜ (ι z) = indicator Aᶜ z := by
    have hmem : ι z ∈ A_pad ↔ z ∈ A := by
      have hunf : undelimit (ι z) = z := undelimit_delimit_append _ _
      simp only [A_pad, Set.mem_ofPred_eq, hunf]
      exact (hV_iff z (ι z).length (hpad_ge z)).symm
    by_cases hz : z ∈ A
    · have h1 : ι z ∈ A_pad := hmem.mpr hz
      simp [indicator, hz, h1]
    · have h1 : ι z ∉ A_pad := fun h => hz (hmem.mp h)
      simp [indicator, hz, h1]
  have hP_inO : ComputableInO P encBits encVPadWinParam
      (fun z => z.length) (fun z => z.length) := by
    have hfr := ComputableInO.delimit' (ComputableInO.of_eq (encIn := encBits) (encMid := encBits)
      fun _ => rfl)
    have hflen := ComputableInO.lengthNat.comp_linear hfr
    have hpad := (natMulTwoPow_inO k_pad).comp_linear (pow2CeilClock_inO E D)
    have htot := (ComputableInO.of_linear ComputableInDegree.natAdd).comp (hflen.prod hpad)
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
          have h3 : (encNat (pow2CeilClock E D z.length)).length ≤
              (E * (z.length + 1).size + D - 1) / D + 2 := by
            rw [length_encNat_eq_size, pow2CeilClock, Nat.size_le]
            exact Nat.pow_lt_pow_right (by omega) (by omega)
          have h4 : (E * (z.length + 1).size + D - 1) / D ≤ E * (z.length + 1) + 1 := by
            have hdiv : (E * (z.length + 1).size + D - 1) / D ≤ E * (z.length + 1).size + 1 := by
              refine Nat.div_le_of_le_mul ?_
              have hmul : 1 * (E * (z.length + 1).size) ≤ D * (E * (z.length + 1).size) :=
                Nat.mul_le_mul_right _ hD
              rw [Nat.mul_add, Nat.mul_one]
              omega
            exact hdiv.trans (Nat.add_le_add_right (Nat.mul_le_mul_left E (Nat.size_le_self _)) 1)
          have h2' : (encNat (2 ^ k_pad * pow2CeilClock E D z.length)).length =
              (encNat (padLen z)).length := rfl
          simp only [Function.comp_apply, encBits_apply, length_encProd, h2']
          nlinarith
    exact (encVPadWinParam_mk_inO hfr htot_lin).mono 4
      (fun _ => by simp only [encBits_apply]; omega)
      (fun _ => by simp only [encBits_apply]; omega)
  have hι_pow (z : List Bool) :
      ((ι z).length + 1) ^ D ≤ (2 ^ k_pad + 4) ^ D * 2 ^ (E + 2 * D) * (z.length + 1) ^ E := by
    have hlen : (ι z).length + 1 ≤ (2 ^ k_pad + 4) * pow2CeilClock E D z.length := by
      have h1 := hclk_ge_len z.length
      simp only [ι, padLen, List.length_append, length_delimit, List.length_replicate]
      nlinarith
    calc ((ι z).length + 1) ^ D
        ≤ ((2 ^ k_pad + 4) * pow2CeilClock E D z.length) ^ D := Nat.pow_le_pow_left hlen D
      _ = (2 ^ k_pad + 4) ^ D * (pow2CeilClock E D z.length) ^ D := mul_pow _ _ _
      _ ≤ (2 ^ k_pad + 4) ^ D * (2 ^ (E + 2 * D) * (z.length + 1) ^ E) :=
          Nat.mul_le_mul_left _ (pow2CeilClock_pow_le E D z.length)
      _ = _ := by ring
  let C_ι : ℕ := (2 ^ k_pad + 4) ^ D * 2 ^ (E + 2 * D) + 1
  have hι_len (z : List Bool) : (ι z).length ≤ C_ι * (z.length + 1) ^ E := by
    have h1 : (ι z).length + 1 ≤ ((ι z).length + 1) ^ D := Nat.le_self_pow hD.ne' _
    have h2 := h1.trans (hι_pow z)
    dsimp only [C_ι]
    nlinarith [Nat.one_le_pow E (z.length + 1) (Nat.succ_pos z.length)]
  let C_T : ℕ := ((c_M * 2) ^ q * (C + 1)) ^ D * C_ι ^ p + 1
  let C_S : ℕ := ((c_M * 2) ^ q * (C + 1)) ^ D * C_ι ^ r_sp + 1
  have hPow (f : ℕ → ℕ) (exp : ℕ) (hf : ∀ m, f m ^ q ≤ C * (m + 1) ^ exp) (z : List Bool) :
      (c_M * (f (ι z).length + 1)) ^ (D * q) ≤
        (((c_M * 2) ^ q * (C + 1)) ^ D * C_ι ^ exp + 1) * (z.length + 1) ^ (E * exp) := by
    rw [Nat.mul_comm D q, pow_mul]
    calc ((c_M * (f (ι z).length + 1)) ^ q) ^ D
        ≤ (((c_M * 2) ^ q * (C + 1)) * ((ι z).length + 1) ^ exp) ^ D :=
          Nat.pow_le_pow_left (scaled_succ_pow_le (hf (ι z).length)) D
      _ = ((c_M * 2) ^ q * (C + 1)) ^ D * (((ι z).length + 1) ^ D) ^ exp := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm exp D, pow_mul]
      _ ≤ ((c_M * 2) ^ q * (C + 1)) ^ D * (C_ι * (z.length + 1) ^ E) ^ exp :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((hι_pow z).trans
            (Nat.mul_le_mul_right _ (by dsimp only [C_ι]; omega))) exp)
      _ = ((c_M * 2) ^ q * (C + 1)) ^ D * C_ι ^ exp * (z.length + 1) ^ (E * exp) := by
          rw [mul_pow C_ι, ← pow_mul, ← mul_assoc]
      _ ≤ (((c_M * 2) ^ q * (C + 1)) ^ D * C_ι ^ exp + 1) * (z.length + 1) ^ (E * exp) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hT_a (z : List Bool) :
      (c_M * (t (ι z).length + 1)) ^ (D * q) ≤ C_T * (z.length + 1) ^ (E * p) :=
    hPow t p ht z
  have hS_a (z : List Bool) :
      (c_M * (s (ι z).length + 1)) ^ (D * q) ≤ C_S * (z.length + 1) ^ (E * r_sp) :=
    hPow s r_sp hs z
  let K_sz : ℕ := 2 * (C_ι + 1) + E + 4
  have htot_sz (z : List Bool) : ((ι z).length + 1).size ≤ K_sz * (z.length.size + 1) := by
    have h1 : (ι z).length + 1 ≤ (C_ι + 1) * (z.length + 1) ^ E + (C_ι + 1) := by
      have := hι_len z
      have := Nat.one_le_pow E (z.length + 1) (Nat.succ_pos z.length)
      nlinarith
    have h2 := (Nat.add_le_add_right (Nat.size_le_size h1) 1).trans
      (size_mul_pow_add_le (C_ι + 1) E z.length)
    have h3 : (2 * (C_ι + 1) + E + 2) * (z.length.size + 1) ≤ K_sz * (z.length.size + 1) :=
      Nat.mul_le_mul_right _ (by dsimp only [K_sz]; omega)
    omega
  let C_0 : ℕ := max (max (max C_ι C_T) C_S) (64 * (K_sz + 4) ^ 2 + 64)
  refine ⟨{
    numTapes := k
    State := State
    fintypeState := hFintype
    eS := eS
    M := M
    π := VPadWinParam
    eP := encVPadWinParam
    P := P
    ι := ι
    buildWin := buildVPadWin
    dLog := 2
    c0 := C_0
    eLen := E
    tA := fun z => c_M * (t (ι z).length + 1)
    sA := fun z => c_M * (s (ι z).length + 1)
    tWin := vpadWinTime
    hP_inO := hP_inO
    hP_len := fun z => by
      have h1 : (encNat ((delimit z).length + padLen z)).length ≤ K_sz * (z.length.size + 1) := by
        have hlen : (delimit z).length + padLen z = (ι z).length := by
          simp only [ι, List.length_append, List.length_replicate]
        rw [hlen, length_encNat_eq_size]
        exact (Nat.size_le_size (Nat.le_succ _)).trans (htot_sz z)
      have h2 : z.length.size + 1 ≤ z.length + 1 := by
        have := Nat.size_le_self z.length
        omega
      have h3 : K_sz * (z.length.size + 1) ≤ K_sz * (z.length + 1) := Nat.mul_le_mul_left _ h2
      have hC : 4 + K_sz + 4 ≤ C_0 := by
        have hsq : K_sz + 4 ≤ (K_sz + 4) ^ 2 := Nat.le_self_pow two_ne_zero _
        have : 64 * (K_sz + 4) ^ 2 + 64 ≤ C_0 := le_max_right _ _
        omega
      rw [length_delimit] at h1
      simp only [encVPadWinParam_apply, encVPadWinParamFields, P, length_encProd, encBits_apply,
        length_delimit]
      have hCmul : (4 + K_sz + 4) * (z.length + 1) ≤ C_0 * (z.length + 1) :=
        Nat.mul_le_mul_right _ hC
      have hexp : (4 + K_sz + 4) * (z.length + 1) =
          4 * z.length + K_sz * (z.length + 1) + 4 * z.length + 8 := by ring
      omega
    hbuildWin_inO := buildVPadWin_inO
    hT_win_honest := fun z pos hpos B => by
      set S := (z.length + B + 2).size + 1
      have hlen_tot : (P z).totalLen = (ι z).length := by
        simp only [P, ι, List.length_append, List.length_replicate]
      have hsz_mono : z.length.size + 1 ≤ S :=
        Nat.add_le_add_right (Nat.size_le_size (by omega)) 1
      have hB_sz : (encNat B).length ≤ S := by
        rw [length_encNat_eq_size]
        exact (Nat.size_le_size (by omega)).trans (Nat.le_succ _)
      have hfy_sz : (encNat (P z).framedBits.length).length ≤ 2 * S := by
        have h1 : (P z).framedBits.length = 2 * z.length + 1 := by simp only [P, length_delimit]
        rw [h1, length_encNat_eq_size]
        have h2 : (2 * z.length + 1).size ≤ z.length.size + 2 := by
          rw [Nat.size_le, pow_add]
          have := Nat.lt_size_self z.length
          omega
        omega
      have htot_e : (encNat (P z).totalLen).length ≤ K_sz * S := by
        rw [hlen_tot, length_encNat_eq_size]
        exact ((Nat.size_le_size (Nat.le_succ _)).trans (htot_sz z)).trans
          (Nat.mul_le_mul_left _ hsz_mono)
      have hpos_e : (encNat pos).length ≤ K_sz * S := by
        rw [length_encNat_eq_size]
        exact ((Nat.size_le_size hpos).trans (htot_sz z)).trans (Nat.mul_le_mul_left _ hsz_mono)
      have h1_S : 1 ≤ S := Nat.succ_pos _
      have hL_le : (encNat (P z).totalLen).length + (encNat pos).length + (encNat B).length +
          (encNat (P z).framedBits.length).length + 2 ≤ (2 * K_sz + 5) * S := by
        have hexp : (2 * K_sz + 5) * S = K_sz * S + K_sz * S + S + 2 * S + 2 * S := by ring
        omega
      have hL_sq : ((encNat (P z).totalLen).length + (encNat pos).length + (encNat B).length +
          (encNat (P z).framedBits.length).length + 2) ^ 2 ≤ (2 * K_sz + 5) ^ 2 * S ^ 2 :=
        (Nat.pow_le_pow_left hL_le 2).trans_eq (mul_pow _ _ _)
      have hsq1 : S ≤ S ^ 2 := Nat.le_self_pow two_ne_zero _
      have h1_S2 : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ h1_S
      have htot_S2 : (encNat (P z).totalLen).length ≤ K_sz * S ^ 2 :=
        htot_e.trans (Nat.mul_le_mul_left _ hsq1)
      have hpos_S2 : (encNat pos).length ≤ K_sz * S ^ 2 :=
        hpos_e.trans (Nat.mul_le_mul_left _ hsq1)
      have hB_S2 : (encNat B).length ≤ S ^ 2 := hB_sz.trans hsq1
      have heQ_le : (encProd encVPadWinParam (encProd encNat encNat) (P z, pos, B)).length ≤
          16 * (z.length + 1) + (4 * K_sz + 8) * S ^ 2 := by
        have hp1 : (encProd encVPadWinParam (encProd encNat encNat) (P z, pos, B)).length =
            2 * (2 * (P z).framedBits.length + 1 + (encNat (P z).totalLen).length) + 1 +
              (2 * (encNat pos).length + 1 + (encNat B).length) := by
          simp only [encVPadWinParam_apply, encVPadWinParamFields, length_encProd, encBits_apply]
        have hfy1 : (P z).framedBits.length = 2 * z.length + 1 := by simp only [P, length_delimit]
        have hexp : (4 * K_sz + 8) * S ^ 2 =
            2 * (K_sz * S ^ 2) + 2 * (K_sz * S ^ 2) + S ^ 2 + 7 * S ^ 2 := by ring
        rw [hp1, hfy1, hexp]
        omega
      have hB_le_term : B + 1 ≤ (B + 1) * S ^ 2 := Nat.le_mul_of_pos_right _ h1_S2
      have hsq_le_B : S ^ 2 ≤ (B + 1) * S ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos B)
      have hC_ge : 64 * (K_sz + 4) ^ 2 + 64 ≤ C_0 := le_max_right _ _
      have hcoef : (4 * K_sz + 8) + (2 * K_sz + 5) ^ 2 + 1 ≤ 64 * (K_sz + 4) ^ 2 + 64 := by
        nlinarith
      dsimp only [vpadWinTime]
      have hm1 : (4 * K_sz + 8) * S ^ 2 ≤ (4 * K_sz + 8) * ((B + 1) * S ^ 2) :=
        Nat.mul_le_mul_left _ hsq_le_B
      have hm2 : (2 * K_sz + 5) ^ 2 * S ^ 2 ≤ (2 * K_sz + 5) ^ 2 * ((B + 1) * S ^ 2) :=
        Nat.mul_le_mul_left _ hsq_le_B
      have hexp2 : ((4 * K_sz + 8) + (2 * K_sz + 5) ^ 2 + 1) * ((B + 1) * S ^ 2) =
          (4 * K_sz + 8) * ((B + 1) * S ^ 2) + (2 * K_sz + 5) ^ 2 * ((B + 1) * S ^ 2) +
            (B + 1) * S ^ 2 := by ring
      have hsum : (encProd encVPadWinParam (encProd encNat encNat) (P z, pos, B)).length +
          ((encNat (P z).totalLen).length + (encNat pos).length + (encNat B).length +
            (encNat (P z).framedBits.length).length + 2) ^ 2 + B + 1 ≤
          16 * (z.length + 1) +
            ((4 * K_sz + 8) + (2 * K_sz + 5) ^ 2 + 1) * ((B + 1) * S ^ 2) := by
        rw [hexp2]
        omega
      have h16 : 16 ≤ C_0 := (by omega : 16 ≤ 64 * (K_sz + 4) ^ 2 + 64).trans hC_ge
      have hfin_le : 16 * (z.length + 1) +
          ((4 * K_sz + 8) + (2 * K_sz + 5) ^ 2 + 1) * ((B + 1) * S ^ 2) ≤
          C_0 * ((z.length + 1) + (B + 1) * S ^ 2) := by
        have ha : 16 * (z.length + 1) ≤ C_0 * (z.length + 1) := Nat.mul_le_mul_right _ h16
        have hb : ((4 * K_sz + 8) + (2 * K_sz + 5) ^ 2 + 1) * ((B + 1) * S ^ 2) ≤
            C_0 * ((B + 1) * S ^ 2) :=
          Nat.mul_le_mul_right _ (hcoef.trans hC_ge)
        rw [Nat.mul_add C_0]
        omega
      exact hsum.trans hfin_le
    hbuildWin_cells := buildVPadWin_cells
    hbuildWin_spec := fun z pos _ B => buildVPadWin_spec (delimit z) (padLen z) pos B
    hι_len := fun z => (hι_len z).trans (Nat.mul_le_mul_right _
      ((le_max_left C_ι C_T).trans ((le_max_left _ C_S).trans (le_max_left _ _))))
    hM := fun z => by
      have h := hM_comp (ι z)
      simp only [encBits_apply, encBool_apply, hind_eq z] at h
      exact h
    hT_a := fun z => (hT_a z).trans (Nat.mul_le_mul_right _
      ((le_max_right C_ι C_T).trans ((le_max_left _ C_S).trans (le_max_left _ _))))
    hS_a := fun z => (hS_a z).trans (Nat.mul_le_mul_right _
      ((le_max_right _ C_S).trans (le_max_left _ _)))
  }⟩

end Cslib.Complexity


