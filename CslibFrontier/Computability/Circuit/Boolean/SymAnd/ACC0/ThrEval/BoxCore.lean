/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.MatrixBoundary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity box, reusable `fastBox` combinators, and Stage 0 `MultiTapeTM` certificates

Defines the shared linear-times-polynomial complexity envelope (`fastLen`, `fastWidth`, `fastBox`)
for all non-MatMul stages of `fastEval`, proves reusable streaming/radix/gather/zipWith combinators
under `fastBox`, certifies polynomial-time leaf subroutines (`evalHalfHi`, `evalHalfLo`, `keyBits`,
`checkPrefixGe`, `evalBndCand`, `evalIntLTFCodeBits`), and proves native `ComputableInO`
certificates for Stage 0 (`scanMeta`, `inFastRegime`, `evalParamsOf`).

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.maxGateEnc`, `.fastLen`, `.fastWidth`, `.fastBox`:
  shared linear-length and poly-width complexity envelope for `fastEval`.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.metaW`: width scale for the initial `scanMeta` pass.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.computableInO_inFastRegime`: native `ComputableInO`
  certificate for the regime check `inFastRegime`.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.box_evalParamsOf`: `fastBox` certificate for
  `evalParamsOf`.
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd.ThrEval

open Finset Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! #### 4.1 Complexity box (`fastLen`, `fastWidth`, `fastBox`) and unconditional size lemmas -/

/-- Maximum binary encoding length across all gate lists in `x.gates`. -/
@[expose] def maxGateEnc (x : SymAndThrInstance) : ℕ :=
  listMax (fun g => (encList encIntLTFCode g).length) x.gates

/-- Linear length scale for the three fast-evaluation stages on `x`. -/
@[expose] def fastLen (x : SymAndThrInstance) : ℕ :=
  let p := evalParamsOf x
  p.N₁ * p.N₁ + p.lTot * (p.N₁ + p.N₂ * (p.bucketSz + 1)) + p.N₁ * (p.M + p.dIn) +
    p.M * p.N₂ + (betaTableOf x).length + (matPOf x).length + 1

/-- Width / bit-length scale for all per-record operations in `fastEval x`. -/
@[expose] def fastWidth (x : SymAndThrInstance) : ℕ :=
  let p := evalParamsOf x
  x.n + p.K + p.W + (fastLen x).size + (encSymAndThrInstance x).length.size + maxGateEnc x +
    p.K * (fastLen x).size +
    listMax (fun β => (encNat β).length) (betaTableOf x) +
    listMax (fun z => (encIntBin z).length) (matPOf x) + 1

/-- Shared linear-times-polynomial envelope for every non-MatMul stage of `fastEval`. -/
abbrev fastBox (d : ℕ) (x : SymAndThrInstance) : ℕ :=
  linearPolyBox (encSymAndThrInstance x).length (fastLen x) (fastWidth x) d

private theorem listMax_eq_foldl_map {α : Type*} (f : α → ℕ) (l : List α) :
    listMax f l = (l.map f).foldl max 0 := by
  have h : ∀ (acc : ℕ) (xs : List ℕ), max acc (xs.foldr max 0) = xs.foldl max acc := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons a t ih => simp only [List.foldr_cons, List.foldl_cons, ← ih, max_assoc]
  simpa only [listMax, Nat.zero_max] using h 0 (l.map f)

private theorem ltfBits_le_encIntLTFCode (L : IntLTFCode) :
    ltfBits L ≤ (encIntLTFCode L).length := by
  have ht : L.threshold.natAbs.size + 1 ≤ (encIntLTFCode L).length := by
    rw [← length_encIntBin]; exact encIntLTFCode_threshold_length_le L
  have hw : listMax (fun w : ℤ => w.natAbs.size + 1) L.weights ≤ (encIntLTFCode L).length :=
    listMax_le fun w hw => by
      rw [← length_encIntBin]
      exact (length_le_encList_of_mem encIntBin hw).trans (encIntLTFCode_weights_length_le L)
  exact max_le ht hw

private theorem gate_K_W_le_maxGateEnc (x : SymAndThrInstance) :
    x.maxFanIn ≤ maxGateEnc x ∧ x.maxWeightBits ≤ maxGateEnc x := by
  refine ⟨listMax_le fun g hg => ?_, listMax_le fun g hg => listMax_le fun L hL => ?_⟩
  · exact (length_le_length_encList encIntLTFCode g).trans
      (le_listMax (f := fun g => (encList encIntLTFCode g).length) hg)
  · exact (ltfBits_le_encIntLTFCode L).trans
      ((length_le_encList_of_mem encIntLTFCode hL).trans
        (le_listMax (f := fun g => (encList encIntLTFCode g).length) hg))

theorem maxGateEnc_le_enc (x : SymAndThrInstance) :
    maxGateEnc x ≤ (encSymAndThrInstance x).length :=
  listMax_le fun _ hg =>
    (length_le_encList_of_mem (encList encIntLTFCode) hg).trans
      (encSymAndThrInstance_gates_length_le x)

theorem length_gates_le_enc (x : SymAndThrInstance) :
    x.gates.length ≤ (encSymAndThrInstance x).length :=
  (length_le_length_encList (encList encIntLTFCode) x.gates).trans
    (encSymAndThrInstance_gates_length_le x)

private theorem lTot_le_enc (x : SymAndThrInstance) :
    (x.gates.map List.length).sum ≤ (encSymAndThrInstance x).length := by
  have h1 : ∀ gs : List (List IntLTFCode),
      (gs.map List.length).sum ≤ (encList (encList encIntLTFCode) gs).length := by
    intro gs; induction gs with
    | nil => simp
    | cons g rest ih =>
      simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_delimit]
      have := length_le_length_encList encIntLTFCode g
      omega
  exact (h1 x.gates).trans (encSymAndThrInstance_gates_length_le x)

theorem fastLen_dom (x : SymAndThrInstance) :
    let p := evalParamsOf x
    2 ^ x.n ≤ fastLen x ∧ x.n < fastLen x ∧ p.N₁ ≤ fastLen x ∧ p.N₂ ≤ fastLen x ∧
    p.M ≤ fastLen x ∧ p.K ≤ fastLen x ∧ p.lTot ≤ fastLen x ∧ p.dIn ≤ fastLen x ∧
    p.bucketSz ≤ fastLen x ∧ p.N₁ * p.N₁ ≤ fastLen x ∧ p.lTot * p.N₁ ≤ fastLen x ∧
    p.lTot * p.N₂ ≤ fastLen x ∧ p.lTot * p.N₂ * p.bucketSz ≤ fastLen x ∧
    p.N₁ * p.M ≤ fastLen x ∧ p.N₁ * p.dIn ≤ fastLen x ∧ p.M * p.N₂ ≤ fastLen x := by
  have hN1 := evalParams_N1_pos x
  have hN2 := evalParams_N2_pos x
  have hN21 := evalParams_N2_le_N1 x
  have h2n := evalParams_N1_mul_N2 x
  have h2n_le : 2 ^ x.n ≤ (evalParamsOf x).N₁ * (evalParamsOf x).N₁ :=
    h2n ▸ Nat.mul_le_mul_left (evalParamsOf x).N₁ hN21
  have hK_le : (evalParamsOf x).K ≤ (evalParamsOf x).lTot := by
    rw [evalParams_K x, evalParams_lTot x]
    exact listMax_le fun g hg => List.le_sum_of_mem (List.mem_map_of_mem hg)
  have hbk_le : (evalParamsOf x).bucketSz ≤ (evalParamsOf x).N₁ := by
    dsimp only [evalParamsOf]
    have hBp : 0 < max 1 ((scanMeta x).M * (scanMeta x).K) :=
      lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    have hle : 2 ^ ((x.n + 1) / 2) ≤
        2 ^ ((x.n + 1) / 2) * max 1 ((scanMeta x).M * (scanMeta x).K) :=
      Nat.le_mul_of_pos_right _ hBp
    refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
    rw [Nat.mul_succ, Nat.mul_comm (max _ _)]; omega
  have hN1_sq : (evalParamsOf x).N₁ ≤ (evalParamsOf x).N₁ * (evalParamsOf x).N₁ :=
    Nat.le_mul_of_pos_right _ hN1
  have hL1 : (evalParamsOf x).lTot ≤
      (evalParamsOf x).lTot *
        ((evalParamsOf x).N₁ + (evalParamsOf x).N₂ * ((evalParamsOf x).bucketSz + 1)) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hLN1 : (evalParamsOf x).lTot * (evalParamsOf x).N₁ ≤
      (evalParamsOf x).lTot *
        ((evalParamsOf x).N₁ + (evalParamsOf x).N₂ * ((evalParamsOf x).bucketSz + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hLN2 : (evalParamsOf x).lTot * (evalParamsOf x).N₂ ≤
      (evalParamsOf x).lTot *
        ((evalParamsOf x).N₁ + (evalParamsOf x).N₂ * ((evalParamsOf x).bucketSz + 1)) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have hLN2b : (evalParamsOf x).lTot * (evalParamsOf x).N₂ * (evalParamsOf x).bucketSz ≤
      (evalParamsOf x).lTot *
        ((evalParamsOf x).N₁ + (evalParamsOf x).N₂ * ((evalParamsOf x).bucketSz + 1)) := by
    have : (evalParamsOf x).lTot * (evalParamsOf x).N₂ * (evalParamsOf x).bucketSz =
        (evalParamsOf x).lTot * ((evalParamsOf x).N₂ * (evalParamsOf x).bucketSz) := by ring
    rw [this]; exact Nat.mul_le_mul_left _ (by nlinarith)
  have hNM : (evalParamsOf x).N₁ * (evalParamsOf x).M ≤
      (evalParamsOf x).N₁ * ((evalParamsOf x).M + (evalParamsOf x).dIn) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hND : (evalParamsOf x).N₁ * (evalParamsOf x).dIn ≤
      (evalParamsOf x).N₁ * ((evalParamsOf x).M + (evalParamsOf x).dIn) :=
    Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hM_le : (evalParamsOf x).M ≤ (evalParamsOf x).N₁ * (evalParamsOf x).M :=
    Nat.le_mul_of_pos_left _ hN1
  have hD_le : (evalParamsOf x).dIn ≤ (evalParamsOf x).N₁ * (evalParamsOf x).dIn :=
    Nat.le_mul_of_pos_left _ hN1
  have hxn : x.n < 2 ^ x.n := Nat.lt_two_pow_self
  dsimp only [fastLen]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem size_fastLen_pos (x : SymAndThrInstance) : 0 < (fastLen x).size :=
  Nat.size_pos.mpr (by dsimp only [fastLen]; omega)

theorem size_fastLen_add_one (x : SymAndThrInstance) :
    (fastLen x + 1).size ≤ (fastLen x).size + 1 := by
  have hpos := size_fastLen_pos x
  have h1s : (1 : ℕ).size = 1 := by decide
  have h := Nat.size_add_le_max (fastLen x) 1
  omega

theorem size_B_le_fastWidth (x : SymAndThrInstance) :
    (evalParamsOf x).B.size ≤ 2 * (fastLen x).size + 1 := by
  have hd := fastLen_dom x
  have hB : (evalParamsOf x).B ≤ fastLen x * fastLen x + 1 := by
    have hM : (evalParamsOf x).M ≤ fastLen x := hd.2.2.2.2.1
    have hK : (evalParamsOf x).K ≤ fastLen x := hd.2.2.2.2.2.1
    have hmul := Nat.mul_le_mul hM hK
    have hBeq : (evalParamsOf x).B = max 1 ((evalParamsOf x).M * (evalParamsOf x).K) := rfl
    omega
  have h1 := (Nat.size_le_size hB).trans (Nat.size_add_le_max _ _)
  have h2 := Nat.size_mul_le (fastLen x) (fastLen x)
  have hpos := size_fastLen_pos x
  have h1s : (1 : ℕ).size = 1 := by decide
  omega

theorem encNat_le_fastWidth {f : SymAndThrInstance → ℕ} (hf : ∀ x, f x ≤ fastLen x) :
    (fun x => (encNat (f x)).length) ≼ fastWidth :=
  ⟨1, fun x => by
    dsimp only
    rw [length_encNat_eq_size]
    have := Nat.size_le_size (hf x)
    dsimp only [fastWidth]; omega⟩

theorem natSize_le_of_bigO_fastLen {f : SymAndThrInstance → ℕ} {c : ℕ}
    (hc : ∀ x, f x ≤ c * (fastLen x + 1)) (x : SymAndThrInstance) :
    (f x).size ≤ (c + 2) * (fastWidth x + 1) := by
  have h1 := (Nat.size_le_size (hc x)).trans (Nat.size_mul_le c (fastLen x + 1))
  have h2 := size_fastLen_add_one x
  have h3 := Nat.size_le_self c
  have h4 : c ≤ c * (fastWidth x + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos _)
  have h5 : (fastLen x).size + 1 ≤ 2 * (fastWidth x + 1) := by dsimp only [fastWidth]; omega
  rw [Nat.add_mul]
  omega

theorem encNat_bigO_fastWidth {f : SymAndThrInstance → ℕ} (hf : f ≼ fastLen) :
    (fun x => (encNat (f x)).length) ≼ fastWidth := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨c + 2, fun x => ?_⟩
  dsimp only
  rw [length_encNat_eq_size]
  exact natSize_le_of_bigO_fastLen hc x

theorem encNat_mem_range_le {nFn : SymAndThrInstance → ℕ}
    (hle : ∀ x, nFn x ≤ fastLen x) :
    ∀ x, ∀ idx ∈ List.range (nFn x), (encNat idx).length ≤ 1 * (fastWidth x + 1) := by
  intro x idx hi
  rw [length_encNat_eq_size]
  have := Nat.size_le_size ((List.mem_range.mp hi).le.trans (hle x))
  dsimp only [fastWidth]; omega

theorem encNat_mem_div_range_le {nFn dFn : SymAndThrInstance → ℕ}
    (hle : ∀ x, nFn x ≤ fastLen x) :
    ∀ x, ∀ v ∈ (List.range (nFn x)).map (fun idx => idx / dFn x),
      (encNat v).length ≤ 1 * (fastWidth x + 1) := by
  intro x v hv
  obtain ⟨idx, hi, rfl⟩ := List.mem_map.mp hv
  rw [length_encNat_eq_size]
  have := Nat.size_le_size
    ((Nat.div_le_self idx (dFn x)).trans ((List.mem_range.mp hi).le.trans (hle x)))
  dsimp only [fastWidth]; omega

theorem encNat_mem_mod_range_le {nFn dFn : SymAndThrInstance → ℕ}
    (hle : ∀ x, nFn x ≤ fastLen x) :
    ∀ x, ∀ v ∈ (List.range (nFn x)).map (fun idx => idx % dFn x),
      (encNat v).length ≤ 1 * (fastWidth x + 1) := by
  intro x v hv
  obtain ⟨idx, hi, rfl⟩ := List.mem_map.mp hv
  rw [length_encNat_eq_size]
  have := Nat.size_le_size
    ((Nat.mod_le idx (dFn x)).trans ((List.mem_range.mp hi).le.trans (hle x)))
  dsimp only [fastWidth]; omega

theorem enc_getD_mem_le {α : Type*} {encA : α ↪ List Bool} {dflt : α}
    {L : SymAndThrInstance → List α} {c : ℕ}
    (hdflt : (encA dflt).length ≤ c)
    (hmem : ∀ x, ∀ a ∈ L x, (encA a).length ≤ c * (fastWidth x + 1)) :
    ∀ x i, (encA ((L x).getD i dflt)).length ≤ c * (fastWidth x + 1) := by
  intro x i
  rcases List.getD_mem_or (L x) i dflt with hm | h0
  · exact hmem x _ hm
  · rw [h0]
    exact hdflt.trans (Nat.le_mul_of_pos_right c (Nat.succ_pos _))

theorem range_len_bigO {f : SymAndThrInstance → ℕ} (hf : ∀ x, f x ≤ fastLen x) :
    (fun x => (List.range (f x)).length) ≼ fastLen :=
  ⟨1, fun x => by dsimp only; rw [List.length_range]; have := hf x; omega⟩

private theorem length_encEvalParams_le (x : SymAndThrInstance) :
    (encEvalParams (evalParamsOf x)).length ≤ 30 * (fastWidth x + 1) := by
  have hd := fastLen_dom x
  have hB : (encNat (evalParamsOf x).B).length ≤ 2 * (fastLen x).size + 1 := by
    rw [length_encNat_eq_size]; exact size_B_le_fastWidth x
  have hn : (evalParamsOf x).n = x.n := evalParams_n x
  have hn1 : (evalParamsOf x).n₁ ≤ x.n + 1 := by dsimp only [evalParamsOf]; omega
  have hn2 : (evalParamsOf x).n₂ ≤ x.n := by dsimp only [evalParamsOf]; omega
  have hsz {m : ℕ} (hm : m ≤ fastLen x) : (encNat m).length ≤ (fastLen x).size := by
    rw [length_encNat_eq_size]; exact Nat.size_le_size hm
  have hN1 := hsz hd.2.2.1; have hN2 := hsz hd.2.2.2.1; have hM := hsz hd.2.2.2.2.1
  have hL := hsz hd.2.2.2.2.2.2.1; have hD := hsz hd.2.2.2.2.2.2.2.1
  have hbk := hsz hd.2.2.2.2.2.2.2.2.1
  have henc : (encEvalParams (evalParamsOf x)).length ≤
      2 * (evalParamsOf x).n + 2 * (evalParamsOf x).n₁ + 2 * (evalParamsOf x).n₂ +
      2 * (encNat (evalParamsOf x).N₁).length + 2 * (encNat (evalParamsOf x).N₂).length +
      2 * (encNat (evalParamsOf x).M).length + 2 * (evalParamsOf x).K +
      2 * (evalParamsOf x).W + 2 * (encNat (evalParamsOf x).B).length +
      2 * (encNat (evalParamsOf x).lTot).length + 2 * (encNat (evalParamsOf x).dIn).length +
      (encNat (evalParamsOf x).bucketSz).length + 12 := by
    enc_len [encEvalParams_apply, encEvalParamsFields, encUnary_apply, List.length_replicate]
  dsimp only [fastWidth]
  omega

theorem size_evalHalf_le_of_enc {n₂ a b : ℕ} {L : IntLTFCode} {M : ℕ}
    (hL : (encIntLTFCode L).length ≤ M) :
    (encIntBin (evalHalfHi n₂ L a)).length ≤ 2 * M + 2 ∧
    (encIntBin (evalHalfLo n₂ L b)).length ≤ 2 * M + 3 := by
  have hzip_sz (ws : List ℤ) (bs : List Bool) (hsub : ∀ w ∈ ws, w ∈ L.weights) :
      ((ws.zip bs).map fun (p : ℤ × Bool) => if p.2 then p.1 else 0).sum.natAbs.size ≤
        M + ws.length.size := by
    have hmem : ∀ z ∈ (ws.zip bs).map fun (p : ℤ × Bool) => if p.2 then p.1 else 0,
        z.natAbs.size ≤ M := by
      intro z hz
      obtain ⟨⟨w, bit⟩, hzb, rfl⟩ := List.mem_map.mp hz
      cases bit
      · simp
      · simp only [↓reduceIte]
        have hw : w ∈ L.weights := hsub w (List.of_mem_zip hzb).1
        have := ((length_le_encList_of_mem encIntBin hw).trans
          (encIntLTFCode_weights_length_le L)).trans hL
        rw [length_encIntBin] at this; omega
    have h1 := Int.size_natAbs_sum_le hmem
    have hlen : ((ws.zip bs).map fun (p : ℤ × Bool) => if p.2 then p.1 else 0).length ≤
        ws.length := by simp
    exact h1.trans (Nat.add_le_add_left (Nat.size_le_size hlen) M)
  have hwl : L.weights.length ≤ M :=
    (length_le_length_encList encIntBin L.weights).trans
      ((encIntLTFCode_weights_length_le L).trans hL)
  have hhi := (hzip_sz (L.weights.drop n₂) (Nat.bits a) fun w h => List.mem_of_mem_drop h).trans
    (Nat.add_le_add_left ((Nat.size_le_size (by simp; omega)).trans (Nat.size_le_self M)) M)
  have hlo_s := (hzip_sz (L.weights.take n₂) (Nat.bits b) fun w h => List.mem_of_mem_take h).trans
    (Nat.add_le_add_left ((Nat.size_le_size (by simp; omega)).trans (Nat.size_le_self M)) M)
  have ht : L.threshold.natAbs.size ≤ M := by
    have := (encIntLTFCode_threshold_length_le L).trans hL
    rw [length_encIntBin] at this; omega
  have hlo := (Int.size_natAbs_sub_le L.threshold
    (((L.weights.take n₂).zip (Nat.bits b)).map fun (p : ℤ × Bool) => if p.2 then p.1 else 0).sum)
  dsimp only [evalHalfHi, evalHalfLo]
  rw [length_encIntBin, length_encIntBin]
  omega

private theorem baseBEncode_eq_foldl_reverse (B : ℕ) (v : List ℕ) :
    baseBEncode B v = v.reverse.foldl (fun acc d => acc * B + d) 0 := by
  induction v with
  | nil => rfl
  | cons d ds ih =>
    simp only [baseBEncode, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih]
    ring

private theorem checkTupleGe_eq_foldl (B σ : ℕ) (βs : List ℕ) :
    checkTupleGe B σ βs =
      (βs.foldl (fun st β => (st.1 / B, st.2 && decide (β ≤ st.1 % B))) (σ, true)).2 := by
  have h : ∀ (σ : ℕ) (acc : Bool) (l : List ℕ),
      (l.foldl (fun st β => (st.1 / B, st.2 && decide (β ≤ st.1 % B))) (σ, acc)).2 =
        (acc && checkTupleGe B σ l) := by
    intro σ acc l
    induction l generalizing σ acc with
    | nil => simp [checkTupleGe]
    | cons β rest ih => simp only [List.foldl_cons, checkTupleGe, ih, Bool.and_assoc]
  simpa using (h σ true βs).symm

theorem size_baseBEncode_le (B : ℕ) (v : List ℕ) (M : ℕ)
    (hv : ∀ d ∈ v, d.size ≤ M) :
    (baseBEncode B v).size ≤ v.length * (B.size + M + 1) := by
  suffices ∀ (acc : ℕ) (l : List ℕ), (∀ d ∈ l, d.size ≤ M) →
      (l.foldl (fun a d => a * B + d) acc).size ≤ acc.size + l.length * (B.size + M + 1) by
    rw [baseBEncode_eq_foldl_reverse]
    simpa only [Nat.size_zero, Nat.zero_add, List.length_reverse] using
      this 0 v.reverse fun d hd => hv d (List.mem_reverse.mp hd)
  intro acc l
  induction l generalizing acc with
  | nil => intro _; simp
  | cons d rest ih =>
    intro hl
    have hd := hl d List.mem_cons_self
    have hstep : (acc * B + d).size ≤ acc.size + B.size + M + 1 := by
      have h1 := Nat.size_add_le_max (acc * B) d
      have h2 := Nat.size_mul_le acc B
      omega
    have hr := ih (acc * B + d) fun u hu => hl u (List.mem_cons_of_mem _ hu)
    simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem log2_fastLen_le_fastWidth {m : SymAndThrInstance → ℕ} (hm : m ≼ fastLen) :
    (fun x => Nat.log2 (m x + 1)) ≼ fastWidth := by
  obtain ⟨c, hc⟩ := hm
  refine ⟨c + 2, fun x => ?_⟩
  have h1 : m x + 1 ≤ (c + 1) * (fastLen x + 1) := by have := hc x; nlinarith
  have h2 := Nat.log2_le_size (m x + 1)
  have h3 := (Nat.size_le_size h1).trans (Nat.size_mul_le (c + 1) (fastLen x + 1))
  have h4 := size_fastLen_add_one x
  have hcs : (c + 1).size ≤ c + 1 := Nat.size_le_self _
  have hc_mul : c + 1 ≤ (c + 1) * (fastWidth x + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hfs : (fastLen x).size + 1 ≤ fastWidth x + 1 := by dsimp only [fastWidth]; omega
  have hsplit : (c + 2) * (fastWidth x + 1) = (c + 1) * (fastWidth x + 1) + (fastWidth x + 1) := by
    ring
  dsimp only; omega

theorem listMax_fastWidth {α : Type*} {L : SymAndThrInstance → List α} {f : α → ℕ}
    {c : ℕ} (hmem : ∀ x, ∀ a ∈ L x, f a ≤ c * (fastWidth x + 1)) :
    (fun x => listMax f (L x)) ≼ fastWidth :=
  ⟨c, fun x => listMax_le (hmem x)⟩

/-! #### 4.2 Reusable `fastBox` combinators -/

theorem box_evalParams_sz :
    (fun x => (encEvalParams (evalParamsOf x)).length) ≼ fastWidth :=
  ⟨30, length_encEvalParams_le⟩

theorem box_const {α : Type} {encA : α ↪ List Bool} (a : α) :
    ComputableInO (fun _ : SymAndThrInstance => a) encSymAndThrInstance encA
      (fastBox 1) (fastBox 1) :=
  (ComputableInO.constZero a).weaken BigOLe.linearPolyBox_base (BigOLe.of_le fun _ => Nat.zero_le _)

theorem box_n :
    ComputableInO SymAndThrInstance.n encSymAndThrInstance encNat (fastBox 1) (fastBox 1) :=
  encSymAndThrInstance_n_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

theorem box_gates :
    ComputableInO SymAndThrInstance.gates encSymAndThrInstance (encList (encList encIntLTFCode))
      (fastBox 1) (fastBox 1) :=
  encSymAndThrInstance_gates_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

theorem box_poly {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {d₁ : ℕ} {g : SymAndThrInstance → α} {h : α → β}
    (hg : ComputableInO g encSymAndThrInstance encA (fastBox d₁) (fastBox d₁))
    (hh : ComputableInPolyTime h encA encB)
    (hbd : (fun x => (encA (g x)).length) ≼ fastWidth) :
    ∃ d, ComputableInO (fun x => h (g x)) encSymAndThrInstance encB (fastBox d) (fastBox d) := by
  obtain ⟨dh, _, hdeg⟩ := hh.exists_degree
  exact ⟨_, computableInO_comp_polyBox hg hdeg.inO (hbd.add (BigOLe.const 1 fastWidth))⟩

theorem box_listRange {d₁ : ℕ} {nFn : SymAndThrInstance → ℕ}
    (hn : ComputableInO nFn encSymAndThrInstance encNat (fastBox d₁) (fastBox d₁))
    (hle : nFn ≼ fastLen) (hsz : (fun x => (encNat (nFn x)).length) ≼ fastWidth) :
    ∃ d, ComputableInO (fun x => List.range (nFn x)) encSymAndThrInstance (encList encNat)
      (fastBox d) (fastBox d) := by
  obtain ⟨dr, hr⟩ := computableInO_listRange
  let D := max d₁ dr
  have hst : (fun x => fastBox d₁ x + (nFn x + 1) * ((encNat (nFn x)).length + 1) ^ dr) ≼
      fastBox D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (le_max_left _ _)).add
      (BigOLe.mul_pow_linearPolyBox (hle.add (BigOLe.const 1 fastLen))
        (hsz.add (BigOLe.const 1 fastWidth)) (le_max_right _ _))
  exact ⟨D, (hr.comp hn).weaken hst hst⟩

theorem box_listRange_le {d₁ : ℕ} {nFn : SymAndThrInstance → ℕ}
    (hn : ComputableInO nFn encSymAndThrInstance encNat (fastBox d₁) (fastBox d₁))
    (hle : ∀ x, nFn x ≤ fastLen x) :
    ∃ d, ComputableInO (fun x => List.range (nFn x)) encSymAndThrInstance (encList encNat)
      (fastBox d) (fastBox d) :=
  box_listRange hn ⟨1, fun x => by have := hle x; omega⟩ (encNat_le_fastWidth hle)

private theorem box_streamWith_cost {σ α : Type}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {dP dL dm : ℕ}
    {pFn : SymAndThrInstance → σ} {LFn : SymAndThrInstance → List α}
    (hP_sz : (fun x => (encS (pFn x)).length) ≼ fastWidth)
    (hL_len : (fun x => (LFn x).length) ≼ fastLen)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ LFn x, (encA a).length ≤ c * (fastWidth x + 1)) :
    (fun x => fastBox (max dP dL) x +
      ((encProd encS (encList encA) (pFn x, LFn x)).length +
        ((LFn x).length + 1) *
          ((encS (pFn x)).length + listMax (fun a => (encA a).length) (LFn x) + 1) ^ dm)) ≼
      fastBox (max (max (max dP dL) dm) 1) := by
  obtain ⟨c, hc⟩ := hL_mem
  let D := max (max (max dP dL) dm) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hpair : (fun x => (encProd encS (encList encA) (pFn x, LFn x)).length) ≼ fastBox D :=
    (BigOLe.of_le fun x => by enc_len).trans
      (((BigOLe.width_linearPolyBox hP_sz hD1).const_mul 2).add
        ((BigOLe.encList_linearPolyBox encA hL_len ⟨c, hc⟩ hD1).add (BigOLe.const 1 _)))
  exact (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
    (hpair.add (BigOLe.mul_pow_linearPolyBox (hL_len.add (BigOLe.const 1 fastLen))
      ((hP_sz.add (listMax_fastWidth hc)).add (BigOLe.const 1 fastWidth)) (by omega)))

theorem box_streamMapWith {σ α β : Type}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {dP dL : ℕ} {pFn : SymAndThrInstance → σ} {LFn : SymAndThrInstance → List α} {f : σ × α → β}
    (hP : ComputableInO pFn encSymAndThrInstance encS (fastBox dP) (fastBox dP))
    (hL : ComputableInO LFn encSymAndThrInstance (encList encA) (fastBox dL) (fastBox dL))
    (hf : ComputableInPolyTime f (encProd encS encA) encB)
    (hP_sz : (fun x => (encS (pFn x)).length) ≼ fastWidth)
    (hL_len : (fun x => (LFn x).length) ≼ fastLen)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ LFn x, (encA a).length ≤ c * (fastWidth x + 1)) :
    ∃ d, ComputableInO (fun x => (LFn x).map fun a => f (pFn x, a))
      encSymAndThrInstance (encList encB) (fastBox d) (fastBox d) := by
  obtain ⟨dm, hm⟩ := computableInO_streamMapWith f hf
  have hst := box_streamWith_cost (dP := dP) (dL := dL) (dm := dm) hP_sz hL_len hL_mem
  exact ⟨_, (hm.comp (computableInO_prod_box hP hL)).weaken hst hst⟩

theorem box_streamFlatMapWith {σ α β : Type}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {dP dL : ℕ} {pFn : SymAndThrInstance → σ} {LFn : SymAndThrInstance → List α}
    {f : σ × α → List β}
    (hP : ComputableInO pFn encSymAndThrInstance encS (fastBox dP) (fastBox dP))
    (hL : ComputableInO LFn encSymAndThrInstance (encList encA) (fastBox dL) (fastBox dL))
    (hf : ComputableInPolyTime f (encProd encS encA) (encList encB))
    (hP_sz : (fun x => (encS (pFn x)).length) ≼ fastWidth)
    (hL_len : (fun x => (LFn x).length) ≼ fastLen)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ LFn x, (encA a).length ≤ c * (fastWidth x + 1)) :
    ∃ d, ComputableInO (fun x => (LFn x).flatMap fun a => f (pFn x, a))
      encSymAndThrInstance (encList encB) (fastBox d) (fastBox d) := by
  obtain ⟨dm, hm⟩ := computableInO_streamFlatMapWith f hf
  have hst := box_streamWith_cost (dP := dP) (dL := dL) (dm := dm) hP_sz hL_len hL_mem
  exact ⟨_, (hm.comp (computableInO_prod_box hP hL)).weaken hst hst⟩

theorem box_listMap_getD {β : Type} {encB : β ↪ List Bool}
    {dT dQ : ℕ} (dflt : β) {tabFn : SymAndThrInstance → List β} {qFn : SymAndThrInstance → List ℕ}
    (hT : ComputableInO tabFn encSymAndThrInstance (encList encB) (fastBox dT) (fastBox dT))
    (hQ : ComputableInO qFn encSymAndThrInstance (encList encNat) (fastBox dQ) (fastBox dQ))
    (hT_len : (fun x => (tabFn x).length) ≼ fastLen)
    (hT_mem : ∃ c, ∀ x, ∀ b ∈ tabFn x, (encB b).length ≤ c * (fastWidth x + 1))
    (hQ_len : (fun x => (qFn x).length) ≼ fastLen)
    (hQ_mem : ∃ c, ∀ x, ∀ i ∈ qFn x, (encNat i).length ≤ c * (fastWidth x + 1)) :
    ∃ d, ComputableInO (fun x => (qFn x).map fun idx => (tabFn x).getD idx dflt)
      encSymAndThrInstance (encList encB) (fastBox d) (fastBox d) := by
  obtain ⟨dg, hg⟩ := computableInO_listMap_getD encB
  obtain ⟨cT, hcT⟩ := hT_mem; obtain ⟨cQ, hcQ⟩ := hQ_mem
  let D := max (max (max (max 1 dT) dQ) dg) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hlen : (fun x => (tabFn x).length + (qFn x).length) ≼ fastLen := hT_len.add hQ_len
  have hpair : (fun x => (encProd (encProd encB (encList encB)) (encList encNat)
      ((dflt, tabFn x), qFn x)).length) ≼ fastBox D :=
    (BigOLe.of_le fun x => by enc_len).trans
      (((BigOLe.const (4 * (encB dflt).length + 3) _).add
        ((BigOLe.encList_linearPolyBox encB hT_len ⟨cT, hcT⟩ hD1).const_mul 2)).add
        (BigOLe.encList_linearPolyBox encNat hQ_len ⟨cQ, hcQ⟩ hD1))
  have hW : (fun x => Nat.log2 ((tabFn x).length + (qFn x).length + 1) + (encB dflt).length +
      listMax (fun b => (encB b).length) (tabFn x) +
      listMax (fun i => (encNat i).length) (qFn x) + 1) ≼ fastWidth :=
    ((((log2_fastLen_le_fastWidth hlen).add (BigOLe.const (encB dflt).length fastWidth)).add
      (listMax_fastWidth hcT)).add (listMax_fastWidth hcQ)).add (BigOLe.const 1 fastWidth)
  have hst : (fun x => fastBox (max (max 1 dT) dQ) x +
      ((encProd (encProd encB (encList encB)) (encList encNat) ((dflt, tabFn x), qFn x)).length +
        ((tabFn x).length + (qFn x).length + 1) *
          (Nat.log2 ((tabFn x).length + (qFn x).length + 1) + (encB dflt).length +
            listMax (fun b => (encB b).length) (tabFn x) +
            listMax (fun i => (encNat i).length) (qFn x) + 1) ^ dg)) ≼ fastBox D :=
    (BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)).add
      (hpair.add (BigOLe.mul_pow_linearPolyBox (hlen.add (BigOLe.const 1 fastLen)) hW (by omega)))
  exact ⟨D, (hg.comp
    (computableInO_prod_box (computableInO_prod_box (box_const dflt) hT) hQ)).weaken hst hst⟩

theorem box_listZipWith_cost {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {dz D : ℕ}
    {L1 : SymAndThrInstance → List α} {L2 : SymAndThrInstance → List β}
    (h1_len : (fun x => (L1 x).length) ≼ fastLen)
    (h1_mem : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (fastWidth x + 1))
    (h2_len : (fun x => (L2 x).length) ≼ fastLen)
    (h2_mem : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (fastWidth x + 1))
    (hD1 : 1 ≤ D) (hDz : dz ≤ D) :
    (fun x => (encProd (encList encA) (encList encB) (L1 x, L2 x)).length +
      ((L1 x).length + (L2 x).length + 1) *
        (Nat.log2 ((L1 x).length + (L2 x).length + 1) +
          listMax (fun a => (encA a).length) (L1 x) +
          listMax (fun b => (encB b).length) (L2 x) + 1) ^ dz) ≼ fastBox D := by
  obtain ⟨c1, hc1⟩ := h1_mem
  obtain ⟨c2, hc2⟩ := h2_mem
  have hlen : (fun x => (L1 x).length + (L2 x).length) ≼ fastLen := h1_len.add h2_len
  have hpair : (fun x => (encProd (encList encA) (encList encB) (L1 x, L2 x)).length) ≼ fastBox D :=
    (BigOLe.of_le fun x => by enc_len).trans
      (((BigOLe.encList_linearPolyBox encA h1_len ⟨c1, hc1⟩ hD1).const_mul 2).add
        ((BigOLe.encList_linearPolyBox encB h2_len ⟨c2, hc2⟩ hD1).add (BigOLe.const 1 _)))
  have hW : (fun x => Nat.log2 ((L1 x).length + (L2 x).length + 1) +
      listMax (fun a => (encA a).length) (L1 x) +
      listMax (fun b => (encB b).length) (L2 x) + 1) ≼ fastWidth :=
    (((log2_fastLen_le_fastWidth hlen).add (listMax_fastWidth hc1)).add
      (listMax_fastWidth hc2)).add (BigOLe.const 1 fastWidth)
  exact hpair.add (BigOLe.mul_pow_linearPolyBox (hlen.add (BigOLe.const 1 fastLen)) hW hDz)

theorem box_listZipWith {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {d1 d2 : ℕ} {L1 : SymAndThrInstance → List α} {L2 : SymAndThrInstance → List β} {f : α × β → γ}
    (h1 : ComputableInO L1 encSymAndThrInstance (encList encA) (fastBox d1) (fastBox d1))
    (h2 : ComputableInO L2 encSymAndThrInstance (encList encB) (fastBox d2) (fastBox d2))
    (hf : ComputableInPolyTime f (encProd encA encB) encC)
    (h1_len : (fun x => (L1 x).length) ≼ fastLen)
    (h1_mem : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (fastWidth x + 1))
    (h2_len : (fun x => (L2 x).length) ≼ fastLen)
    (h2_mem : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (fastWidth x + 1)) :
    ∃ d, ComputableInO (fun x => List.zipWith (Function.curry f) (L1 x) (L2 x))
      encSymAndThrInstance (encList encC) (fastBox d) (fastBox d) := by
  obtain ⟨dz, hz⟩ := computableInO_listZipWith f hf
  let D := max (max (max d1 d2) dz) 1
  have h12 : fastBox (max d1 d2) ≼ fastBox D :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)
  have hst := h12.add
    (box_listZipWith_cost (dz := dz) (D := D) h1_len h1_mem h2_len h2_mem (le_max_right _ _)
      (by omega))
  exact ⟨D, (hz.comp (computableInO_prod_box h1 h2)).weaken hst hst⟩

theorem mem_zipWith_ex {α β γ : Type*} {f : α → β → γ} :
    ∀ {l₁ : List α} {l₂ : List β} {c : γ},
      c ∈ List.zipWith f l₁ l₂ → ∃ a ∈ l₁, ∃ b ∈ l₂, f a b = c
  | [], _, _, h => by simp at h
  | _, [], _, h => by simp at h
  | a :: t₁, b :: t₂, c, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
    · obtain ⟨a', ha', b', hb', heq⟩ := mem_zipWith_ex h
      exact ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_cons_of_mem _ hb', heq⟩

theorem box_listZipWith_pair {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {d1 d2 c1 c2 : ℕ} {L1 : SymAndThrInstance → List α} {L2 : SymAndThrInstance → List β}
    (h1 : ComputableInO L1 encSymAndThrInstance (encList encA) (fastBox d1) (fastBox d1))
    (h2 : ComputableInO L2 encSymAndThrInstance (encList encB) (fastBox d2) (fastBox d2))
    (h1_len : (fun x => (L1 x).length) ≼ fastLen)
    (h1_mem : ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c1 * (fastWidth x + 1))
    (h2_len : (fun x => (L2 x).length) ≼ fastLen)
    (h2_mem : ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c2 * (fastWidth x + 1)) :
    (∃ d, ComputableInO (fun x => List.zipWith Prod.mk (L1 x) (L2 x))
      encSymAndThrInstance (encList (encProd encA encB)) (fastBox d) (fastBox d)) ∧
    (∀ x, ∀ q ∈ List.zipWith Prod.mk (L1 x) (L2 x),
      (encProd encA encB q).length ≤ (2 * c1 + c2 + 1) * (fastWidth x + 1)) := by
  refine ⟨box_listZipWith h1 h2 (id' (encIn := encProd encA encB))
      h1_len ⟨c1, h1_mem⟩ h2_len ⟨c2, h2_mem⟩, fun x q hq => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_zipWith_ex hq
  have ha' := h1_mem x a ha
  have hb' := h2_mem x b hb
  rw [length_encProd]
  nlinarith

theorem box_zipWithPar {σ α β γ : Type}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {dP d1 d2 : ℕ} {pFn : SymAndThrInstance → σ}
    {L1 : SymAndThrInstance → List α} {L2 : SymAndThrInstance → List β} {f : σ × (α × β) → γ}
    (hP : ComputableInO pFn encSymAndThrInstance encS (fastBox dP) (fastBox dP))
    (h1 : ComputableInO L1 encSymAndThrInstance (encList encA) (fastBox d1) (fastBox d1))
    (h2 : ComputableInO L2 encSymAndThrInstance (encList encB) (fastBox d2) (fastBox d2))
    (hf : ComputableInPolyTime f (encProd encS (encProd encA encB)) encC)
    (hP_sz : (fun x => (encS (pFn x)).length) ≼ fastWidth)
    (h1_len : (fun x => (L1 x).length) ≼ fastLen)
    (h1_mem : ∃ c, ∀ x, ∀ a ∈ L1 x, (encA a).length ≤ c * (fastWidth x + 1))
    (h2_len : (fun x => (L2 x).length) ≼ fastLen)
    (h2_mem : ∃ c, ∀ x, ∀ b ∈ L2 x, (encB b).length ≤ c * (fastWidth x + 1)) :
    ∃ d, ComputableInO (fun x => List.zipWith (fun a b => f (pFn x, (a, b))) (L1 x) (L2 x))
      encSymAndThrInstance (encList encC) (fastBox d) (fastBox d) := by
  obtain ⟨dz, hz⟩ := box_listZipWith h1 h2 (id' (encIn := encProd encA encB))
    h1_len h1_mem h2_len h2_mem
  obtain ⟨c1, hc1⟩ := h1_mem; obtain ⟨c2, hc2⟩ := h2_mem
  obtain ⟨dm, hm⟩ := box_streamMapWith hP hz hf hP_sz
    ((BigOLe.of_le fun x => by simp only [List.length_zipWith]; exact Nat.min_le_left _ _).trans
      h1_len)
    ⟨2 * c1 + c2 + 1, fun x ⟨a, b⟩ hab => by
      obtain ⟨a', ha', b', hb', heq⟩ := mem_zipWith_ex hab
      cases heq
      have h1' := hc1 x a ha'; have h2' := hc2 x b hb'
      rw [length_encProd]; nlinarith⟩
  exact ⟨dm, hm.of_enc_eq fun x => congrArg (encList encC) (by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp)⟩

theorem box_gatherByKey {α : Type} {encA : α ↪ List Bool} (dflt : α)
    {db dD dQ : ℕ} {bFn : SymAndThrInstance → ℕ}
    {dFn : SymAndThrInstance → List (ℕ × α)} {qFn : SymAndThrInstance → List ℕ}
    (hb : ComputableInO bFn encSymAndThrInstance encNat (fastBox db) (fastBox db))
    (hD : ComputableInO dFn encSymAndThrInstance (encList (encProd encNat encA))
      (fastBox dD) (fastBox dD))
    (hQ : ComputableInO qFn encSymAndThrInstance (encList encNat) (fastBox dQ) (fastBox dQ))
    (hb_le : bFn ≼ fastWidth)
    (hD_len : (fun x => (dFn x).length) ≼ fastLen) (hQ_len : (fun x => (qFn x).length) ≼ fastLen)
    (hMD : ∃ c, ∀ x, ∀ p ∈ dFn x,
      (encNat p.1).length ≤ c * (fastWidth x + 1) ∧ (encA p.2).length ≤ c * (fastWidth x + 1))
    (hMQ : ∃ c, ∀ x, ∀ q ∈ qFn x, (encNat q).length ≤ c * (fastWidth x + 1)) :
    ∃ d, ComputableInO (fun x => gatherByKey (bFn x) dflt (dFn x) (qFn x))
      encSymAndThrInstance (encList encA) (fastBox d) (fastBox d) := by
  obtain ⟨cD, hcD⟩ := hD_len; obtain ⟨cQ, hcQ⟩ := hQ_len
  obtain ⟨c1, hc1⟩ := hMD; obtain ⟨c2, hc2⟩ := hMQ
  let cM := max c1 c2
  obtain ⟨dg, hg⟩ := computableInO_gatherByKey dflt hb hD hQ (M := fun x => cM * (fastWidth x + 1))
    (fun x p hp => ⟨(hc1 x p hp).1.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
      (hc1 x p hp).2.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩)
    (fun x q hq => (hc2 x q hq).trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
  let D := max (max (max db dD) dQ) (dg + 1)
  have hqsz : (fun x => (qFn x).length.size) ≼ fastWidth :=
    ⟨cQ + 2, fun x => natSize_le_of_bigO_fastLen hcQ x⟩
  have hK : (fun x => bFn x + (qFn x).length.size + 1) ≼ fastWidth :=
    (hb_le.add hqsz).add (BigOLe.const 1 fastWidth)
  have hW : (fun x => (encNat (bFn x)).length + (qFn x).length.size +
      cM * (fastWidth x + 1) + 1) ≼ fastWidth :=
    ((((BigOLe.of_le fun x => length_encNat_le_self (bFn x)).trans hb_le).add hqsz).add
      ⟨cM, fun _ => le_rfl⟩).add (BigOLe.const 1 fastWidth)
  have hN : (fun x => (dFn x).length + (qFn x).length + 1) ≼ fastLen :=
    (BigOLe.add ⟨cD, hcD⟩ ⟨cQ, hcQ⟩).add (BigOLe.const 1 fastLen)
  have hbox (d : ℕ) (hd : d ≤ D) : fastBox d ≼ fastBox D :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl hd
  have hmul : (fun x => (bFn x + (qFn x).length.size + 1) *
      (((dFn x).length + (qFn x).length + 1) *
        ((encNat (bFn x)).length + (qFn x).length.size + cM * (fastWidth x + 1) + 1) ^ dg + 1)) ≼
      fastBox D := by
    have h1 : (fun x => (bFn x + (qFn x).length.size + 1) *
        (((dFn x).length + (qFn x).length + 1) *
          ((encNat (bFn x)).length + (qFn x).length.size + cM * (fastWidth x + 1) + 1) ^ dg)) ≼
        fastBox D :=
      (BigOLe.of_le fun x => by
        have hp : (bFn x + (qFn x).length.size + 1) *
            ((encNat (bFn x)).length + (qFn x).length.size + cM * (fastWidth x + 1) + 1) ^ dg ≤
            ((bFn x + (qFn x).length.size + 1) +
              ((encNat (bFn x)).length + (qFn x).length.size + cM * (fastWidth x + 1) + 1)) ^
                (dg + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (Nat.le_add_left _ _) dg)
        calc _ = ((dFn x).length + (qFn x).length + 1) * ((bFn x + (qFn x).length.size + 1) *
              ((encNat (bFn x)).length + (qFn x).length.size + cM * (fastWidth x + 1) + 1) ^ dg) :=
              by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hp).trans
        (BigOLe.mul_pow_linearPolyBox hN (hK.add hW) (by omega))
    exact (BigOLe.of_le fun x => by rw [Nat.mul_add, Nat.mul_one]).trans
      (h1.add (BigOLe.width_linearPolyBox hK (by omega)))
  refine ⟨D, hg.weaken ?_ ?_⟩
  · exact (((BigOLe.linearPolyBox_base.add (hbox db (by omega))).add
      (hbox dD (by omega))).add (hbox dQ (by omega))).add hmul
  · exact (((BigOLe.linearPolyBox_base.add (hbox db (by omega))).add
      (hbox dD (by omega))).add (hbox dQ (by omega))).add
      (BigOLe.mul_pow_linearPolyBox hN hW (by omega))

private def foldEmit {σ α β : Type*} (next : σ × α → σ) (emit : σ × α → List β) :
    σ → List α → List β
  | _, [] => []
  | s, a :: t => emit (s, a) ++ foldEmit next emit (next (s, a)) t

private theorem foldEmit_streamEmit {σ α β : Type} (encB : β ↪ List Bool)
    (next : σ × α → σ) (emit : σ × α → List β) (s : σ) (L : List α) :
    encList encB (foldEmit next emit s L) =
      streamEmit next (fun p => encList encB (emit p)) s L := by
  induction L generalizing s with
  | nil => rfl
  | cons a t ih => simp only [foldEmit, encList_append, streamEmit, ih]

theorem box_streamFold {σ α β : Type}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {dI dL : ℕ} {init : SymAndThrInstance → σ} {elems : SymAndThrInstance → List α}
    {next : σ × α → σ} {emit : σ × α → List β} {g : SymAndThrInstance → List β}
    (hI : ComputableInO init encSymAndThrInstance encS (fastBox dI) (fastBox dI))
    (hL : ComputableInO elems encSymAndThrInstance (encList encA) (fastBox dL) (fastBox dL))
    (hnext : ComputableInPolyTime next (encProd encS encA) encS)
    (hemit : ComputableInPolyTime emit (encProd encS encA) (encList encB))
    (hg : ∀ x, encList encB (g x) =
      streamEmit next (fun p => encList encB (emit p)) (init x) (elems x))
    (hL_len : (fun x => (elems x).length) ≼ fastLen)
    (hS : ∃ c, ∀ x j, j ≤ (elems x).length →
      (encS (streamState (init x) next (elems x) j)).length ≤ c * (fastWidth x + 1))
    (hA : ∃ c, ∀ x, ∀ a ∈ elems x, (encA a).length ≤ c * (fastWidth x + 1))
    (hOut_len : (fun x => (g x).length) ≼ fastLen)
    (hOut_mem : ∃ c, ∀ x, ∀ b ∈ g x, (encB b).length ≤ c * (fastWidth x + 1)) :
    ∃ d, ComputableInO g encSymAndThrInstance (encList encB) (fastBox d) (fastBox d) := by
  obtain ⟨cS, hcS⟩ := hS; obtain ⟨cA, hcA⟩ := hA; obtain ⟨cO, hcO⟩ := hOut_mem
  let lMax (q : σ × List α) : ℕ :=
    listMax (fun j => (encS (streamState q.1 next q.2 j)).length) (List.range (q.2.length + 1)) +
    listMax (fun a => (encA a).length) q.2
  obtain ⟨ds, hsf⟩ := ComputableInO.streamFold (encA := encA) (encS := encS) (encB := encB)
    (encIn := encStreamInput encS encA) Prod.fst Prod.snd (fun _ => rfl) hnext hemit
    (g := fun q : σ × List α => foldEmit next emit q.1 q.2)
    (fun q => foldEmit_streamEmit encB next emit q.1 q.2)
    (lMax := lMax) (B := fun q => (encList encB (foldEmit next emit q.1 q.2)).length) 1
    (fun q j hj => by
      have h1 := le_listMax (f := fun j => (encS (streamState q.1 next q.2 j)).length)
        (List.mem_range.mpr (Nat.lt_add_one_of_le hj))
      dsimp only [lMax]; omega)
    (fun q j hj => by
      have h1 := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)
      dsimp only [lMax]; omega)
    (BigOLe.refl _)
  have hg_eq (x : SymAndThrInstance) : foldEmit next emit (init x) (elems x) = g x :=
    (encList encB).injective ((foldEmit_streamEmit encB next emit _ _).trans (hg x).symm)
  let D := max (max (max dI dL) ds) 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hlMax : (fun x => lMax (init x, elems x) + 1) ≼ fastWidth :=
    ⟨cS + cA + 1, fun x => by
      have h1 : listMax (fun j => (encS (streamState (init x) next (elems x) j)).length)
          (List.range ((elems x).length + 1)) ≤ cS * (fastWidth x + 1) :=
        listMax_le fun j hj => hcS x j (Nat.lt_succ_iff.mp (List.mem_range.mp hj))
      have h2 := listMax_le (hcA x)
      dsimp only [lMax]; nlinarith⟩
  have hI0 : (fun x => (encS (init x)).length) ≼ fastWidth :=
    ⟨cS, fun x => by simpa [streamState] using hcS x 0 (Nat.zero_le _)⟩
  have hpair : (fun x => (encStreamInput encS encA (init x, elems x)).length) ≼ fastBox D :=
    (BigOLe.of_le fun x => by dsimp only [encStreamInput]; enc_len).trans
      (((BigOLe.width_linearPolyBox hI0 hD1).const_mul 2).add
        ((BigOLe.encList_linearPolyBox encA hL_len ⟨cA, hcA⟩ hD1).add (BigOLe.const 1 _)))
  have hout : (fun x => (encList encB (foldEmit next emit (init x) (elems x))).length) ≼
      fastBox D := by
    simp_rw [hg_eq]
    exact BigOLe.encList_linearPolyBox encB hOut_len ⟨cO, hcO⟩ hD1
  have hbox : fastBox (max dI dL) ≼ fastBox D :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)
  refine ⟨D, ((hsf.comp (computableInO_prod_box hI hL)).of_enc_eq
    fun x => congrArg (encList encB) (hg_eq x).symm).weaken ?_ ?_⟩
  · exact hbox.add (hpair.add (BigOLe.mul_pow_linearPolyBox
      (hL_len.add (BigOLe.const 1 fastLen)) hlMax (by omega)))
  · exact hbox.add ((BigOLe.pow_linearPolyBox hlMax (by omega)).add hout)

private theorem box_natToUnary :
    ∃ d, ComputableInO (fun x : SymAndThrInstance => x.n) encSymAndThrInstance encUnary
      (fastBox d) (fastBox d) := by
  obtain ⟨dr, hr⟩ := box_listRange_le box_n fun x => (fastLen_dom x).2.1.le
  have hlen := (ComputableInO.listLengthUnary encNat).comp hr
  have hlist : (fun x => (encList encNat (List.range x.n)).length) ≼ fastBox (max dr 1) :=
    BigOLe.encList_linearPolyBox encNat (range_len_bigO fun x => (fastLen_dom x).2.1.le)
      ⟨1, fun x a ha => by
        rw [length_encNat_eq_size]
        have := Nat.size_le_size ((List.mem_range.mp ha).le.trans (fastLen_dom x).2.1.le)
        dsimp only [fastWidth]; omega⟩ (le_max_right _ _)
  have hbox : fastBox dr ≼ fastBox (max dr 1) :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (le_max_left _ _)
  exact ⟨max dr 1, (hlen.of_enc_eq fun x => congrArg encUnary List.length_range.symm).weaken
    (hbox.add hlist) (hbox.add hlist)⟩

/-! #### 4.3 Polynomial-time leaf helpers -/

private theorem polyTime_ltfBits : ComputableInPolyTime ltfBits encIntLTFCode encUnary := by
  have ht : ComputableInPolyTime (fun L : IntLTFCode => L.threshold.natAbs.size + 1)
      encIntLTFCode encUnary := by
    have h1 := binary_size.comp (intBin_natAbs.comp (encIntLTFCode_threshold_polyTime id'))
    exact unary_add.comp (h1.prod (const 1))
  have hw : ComputableInPolyTime (fun L : IntLTFCode =>
      listMax (fun w : ℤ => w.natAbs.size + 1) L.weights) encIntLTFCode encUnary := by
    have hmap : ComputableInPolyTime (fun w : ℤ => w.natAbs.size + 1) encIntBin encUnary :=
      unary_add.comp ((binary_size.comp intBin_natAbs).prod (const 1))
    exact ((unary_foldl_max 0).comp
      ((map hmap).comp (encIntLTFCode_weights_polyTime id'))).of_enc_eq fun L =>
        congrArg encUnary (listMax_eq_foldl_map _ L.weights)
  exact unary_max' ht hw

private theorem polyTime_scanMetaStep :
    ComputableInPolyTime (fun q : ScanMeta × List IntLTFCode => scanMetaStep q.1 q.2)
      (encProd encScanMeta (encList encIntLTFCode)) encScanMeta := by
  have hst := fst encScanMeta (encList encIntLTFCode)
  have hg := snd encScanMeta (encList encIntLTFCode)
  have hn := encScanMeta_n_polyTime hst
  have hM := binary_add' (encScanMeta_M_polyTime hst) (const 1)
  have hglen := length_list' hg
  have hK := unary_max' (encScanMeta_K_polyTime hst) hglen
  have hW_g : ComputableInPolyTime (fun q : ScanMeta × List IntLTFCode => listMax ltfBits q.2)
      (encProd encScanMeta (encList encIntLTFCode)) encUnary :=
    ((unary_foldl_max 0).comp ((map polyTime_ltfBits).comp hg)).of_enc_eq fun q =>
      congrArg encUnary (listMax_eq_foldl_map _ q.2)
  have hW := unary_max' (encScanMeta_W_polyTime hst) hW_g
  have hL := binary_add' (encScanMeta_lTot_polyTime hst) (unary_to_binary.comp hglen)
  have hall : ComputableInPolyTime (fun q : ScanMeta × List IntLTFCode =>
      q.2.all fun L => decide (L.weights.length ≤ q.1.n))
      (encProd encScanMeta (encList encIntLTFCode)) encBool :=
    allWithInput (test := fun q L => decide (L.weights.length ≤ q.1.n)) hg
      ((binary_le'
        (unary_to_binary.comp (length_list'
          (encIntLTFCode_weights_polyTime
            (snd (encProd encScanMeta (encList encIntLTFCode)) encIntLTFCode))))
        (hn.comp (fst (encProd encScanMeta (encList encIntLTFCode)) encIntLTFCode))).of_enc_eq
        fun _ => rfl)
  have hv := bool_and' (encScanMeta_valid_polyTime hst) hall
  exact encScanMeta_mk_polyTime hn hM hK hW hL hv

private theorem polyTime_inFastRegimeOfMeta :
    ComputableInPolyTime inFastRegimeOfMeta encScanMeta encBool := by
  have hM := encScanMeta_M_polyTime (id' (encIn := encScanMeta))
  have hK_u := encScanMeta_K_polyTime (id' (encIn := encScanMeta))
  have hK := unary_to_binary.comp hK_u
  have hB := binary_max' (const 1) (binary_mul' hM hK)
  have hbase := binary_mul' (binary_mul' (const 4) hM) (binary_pow' hB hK_u)
  have hpow9 := binary_pow' hbase (const (encOut := encUnary) 9)
  have hsz := unary_to_binary.comp (binary_size.comp (binary_sub' hpow9 (const 1)))
  have hhalf := binary_div' (binary_add' (encScanMeta_n_polyTime id') (const 1)) (const 2)
  exact bool_and' (encScanMeta_valid_polyTime id') (binary_le' hsz hhalf)

private theorem polyTime_weightedBitSum :
    ComputableInPolyTime
      (fun p : List ℤ × List Bool => ((p.1.zip p.2).map fun q => if q.2 then q.1 else 0).sum)
      (encProd (encList encIntBin) encBits) encIntBin := by
  have hzip := (zip encIntBin encBool).comp
    ((fst (encList encIntBin) encBits).prod (bitsToList.comp (snd _ _)))
  have hsel : ComputableInPolyTime (fun q : ℤ × Bool => if q.2 then q.1 else 0)
      (encProd encIntBin encBool) encIntBin :=
    (snd encIntBin encBool).ite' (fst encIntBin encBool) (const 0)
  exact intBin_sum.comp ((map hsel).comp hzip)

theorem polyTime_evalHalfHi :
    ComputableInPolyTime (fun p : (ℕ × IntLTFCode) × ℕ => evalHalfHi p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encIntLTFCode) encNat) encIntBin := by
  have h1 := fst (encProd encUnary encIntLTFCode) encNat
  have hdrop := listDropWithInput
    (encIntLTFCode_weights_polyTime ((snd encUnary encIntLTFCode).comp h1))
    ((fst encUnary encIntLTFCode).comp h1)
  exact polyTime_weightedBitSum.comp (hdrop.prod (natBits.comp (snd _ _)))

theorem polyTime_evalHalfLo :
    ComputableInPolyTime (fun p : (ℕ × IntLTFCode) × ℕ => evalHalfLo p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encIntLTFCode) encNat) encIntBin := by
  have h1 := fst (encProd encUnary encIntLTFCode) encNat
  have hL := (snd encUnary encIntLTFCode).comp h1
  have htake := listTakeWithInput (encIntLTFCode_weights_polyTime hL)
    ((fst encUnary encIntLTFCode).comp h1)
  exact intBin_sub' (encIntLTFCode_threshold_polyTime hL)
    (polyTime_weightedBitSum.comp (htake.prod (natBits.comp (snd _ _))))

theorem polyTime_evalIntLTFCodeBits :
    ComputableInPolyTime (fun p : List Bool × IntLTFCode => evalIntLTFCodeBits p.1 p.2)
      (encProd encBits encIntLTFCode) encBool :=
  intBin_le' (encIntLTFCode_threshold_polyTime (snd _ _))
    (polyTime_weightedBitSum.comp
      ((encIntLTFCode_weights_polyTime (snd _ _)).prod (fst _ _)))

theorem polyTime_keyBits :
    ComputableInPolyTime (fun p : ℕ × ℤ => keyBits p.1 p.2)
      (encProd encUnary encIntBin) encBits := by
  have hS := fst encUnary encIntBin
  have hz := snd encUnary encIntBin
  have hnn := bool_not.comp (intBin_isNeg.comp hz)
  have hpos := bitsAppend (bitsLow hS (intBin_natAbs.comp hz)) (const [true])
  have hneg_low := bitsLow hS (binary_sub' (intBin_natAbs.comp hz) (const 1))
  have hneg := bitsAppend
    (bitsMapWithInput (f := fun _ b => !b) hneg_low
      (bool_not.comp (snd (encProd encUnary encIntBin) encBool)))
    (const [false])
  refine (hnn.ite' hpos hneg).of_enc_eq fun ⟨S, z⟩ => congrArg encBits ?_
  dsimp only [keyBits]
  by_cases h : 0 ≤ z
  · have hlt : ¬ z < 0 := by omega
    simp [h, hlt]
  · have hlt : z < 0 := by omega
    simp [h, hlt]

theorem polyTime_baseBEncode :
    ComputableInPolyTime (fun p : ℕ × List ℕ => baseBEncode p.1 p.2)
      (encProd encNat (encList encNat)) encNat := by
  have hq := fst (encProd encNat encNat) encNat
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2 * p.1.1 + p.2)
      (encProd (encProd encNat encNat) encNat) encNat :=
    binary_add' (binary_mul' hq.snd' hq.fst') (snd _ _)
  have hrev := (listReverse encNat).comp (snd encNat (encList encNat))
  have hfold := foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (encB := encNat) (par := Prod.fst) (list := fun p => p.2.reverse)
    (init := fun _ => 0) (step := fun B acc d => acc * B + d)
    (fst encNat (encList encNat)) hrev (const 0) hstep
    (growth := fun p => (encProd encNat (encList encNat) p).length + 2)
    (.add .self (.const 2))
    fun p acc d hd => by
      have hB : p.1.size ≤ (encProd encNat (encList encNat) p).length := by
        rw [← length_encNat_eq_size]; exact length_le_encProd_left encNat (encList encNat) p
      have hd_sz : d.size ≤ (encProd encNat (encList encNat) p).length := by
        rw [← length_encNat_eq_size]
        exact (length_le_encList_of_mem encNat (List.mem_reverse.mp hd)).trans
          (length_le_encProd_right encNat (encList encNat) p)
      rw [length_encNat_eq_size, length_encNat_eq_size]
      have h1 := Nat.size_add_le_max (acc * p.1) d
      have h2 := Nat.size_mul_le acc p.1
      omega
  exact hfold.of_enc_eq fun p => congrArg encNat (baseBEncode_eq_foldl_reverse p.1 p.2)

theorem polyTime_checkTupleGe :
    ComputableInPolyTime (fun p : ℕ × (ℕ × List ℕ) => checkTupleGe p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat (encList encNat))) encBool := by
  let encIn := encProd encNat (encProd encNat (encList encNat))
  let encSt := encProd encNat encBool
  have hB := fst encNat (encProd encNat (encList encNat))
  have h2 := snd encNat (encProd encNat (encList encNat))
  have hσ := (fst encNat (encList encNat)).comp h2
  have hβs := (snd encNat (encList encNat)).comp h2
  have hq := fst (encProd encNat encSt) encNat
  have hstep : ComputableInPolyTime (fun p : (ℕ × (ℕ × Bool)) × ℕ =>
      (p.1.2.1 / p.1.1, p.1.2.2 && decide (p.2 ≤ p.1.2.1 % p.1.1)))
      (encProd (encProd encNat encSt) encNat) encSt :=
    (binary_div' ((fst encNat encBool).comp hq.snd') hq.fst').prod
      (bool_and' ((snd encNat encBool).comp hq.snd')
        (binary_le' (snd _ _) (binary_mod' ((fst encNat encBool).comp hq.snd') hq.fst')))
  have hfold := foldlWith_inv (encA := encNat) (encL := encList encNat) (encB := encSt)
    (par := Prod.fst) (list := fun p => p.2.2) (init := fun p => (p.2.1, true))
    (step := fun B st β => (st.1 / B, st.2 && decide (β ≤ st.1 % B)))
    hB hβs (hσ.prod (const true)) hstep
    (inv := fun p st => st.1 ≤ p.2.1) (fun _ => le_rfl)
    (fun _ st _ _ hle => (Nat.div_le_self _ _).trans hle)
    (size := fun p => 2 * (encIn p).length + 5)
    ((PolyBounded.const 2).mul .self |>.add (.const 5))
    fun p st hle => by
      have h1 : (encNat st.1).length ≤ (encIn p).length := by
        have hσ_le : (encNat p.2.1).length ≤ (encIn p).length :=
          (length_le_encProd_left encNat (encList encNat) p.2).trans
            (length_le_encProd_right encNat _ p)
        exact (length_encNat_mono hle).trans hσ_le
      have h2 := encBool_length_le_two st.2
      dsimp only [encSt]; enc_len
  exact ((snd encNat encBool).comp hfold).of_enc_eq fun p =>
    congrArg encBool (checkTupleGe_eq_foldl p.1 p.2.1 p.2.2)

private theorem polyTime_checkPrefixGe :
    ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ) => checkPrefixGe p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encNat) (encList encNat))) encBool := by
  have hzip := (zip encNat encNat).comp (snd encUnary (encProd (encList encNat) (encList encNat)))
  have htake := listTakeWithInput hzip (fst _ _)
  exact allWithInput (test := fun _ (q : ℕ × ℕ) => decide (q.2 ≤ q.1)) htake
    ((binary_le' ((snd encNat encNat).comp (snd _ _))
      ((fst encNat encNat).comp (snd _ _))).of_enc_eq fun _ => rfl)

theorem polyTime_evalBndCand :
    ComputableInPolyTime (fun p : EvalParams × BndCand => evalBndCand p.1 p.2)
      (encProd encEvalParams encBndCand) (encList (encProd encBits encBool)) := by
  have hp := fst encEvalParams encBndCand
  have hc := snd encEvalParams encBndCand
  have hpre := polyTime_checkPrefixGe.comp
    ((encBndCand_r₀_polyTime hc).prod
      ((encBndCand_bktVec_polyTime hc).prod (encBndCand_betaVec_polyTime hc)))
  have hall := allWithInput
    (test := fun (p : EvalParams × BndCand) (L : IntLTFCode) =>
      decide (evalHalfLo p.1.n₂ L p.2.b ≤ evalHalfHi p.1.n₂ L p.2.a))
    (encBndCand_gate_polyTime hc)
    ((intBin_le'
      (polyTime_evalHalfLo.comp
        (((encEvalParams_n₂_polyTime (hp.comp (fst _ _))).prod (snd _ _)).prod
          (encBndCand_b_polyTime (hc.comp (fst _ _)))))
      (polyTime_evalHalfHi.comp
        (((encEvalParams_n₂_polyTime (hp.comp (fst _ _))).prod (snd _ _)).prod
          (encBndCand_a_polyTime (hc.comp (fst _ _)))))).of_enc_eq fun _ => rfl)
  have hcond := bool_and' (bool_and' (encBndCand_active_polyTime hc) hpre) hall
  have hbits := bitsLow (encEvalParams_n_polyTime hp)
    (binary_add' (binary_mul' (encBndCand_a_polyTime hc) (encEvalParams_N₂_polyTime hp))
      (encBndCand_b_polyTime hc))
  exact hcond.ite'
    ((ComputableInPolyTime.cons _).comp ((hbits.prod (const false)).prod (const []))) (const [])

/-! #### 4.4 Stage 0 & Stage 1 `ComputableInO` certificates -/

/-- Width scale for the initial scalar metadata scan `scanMeta`. -/
@[expose] def metaW (x : SymAndThrInstance) : ℕ :=
  x.n.size + x.gates.length.size + maxGateEnc x + (encSymAndThrInstance x).length.size + 1

private theorem encScanMeta_length_le_fields (r : ScanMeta) :
    (encScanMeta r).length ≤
      2 * (encNat r.n).length + 2 * (encNat r.M).length + 2 * r.K + 2 * r.W +
      2 * (encNat r.lTot).length + (encBool r.valid).length + 6 := by
  enc_len [encScanMeta_apply, encScanMetaFields, encUnary_apply, List.length_replicate]

private theorem scanMeta_state_enc_le (x : SymAndThrInstance) (j : ℕ) :
    (encScanMeta ((x.gates.take j).foldl scanMetaStep ⟨x.n, 0, 0, 0, 0, true⟩)).length ≤
      14 * metaW x := by
  obtain ⟨hn, hM, hK, hW, hL, _⟩ := foldl_scanMetaStep (x.gates.take j) ⟨x.n, 0, 0, 0, 0, true⟩
  set r := (x.gates.take j).foldl scanMetaStep ⟨x.n, 0, 0, 0, 0, true⟩
  dsimp only at hn hM hK hW hL
  have hM_le : r.M ≤ x.gates.length := by
    rw [hM, Nat.zero_add, List.length_take]
    omega
  have hK_le : r.K ≤ maxGateEnc x := by
    rw [hK, Nat.zero_max]
    exact (listMax_le fun g hg =>
      le_listMax (f := List.length) (List.mem_of_mem_take hg)).trans (gate_K_W_le_maxGateEnc x).1
  have hW_le : r.W ≤ maxGateEnc x := by
    rw [hW, Nat.zero_max]
    exact (listMax_le fun g hg =>
      le_listMax (f := fun g => listMax ltfBits g) (List.mem_of_mem_take hg)).trans
      (gate_K_W_le_maxGateEnc x).2
  have hL_le : r.lTot ≤ (encSymAndThrInstance x).length := by
    rw [hL, Nat.zero_add]
    have hsub : ((x.gates.take j).map List.length).sum ≤ (x.gates.map List.length).sum := by
      conv_rhs => rw [← List.take_append_drop j x.gates, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    exact hsub.trans (lTot_le_enc x)
  have henc := encScanMeta_length_le_fields r
  have hMs : (encNat r.M).length ≤ x.gates.length.size := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size hM_le
  have hLs : (encNat r.lTot).length ≤ (encSymAndThrInstance x).length.size := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size hL_le
  have hns : (encNat r.n).length = x.n.size := by
    rw [hn, length_encNat_eq_size]
  have hbv := encBool_length_le_two r.valid
  dsimp only [metaW]; omega

private theorem computableInO_scanMeta :
    ∃ d, ComputableInO scanMeta encSymAndThrInstance encScanMeta
      (fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ d)
      (fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ d) := by
  let step : ScanMeta × List IntLTFCode → ScanMeta := fun q => scanMetaStep q.1 q.2
  let lMax (q : ScanMeta × List (List IntLTFCode)) : ℕ :=
    listMax (fun j => (encScanMeta (streamState q.1 step q.2 j)).length)
      (List.range (q.2.length + 1)) +
    listMax (fun g => (encList encIntLTFCode g).length) q.2
  obtain ⟨ds, hsf⟩ := ComputableInO.streamFold_pair_final (encA := encList encIntLTFCode)
    (encS := encScanMeta) (encOut := encScanMeta) polyTime_scanMetaStep id' (lMax := lMax)
    (fun q j hj => (le_listMax
      (f := fun j => (encScanMeta (streamState q.1 step q.2 j)).length)
      (List.mem_range.mpr (Nat.lt_add_one_of_le hj))).trans (Nat.le_add_right _ _))
    (fun q j hj => (le_listMax (f := fun g => (encList encIntLTFCode g).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
  have hinit : ComputableInO (fun x : SymAndThrInstance => (⟨x.n, 0, 0, 0, 0, true⟩ : ScanMeta))
      encSymAndThrInstance encScanMeta
      (fun x => (encSymAndThrInstance x).length) (fun x => (encSymAndThrInstance x).length) :=
    (encScanMeta_mk_inO encSymAndThrInstance_n_inO (ComputableInO.constZero 0)
      (ComputableInO.constZero 0) (ComputableInO.constZero 0)
      (ComputableInO.constZero 0) (ComputableInO.constZero true)).weaken (by bigO) (by bigO)
  have hlMax : (fun x : SymAndThrInstance =>
      lMax (⟨x.n, 0, 0, 0, 0, true⟩, x.gates) + 1) ≼ metaW := by
    refine ⟨16, fun x => ?_⟩
    have h1 : listMax (fun j =>
        (encScanMeta (streamState ⟨x.n, 0, 0, 0, 0, true⟩ step x.gates j)).length)
        (List.range (x.gates.length + 1)) ≤ 14 * metaW x :=
      listMax_le fun j _ => scanMeta_state_enc_le x j
    have h2 : listMax (fun g => (encList encIntLTFCode g).length) x.gates ≤ metaW x := by
      dsimp only [maxGateEnc, metaW]; omega
    dsimp only [lMax]; omega
  refine ⟨ds, ((hsf.comp (hinit.prod encSymAndThrInstance_gates_inO)).of_enc_eq
    fun _ => rfl).weaken ?_ ?_⟩
  · exact BigOLe.add ⟨2, fun x => by dsimp only; omega⟩
      (BigOLe.mul_pow_linearPolyBox (e := fun x => (encSymAndThrInstance x).length)
        (N := fun x => x.gates.length) (W := metaW)
        ⟨1, fun x => by dsimp only; omega⟩ hlMax le_rfl)
  · exact BigOLe.add ⟨2, fun x => by dsimp only; omega⟩
      (BigOLe.pow_linearPolyBox (e := fun x => (encSymAndThrInstance x).length)
        (N := fun x => x.gates.length) (W := metaW) hlMax le_rfl)

theorem computableInO_inFastRegime :
    ∃ d, ComputableInO inFastRegime encSymAndThrInstance encBool
      (fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ d)
      (fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ d) := by
  obtain ⟨dm, hm⟩ := computableInO_scanMeta
  obtain ⟨dr, _, hdeg⟩ := polyTime_inFastRegimeOfMeta.exists_degree
  have hmlen : (fun x => (encScanMeta (scanMeta x)).length + 1) ≼ metaW :=
    ⟨15, fun x => by
      have h := scanMeta_state_enc_le x x.gates.length
      rw [List.take_length] at h
      dsimp only [scanMeta]; omega⟩
  let D := max dm dr
  have h1 : (fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ dm) ≼
      fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ D :=
    BigOLe.of_le fun x => linearPolyBox_mono le_rfl le_rfl le_rfl (le_max_left dm dr)
  have h2 : (fun x => ((encScanMeta (scanMeta x)).length + 1) ^ dr) ≼
      fun x => (encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ D :=
    BigOLe.pow_linearPolyBox (e := fun x => (encSymAndThrInstance x).length)
      (N := fun x => x.gates.length) (W := metaW) hmlen (le_max_right dm dr)
  exact ⟨D, (hdeg.inO.comp hm).weaken (h1.add h2) (h1.add h2)⟩

private theorem encScanMeta_scanMeta_le_fastWidth (x : SymAndThrInstance) :
    (encScanMeta (scanMeta x)).length ≤ 14 * (fastWidth x + 1) := by
  obtain ⟨hn, hM, hK, hW, hL, _⟩ := scanMeta_spec x
  have hd := fastLen_dom x
  have henc := encScanMeta_length_le_fields (scanMeta x)
  rw [hn, hM, hK, hW, hL, length_encNat_eq_size, length_encNat_eq_size,
    length_encNat_eq_size] at henc
  have hns := Nat.size_le_size hd.2.1.le
  have hMs : x.gates.length.size ≤ (fastLen x).size := by
    rw [← evalParams_M x]
    exact Nat.size_le_size hd.2.2.2.2.1
  have hLs : (x.gates.map List.length).sum.size ≤ (fastLen x).size := by
    rw [← evalParams_lTot x]
    exact Nat.size_le_size hd.2.2.2.2.2.2.1
  have hK' : x.maxFanIn = (evalParamsOf x).K := (evalParams_K x).symm
  have hW' : x.maxWeightBits = (evalParamsOf x).W := (evalParams_W x).symm
  have hbv := encBool_length_le_two (scanMeta x).valid
  dsimp only [fastWidth]; omega

private theorem box_scanMeta :
    ∃ d, ComputableInO scanMeta encSymAndThrInstance encScanMeta (fastBox d) (fastBox d) := by
  obtain ⟨dm, hm⟩ := computableInO_scanMeta
  have hmw : (fun x => metaW x + 1) ≼ fastWidth := ⟨6, fun x => by
    dsimp only
    have hd := fastLen_dom x
    have hMs : x.gates.length.size ≤ (fastLen x).size := by
      rw [← evalParams_M x]; exact Nat.size_le_size hd.2.2.2.2.1
    have hns : x.n.size ≤ (fastLen x).size := Nat.size_le_size hd.2.1.le
    dsimp only [metaW, fastWidth]; omega⟩
  have hlen : (fun x => x.gates.length + 1) ≼ fastLen :=
    ⟨1, fun x => by dsimp only; rw [← evalParams_M x]; have := (fastLen_dom x).2.2.2.2.1; omega⟩
  exact ⟨dm, hm.weaken
    (BigOLe.linearPolyBox_base.add (BigOLe.mul_pow_linearPolyBox hlen hmw le_rfl))
    (BigOLe.linearPolyBox_base.add (BigOLe.mul_pow_linearPolyBox hlen hmw le_rfl))⟩

theorem innerDim_take_le_dIn (x : SymAndThrInstance) (j : ℕ) :
    innerDim (evalParamsOf x).B (x.gates.take j) ≤ (evalParamsOf x).dIn := by
  rw [evalParams_dIn x]
  conv_rhs => rw [← List.take_append_drop j x.gates]
  simp only [innerDim, List.map_append, List.sum_append]; omega

private theorem foldl_innerDim_eq (B acc : ℕ) (gs : List (List IntLTFCode)) :
    gs.foldl (fun (s : ℕ × ℕ) (g : List IntLTFCode) => (s.1, s.2 + s.1 ^ g.length)) (B, acc) =
      (B, acc + innerDim B gs) := by
  induction gs generalizing acc with
  | nil => simp [innerDim]
  | cons g rest ih =>
    simp only [List.foldl_cons, ih, innerDim, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem box_innerDim :
    ∃ d, ComputableInO (fun x : SymAndThrInstance => innerDim (evalParamsOf x).B x.gates)
      encSymAndThrInstance encNat (fastBox d) (fastBox d) := by
  obtain ⟨dm, hm⟩ := box_scanMeta
  have hB_poly : ComputableInPolyTime (fun m : ScanMeta => max 1 (m.M * m.K)) encScanMeta encNat :=
    binary_max' (const 1) (binary_mul' (encScanMeta_M_polyTime id')
      (unary_to_binary.comp (encScanMeta_K_polyTime id')))
  obtain ⟨dB, hB⟩ := box_poly hm hB_poly ⟨14, fun x => encScanMeta_scanMeta_le_fastWidth x⟩
  let step : (ℕ × ℕ) × List IntLTFCode → ℕ × ℕ := fun q => (q.1.1, q.1.2 + q.1.1 ^ q.2.length)
  have hstep : ComputableInPolyTime step
      (encProd (encProd encNat encNat) (encList encIntLTFCode)) (encProd encNat encNat) :=
    ((fst encNat encNat).comp (fst _ _)).prod (binary_add' ((snd encNat encNat).comp (fst _ _))
      (binary_pow' ((fst encNat encNat).comp (fst _ _)) (length_list' (snd _ _))))
  let lMax (q : (ℕ × ℕ) × List (List IntLTFCode)) : ℕ :=
    listMax (fun j => (encProd encNat encNat (streamState q.1 step q.2 j)).length)
      (List.range (q.2.length + 1)) + listMax (fun g => (encList encIntLTFCode g).length) q.2
  obtain ⟨ds, hsf⟩ := ComputableInO.streamFold_pair_final (encA := encList encIntLTFCode)
    (encS := encProd encNat encNat) (encOut := encNat) hstep (snd encNat encNat) (lMax := lMax)
    (fun q j hj => (le_listMax
      (f := fun j => (encProd encNat encNat (streamState q.1 step q.2 j)).length)
      (List.mem_range.mpr (Nat.lt_add_one_of_le hj))).trans (Nat.le_add_right _ _))
    (fun q j hj => (le_listMax (f := fun g => (encList encIntLTFCode g).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
  have hlMax : (fun x => lMax (((evalParamsOf x).B, 0), x.gates) + 1) ≼ fastWidth := by
    refine ⟨12, fun x => ?_⟩
    have h1 : listMax (fun j =>
        (encProd encNat encNat (streamState ((evalParamsOf x).B, 0) step x.gates j)).length)
        (List.range (x.gates.length + 1)) ≤ 8 * fastWidth x := listMax_le fun j _ => by
      have hst_eq : streamState ((evalParamsOf x).B, 0) step x.gates j =
          ((evalParamsOf x).B, innerDim (evalParamsOf x).B (x.gates.take j)) := by
        simpa only [streamState, Nat.zero_add] using
          foldl_innerDim_eq (evalParamsOf x).B 0 (x.gates.take j)
      rw [hst_eq]
      have hBsz := size_B_le_fastWidth x
      have hDsz := Nat.size_le_size
        ((innerDim_take_le_dIn x j).trans (fastLen_dom x).2.2.2.2.2.2.2.1)
      enc_len [length_encNat_eq_size, fastWidth]
    have h2 : listMax (fun g => (encList encIntLTFCode g).length) x.gates ≤ fastWidth x := by
      dsimp only [maxGateEnc, fastWidth]; omega
    dsimp only [lMax]; omega
  let D := max (max dB 1) ds
  have hcomp := hsf.comp
    (computableInO_prod_box (computableInO_prod_box hB (box_const 0)) box_gates)
  have hbox : fastBox (max (max dB 1) 1) ≼ fastBox D :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl (by omega)
  have hlen : (fun x => x.gates.length + 1) ≼ fastLen := ⟨1, fun x => by
    dsimp only
    rw [← evalParams_M x]
    have := (fastLen_dom x).2.2.2.2.1
    omega⟩
  refine ⟨D, (hcomp.of_enc_eq fun x => congrArg encNat (by
    dsimp only [Function.comp_apply, evalParamsOf]
    rw [foldl_innerDim_eq, Nat.zero_add])).weaken
    (hbox.add (BigOLe.mul_pow_linearPolyBox hlen hlMax (by omega)))
    (hbox.add (BigOLe.pow_linearPolyBox hlMax (by omega)))⟩

theorem box_evalParamsOf :
    ∃ d, ComputableInO evalParamsOf encSymAndThrInstance encEvalParams (fastBox d) (fastBox d) := by
  obtain ⟨dn, hn⟩ := box_natToUnary
  obtain ⟨dm, hm⟩ := box_scanMeta
  obtain ⟨dD, hD⟩ := box_innerDim
  have hnu := fst encUnary (encProd encScanMeta encNat)
  have h2 := snd encUnary (encProd encScanMeta encNat)
  have hsc := (fst encScanMeta encNat).comp h2
  have hdi := (snd encScanMeta encNat).comp h2
  have hn1 := (unary_div_const 2).comp (unary_add.comp (hnu.prod (const 1)))
  have hn2 := (unary_div_const 2).comp hnu
  have hN1 := binary_two_pow.comp hn1
  have hN2 := binary_two_pow.comp hn2
  have hM := encScanMeta_M_polyTime hsc
  have hK := encScanMeta_K_polyTime hsc
  have hW := encScanMeta_W_polyTime hsc
  have hB := binary_max' (const 1) (binary_mul' hM (unary_to_binary.comp hK))
  have hL := encScanMeta_lTot_polyTime hsc
  have hbk := binary_div' (binary_sub' (binary_add' hN1 hB) (const 1)) hB
  have hmk := encEvalParams_mk_polyTime hnu hn1 hn2 hN1 hN2 hM hK hW hB hL hdi hbk
  obtain ⟨d, hd⟩ := box_poly (computableInO_prod_box hn (computableInO_prod_box hm hD)) hmk
    ⟨40, fun x => by
      dsimp only
      have hsc_le := encScanMeta_scanMeta_le_fastWidth x
      have hDs : (innerDim (evalParamsOf x).B x.gates).size ≤ fastWidth x := by
        rw [← evalParams_dIn x]
        have := Nat.size_le_size (fastLen_dom x).2.2.2.2.2.2.2.1
        dsimp only [fastWidth]; omega
      have hx : x.n ≤ fastWidth x := by dsimp only [fastWidth]; omega
      enc_len [encUnary_apply, List.length_replicate, length_encNat_eq_size]⟩
  exact ⟨d, hd.of_enc_eq fun _ => congrArg encEvalParams rfl⟩

theorem box_evalRange {f : EvalParams → ℕ}
    (hf : ComputableInPolyTime f encEvalParams encNat)
    (hle : ∀ x, f (evalParamsOf x) ≤ fastLen x) :
    ∃ d, ComputableInO (fun x => List.range (f (evalParamsOf x)))
      encSymAndThrInstance (encList encNat) (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dn, hn⟩ := box_poly hP hf box_evalParams_sz
  exact box_listRange_le hn hle

theorem box_evalRangeMap {f : EvalParams → ℕ} {g : EvalParams × ℕ → ℕ}
    (hf : ComputableInPolyTime f encEvalParams encNat)
    (hg : ComputableInPolyTime g (encProd encEvalParams encNat) encNat)
    (hle : ∀ x, f (evalParamsOf x) ≤ fastLen x) :
    ∃ d, ComputableInO (fun x => (List.range (f (evalParamsOf x))).map fun idx =>
        g (evalParamsOf x, idx))
      encSymAndThrInstance (encList encNat) (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  obtain ⟨dr, hr⟩ := box_evalRange hf hle
  exact box_streamMapWith hP hr hg box_evalParams_sz
    (range_len_bigO hle) ⟨1, encNat_mem_range_le hle⟩

theorem polyTime_evalShiftS {α : Type} {encA : α ↪ List Bool}
    (hp : ComputableInPolyTime (fun p : EvalParams × α => p.1) (encProd encEvalParams encA)
      encEvalParams) :
    ComputableInPolyTime (fun p : EvalParams × α => p.1.W + (p.1.n + 1).size)
      (encProd encEvalParams encA) encUnary :=
  unary_add.comp ((encEvalParams_W_polyTime hp).prod
    (binary_size.comp (unary_to_binary.comp
      (unary_add.comp ((encEvalParams_n_polyTime hp).prod (const 1))))))

theorem box_evalShiftBits (extra : ℕ) :
    ∃ d, ComputableInO (fun x : SymAndThrInstance =>
        ((evalParamsOf x).W + ((evalParamsOf x).n + 1).size + 1 +
          (evalParamsOf x).lTot.size) + extra)
      encSymAndThrInstance encNat (fastBox d) (fastBox d) := by
  obtain ⟨dp, hP⟩ := box_evalParamsOf
  have hsh := unary_add.comp ((encEvalParams_W_polyTime id').prod
    (binary_size.comp (unary_to_binary.comp
      (unary_add.comp ((encEvalParams_n_polyTime id').prod (const 1))))))
  have hbase := binary_add' (unary_to_binary.comp (unary_add.comp (hsh.prod (const 1))))
    (unary_to_binary.comp (binary_size.comp (encEvalParams_lTot_polyTime id')))
  obtain ⟨db, hb⟩ := box_poly hP (binary_add' hbase (const extra)) box_evalParams_sz
  exact ⟨db, hb.of_enc_eq fun _ => rfl⟩

theorem evalShiftBits_bigO (extra : ℕ) :
    (fun x : SymAndThrInstance =>
      ((evalParamsOf x).W + ((evalParamsOf x).n + 1).size + 1 +
        (evalParamsOf x).lTot.size) + extra) ≼ fastWidth := by
  refine ⟨extra + 4, fun x => ?_⟩
  dsimp only
  have hns : (x.n + 1).size ≤ x.n + 1 := Nat.size_le_self _
  have hLs := Nat.size_le_size (fastLen_dom x).2.2.2.2.2.2.1
  have hex : extra ≤ extra * (fastWidth x + 1) := Nat.le_mul_of_pos_right extra (Nat.succ_pos _)
  have h4 : (evalParamsOf x).W + (x.n + 1).size + 1 + (evalParamsOf x).lTot.size ≤
      4 * (fastWidth x + 1) := by dsimp only [fastWidth]; omega
  have hsp : (extra + 4) * (fastWidth x + 1) = extra * (fastWidth x + 1) + 4 * (fastWidth x + 1) :=
    by ring
  rw [evalParams_n x, hsp]
  omega

end Cslib.Circuits.Boolean.SymAnd.ThrEval
