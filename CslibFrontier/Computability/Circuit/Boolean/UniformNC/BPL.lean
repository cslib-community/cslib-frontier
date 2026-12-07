/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.IntegerMatrixPowering
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.MatrixSquaring
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.CompactMatrix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.FairCoin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.RadixRounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Routines
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Defs

/-!
# Borodin–Cook–Pippenger simulation `BPL ⊆ L`-uniform `NC²`

Proves the classical unconditional simulation **`BPL ⊆ L`-uniform `NC²`** (and its nonuniform
corollary **`BPL ⊆ NC²`**) on native fair-coin multi-tape Turing machines (`Cslib.Complexity.BPL`)
and fan-in-2 De Morgan circuits (`Cslib.Circuits.Boolean.LogspaceUniformNC 2`)
[Borodin, Cook and Pippenger][BorodinCookPippenger1983], [Arora and Barak][AroraBarak09],
[Vollmer][Vollmer1999].

Given `A ∈ BPL encBits`, `Cslib.Complexity.exists_polyClock_of_mem_BPL` extracts a fair-coin
machine `M` running in space `c * (Nat.log2 n + 1)` and halting within `T = polyClock d n` steps,
with acceptance count `S = M.acceptCoins w T` satisfying `2 * 2 ^ T ≤ 3 * S` for `w ∈ A` and
`3 * S ≤ 2 ^ T` for `w ∉ A`. In particular, `w ∈ A ↔ 2 ^ (T - 1) ≤ S`.

Over the compact configuration box `V = vertexBound (radix D n) = poly(n)`, the integer matrix
`A₀[u, v] = coinCountWithSymbol M B n u v w[queryIndex B u]? ∈ {0, 1, 2}` has every row sum at
most `2`, and clearing the `2 ^ T` denominator in
`Turing.MultiTapePTM.ConfigurationGraph.compactCoinMatrix_pow_accept` over `ℚ` identifies `S` with
the exact `ℕ` filtered row sum `∑ v, if bad B n v then (A₀ ^ T) start v else 0`. Instantiating
`Cslib.Circuits.Boolean.IntMatPow.matPowCircuit` yields a polynomial-size,
`O((⌊log₂ n⌋ + 1)²)`-depth De Morgan circuit family emitted in deterministic logarithmic space via
`MatrixSquaring.computableInLogSpace_encCircuit`.

Together with `Cslib.Circuits.Boolean.LogspaceUniformNC` and
`Cslib.Circuits.Boolean.LogspaceUniformNCAll`, this gives the canonical unconditional inclusions:

`LogspaceUniformNC 1 ⊆ L ⊆ RL ⊆ BPL ⊆ LogspaceUniformNC 2 ⊆ … ⊆ LogspaceUniformNCAll ⊆ P ∩ PolyL`
and `LogspaceUniformNCAll ⊊ DSPACE id ⊆ PSPACE`.

## Main results

* `Cslib.Circuits.Boolean.BPL_subset_LogspaceUniformNC_two`: **`BPL ⊆ L`-uniform `NC²`**.
* `Cslib.Circuits.Boolean.BPL_subset_NC_two`: **`BPL ⊆ NC²`** (nonuniform).

## References

* [A. Borodin, S. Cook, N. Pippenger, *Parallel Computation for Well-Endowed Rings and
  Space-Bounded Probabilistic Machines*][BorodinCookPippenger1983]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Circuits.Boolean.IntMatPow Cslib.Circuits.Boolean.MatrixSquaring
  Cslib.Complexity Cslib.Complexity.CircuitValue
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  _root_.Turing.MultiTapeNTM.ConfigurationGraph _root_.Turing.MultiTapePTM.ConfigurationGraph

/-! ### Fair-coin compact-matrix powering circuit family -/

section BPLCircuit

variable {k : ℕ} {State : Type} [Fintype State] (M : MultiTapePTM k Bool State) (c d : ℕ)

private noncomputable abbrev bplVerts (n : ℕ) : ℕ :=
  vertexBound (k := k) (radix (radixExponent State c) n)

private noncomputable abbrev bplStart (n : ℕ) : ℕ :=
  startID M.toNTM (radix (radixExponent State c) n)

private theorem bplStart_lt_bplVerts (n : ℕ) :
    bplStart M c n < bplVerts (k := k) (State := State) c n :=
  startID_lt (card_succ_lt_radix c n)

private theorem bplVerts_pos (n : ℕ) : 1 ≤ bplVerts (k := k) (State := State) c n := by
  dsimp only [bplVerts, vertexBound, radix]
  exact Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))

private theorem polyClock_pos (d n : ℕ) : 1 ≤ polyClock d n := by
  dsimp only [polyClock]
  have h1 : 1 ≤ (2 * (n + 1)) ^ d := Nat.one_le_pow d (2 * (n + 1)) (by omega)
  omega

/-- Bit `b ∈ {0, 1}` of an integer count `cnt ∈ {0, 1, 2}`. -/
private def countBit (cnt b : ℕ) : Bool :=
  if b = 0 then decide (cnt % 2 = 1) else decide (cnt / 2 = 1)

private theorem countBit_val {cnt : ℕ} (h : cnt ≤ 2) :
    (countBit cnt 0).toNat + 2 * (countBit cnt 1).toNat = cnt := by
  have hcases : cnt = 0 ∨ cnt = 1 ∨ cnt = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-- Depth-1 De Morgan gate computing bit `b ∈ {0, 1}` of `coinCountWithSymbol M B n u v w[q]?`,
reading at most the single input wire `q = queryIndex B u`. -/
private noncomputable def bplBaseBitGate (n u v b : ℕ) : Op × List ℕ :=
  let B := radix (radixExponent State c) n
  inputQueryGate n (queryIndex (k := k) B u)
    (countBit (coinCountWithSymbol M B n u v (some false)) b)
    (countBit (coinCountWithSymbol M B n u v (some true)) b)
    (countBit (coinCountWithSymbol M B n u v none) b)

private theorem baseBitGateWf_bplBaseBitGate (n : ℕ) :
    BaseBitGateWf n (bplVerts (k := k) (State := State) c n) (bplBaseBitGate M c n) :=
  fun _ _ _ _ _ _ => inputQueryGate_wf ..

private theorem baseGateEval_bplBaseBitGate {n : ℕ} (x : BitString n) (u v b : ℕ) :
    baseGateEval x (bplBaseBitGate M c n u v b) =
      countBit (coinCountWithSymbol M (radix (radixExponent State c) n) n u v
        (List.ofFn x)[queryIndex (k := k) (radix (radixExponent State c) n) u]?) b := by
  dsimp only [bplBaseBitGate]
  rw [baseGateEval_inputQueryGate]
  cases (List.ofFn x)[queryIndex (k := k) (radix (radixExponent State c) n) u]? with
  | none => rfl
  | some s => cases s <;> rfl

/-- Exact `ℕ`-valued compact transition-count matrix powering recovers `M.acceptCoins w t` by
clearing the `2 ^ t` denominator in `compactCoinMatrix_pow_accept` over `ℚ`. -/
private theorem natMatPow_accept_eq {w : List Bool}
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (t : ℕ) :
    let B := radix (radixExponent State c) w.length
    let A : Matrix (Fin (vertexBound (k := k) B)) (Fin (vertexBound (k := k) B)) ℕ :=
      fun u v => coinCountWithSymbol M B w.length u.val v.val w[queryIndex (k := k) B u.val]?
    (∑ v : Fin (vertexBound (k := k) B),
        if bad (k := k) (State := State) B w.length v.val then
          (A ^ t) (compactStart M c hs) v
        else 0) = M.acceptCoins w t := by
  intro B A
  let f : ℕ →+* ℚ := Nat.castRingHom ℚ
  have hA_map : compactCoinMatrix M ℚ B w = (2 : ℚ)⁻¹ • A.map f := by
    ext u v
    change (coinCountWithSymbol M B w.length u.val v.val
      w[queryIndex (k := k) B u.val]? : ℚ) / 2 = (2 : ℚ)⁻¹ * (A u v : ℚ)
    rw [div_eq_inv_mul]
  have hmap_pow : ∀ m, (A.map f) ^ m = (A ^ m).map f := by
    intro m
    induction m with
    | zero =>
      ext u v
      simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp only [map_one, map_zero]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]
      ext u v
      simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  have hpow : compactCoinMatrix M ℚ B w ^ t = ((2 : ℚ) ^ t)⁻¹ • (A ^ t).map f := by
    rw [hA_map, smul_pow, inv_pow, hmap_pow]
  have hacc := compactCoinMatrix_pow_accept (R := ℚ) (machine := M) c hs t
  dsimp only at hacc
  rw [hpow, Matrix.smul_mulVec] at hacc
  have hmul : (((A ^ t).map f).mulVec (compactAcceptVec (k := k) (State := State) ℚ B w.length))
      (compactStart M c hs) =
      ((∑ v : Fin (vertexBound (k := k) B),
        if bad (k := k) (State := State) B w.length v.val then
          (A ^ t) (compactStart M c hs) v
        else 0 : ℕ) : ℚ) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, compactAcceptVec, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp only [mul_one, mul_zero, Nat.cast_zero, f, eq_natCast]
  have hrat : ((2 : ℚ) ^ t)⁻¹ * ((∑ v : Fin (vertexBound (k := k) B),
      if bad (k := k) (State := State) B w.length v.val then
        (A ^ t) (compactStart M c hs) v
      else 0 : ℕ) : ℚ) = (M.acceptCoins w t : ℚ) / 2 ^ t := by
    rw [Pi.smul_apply, smul_eq_mul] at hacc
    rw [← hmul]
    exact hacc
  rw [div_eq_inv_mul] at hrat
  have hne : ((2 : ℚ) ^ t)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero t (by norm_num))
  exact Nat.cast_injective (mul_left_cancel₀ hne hrat)

/-- The `BPL` integer matrix-powering De Morgan circuit family on inputs of length `n`. -/
private noncomputable def bplCircuit (n : ℕ) : Circuit signature n 1 :=
  matPowCircuit n (bplVerts (k := k) (State := State) c n) (polyClock d n)
    (bplBaseBitGate M c n)
    (bad (k := k) (State := State) (radix (radixExponent State c) n) n)
    (bplStart M c n) (bplStart_lt_bplVerts M c n) (baseBitGateWf_bplBaseBitGate M c n)

private theorem bplBaseBitGate_entry_eq {n : ℕ} (x : BitString n)
    (u v : Fin (bplVerts (k := k) (State := State) c n)) :
    (baseGateEval x (bplBaseBitGate M c n u.val v.val 0)).toNat +
      2 * (baseGateEval x (bplBaseBitGate M c n u.val v.val 1)).toNat =
    coinCountWithSymbol M (radix (radixExponent State c) n) n u.val v.val
      (List.ofFn x)[queryIndex (k := k) (radix (radixExponent State c) n) u.val]? := by
  rw [baseGateEval_bplBaseBitGate, baseGateEval_bplBaseBitGate,
    countBit_val (coinCountWithSymbol_le_two ..)]

private theorem bplBaseBitGate_rowSum_le_two {n : ℕ} (x : BitString n)
    (u : Fin (bplVerts (k := k) (State := State) c n)) :
    ∑ v : Fin (bplVerts (k := k) (State := State) c n),
      ((baseGateEval x (bplBaseBitGate M c n u.val v.val 0)).toNat +
        2 * (baseGateEval x (bplBaseBitGate M c n u.val v.val 1)).toNat) ≤ 2 := by
  set B := radix (radixExponent State c) n
  rw [Finset.sum_congr rfl fun v _ => bplBaseBitGate_entry_eq M c x u v]
  have h0 := sum_edgeWithSymbol_le_one (M.withCoin false).toTM B n u.val
    (List.ofFn x)[queryIndex (k := k) B u.val]?
  have h1 := sum_edgeWithSymbol_le_one (M.withCoin true).toTM B n u.val
    (List.ofFn x)[queryIndex (k := k) B u.val]?
  simp only [coinCountWithSymbol, Finset.sum_add_distrib]
  change (∑ v : Fin (vertexBound (k := k) B),
      (edgeWithSymbol (M.withCoin false).toTM.toMultiTapeNTM B n u.val v.val
        (List.ofFn x)[queryIndex (k := k) B u.val]?).toNat) +
    (∑ v : Fin (vertexBound (k := k) B),
      (edgeWithSymbol (M.withCoin true).toTM.toMultiTapeNTM B n u.val v.val
        (List.ofFn x)[queryIndex (k := k) B u.val]?).toNat) ≤ 2
  omega

private theorem eval_bplCircuit_eq_true_iff {n : ℕ} (x : BitString n)
    (hs : M.toNTM.RunsInSpace (List.ofFn x) (c * (Nat.log2 (List.ofFn x).length + 1))) :
    (bplCircuit M c d n).eval interpretation x 0 = true ↔
      2 ^ (polyClock d n - 1) ≤ M.acceptCoins (List.ofFn x) (polyClock d n) := by
  set B := radix (radixExponent State c) n
  have hmat_eq : (fun u v : Fin (bplVerts (k := k) (State := State) c n) =>
      (baseGateEval x (bplBaseBitGate M c n u.val v.val 0)).toNat +
        2 * (baseGateEval x (bplBaseBitGate M c n u.val v.val 1)).toNat) =
      fun u v => coinCountWithSymbol M B n u.val v.val
        (List.ofFn x)[queryIndex (k := k) B u.val]? :=
    funext fun u => funext fun v => bplBaseBitGate_entry_eq M c x u v
  have hev := eval_matPowCircuit_eq_true_iff n (bplVerts (k := k) (State := State) c n)
    (polyClock d n) (bplBaseBitGate M c n)
    (bad (k := k) (State := State) B n) (bplStart M c n)
    (polyClock_pos d n) (bplStart_lt_bplVerts M c n)
    (baseBitGateWf_bplBaseBitGate M c n) x (bplBaseBitGate_rowSum_le_two M c x)
  refine hev.trans ?_
  rw [hmat_eq]
  have hgeneral : ∀ (w : List Bool) (m : ℕ) (hm : m = w.length)
      (hsw : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))),
      let Bm := radix (radixExponent State c) m
      (∑ v : Fin (vertexBound (k := k) Bm),
        if bad (k := k) (State := State) Bm m v.val then
          ((Matrix.of fun u z : Fin (vertexBound (k := k) Bm) =>
              coinCountWithSymbol M Bm m u.val z.val w[queryIndex (k := k) Bm u.val]?) ^
            polyClock d m)
            ⟨startID M.toNTM Bm, startID_lt (card_succ_lt_radix c m)⟩ v
        else 0) = M.acceptCoins w (polyClock d m) := by
    intro w m hm hsw
    subst hm
    exact natMatPow_accept_eq M c hsw (polyClock d w.length)
  rw [hgeneral (List.ofFn x) n (List.length_ofFn (f := x)).symm hs]

private theorem size_bpl_bounds (n : ℕ) :
    let E := radixExponent State c * Fintype.card (Register k)
    let P := max (2 * E + 2) (2 * d + 4)
    let L := Nat.log 2 n + 1
    Nat.size (polyClock d n) ≤ P * L ∧
    Nat.size (polyClock d n + 1) ≤ P * L ∧
    Nat.size (bplVerts (k := k) (State := State) c n * (polyClock d n + 1)) ≤ 2 * P * L := by
  intro E P L
  have hL : 1 ≤ L := Nat.succ_pos _
  have hlt_n : n < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two n
  have hn2 : n + 2 ≤ 2 ^ (L + 1) := by
    rw [pow_succ']
    have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    omega
  have hV_le : bplVerts (k := k) (State := State) c n ≤ 2 ^ (E * (L + 1)) := by
    have hV_eq : bplVerts (k := k) (State := State) c n = (n + 2) ^ E := by
      simp only [bplVerts, vertexBound, radix, ← pow_mul, E]
    rw [hV_eq]
    exact (Nat.pow_le_pow_left hn2 E).trans_eq (by rw [← pow_mul, Nat.mul_comm])
  have hT_le : polyClock d n + 1 < 2 ^ (d * (L + 1) + 3) := by
    have h2n1 : 2 * (n + 1) ≤ 2 ^ (L + 1) := by
      rw [pow_succ']
      omega
    have hpow : (2 * (n + 1)) ^ d ≤ 2 ^ (d * (L + 1)) :=
      (Nat.pow_le_pow_left h2n1 d).trans_eq (by rw [← pow_mul, Nat.mul_comm])
    have hpos : 1 ≤ 2 ^ (d * (L + 1)) := Nat.one_le_two_pow
    have h8 : 2 ^ (d * (L + 1) + 3) = 8 * 2 ^ (d * (L + 1)) := by ring
    dsimp only [polyClock]
    rw [h8]
    omega
  have hVW_lt : bplVerts (k := k) (State := State) c n * (polyClock d n + 1) <
      2 ^ (E * (L + 1) + d * (L + 1) + 3) := by
    calc bplVerts (k := k) (State := State) c n * (polyClock d n + 1)
        ≤ 2 ^ (E * (L + 1)) * (polyClock d n + 1) := Nat.mul_le_mul_right _ hV_le
      _ < 2 ^ (E * (L + 1)) * 2 ^ (d * (L + 1) + 3) :=
          Nat.mul_lt_mul_of_pos_left hT_le (Nat.two_pow_pos _)
      _ = 2 ^ (E * (L + 1) + d * (L + 1) + 3) := by rw [← pow_add, ← Nat.add_assoc]
  have hPE : 2 * E + 2 ≤ P := le_max_left _ _
  have hPd : 2 * d + 4 ≤ P := le_max_right _ _
  have h1 : Nat.size (polyClock d n) ≤ d * (L + 1) + 3 :=
    Nat.size_le.mpr (lt_trans (Nat.lt_succ_self _) hT_le)
  have h2 : Nat.size (polyClock d n + 1) ≤ d * (L + 1) + 3 := Nat.size_le.mpr hT_le
  have h3 : Nat.size (bplVerts (k := k) (State := State) c n * (polyClock d n + 1)) ≤
      E * (L + 1) + d * (L + 1) + 3 := Nat.size_le.mpr hVW_lt
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private theorem depth_bplCircuit_le :
    ∃ K : ℕ, ∀ n : ℕ, (bplCircuit M c d n).depth ≤ K * (Nat.log 2 n + 1) ^ 2 := by
  set E := radixExponent State c * Fintype.card (Register k) with hE
  set P := max (2 * E + 2) (2 * d + 4) with hP
  refine ⟨(2 * P + 1) * (14 * (2 * P) + 8) + 2, fun n => ?_⟩
  have hd := depth_matPowCircuit_le n (bplVerts (k := k) (State := State) c n) (polyClock d n)
    (bplBaseBitGate M c n)
    (bad (k := k) (State := State) (radix (radixExponent State c) n) n)
    (bplStart M c n) (bplStart_lt_bplVerts M c n) (baseBitGateWf_bplBaseBitGate M c n)
  set L := Nat.log 2 n + 1 with hL_def
  have hL : 1 ≤ L := Nat.succ_pos _
  obtain ⟨hszT, hszW, hszVW⟩ := size_bpl_bounds (k := k) (State := State) c d n
  rw [← hE, ← hP, ← hL_def] at hszT hszW hszVW
  have h1_le_sq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL
  have hfac1 : Nat.size (polyClock d n) + 1 ≤ (2 * P + 1) * L := by nlinarith
  have hfac2 : 12 * Nat.size (bplVerts (k := k) (State := State) c n * (polyClock d n + 1)) +
      2 * Nat.size (polyClock d n + 1) + 8 ≤ (14 * (2 * P) + 8) * L := by nlinarith
  have hmul := Nat.mul_le_mul hfac1 hfac2
  have hmul_eq : (2 * P + 1) * L * ((14 * (2 * P) + 8) * L) =
      (2 * P + 1) * (14 * (2 * P) + 8) * L ^ 2 := by ring
  rw [hmul_eq] at hmul
  change (matPowCircuit n (bplVerts (k := k) (State := State) c n) (polyClock d n)
    (bplBaseBitGate M c n)
    (bad (k := k) (State := State) (radix (radixExponent State c) n) n)
    (bplStart M c n) (bplStart_lt_bplVerts M c n) (baseBitGateWf_bplBaseBitGate M c n)).depth ≤ _
  nlinarith

private theorem polynomiallyBounded_bplTotalGates :
    PolynomiallyBounded fun n =>
      totalGates (bplVerts (k := k) (State := State) c n) (polyClock d n) := by
  let V : ℕ → ℕ := bplVerts (k := k) (State := State) c
  let T : ℕ → ℕ := polyClock d
  have hV_poly : PolynomiallyBounded V := by
    change PolynomiallyBounded fun n =>
      ((n + 2) ^ radixExponent State c) ^ Fintype.card (Register k)
    fun_prop
  have hT_poly : PolynomiallyBounded T := by
    change PolynomiallyBounded fun n => 2 * (2 * (n + 1)) ^ d
    fun_prop
  have hdom : PolynomiallyBounded fun n => 200 * (V n) ^ 3 * (T n + 1) ^ 3 := by fun_prop
  exact hdom.mono_of_le fun n => totalGates_le (bplVerts_pos (k := k) (State := State) c n)

private theorem countBit_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {cnt b : α → ℕ}
    (hcnt : ComputableInSpace cnt encIn encNat Bs)
    (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => countBit (cnt x) (b x)) encIn encBool Bs := by
  have h0 := budget_natEq (budget_natMod hcnt (budget_const 2)) (budget_const 1)
  have h1 := budget_natEq (budget_natDiv hcnt (budget_const 2)) (budget_const 1)
  simpa only [countBit, decide_eq_true_eq] using budget_ite (budget_natEq hb (budget_const 0)) h0 h1

private theorem bplBaseBitGate_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n u v b : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => bplBaseBitGate M c (n x) (u x) (v x) (b x))
      encIn encGate Bs := by
  have hB := radix_budget (radixExponent State c) hn
  have hq := queryIndex_budget (k := k) hB hu
  have he0 := countBit_inSpace (coinCountWithSymbol_budget M hB hn hu hv
    (budget_const (encB := encOption encBool) (some false))) hb
  have he1 := countBit_inSpace (coinCountWithSymbol_budget M hB hn hu hv
    (budget_const (encB := encOption encBool) (some true))) hb
  have heNone := countBit_inSpace (coinCountWithSymbol_budget M hB hn hu hv
    (budget_const (encB := encOption encBool) none)) hb
  exact inputQueryGate_inSpace hn hq he0 he1 heNone

private theorem computableInLogSpace_bplCircuit :
    Circuit.IsLogspaceUniform encOp (bplCircuit M c d) := by
  have hn := fst' encStepIn_pair_inSpace
  have hi := snd' encStepIn_pair_inSpace
  have hB := radix_budget (radixExponent State c) hn
  have hV := vertexBound_budget (k := k) hB
  have hT := budget_natMul (budget_const 2)
    (budget_natPow (budget_natMul (budget_const 2) (budget_natAdd hn (budget_const 1))) d)
  have hstart := startID_budget M.toNTM hB
  have hrem := budget_natSub hi (budget_const 2)
  have hpair := budget_natDiv hrem (budget_const 2)
  have hbase := bplBaseBitGate_inSpace M c hn (budget_natDiv hpair hV) (budget_natMod hpair hV)
    (budget_natMod hrem (budget_const 2))
  have hgCode := IntMatPow.gateCode_inSpace
    (baseBitGate := bplBaseBitGate M c)
    (acceptRow := fun n => bad (k := k) (State := State) (radix (radixExponent State c) n) n)
    hn hV hT hstart hi hbase (fun hj => bad_budget (k := k) (State := State) hB hn hj)
  exact computableInLogSpace_encCircuit (bplCircuit M c d)
    (fun n => totalGates (bplVerts (k := k) (State := State) c n) (polyClock d n))
    (fun n i => IntMatPow.gateCode n (bplVerts (k := k) (State := State) c n) (polyClock d n)
      (bplBaseBitGate M c n)
      (bad (k := k) (State := State) (radix (radixExponent State c) n) n)
      (bplStart M c n) i)
    (fun n => outWire n (bplVerts (k := k) (State := State) c n) (polyClock d n))
    (fun n => code_matPowCircuit n _ _ _ _ _ _ _)
    (polynomiallyBounded_bplTotalGates (k := k) (State := State) c d)
    (totalGates_inSpace hV hT) hgCode (outWire_inSpace hn hV hT)

end BPLCircuit

/-! ### Borodin–Cook–Pippenger simulation `BPL ⊆ L`-uniform `NC²` -/

/-- **Borodin–Cook–Pippenger simulation: `BPL ⊆ L`-uniform `NC²`**
[Borodin, Cook and Pippenger][BorodinCookPippenger1983], [Arora and Barak][AroraBarak09],
[Vollmer][Vollmer1999]. -/
theorem BPL_subset_LogspaceUniformNC_two : BPL encBits ⊆ LogspaceUniformNC 2 := by
  intro A hA
  classical
  let L : Language Bool := A
  obtain ⟨k, State, _, M, c, d, hlog, hacc⟩ := exists_polyClock_of_mem_BPL hA
  let := Fintype.ofFinite State
  obtain ⟨K, hK⟩ := depth_bplCircuit_le M c d
  refine ⟨bplCircuit M c d, computableInLogSpace_bplCircuit M c d, K, fun n => ⟨fun x => ?_, hK n⟩⟩
  funext j
  fin_cases j
  change (bplCircuit M c d n).eval interpretation x 0 = L.slice n x
  have hw_len : (List.ofFn x).length = n := List.length_ofFn (f := x)
  have hs : M.toNTM.RunsInSpace (List.ofFn x) (c * (Nat.log2 (List.ofFn x).length + 1)) :=
    hlog.runsInSpace (List.ofFn x)
  rw [Bool.eq_iff_iff, eval_bplCircuit_eq_true_iff M c d x hs, Language.slice_eq_true_iff]
  obtain ⟨hmem, hnot⟩ := hacc (List.ofFn x)
  simp only [encBits_apply, hw_len] at hmem hnot
  have hTpos : 1 ≤ polyClock d n := polyClock_pos d n
  have h2pow : 2 ^ polyClock d n = 2 * 2 ^ (polyClock d n - 1) := by
    conv_lhs => rw [show polyClock d n = polyClock d n - 1 + 1 by omega, pow_succ']
  constructor
  · intro hge
    by_contra hna
    have hle := hnot hna
    have hpos : 1 ≤ 2 ^ (polyClock d n - 1) := Nat.one_le_two_pow
    omega
  · intro ha
    have hge := hmem ha
    omega

/-- **`BPL ⊆ NC²`**: randomized logarithmic space with bounded two-sided error is contained in
nonuniform `NC²` [Borodin, Cook and Pippenger][BorodinCookPippenger1983]. -/
theorem BPL_subset_NC_two : BPL encBits ⊆ NC 2 :=
  BPL_subset_LogspaceUniformNC_two.trans LogspaceUniformDepthClass.subset_depthClass

end Cslib.Circuits.Boolean
