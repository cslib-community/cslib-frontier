/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import
  CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.GCircuit.EquiangleGeometry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Foundations.Analysis.Brouwer
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-time search reduction from `BrouwerF1` to `Poly3GCircuit`

Formalizes Lemma 5.6 and Section 8 of Chen, Deng, and Teng [ChenDengTeng2009], proving
`Cslib.Complexity.BrouwerF1_searchReducible_Poly3GCircuit : SearchReducible encBrouwerF1 encGCircuit
BrouwerF1 Poly3GCircuit`. For `d = inst.dim ≥ 1`, `GCircuit.compileBrouwerToGCircuit` builds an
8-block equiangle averaging generalized circuit (`H = (max d 8) ^ 3`) and
`GCircuit.decodeBrouwerFromGCircuit` extracts a Definition 4.4 violation or panchromatic simplex.

## Main definitions

* `Cslib.Complexity.GCircuit.compileBrouwerToGCircuit`,
  `Cslib.Complexity.GCircuit.decodeBrouwerFromGCircuit`: compiler and rational witness extractor.

## Main results

* `Cslib.Complexity.GCircuit.part3_sum_prefix`, `Cslib.Complexity.GCircuit.part3_sum_approx`,
  `Cslib.Complexity.GCircuit.part3_diff_sub_goodColorSum_lt`: Part 3 prefix-sum and residual bounds.
* `Cslib.Complexity.GCircuit.compileBrouwerToGCircuit_wellFormed`,
  `Cslib.Complexity.GCircuit.compileBrouwerToGCircuit_polytime`,
  `Cslib.Complexity.GCircuit.decodeBrouwerFromGCircuit_polytime`,
  `Cslib.Complexity.GCircuit.decodeBrouwerFromGCircuit_sound`,
  `Cslib.Complexity.GCircuit.wellFormed_mem_searchDomain_poly3GCircuit`,
  `Cslib.Complexity.BrouwerF1_searchReducible_Poly3GCircuit`: reduction correctness and Lemma 5.6.

## References

* [X. Chen, X. Deng, and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
  Equilibria*][ChenDengTeng2009], Lemma 5.6 and Section 8.
* [C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The Complexity of Computing a Nash
  Equilibrium*][DaskalakisGoldbergPapadimitriou2009], and expository version
  [DaskalakisGoldbergPapadimitriou2009CACM].
* Reuses in-repo `Brouwer`, `GCircuit`, `EquiangleGeometry`, `Analysis.Brouwer`,
  `BitString.List.LowBits`, and multi-tape polynomial-time binary/rational arithmetic and decoders
  authored by Christian Reitwiessner, Edward Lockhart, Karn Seth, and Samuel Schlesinger.
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity.Brouwer Cslib.Sperner
open Turing.MultiTapeTM ComputableInPolyTime

namespace GCircuit

/-! ### Part 3 prefix-sum chains and aggregate residual (CDT Section 8.3) -/

section Part3Bridge

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private lemma part3_scaled_sum_ub {H K m : ℕ} {u : ℕ → ℕ} {x : ℕ → F}
    (hH : 1 ≤ H) (hKH : 100 * H ≤ K) (hm : m ≤ H)
    (hu : ∀ k < H, x (u k) ≤ (1 : F) / (K : F) + (1 : F) / (K : F) ^ 3) :
    (1 / (K : F)) * ∑ t ∈ Finset.range m, x (u t) ≤
      (H : F) / (K : F) ^ 2 + (H : F) * ((1 : F) / (K : F) ^ 3) := by
  have hKH' : (100 : F) * (H : F) ≤ (K : F) := by exact_mod_cast hKH
  have hHpos : (1 : F) ≤ (H : F) := by exact_mod_cast hH
  have h1 : ∑ t ∈ Finset.range m, x (u t) ≤
      (H : F) * ((1 : F) / (K : F) + (1 : F) / (K : F) ^ 3) :=
    (Finset.sum_le_sum fun t ht => hu t (lt_of_lt_of_le (Finset.mem_range.mp ht) hm)).trans <|
      by simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m : F) ≤ (H : F)) (by positivity)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [← sub_nonneg]
  field_simp [Nat.cast_ne_zero.mpr (by omega : K ≠ 0)]
  exact div_nonneg (by nlinarith) (by positivity)

section Part3Sum

variable {H K : ℕ} {u sc sum : ℕ → ℕ} {x : ℕ → F}
  (hKH : 100 * H ≤ K)
  (hu : ∀ k < H, x (u k) ≤ (1 : F) / (K : F) + (1 : F) / (K : F) ^ 3)
  (hsc : ∀ k < H,
    SatGate K ((1 : F) / (K : F) ^ 3) ⟨.mulConst, u k, 0, sc k, (1 : ℚ) / (K : ℚ)⟩ x)
  (hsum0 : SatGate K ((1 : F) / (K : F) ^ 3) ⟨.copy, sc 0, 0, sum 0, 0⟩ x)
  (hsumS : ∀ k, k + 1 < H →
    SatGate K ((1 : F) / (K : F) ^ 3) ⟨.add, sum k, sc (k + 1), sum (k + 1), 0⟩ x)

include hKH hu hsc hsum0 hsumS

/-- Prefix accuracy for a Part 3 scaled prefix-sum chain: prefix `sum k` tracks
`(1 / K) * ∑_{t ≤ k} x (u t)` within `2 * (k + 1) / K ^ 3`. -/
theorem part3_sum_prefix :
    ∀ k < H, |x (sum k) - (1 / (K : F)) * ∑ t ∈ Finset.range (k + 1), x (u t)| ≤
      ((2 * (k + 1) : ℕ) : F) * ((1 : F) / (K : F) ^ 3) := by
  intro k hk
  have hH : 1 ≤ H := by omega
  set ε : F := (1 : F) / (K : F) ^ 3
  have hKne : (K : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKH' : (100 : F) * (H : F) ≤ (K : F) := by exact_mod_cast hKH
  have hHpos : (1 : F) ≤ (H : F) := by exact_mod_cast hH
  have hsc_ok (j : ℕ) (hj : j < H) : |x (sc j) - (1 / (K : F)) * x (u j)| ≤ ε := by
    have hg := hsc j hj
    simp only [satGate_iff, satGateWith_iff, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hg
    have hlt : (1 / (K : F)) * x (u j) ≤ (1 : F) / (K : F) :=
      (mul_le_mul_of_nonneg_left (hu j hj) (by positivity)).trans (by
        rw [← sub_nonneg, show ε = 1 / (K : F) ^ 3 from rfl]
        field_simp [hKne]
        nlinarith)
    rw [min_eq_left hlt] at hg
    exact abs_sub_le_iff.mpr ⟨by linarith [hg.2], by linarith [hg.1]⟩
  have hcap : (H : F) / (K : F) ^ 2 + 3 * (H : F) * ε ≤ (1 : F) / (K : F) := by
    rw [← sub_nonneg, show ε = 1 / (K : F) ^ 3 from rfl]
    field_simp [hKne]
    nlinarith
  induction k with
  | zero =>
    have h0 := abs_sub_le_iff.mp (hsc_ok 0 hk)
    have hu0 := part3_scaled_sum_ub hH hKH hH hu
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.mul_one, Nat.cast_ofNat]
      at hu0 ⊢
    simp only [satGate_iff, satGateWith_iff] at hsum0
    rw [min_eq_left (by nlinarith [show (0 : F) ≤ ε by positivity])] at hsum0
    exact abs_sub_le_iff.mpr ⟨by linarith [hsum0.2], by linarith [hsum0.1]⟩
  | succ k ih =>
    have hprev := abs_sub_le_iff.mp (ih (by omega))
    have hcur := abs_sub_le_iff.mp (hsc_ok (k + 1) hk)
    have hu2 := part3_scaled_sum_ub hH hKH (by omega : k + 2 ≤ H) hu
    rw [Finset.sum_range_succ, mul_add] at hu2 ⊢
    have hkH : ((2 * (k + 1) : ℕ) : F) + 1 ≤ 2 * (H : F) := by
      exact_mod_cast (by omega : 2 * (k + 1) + 1 ≤ 2 * H)
    have hg := hsumS k hk
    simp only [satGate_iff, satGateWith_iff] at hg
    rw [min_eq_left (by nlinarith [show (0 : F) ≤ ε by positivity])] at hg
    have hcast : ((2 * (k + 1 + 1) : ℕ) : F) * ε = ((2 * (k + 1) : ℕ) : F) * ε + 2 * ε := by
      push_cast
      ring
    exact abs_sub_le_iff.mpr ⟨by linarith [hg.2], by linarith [hg.1]⟩

/-- Final output accuracy and upper bound for a Part 3 prefix-sum chain (`sum (H - 1)`). -/
theorem part3_sum_approx (hH : 1 ≤ H) :
    |x (sum (H - 1)) - (1 / (K : F)) * ∑ k ∈ Finset.range H, x (u k)| ≤
        2 * (H : F) / (K : F) ^ 3 ∧
      x (sum (H - 1)) ≤ (H : F) / (K : F) ^ 2 + 3 * (H : F) / (K : F) ^ 3 := by
  have hfinal := part3_sum_prefix hKH hu hsc hsum0 hsumS (H - 1) (by omega)
  have hub := part3_scaled_sum_ub hH hKH le_rfl hu
  rw [show H - 1 + 1 = H by omega,
    show ((2 * H : ℕ) : F) * ((1 : F) / (K : F) ^ 3) = 2 * (H : F) / (K : F) ^ 3 by
      push_cast
      ring] at hfinal
  exact ⟨hfinal, by linarith [(abs_sub_le_iff.mp hfinal).1,
    show (H : F) * ((1 : F) / (K : F) ^ 3) + 2 * (H : F) / (K : F) ^ 3 =
      3 * (H : F) / (K : F) ^ 3 by ring]⟩

end Part3Sum

/-- Aggregate Part 3 residual bound keeping the loop residual below
`(inst.dim + 2) / K ^ 2 - 4 / K ^ 3`. -/
theorem part3_diff_sub_goodColorSum_lt {H K : ℕ} {inst : BrouwerF1Instance}
    {v : Fin inst.dim → ℕ → ℕ} {vPos vNeg : ℕ} {uPos uNeg : ℕ → ℕ} {x : ℕ → F}
    (hdH : inst.dim ≤ H) (hKH : 100 * H ≤ K) (hp1 : Part1Approx H K v x) (i : Fin inst.dim)
    (hpart3 :
      |x vPos - (1 / (K : F)) * ∑ k ∈ Finset.range H, x (uPos k)| ≤
        2 * (H : F) / (K : F) ^ 3 ∧
      |x vNeg - (1 / (K : F)) * ∑ k ∈ Finset.range H, x (uNeg k)| ≤
        2 * (H : F) / (K : F) ^ 3)
    (hbad_diff : ∀ k ∈ poorlyPosSet H K v x,
      |x (uPos k.val) - x (uNeg k.val)| ≤ (1 : F) / (K : F) + (1 : F) / (K : F) ^ 3)
    (hgood_col : ∀ k ∈ wellPosSet H K v x,
      |(1 / (K : F)) * (x (uPos k.val) - x (uNeg k.val)) -
        colorVec K (inst.color (samplePt K v x k)) i| ≤ 2 * ((1 : F) / (K : F) ^ 3) / (K : F)) :
    |(x vPos - x vNeg) -
      goodColorSum K (wellPosSet H K v x) (fun k => inst.color (samplePt K v x k)) i| +
      4 * ((1 : F) / (K : F) ^ 3) < ((inst.dim + 2 : ℕ) : F) / (K : F) ^ 2 := by
  set IG := wellPosSet H K v x
  set IB := poorlyPosSet H K v x
  have hK100 : 100 ≤ K := by
    have := i.isLt
    omega
  have hKpos : (0 : F) < (K : F) := Nat.cast_pos.mpr (by omega)
  have hIB : (IB.card : F) ≤ (inst.dim : F) := by exact_mod_cast card_poorlyPositioned_le hp1 hKH
  have hIG_err : |∑ k ∈ IG, (1 / (K : F)) * (x (uPos k.val) - x (uNeg k.val)) -
      goodColorSum K IG (fun k => inst.color (samplePt K v x k)) i| ≤
      2 * (H : F) / (K : F) ^ 4 := by
    rw [goodColorSum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ => (2 : F) / (K : F) ^ 4) fun k hk =>
        (hgood_col k hk).trans_eq (by rw [mul_one_div, div_div, ← pow_succ])).trans <| by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hcard : (IG.card : F) ≤ (H : F) := by
          exact_mod_cast (Finset.card_le_univ IG).trans_eq (Fintype.card_fin H)
        exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hIB_err : |∑ k ∈ IB, (1 / (K : F)) * (x (uPos k.val) - x (uNeg k.val))| ≤
      (inst.dim : F) / (K : F) ^ 2 + (inst.dim : F) / (K : F) ^ 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ => (1 : F) / (K : F) ^ 2 + (1 : F) / (K : F) ^ 4)
        fun k hk => ?_).trans (by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hIB (by positivity)).trans_eq (by ring))
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hKpos)]
    exact (mul_le_mul_of_nonneg_left (hbad_diff k hk) (by positivity)).trans_eq
      (by field_simp [hKpos.ne'])
  have hsplit : (1 / (K : F)) * ∑ k ∈ Finset.range H, x (uPos k) -
      (1 / (K : F)) * ∑ k ∈ Finset.range H, x (uNeg k) =
      ∑ k ∈ IG, (1 / (K : F)) * (x (uPos k.val) - x (uNeg k.val)) +
        ∑ k ∈ IB, (1 / (K : F)) * (x (uPos k.val) - x (uNeg k.val)) := by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, ← mul_sub,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have htri : |(x vPos - x vNeg) -
      goodColorSum K IG (fun k => inst.color (samplePt K v x k)) i| ≤
      4 * (H : F) / (K : F) ^ 3 + 2 * (H : F) / (K : F) ^ 4 +
        (inst.dim : F) / (K : F) ^ 2 + (inst.dim : F) / (K : F) ^ 4 := by
    have h1 := abs_sub_le_iff.mp hpart3.1
    have h2 := abs_sub_le_iff.mp hpart3.2
    have h3 := abs_sub_le_iff.mp hIG_err
    have h4 := abs_le.mp hIB_err
    have h24 : 2 * (H : F) / (K : F) ^ 3 + 2 * (H : F) / (K : F) ^ 3 =
        4 * (H : F) / (K : F) ^ 3 := by ring
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hslack : 4 * (H : F) / (K : F) ^ 3 + 2 * (H : F) / (K : F) ^ 4 +
      (inst.dim : F) / (K : F) ^ 2 + (inst.dim : F) / (K : F) ^ 4 +
      4 * ((1 : F) / (K : F) ^ 3) < ((inst.dim + 2 : ℕ) : F) / (K : F) ^ 2 := by
    rw [← sub_pos]
    push_cast
    field_simp [hKpos.ne']
    nlinarith [show (100 : F) ≤ (K : F) by exact_mod_cast hK100,
      show (100 : F) * (H : F) ≤ (K : F) by exact_mod_cast hKH,
      show (inst.dim : F) ≤ (H : F) by exact_mod_cast hdH]
  linarith

end Part3Bridge

/-! ### 8-block equiangle averaging circuit compiler -/

section Compiler

private def sampleCount (d : ℕ) : ℕ :=
  let m := if d ≤ 8 then 8 else d
  m * m * m

private lemma sampleCount_bounds (d : ℕ) :
    512 ≤ sampleCount d ∧ 2 * d ^ 2 + 5 * d < sampleCount d := by
  unfold sampleCount
  dsimp only
  split_ifs with h
  · exact ⟨by decide, by nlinarith⟩
  · push Not at h
    exact ⟨by nlinarith, by nlinarith⟩

private def offNode (k : ℕ) : ℕ := 5 + k
private def vNode (H i k : ℕ) : ℕ := 5 + H + i * H + k
private def extNode (d H k i r : ℕ) : ℕ := 5 + H + d * H + (k * d + i) * 7 + r
private def simNode (d H gLen k j : ℕ) : ℕ := 5 + H + 8 * (d * H) + k * gLen + j

private def simWireNode (d H gLen k w : ℕ) : ℕ :=
  if w < 3 * d then extNode d H k (w / 3) (3 * (2 - w % 3))
  else simNode d H gLen k (w - 3 * d)

private def scNode (d H gLen s k : ℕ) : ℕ := 5 + H + 8 * (d * H) + H * gLen + s * H + k
private def sumNode (d H gLen s k : ℕ) : ℕ := 5 + H + 10 * (d * H) + H * gLen + s * H + k
private def loopNode (d H gLen i b : ℕ) : ℕ := 5 + H + 12 * (d * H) + H * gLen + 2 * i + b
private def usedNodes (d H gLen : ℕ) : ℕ := 5 + H + 12 * (d * H) + H * gLen + 2 * d

private def totalNodes (d gLen : ℕ) : ℕ :=
  usedNodes d (sampleCount d) gLen + 100 * sampleCount d

private def colorOutNode (d H gLen : ℕ) (outs : List ℕ) (k s : ℕ) : ℕ :=
  simBoolArg 0 (3 * d + gLen) (simWireNode d H gLen k) outs s

private def globalGates (K : ℕ) : List GCircuitGate :=
  [ ⟨.const, 0, 0, 0, 0⟩, ⟨.const, 0, 0, 1, 1 / (K : ℚ)⟩, ⟨.const, 0, 0, 2, 1 / (2 * (K : ℚ))⟩,
    ⟨.const, 0, 0, 3, 1 / (4 * (K : ℚ))⟩, ⟨.const, 0, 0, 4, 1 / (8 * (K : ℚ))⟩ ]

private def offGates (H K : ℕ) : List GCircuitGate :=
  (List.range H).map fun k => ⟨.const, 0, 0, offNode k, (k : ℚ) / (8 * (K : ℚ) * (K : ℚ))⟩

private def vGates (d H gLen : ℕ) : List GCircuitGate :=
  (List.range d).flatMap fun i => (List.range H).map fun k =>
    if k = 0 then ⟨.copy, loopNode d H gLen i 1, 0, vNode H i 0, 0⟩
    else ⟨.add, vNode H i 0, offNode k, vNode H i k, 0⟩

private def extGates (d H : ℕ) : List GCircuitGate :=
  (List.range H).flatMap fun k => (List.range d).flatMap fun i =>
    extractBitsGates 2 3 4 (vNode H i k) (extNode d H k i 0)

private def simGates (d H K : ℕ) (gates : List (Boolean.Op × List ℕ)) : List GCircuitGate :=
  let gLen := gates.length
  (List.range H).flatMap fun k => gates.zipIdx.map fun gj =>
    simBoolGate K 0 1 (3 * d) gj.2 (simNode d H gLen k gj.2) (simWireNode d H gLen k) gj.1

private def scGates (d H K gLen : ℕ) (outs : List ℕ) : List GCircuitGate :=
  (List.range (2 * d)).flatMap fun s => (List.range H).map fun k =>
    ⟨.mulConst, colorOutNode d H gLen outs k s, 0, scNode d H gLen s k, (1 : ℚ) / (K : ℚ)⟩

private def sumGates (d H gLen : ℕ) : List GCircuitGate :=
  (List.range (2 * d)).flatMap fun s => (List.range H).map fun k =>
    if k = 0 then ⟨.copy, scNode d H gLen s 0, 0, sumNode d H gLen s 0, 0⟩
    else ⟨.add, sumNode d H gLen s (k - 1), scNode d H gLen s k, sumNode d H gLen s k, 0⟩

private def loopGates (d H gLen : ℕ) : List GCircuitGate :=
  (List.range d).flatMap fun i =>
    [ ⟨.add, vNode H i 0, sumNode d H gLen (2 * i) (H - 1), loopNode d H gLen i 0, 0⟩,
      ⟨.sub, loopNode d H gLen i 0, sumNode d H gLen (2 * i + 1) (H - 1),
        loopNode d H gLen i 1, 0⟩ ]

/-- Compile a `BrouwerF1Instance` into a `GCircuitCode` implementing the 8-block equiangle
averaging circuit of Section 8 of [ChenDengTeng2009] (returning `⟨4, []⟩` when `inst.dim = 0`). -/
def compileBrouwerToGCircuit (inst : BrouwerF1Instance) : GCircuitCode :=
  if inst.dim = 0 then ⟨4, []⟩
  else
    let d := inst.dim
    let H := sampleCount d
    let K := totalNodes d inst.circuit.1.length
    ⟨K, globalGates K ++ offGates H K ++ vGates d H inst.circuit.1.length ++ extGates d H ++
      simGates d H K inst.circuit.1 ++ scGates d H K inst.circuit.1.length inst.circuit.2 ++
      sumGates d H inst.circuit.1.length ++ loopGates d H inst.circuit.1.length⟩

private lemma numNodes_compile {inst : BrouwerF1Instance} (hd : inst.dim ≠ 0) :
    (compileBrouwerToGCircuit inst).numNodes = totalNodes inst.dim inst.circuit.1.length := by
  simp [compileBrouwerToGCircuit, hd]

private lemma totalNodes_ge (d gLen : ℕ) :
    100 * sampleCount d ≤ totalNodes d gLen ∧
      usedNodes d (sampleCount d) gLen ≤ totalNodes d gLen :=
  ⟨Nat.le_add_left _ _, Nat.le_add_right _ _⟩

private lemma range_flatMap_range_add (b m n : ℕ) :
    ((List.range m).flatMap fun i => (List.range n).map fun j => b + i * n + j) =
      (List.range (m * n)).map (b + ·) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, Nat.succ_mul,
      List.range_add, List.map_append, List.map_map]
    exact congrArg (_ ++ ·) (List.map_congr_left fun _ _ => by simp [Nat.add_assoc])

private lemma map_range_append {b₁ b₂ m n : ℕ} (h : b₂ = b₁ + m) :
    (List.range m).map (b₁ + ·) ++ (List.range n).map (b₂ + ·) =
      (List.range (m + n)).map (b₁ + ·) := by
  simp [h, List.range_add, List.map_append, Function.comp_def, Nat.add_assoc]

private lemma vNode_bounds {d H i k : ℕ} (hi : i < d) (hk : k < H) :
    5 + H ≤ vNode H i k ∧ vNode H i k < 5 + H + d * H := by
  unfold vNode
  exact ⟨by omega, by nlinarith⟩

private lemma extNode_bounds {d H k i r : ℕ} (hk : k < H) (hi : i < d) (hr : r ≤ 7) :
    5 + H + d * H ≤ extNode d H k i 0 ∧ extNode d H k i 0 + r ≤ 5 + H + 8 * (d * H) := by
  unfold extNode
  exact ⟨by omega, by nlinarith⟩

private lemma simNode_bounds {d H gLen k j : ℕ} (hk : k < H) (hj : j < gLen) :
    5 + H + 8 * (d * H) ≤ simNode d H gLen k j ∧
      simNode d H gLen k j < 5 + H + 8 * (d * H) + H * gLen := by
  unfold simNode
  exact ⟨by omega, by nlinarith⟩

private lemma sumNode_bounds {d H gLen s k : ℕ} (hs : s < 2 * d) (hk : k < H) :
    5 + H + 10 * (d * H) + H * gLen ≤ sumNode d H gLen s k ∧
      sumNode d H gLen s k < 5 + H + 12 * (d * H) + H * gLen := by
  unfold sumNode
  exact ⟨by omega, by nlinarith⟩

private lemma simWireNode_bounds {d H gLen K k w : ℕ} (hk : k < H) (hw : w < 3 * d + gLen)
    (hK : usedNodes d H gLen ≤ K) :
    simWireNode d H gLen k w < K ∧ simWireNode d H gLen k w ≠ 1 := by
  unfold usedNodes at hK
  unfold simWireNode
  split_ifs with h3d
  · obtain ⟨he1, he2⟩ := extNode_bounds (d := d) (H := H) hk (by omega : w / 3 < d)
      (by omega : 3 * (2 - w % 3) + 1 ≤ 7)
    unfold extNode at he1 he2 ⊢
    omega
  · obtain ⟨hs1, hs2⟩ := simNode_bounds (d := d) (H := H) (gLen := gLen) hk
      (by omega : w - 3 * d < gLen)
    omega

private lemma colorOutNode_lt {d H gLen K k s : ℕ} {outs : List ℕ} (hk : k < H)
    (hK : usedNodes d H gLen ≤ K) : colorOutNode d H gLen outs k s < K := by
  have hK5 : 5 ≤ K := by
    unfold usedNodes at hK
    omega
  unfold colorOutNode simBoolArg
  split
  · omega
  · split_ifs with hw
    · exact (simWireNode_bounds hk hw hK).1
    · omega

private lemma map_out_compileBrouwerToGCircuit {inst : BrouwerF1Instance} (hd : inst.dim ≠ 0) :
    (compileBrouwerToGCircuit inst).gates.map GCircuitGate.out =
      List.range (usedNodes inst.dim (sampleCount inst.dim) inst.circuit.1.length) := by
  simp only [compileBrouwerToGCircuit, hd, ↓reduceIte, List.map_append]
  set d := inst.dim
  set H := sampleCount d
  set g := inst.circuit.1.length
  have hb3 : (extGates d H).map GCircuitGate.out =
      (List.range (7 * (d * H))).map (5 + H + d * H + ·) := by
    simp only [extGates, List.map_flatMap, map_out_extractBitsGates, extNode, Nat.add_zero]
    simp_rw [Nat.add_mul, ← Nat.add_assoc, range_flatMap_range_add, Nat.mul_assoc]
    rw [range_flatMap_range_add, show H * (d * 7) = 7 * (d * H) by ring]
  have hb4 : (simGates d H (totalNodes d g) inst.circuit.1).map GCircuitGate.out =
      (List.range (H * g)).map (5 + H + 8 * (d * H) + ·) := by
    have hstep (k : ℕ) : (inst.circuit.1.zipIdx.map fun x =>
        5 + H + 8 * (d * H) + k * inst.circuit.1.length + x.2) =
        (List.range g).map (5 + H + 8 * (d * H) + k * g + ·) :=
      List.ext_getElem (by simp [g]) fun _ _ _ => by simp [g]
    simpa only [simGates, List.map_flatMap, List.map_map, Function.comp_def, simBoolGate_out,
      simNode, hstep] using range_flatMap_range_add (5 + H + 8 * (d * H)) H g
  have hb7 : (loopGates d H g).map GCircuitGate.out =
      (List.range (2 * d)).map (5 + H + 12 * (d * H) + H * g + ·) := by
    simpa [loopGates, List.map_flatMap, loopNode, List.range_succ, Nat.mul_comm,
      Nat.mul_two] using range_flatMap_range_add (5 + H + 12 * (d * H) + H * g) d 2
  have hite (b k : ℕ) : (if k = 0 then b + 0 else b + k) = b + k := by split_ifs <;> omega
  simp only [globalGates, offGates, offNode, vGates, vNode, scGates, scNode, sumGates, sumNode,
    apply_ite GCircuitGate.out, List.map_cons, List.map_nil, List.map_map, List.map_flatMap,
    Function.comp_def, hite, range_flatMap_range_add, hb3, hb4, hb7,
    show [0, 1, 2, 3, 4] = (List.range 5).map (0 + ·) by decide]
  repeat rw [map_range_append (by ring)]
  simpa [usedNodes] using congrArg List.range (by ring :
    5 + H + d * H + 7 * (d * H) + H * g + 2 * d * H + 2 * d * H + 2 * d =
      5 + H + 12 * (d * H) + H * g + 2 * d)

private lemma blocks0123_wellFormed {d H gLen K : ℕ} (hH : 1 ≤ H)
    (hused : usedNodes d H gLen ≤ K) :
    ∀ g ∈ globalGates K ++ offGates H K ++ vGates d H gLen ++ extGates d H, g.WellFormed K := by
  unfold usedNodes at hused
  have hKpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr (by omega)
  intro g hg
  rcases (by simpa only [List.mem_append] using hg) with ((hg | hg) | hg) | hg
  · simp only [globalGates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp only [GCircuitGate.wellFormed_iff] <;>
      first | exact ⟨by omega, le_rfl, by positivity⟩ | exact ⟨by omega, by positivity, le_rfl⟩
            | exact ⟨by omega, by positivity,
                (div_le_div_iff₀ (by positivity) hKpos).mpr (by linarith)⟩
  · rcases (by simpa [offGates] using hg) with ⟨k, hk, rfl⟩
    simp only [GCircuitGate.wellFormed_iff, offNode]
    exact ⟨by omega, by positivity, (div_le_div_iff₀ (by positivity) hKpos).mpr
      (by nlinarith [show (k : ℚ) ≤ (K : ℚ) by exact_mod_cast (by omega : k ≤ K)])⟩
  · rcases (by simpa [vGates] using hg) with ⟨i, hi, k, hk, rfl⟩
    have := (vNode_bounds hi hk).2
    have := vNode_bounds hi hH
    split_ifs <;> simp only [GCircuitGate.wellFormed_iff, offNode, loopNode] <;> omega
  · rcases (by simpa [extGates] using hg) with ⟨k, hk, i, hi, hg⟩
    have := vNode_bounds hi hk
    have := extNode_bounds hk hi (le_refl 7)
    exact extractBitsGates_wellFormed (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) g hg

private lemma blocks4567_wellFormed {d H K : ℕ} {code : CircuitCode}
    (hH : 1 ≤ H) (hused : usedNodes d H code.1.length ≤ K) :
    ∀ g ∈ simGates d H K code.1 ++ scGates d H K code.1.length code.2 ++
        sumGates d H code.1.length ++ loopGates d H code.1.length, g.WellFormed K := by
  have hused' : 5 + H + 12 * (d * H) + H * code.1.length + 2 * d ≤ K := hused
  intro g hg
  rcases (by simpa only [List.mem_append] using hg) with ((hg | hg) | hg) | hg
  · simp only [simGates, List.mem_flatMap, List.mem_map, List.mem_range] at hg
    rcases hg with ⟨k, hk, gj, hgj, rfl⟩
    have hgj_lt : gj.2 < code.1.length := by
      simpa using Option.isSome_iff_exists.mpr ⟨gj.1, List.mem_zipIdx_iff_getElem?.mp hgj⟩
    have := (simNode_bounds (d := d) (H := H) hk hgj_lt).2
    exact simBoolGate_wellFormed (by omega) (by omega) (by omega) (by decide)
      (fun w hw => simWireNode_bounds hk (by omega) hused)
  · rcases (by simpa [scGates] using hg) with ⟨s, hs, k, hk, rfl⟩
    simp only [GCircuitGate.wellFormed_iff, scNode]
    exact ⟨by nlinarith, colorOutNode_lt (outs := code.2) (s := s) hk hused, by positivity,
      by simpa only [one_div] using inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (by omega : 1 ≤ K))⟩
  · rcases (by simpa [sumGates] using hg) with ⟨s, hs, (_ | k), hk, rfl⟩ <;>
      simp only [GCircuitGate.wellFormed_iff, sumNode, scNode, ↓reduceIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith, by nlinarith, ne_of_gt (by nlinarith)⟩
  · rcases (by simpa [loopGates] using hg) with ⟨i, hi, hloop⟩
    have := vNode_bounds hi hH
    have := sumNode_bounds (gLen := code.1.length) (by omega : 2 * i < 2 * d)
      (by omega : H - 1 < H)
    have := sumNode_bounds (gLen := code.1.length) (by omega : 2 * i + 1 < 2 * d)
      (by omega : H - 1 < H)
    rcases hloop with rfl | rfl <;> simp only [GCircuitGate.wellFormed_iff, loopNode] <;> omega

/-- Every compiled circuit `compileBrouwerToGCircuit inst` is syntactically well-formed. -/
theorem compileBrouwerToGCircuit_wellFormed (inst : BrouwerF1Instance) :
    (compileBrouwerToGCircuit inst).WellFormed := by
  rw [GCircuitCode.wellFormed_iff]
  by_cases hd : inst.dim = 0
  · simp [compileBrouwerToGCircuit, hd]
  · have hH := (sampleCount_bounds inst.dim).1
    obtain ⟨_, hused⟩ := totalNodes_ge inst.dim inst.circuit.1.length
    refine ⟨?_, ?_, fun g hg => ?_⟩
    · rw [numNodes_compile hd]
      omega
    · rw [map_out_compileBrouwerToGCircuit hd]
      exact List.nodup_range
    · rw [numNodes_compile hd]
      simp only [compileBrouwerToGCircuit, hd, ↓reduceIte, List.mem_append] at hg
      rcases hg with (((hg03 | hg) | hg) | hg) | hg
      · exact blocks0123_wellFormed (by omega) hused g (by simpa only [List.mem_append] using hg03)
      all_goals exact blocks4567_wellFormed (by omega) hused g (by simp [hg])

end Compiler

/-! ### Polynomial-time compiler and rational witness extractor -/

section PolyTimeAndDecoder

@[local fun_prop]
private theorem opToNat_polytime :
    ComputableInPolyTime Boolean.Op.toNat Boolean.encOp encUnary :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop]
private theorem sampleCount_polytime : ComputableInPolyTime sampleCount encUnary encUnary := by
  polytime [sampleCount]

private lemma simBoolArg_eq_min (zeroNode bound : ℕ) (wireNode : ℕ → ℕ) (args : List ℕ) (a : ℕ) :
    simBoolArg zeroNode bound wireNode args a =
      Option.elim args[a]? zeroNode fun w =>
        if min bound w < bound then wireNode (min bound w) else zeroNode := by
  unfold simBoolArg
  cases args[a]? with
  | none => rfl
  | some w =>
    by_cases hlt : w < bound
    · simp [hlt, min_eq_right (Nat.le_of_lt hlt)]
    · simp [hlt]

section CompilerPoly

variable {α : Type} {encIn : α ↪ List Bool} {d H K gLen k w : α → ℕ}
  (hd : ComputableInPolyTime d encIn encUnary)
include hd

private theorem totalNodes_polytime (hg : ComputableInPolyTime gLen encIn encUnary) :
    ComputableInPolyTime (fun x => totalNodes (d x) (gLen x)) encIn encUnary := by
  polytime [totalNodes, usedNodes]

private theorem simWireNode_polytime (hH : ComputableInPolyTime H encIn encUnary)
    (hg : ComputableInPolyTime gLen encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => simWireNode (d x) (H x) (gLen x) (k x) (w x)) encIn encUnary :=
  by polytime [simWireNode, extNode, simNode]

attribute [local fun_prop] simWireNode_polytime

private theorem simGates_polytime {gates : α → List (Boolean.Op × List ℕ)}
    (hH : ComputableInPolyTime H encIn encUnary) (hK : ComputableInPolyTime K encIn encUnary)
    (hgates : ComputableInPolyTime gates encIn (encList Boolean.encGate)) :
    ComputableInPolyTime (fun x => simGates (d x) (H x) (K x) (gates x))
      encIn (encList encGCircuitGate) := by
  have heq : (fun x => simGates (d x) (H x) (K x) (gates x)) = fun x =>
      let gLen := (gates x).length
      (List.range (H x)).flatMap fun k => (gates x).zipIdx.map fun gj =>
        let b := 3 * d x + gj.2
        let u := Option.elim gj.1.2[0]? 0 fun w =>
          if min b w < b then simWireNode (d x) (H x) gLen k (min b w) else 0
        let w := Option.elim gj.1.2[1]? 0 fun w =>
          if min b w < b then simWireNode (d x) (H x) gLen k (min b w) else 0
        let out := simNode (d x) (H x) gLen k gj.2
        if gj.1.1.toNat = 0 then ⟨.const, 0, 0, out, 0⟩
        else if gj.1.1.toNat = 1 then ⟨.const, 0, 0, out, (1 : ℚ) / (K x : ℚ)⟩
        else if gj.1.1.toNat = 2 then ⟨.not, u, 0, out, 0⟩
        else if gj.1.1.toNat = 3 then
          if u = w then ⟨.and, u, 1, out, 0⟩ else ⟨.and, u, w, out, 0⟩
        else if u = w then ⟨.and, u, 1, out, 0⟩ else ⟨.or, u, w, out, 0⟩ := by
    funext x
    refine List.flatMap_congr fun k _ => List.map_congr_left fun ⟨⟨op, args⟩, j⟩ _ => ?_
    cases op with
    | const b => cases b <;> rfl
    | not | and | or => simp [simBoolGate, Boolean.Op.toNat, simBoolArg_eq_min]
  rw [heq]
  have _ : ComputableInPolyTime (fun x => (K x : ℚ)) encIn encRat :=
    rat_natCast.comp (unary_to_binary.comp hK)
  polytime [simNode]

private theorem scGates_polytime {outs : α → List ℕ} (hH : ComputableInPolyTime H encIn encUnary)
    (hK : ComputableInPolyTime K encIn encUnary) (hg : ComputableInPolyTime gLen encIn encUnary)
    (houts : ComputableInPolyTime outs encIn (encList encNat)) :
    ComputableInPolyTime (fun x => scGates (d x) (H x) (K x) (gLen x) (outs x))
      encIn (encList encGCircuitGate) := by
  have heq : (fun x => scGates (d x) (H x) (K x) (gLen x) (outs x)) = fun x =>
      (List.range (2 * d x)).flatMap fun s => (List.range (H x)).map fun k =>
        let b := 3 * d x + gLen x
        let inp := Option.elim (outs x)[s]? 0 fun w =>
          if min b w < b then simWireNode (d x) (H x) (gLen x) k (min b w) else 0
        ⟨.mulConst, inp, 0, scNode (d x) (H x) (gLen x) s k, (1 : ℚ) / (K x : ℚ)⟩ :=
    funext fun x => List.flatMap_congr fun _ _ => List.map_congr_left fun _ _ => by
      simp [colorOutNode, simBoolArg_eq_min]
  rw [heq]
  have _ : ComputableInPolyTime (fun x => (K x : ℚ)) encIn encRat :=
    rat_natCast.comp (unary_to_binary.comp hK)
  polytime [scNode]

end CompilerPoly

attribute [local fun_prop] totalNodes_polytime simWireNode_polytime simGates_polytime
  scGates_polytime

/-- `compileBrouwerToGCircuit` is computable in polynomial time under `encBrouwerF1` and
`encGCircuit`. -/
theorem compileBrouwerToGCircuit_polytime :
    ComputableInPolyTime compileBrouwerToGCircuit encBrouwerF1 encGCircuit := by
  polytime [compileBrouwerToGCircuit, globalGates, offGates, vGates, extGates, extractBitsGates,
    sumGates, loopGates, offNode, vNode, extNode, scNode, sumNode, loopNode]

private def isGoodSampleB (d H K : ℕ) (xs : List ℚ) (k : ℕ) : Bool :=
  let Kq : ℚ := (K : ℚ)
  let thresh : ℚ := (80 : ℚ) / (Kq * Kq)
  (List.range d).all fun i =>
    let a : ℚ := (8 : ℚ) * Kq * xs.getD (vNode H i k) 0
    (List.range 8).all fun t => decide (thresh < a - (t : ℚ)) || decide (thresh < -(a - (t : ℚ)))

private def sampleCoords (d H K : ℕ) (xs : List ℚ) (k : ℕ) : List ℕ :=
  (List.range d).map fun i => truncCoord ((8 : ℚ) * (K : ℚ) * xs.getD (vNode H i k) 0)

private def sampleWord (d H K : ℕ) (xs : List ℚ) (k : ℕ) : List Bool :=
  (sampleCoords d H K xs k).flatMap (lowBits 3)

private def isValidSampleB (inst : BrouwerF1Instance) (d H K : ℕ) (xs : List ℚ) (k : ℕ) : Bool :=
  let coords := sampleCoords d H K xs k
  let out := evalCircuitOutputs inst.circuit (sampleWord d H K xs k)
  let onBdy := coords.any fun v => decide (v = 0) || decide (v = 7)
  let bcol := Option.elim ((List.range d).reverse.find? fun i => decide (coords.getD i 1 = 0)) 0
    (· + 1)
  decide (out = encodeColorBitsRaw d (decodeColorBitsRaw d out)) &&
    (!onBdy || decide (out = encodeColorBitsRaw d bcol))

/-- Polynomial-time rational witness extractor mapping a `Poly3GCircuit` solution of
`compileBrouwerToGCircuit inst` back to a `BrouwerF1` witness for `inst`. -/
def decodeBrouwerFromGCircuit (p : BrouwerF1Instance × List Bool) : List Bool :=
  let inst := p.1
  if inst.dim = 0 then
    if (evalCircuitOutputs inst.circuit []).isEmpty then [true] else [false]
  else
    let d := inst.dim
    let H := sampleCount d
    let K := totalNodes d inst.circuit.1.length
    let xs := (Decoder.list Decoder.rat).decode p.2
    let good := (List.range H).filter (isGoodSampleB d H K xs)
    Option.elim (good.find? fun k => !isValidSampleB inst d H K xs k)
      (true :: (List.range (d + 1)).flatMap fun c =>
        sampleWord d H K xs ((good.find? fun k =>
          decide (evalCircuitOutputs inst.circuit (sampleWord d H K xs k) =
            encodeColorBitsRaw d c)).getD 0))
      (fun k => false :: sampleWord d H K xs k)

@[local fun_prop]
private theorem truncCoord_polytime :
    ComputableInPolyTime (truncCoord (F := ℚ)) encRat encUnary := by
  have heq : (truncCoord (F := ℚ)) = fun a =>
      if decide ((7 : ℚ) < a) then 7 else if decide ((6 : ℚ) < a) then 6
      else if decide ((5 : ℚ) < a) then 5 else if decide ((4 : ℚ) < a) then 4
      else if decide ((3 : ℚ) < a) then 3 else if decide ((2 : ℚ) < a) then 2
      else if decide ((1 : ℚ) < a) then 1 else 0 := funext fun _ => by simp [truncCoord]
  rw [heq]
  polytime

@[local fun_prop]
private theorem eq_encodeColorBitsRaw_polytime {α : Type} {encIn : α ↪ List Bool}
    {bits : α → List Bool} {d c : α → ℕ} (hb : ComputableInPolyTime bits encIn encBits)
    (hd : ComputableInPolyTime d encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => decide (bits x = encodeColorBitsRaw (d x) (c x)))
      encIn encBool := by
  have _ : ComputableInPolyTime (fun x => encodeColorBitsRaw (d x) (c x)) encIn encBits := by
    unfold encodeColorBitsRaw colorBitPair
    refine flatMapToBitsWithInput (range.comp hd) ?_
    polytime
  polytime

section DecoderPoly

variable {α : Type} {encIn : α ↪ List Bool} {d H K k : α → ℕ} {xs : α → List ℚ}
  (hd : ComputableInPolyTime d encIn encUnary) (hH : ComputableInPolyTime H encIn encUnary)
  (hK : ComputableInPolyTime K encIn encUnary)
  (hxs : ComputableInPolyTime xs encIn (encList encRat))
  (hk : ComputableInPolyTime k encIn encUnary)
include hd hH hK hxs hk

private theorem isGoodSampleB_polytime :
    ComputableInPolyTime (fun x => isGoodSampleB (d x) (H x) (K x) (xs x) (k x)) encIn encBool := by
  have _ : ComputableInPolyTime (fun x => (K x : ℚ)) encIn encRat :=
    rat_natCast.comp (unary_to_binary.comp hK)
  polytime [isGoodSampleB, vNode]

private theorem sampleCoords_polytime :
    ComputableInPolyTime (fun x => sampleCoords (d x) (H x) (K x) (xs x) (k x))
      encIn (encList encUnary) := by
  have _ : ComputableInPolyTime (fun x => (K x : ℚ)) encIn encRat :=
    rat_natCast.comp (unary_to_binary.comp hK)
  polytime [sampleCoords, vNode]

@[local fun_prop]
private theorem sampleWord_polytime :
    ComputableInPolyTime (fun x => sampleWord (d x) (H x) (K x) (xs x) (k x)) encIn encBits := by
  unfold sampleWord
  refine flatMapToBitsWithInput (enc := encUnary) (sampleCoords_polytime hd hH hK hxs hk) ?_
  have heq : (fun p : α × ℕ => lowBits 3 p.2) = fun p =>
      [decide (p.2 % 2 = 1), decide ((p.2 / 2) % 2 = 1), decide ((p.2 / 4) % 2 = 1)] :=
    funext fun p => by simp [lowBits, List.range_succ, Nat.testBit_eq_decide_div_mod_eq]
  rw [heq]
  polytime

private theorem isValidSampleB_polytime {inst : α → BrouwerF1Instance}
    (hinst : ComputableInPolyTime inst encIn encBrouwerF1) :
    ComputableInPolyTime (fun x => isValidSampleB (inst x) (d x) (H x) (K x) (xs x) (k x))
      encIn encBool := by
  have _ := sampleCoords_polytime hd hH hK hxs hk
  polytime [isValidSampleB, decodeColorBitsRaw]

end DecoderPoly

attribute [local fun_prop] isGoodSampleB_polytime sampleCoords_polytime sampleWord_polytime
  isValidSampleB_polytime

/-- `decodeBrouwerFromGCircuit` is computable in polynomial time under
`encProd encBrouwerF1 encBits` and `encBits`. -/
theorem decodeBrouwerFromGCircuit_polytime :
    ComputableInPolyTime decodeBrouwerFromGCircuit (encProd encBrouwerF1 encBits) encBits := by
  have _ : ComputableInPolyTime (fun p : BrouwerF1Instance × List Bool =>
      (Decoder.list Decoder.rat).decode p.2) (encProd encBrouwerF1 encBits) (encList encRat) :=
    (Decoder.list Decoder.rat).computableInPolyTime.comp (snd encBrouwerF1 encBits)
  polytime [decodeBrouwerFromGCircuit]

end PolyTimeAndDecoder

/-! ### Soundness of the witness extractor -/

section Soundness

private abbrev HOf (inst : BrouwerF1Instance) : ℕ := sampleCount inst.dim
private abbrev gOf (inst : BrouwerF1Instance) : ℕ := inst.circuit.1.length
private abbrev KOf (inst : BrouwerF1Instance) : ℕ := totalNodes inst.dim inst.circuit.1.length
private abbrev εOf (inst : BrouwerF1Instance) : ℚ := (1 : ℚ) / (KOf inst : ℚ) ^ 3

private lemma boundaryColorExpr_eq {d : ℕ} (p : Fin d → ℕ) :
    Option.elim ((List.range d).reverse.find? fun i => decide ((List.ofFn p).getD i 1 = 0)) 0
      (· + 1) = (hypergridBoundaryColor p).val := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.find?_cons, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.lt_succ_self,
      ↓reduceDIte, Option.getD_some, hypergridBoundaryColor]
    by_cases h0 : p (Fin.last n) = 0
    · simp only [Fin.last] at h0 ⊢
      simp [h0]
    · simp only [h0, ↓reduceIte, Fin.val_castSucc, show p ⟨n, Nat.lt_succ_self n⟩ ≠ 0 from h0,
        decide_false]
      rw [← ih (Fin.init p)]
      congr 1
      refine List.find?_congr rfl fun i hi => ?_
      have hin : i < n := List.mem_range.mp (List.mem_reverse.mp hi)
      simp [List.getD_eq_getElem?_getD, hin, Nat.lt_succ_of_lt hin, Fin.init]

private lemma isGoodSampleB_eq_true_iff {d H K : ℕ} {xs : List ℚ} {k : ℕ} :
    isGoodSampleB d H K xs k = true ↔
      IsWellPositioned K (fun i : Fin d => 8 * (K : ℚ) * xs.getD (vNode H i.val k) 0) := by
  simp only [isGoodSampleB, IsWellPositioned, IsPoorlyPositioned, Bool.or_eq_true,
    List.all_eq_true, List.mem_range, decide_eq_true_eq, not_exists, not_le, sq]
  exact ⟨fun h i t => (h i.val i.isLt t.val t.isLt).elim (fun h1 => lt_abs.mpr (Or.inl h1))
      (fun h2 => lt_abs.mpr (Or.inr (by linarith))),
    fun h i hi t ht => (lt_abs.mp (h ⟨i, hi⟩ ⟨t, ht⟩)).elim Or.inl
      (fun h2 => Or.inr (by linarith))⟩

private lemma sampleCoords_eq_ofFn {d H K : ℕ} {xs : List ℚ} {k : Fin H} :
    sampleCoords d H K xs k.val =
      List.ofFn (samplePt K (fun i : Fin d => vNode H i.val) (fun v => xs.getD v 0) k) :=
  List.ext_getElem (by simp [sampleCoords]) fun _ _ _ => by simp [sampleCoords, samplePt]

private lemma sampleWord_eq_encodeGridPoint {d H K : ℕ} {xs : List ℚ} {k : Fin H} :
    sampleWord d H K xs k.val =
      encodeGridPoint (samplePt K (fun i : Fin d => vNode H i.val) (fun v => xs.getD v 0) k) := by
  unfold sampleWord encodeGridPoint encodeGridPointList
  rw [sampleCoords_eq_ofFn, List.flatMap_def]

private lemma isValidSampleB_eq_true_iff {inst : BrouwerF1Instance} {H K : ℕ} {xs : List ℚ}
    {k : Fin H} :
    isValidSampleB inst inst.dim H K xs k.val = true ↔
      inst.IsValidAt
        (samplePt K (fun i : Fin inst.dim => vNode H i.val) (fun v => xs.getD v 0) k) := by
  set q := samplePt K (fun i : Fin inst.dim => vNode H i.val) (fun v => xs.getD v 0) k
  have hbdy : ((List.ofFn q).any fun v => decide (v = 0) || decide (v = 7)) = true ↔
      ∃ i : Fin inst.dim, q i = 0 ∨ q i = 7 := by
    simp only [List.any_eq_true, List.mem_ofFn, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨q i, ⟨i, rfl⟩, h⟩⟩
  simp only [isValidSampleB, sampleCoords_eq_ofFn, sampleWord_eq_encodeGridPoint,
    boundaryColorExpr_eq, BrouwerF1Instance.isValidAt_iff, BrouwerF1Instance.evalColorBits,
    BrouwerF1Instance.color_eq, isValidColorBits_iff, encodeColorBits, val_decodeColorBits,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq,
    ← hbdy]
  refine and_congr_right fun hfmt => ⟨fun h hon => ?_, fun h => ?_⟩
  · exact h.elim (fun hnot => absurd hon hnot) fun heq => encodeColorBits_injective inst.dim
      (by simpa only [encodeColorBits, val_decodeColorBits] using hfmt.symm.trans heq)
  · by_cases hon : ((List.ofFn q).any fun v => decide (v = 0) || decide (v = 7)) = true
    · exact Or.inr (hfmt.trans (by
        simpa only [encodeColorBits, val_decodeColorBits] using
          congrArg (encodeColorBits inst.dim) (h hon)))
    · exact Or.inl hon

private lemma getD_encodeGridPoint {d : ℕ} {p : Fin d → ℕ} {w : ℕ} (hw : w < 3 * d) :
    (encodeGridPoint p).getD w false = (p ⟨w / 3, by omega⟩).testBit (w % 3) := by
  induction d generalizing w with
  | zero => omega
  | succ n ih =>
    have hflat : encodeGridPoint p =
        lowBits 3 (p 0) ++ encodeGridPoint (fun i : Fin n => p i.succ) := by
      simp [encodeGridPoint, encodeGridPointList, List.ofFn_succ, Function.comp_def]
    have hl0 := length_lowBits 3 (p 0)
    rw [hflat, List.getD_eq_getElem?_getD]
    by_cases hw3 : w < 3
    · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD,
        getD_lowBits hw3, show w % 3 = w by omega]
      exact congrArg (fun idx => (p idx).testBit w) (Fin.ext (by omega : (0 : ℕ) = w / 3))
    · rw [List.getElem?_append_right (by omega), hl0, ← List.getD_eq_getElem?_getD,
        ih (w := w - 3) (by omega), show (w - 3) % 3 = w % 3 by omega]
      exact congrArg (fun idx => (p idx).testBit (w % 3))
        (Fin.ext (by omega : (w - 3) / 3 + 1 = w / 3))

private lemma vNode_lt_used {d H gLen i k : ℕ} (hi : i < d) (hk : k < H) :
    vNode H i k < usedNodes d H gLen := by
  have hv := (vNode_bounds hi hk).2
  unfold usedNodes
  omega

section CompiledSat

variable {inst : BrouwerF1Instance} (hd : inst.dim ≠ 0) {x : ℕ → ℚ}
  (hsat : IsApproxSolution (compileBrouwerToGCircuit inst)
    ((1 : ℚ) / ((compileBrouwerToGCircuit inst).numNodes : ℚ) ^ 3) x)

include hd hsat

private lemma range_of_lt {u : ℕ} (hu : u < KOf inst) :
    0 ≤ x u ∧ x u ≤ (1 : ℚ) / (KOf inst : ℚ) + εOf inst := by
  have hS := numNodes_compile hd
  simpa only [hS] using ((isApproxSolution_iff _ _ _).mp hsat).1 u (hS.symm ▸ hu)

private lemma range_of_lt_used {u : ℕ}
    (hu : u < usedNodes inst.dim (HOf inst) (gOf inst)) :
    0 ≤ x u ∧ x u ≤ (1 : ℚ) / (KOf inst : ℚ) + εOf inst :=
  range_of_lt hd hsat (lt_of_lt_of_le hu (totalNodes_ge _ _).2)

private lemma sat_mem {g : GCircuitGate}
    (hg : g ∈ (compileBrouwerToGCircuit inst).gates) :
    SatGate (KOf inst) (εOf inst) g x := by
  have hS := numNodes_compile hd
  simpa only [hS] using ((isApproxSolution_iff _ _ _).mp hsat).2 g hg

private lemma part1Approx_of_compiled :
    Part1Approx (HOf inst) (KOf inst) (fun i : Fin inst.dim => vNode (HOf inst) i.val) x := by
  have hH0 : 0 < HOf inst := Nat.lt_of_lt_of_le (by decide) (sampleCount_bounds inst.dim).1
  refine part1Approx_of_add_const (off := offNode)
    (fun i => (range_of_lt_used hd hsat (vNode_lt_used i.isLt hH0)).2)
    (fun k _ hk => sat_mem hd hsat (by
      simp [compileBrouwerToGCircuit, hd, offGates, List.mem_map_of_mem (List.mem_range.mpr hk)]))
    fun i k hk0 hk => sat_mem hd hsat (by
      simp only [compileBrouwerToGCircuit, hd, ↓reduceIte, List.mem_append, vGates,
        List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
        ⟨i.val, i.isLt, k, hk, by simp [Nat.ne_of_gt hk0]⟩)

private lemma globalConsts_of_compiled :
    BoolValEps (KOf inst) (εOf inst) false (x 0) ∧ BoolValEps (KOf inst) (εOf inst) true (x 1) ∧
      ((1 : ℚ) / (2 * (KOf inst : ℚ)) - εOf inst ≤ x 2 ∧
        x 2 ≤ (1 : ℚ) / (2 * (KOf inst : ℚ)) + εOf inst) ∧
      ((1 : ℚ) / (4 * (KOf inst : ℚ)) - εOf inst ≤ x 3 ∧
        x 3 ≤ (1 : ℚ) / (4 * (KOf inst : ℚ)) + εOf inst) ∧
      ((1 : ℚ) / (8 * (KOf inst : ℚ)) - εOf inst ≤ x 4 ∧
        x 4 ≤ (1 : ℚ) / (8 * (KOf inst : ℚ)) + εOf inst) := by
  have h04 : ∀ g ∈ globalGates (KOf inst), SatGate (KOf inst) (εOf inst) g x :=
    fun g hg => sat_mem hd hsat (by simp [compileBrouwerToGCircuit, hd, hg])
  simp only [globalGates, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    satGate_iff, satGateWith_iff, Rat.cast_id, zero_add] at h04
  have h0lt : 0 < usedNodes inst.dim (HOf inst) (gOf inst) := by
    unfold usedNodes
    omega
  exact ⟨(boolValEps_false_iff _ _ _).mpr ⟨(range_of_lt_used hd hsat h0lt).1, h04.1.2⟩,
    (boolValEps_true_iff _ _ _).mpr h04.2.1, h04.2.2⟩

private lemma colorOut_boolValEps_of_compiled {k : Fin (HOf inst)}
    (hgood : k ∈ wellPosSet (HOf inst) (KOf inst)
      (fun i : Fin inst.dim => vNode (HOf inst) i.val) x)
    (s : ℕ) :
    BoolValEps (KOf inst) (εOf inst)
      ((inst.evalColorBits (samplePt (KOf inst)
        (fun i : Fin inst.dim => vNode (HOf inst) i.val) x k)).getD s false)
      (x (colorOutNode inst.dim (HOf inst) (gOf inst) inst.circuit.2 k.val s)) := by
  have hH : 512 ≤ HOf inst := (sampleCount_bounds inst.dim).1
  have hKH : 100 * HOf inst ≤ KOf inst := (totalNodes_ge inst.dim (gOf inst)).1
  obtain ⟨hzero, hone, hxh, hxq, hxe⟩ := globalConsts_of_compiled hd hsat
  set q := samplePt (KOf inst) (fun i : Fin inst.dim => vNode (HOf inst) i.val) x k
  have hin : ∀ w < (encodeGridPoint q).length, BoolValEps (KOf inst) (εOf inst)
      ((encodeGridPoint q).getD w false)
      (x (simWireNode inst.dim (HOf inst) (gOf inst) k.val w)) := fun w hw => by
    rw [length_encodeGridPoint] at hw
    simp only [getD_encodeGridPoint hw, simWireNode, hw, ↓reduceIte]
    have hi : w / 3 < inst.dim := by omega
    simpa only [q, samplePt, extNode, Nat.add_zero] using extractBitsGates_correct (by omega)
      hxh hxq hxe (range_of_lt_used hd hsat (vNode_lt_used hi k.isLt))
      (fun g hg => sat_mem hd hsat (by
        simp only [compileBrouwerToGCircuit, hd, ↓reduceIte, List.mem_append, extGates,
          List.mem_flatMap, List.mem_range]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨k.val, k.isLt, w / 3, hi, hg⟩))
      ((Finset.mem_filter.mp hgood).2 ⟨w / 3, hi⟩) (w % 3) (by omega)
  have hsim_nn : ∀ j < gOf inst,
      0 ≤ x (simWireNode inst.dim (HOf inst) (gOf inst) k.val ((encodeGridPoint q).length + j)) :=
    fun j hj => by
      simp only [length_encodeGridPoint, simWireNode, show ¬(3 * inst.dim + j < 3 * inst.dim) by
        omega, ↓reduceIte, Nat.add_sub_cancel_left]
      exact (range_of_lt_used hd hsat (by
        have := (simNode_bounds (d := inst.dim) (H := HOf inst) k.isLt hj).2
        unfold usedNodes
        omega)).1
  have hsim_sat : ∀ j (hj : j < gOf inst), SatGate (KOf inst) (εOf inst)
      (simBoolGate (KOf inst) 0 1 (encodeGridPoint q).length j
        (simWireNode inst.dim (HOf inst) (gOf inst) k.val ((encodeGridPoint q).length + j))
        (simWireNode inst.dim (HOf inst) (gOf inst) k.val) inst.circuit.1[j]) x := fun j hj => by
    simp only [length_encodeGridPoint, simWireNode, show ¬(3 * inst.dim + j < 3 * inst.dim) by
      omega, ↓reduceIte, Nat.add_sub_cancel_left]
    exact sat_mem hd hsat (by
      simp only [compileBrouwerToGCircuit, hd, ↓reduceIte, List.mem_append, simGates,
        List.mem_flatMap, List.mem_range, List.mem_map]
      exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨k.val, k.isLt, (inst.circuit.1[j], j),
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj), rfl⟩)
  simpa only [BrouwerF1Instance.evalColorBits, colorOutNode, length_encodeGridPoint] using
    evalCircuitOutputs_boolValEps hzero hone hin hsim_nn hsim_sat s

private lemma part3_sum_of_compiled {s : ℕ} (hs : s < 2 * inst.dim) :
    |x (sumNode inst.dim (HOf inst) (gOf inst) s (HOf inst - 1)) - (1 / (KOf inst : ℚ)) *
        ∑ k ∈ Finset.range (HOf inst),
          x (colorOutNode inst.dim (HOf inst) (gOf inst) inst.circuit.2 k s)| ≤
        2 * (HOf inst : ℚ) / (KOf inst : ℚ) ^ 3 ∧
      x (sumNode inst.dim (HOf inst) (gOf inst) s (HOf inst - 1)) ≤
        (HOf inst : ℚ) / (KOf inst : ℚ) ^ 2 + 3 * (HOf inst : ℚ) / (KOf inst : ℚ) ^ 3 := by
  have hS := numNodes_compile hd
  have hH : 512 ≤ HOf inst := (sampleCount_bounds inst.dim).1
  have hKH : 100 * HOf inst ≤ KOf inst := (totalNodes_ge inst.dim (gOf inst)).1
  have hused : usedNodes inst.dim (HOf inst) (gOf inst) ≤ KOf inst :=
    (totalNodes_ge inst.dim (gOf inst)).2
  refine part3_sum_approx hKH
    (fun k hk => by simpa only [hS] using
      (((isApproxSolution_iff _ _ _).mp hsat).1 _ (hS.symm ▸ colorOutNode_lt hk hused)).2)
    (fun k hk => sat_mem hd hsat (by
      simp only [compileBrouwerToGCircuit, hd, ↓reduceIte, List.mem_append, scGates,
        List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl <| Or.inl <| Or.inr ⟨s, hs, k, hk, rfl⟩))
    (sat_mem hd hsat (by
      simp only [compileBrouwerToGCircuit, hd, ↓reduceIte, List.mem_append, sumGates,
        List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl <| Or.inr ⟨s, hs, 0, Nat.lt_of_lt_of_le (by decide) hH, by simp⟩))
    (fun k hk => sat_mem hd hsat (by
      simp only [compileBrouwerToGCircuit, hd, ↓reduceIte, List.mem_append, sumGates,
        List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl <| Or.inr ⟨s, hs, k + 1, hk, by simp⟩)) (by omega)

private lemma loopGates_sat_of_compiled (i : Fin inst.dim) :
    SatGate (KOf inst) (εOf inst) ⟨.add, vNode (HOf inst) i.val 0,
        sumNode inst.dim (HOf inst) (gOf inst) (2 * i.val) (HOf inst - 1),
        loopNode inst.dim (HOf inst) (gOf inst) i.val 0, 0⟩ x ∧
      SatGate (KOf inst) (εOf inst) ⟨.sub, loopNode inst.dim (HOf inst) (gOf inst) i.val 0,
        sumNode inst.dim (HOf inst) (gOf inst) (2 * i.val + 1) (HOf inst - 1),
        loopNode inst.dim (HOf inst) (gOf inst) i.val 1, 0⟩ x ∧
      SatGate (KOf inst) (εOf inst) ⟨.copy, loopNode inst.dim (HOf inst) (gOf inst) i.val 1,
        0, vNode (HOf inst) i.val 0, 0⟩ x := by
  have hH0 : 0 < HOf inst := Nat.lt_of_lt_of_le (by decide) (sampleCount_bounds inst.dim).1
  refine ⟨sat_mem hd hsat ?_, sat_mem hd hsat ?_, sat_mem hd hsat ?_⟩
  · simp only [compileBrouwerToGCircuit, hd, ↓reduceIte, List.mem_append, loopGates,
      List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr ⟨i.val, i.isLt, Or.inl rfl⟩
  · simp only [compileBrouwerToGCircuit, hd, ↓reduceIte, List.mem_append, loopGates,
      List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr ⟨i.val, i.isLt, Or.inr rfl⟩
  · simp only [compileBrouwerToGCircuit, hd, ↓reduceIte, List.mem_append, vGates,
      List.mem_flatMap, List.mem_map, List.mem_range]
    exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨i.val, i.isLt, 0, hH0, rfl⟩

private lemma equiangleLoopHyp_of_compiled
    (hvalid : ∀ k ∈ wellPosSet (HOf inst) (KOf inst)
      (fun i : Fin inst.dim => vNode (HOf inst) i.val) x,
      inst.IsValidAt (samplePt (KOf inst)
        (fun i : Fin inst.dim => vNode (HOf inst) i.val) x k)) :
    EquiangleLoopHyp ℚ (HOf inst) (KOf inst) inst
      (fun i : Fin inst.dim => vNode (HOf inst) i.val)
      (fun i : Fin inst.dim => sumNode inst.dim (HOf inst) (gOf inst) (2 * i.val) (HOf inst - 1))
      (fun i : Fin inst.dim =>
        sumNode inst.dim (HOf inst) (gOf inst) (2 * i.val + 1) (HOf inst - 1)) x := by
  have hH512 : 512 ≤ HOf inst := (sampleCount_bounds inst.dim).1
  have hKH : 100 * HOf inst ≤ KOf inst := (totalNodes_ge inst.dim (gOf inst)).1
  have hp1 := part1Approx_of_compiled hd hsat
  refine ⟨(sampleCount_bounds inst.dim).2, hKH, hp1,
    fun i hgt => let ⟨a, s, c⟩ := loopGates_sat_of_compiled hd hsat i
      part4_loop_lower (by omega) a s c hgt,
    fun i hlt => let ⟨a, s, c⟩ := loopGates_sat_of_compiled hd hsat i
      part4_loop_upper (by omega) hKH (range_of_lt_used hd hsat (Nat.lt_of_lt_of_le
        (sumNode_bounds (gLen := gOf inst) (by omega) (by omega)).2 (Nat.le_add_right _ _))).1
        (part3_sum_of_compiled hd hsat (s := 2 * i.val) (by omega)).2 a s c hlt,
    hvalid, fun i => ?_⟩
  have hco (s : ℕ) {k} (hk : k < HOf inst) := range_of_lt hd hsat
    (colorOutNode_lt (outs := inst.circuit.2) (s := s) hk (totalNodes_ge inst.dim (gOf inst)).2)
  exact part3_diff_sub_goodColorSum_lt (by nlinarith [(sampleCount_bounds inst.dim).2]) hKH hp1 i
    ⟨(part3_sum_of_compiled hd hsat (by omega)).1, (part3_sum_of_compiled hd hsat (by omega)).1⟩
    (fun k _ => abs_le.mpr
      ⟨by linarith [(hco (2 * i.val) k.isLt).1, (hco (2 * i.val + 1) k.isLt).2],
        by linarith [(hco (2 * i.val) k.isLt).2, (hco (2 * i.val + 1) k.isLt).1]⟩)
    fun k hk => colorOutput_diff_approx (by omega) (hvalid k hk) i
      (colorOut_boolValEps_of_compiled hd hsat hk _)
      (colorOut_boolValEps_of_compiled hd hsat hk _)

end CompiledSat

private lemma decodeBrouwerFromGCircuit_panchromatic {inst : BrouwerF1Instance} (hd : inst.dim ≠ 0)
    {xs : List ℚ} (hsat : IsApproxSolution (compileBrouwerToGCircuit inst)
      ((1 : ℚ) / ((compileBrouwerToGCircuit inst).numNodes : ℚ) ^ 3) (fun v => xs.getD v 0))
    (hvalid : ∀ k ∈ wellPosSet (HOf inst) (KOf inst)
      (fun i : Fin inst.dim => vNode (HOf inst) i.val) (fun v => xs.getD v 0),
      inst.IsValidAt (samplePt (KOf inst)
        (fun i : Fin inst.dim => vNode (HOf inst) i.val) (fun v => xs.getD v 0) k)) :
    let good := (List.range (HOf inst)).filter (isGoodSampleB inst.dim (HOf inst) (KOf inst) xs)
    inst.IsPanchromaticSimplexWitness ((List.range (inst.dim + 1)).flatMap fun c =>
      sampleWord inst.dim (HOf inst) (KOf inst) xs ((good.find? fun k =>
        decide (evalCircuitOutputs inst.circuit (sampleWord inst.dim (HOf inst) (KOf inst) xs k) =
          encodeColorBitsRaw inst.dim c)).getD 0)) := by
  intro good
  let x : ℕ → ℚ := fun v => xs.getD v 0
  let vFn : Fin inst.dim → ℕ → ℕ := fun i => vNode (HOf inst) i.val
  let pred (c k : ℕ) : Bool := decide (evalCircuitOutputs inst.circuit
    (sampleWord inst.dim (HOf inst) (KOf inst) xs k) = encodeColorBitsRaw inst.dim c)
  have hmem (k : Fin (HOf inst)) : k.val ∈ good ↔ k ∈ wellPosSet (HOf inst) (KOf inst) vFn x := by
    simp only [good, x, vFn, List.mem_filter, List.mem_range, k.isLt, true_and, wellPosSet,
      Finset.mem_filter, Finset.mem_univ, isGoodSampleB_eq_true_iff]
  have hhyp := equiangleLoopHyp_of_compiled hd hsat hvalid
  have hpick_ok (c : Fin (inst.dim + 1)) : ∃ k : Fin (HOf inst),
      good.find? (pred c.val) = some k.val ∧ k ∈ wellPosSet (HOf inst) (KOf inst) vFn x ∧
      inst.evalColorBits (samplePt (KOf inst) vFn x k) = encodeColorBits inst.dim c := by
    obtain ⟨k₀, hk₀, hcol₀⟩ := equiangle_all_colors_present hhyp c
    cases hkv : good.find? (pred c.val) with
    | none =>
      exact absurd hcol₀ (by simpa [pred, sampleWord_eq_encodeGridPoint (k := k₀),
        BrouwerF1Instance.evalColorBits, encodeColorBits] using
        List.find?_eq_none.mp hkv k₀.val ((hmem k₀).mpr hk₀))
    | some kv =>
      have hlt := List.mem_range.mp (List.mem_filter.mp (List.mem_of_find?_eq_some hkv)).1
      refine ⟨⟨kv, hlt⟩, rfl, (hmem ⟨kv, hlt⟩).mp (List.mem_of_find?_eq_some hkv), ?_⟩
      simpa only [pred, BrouwerF1Instance.evalColorBits, encodeColorBits,
        sampleWord_eq_encodeGridPoint (k := ⟨kv, hlt⟩), decide_eq_true_eq] using
        List.find?_some hkv
  choose pick hfind hgood hcol using hpick_ok
  convert equiangle_isPanchromaticSimplexWitness hhyp.hp1 hhyp.hKH hgood hcol using 1
  rw [encodeSimplex, List.flatMap_def]
  refine congrArg List.flatten (List.ext_getElem (by simp) fun c hc _ => ?_)
  dsimp only [pred] at hfind
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
    hfind ⟨c, by simpa using hc⟩, Option.getD_some, sampleWord_eq_encodeGridPoint]

/-- Soundness of `decodeBrouwerFromGCircuit`: any `Poly3GCircuit` witness for
`compileBrouwerToGCircuit inst` decodes to a valid `BrouwerF1` witness for `inst`. -/
theorem decodeBrouwerFromGCircuit_sound (inst : BrouwerF1Instance) (w : List Bool)
    (hw : Poly3GCircuit (compileBrouwerToGCircuit inst) w) :
    BrouwerF1 inst (decodeBrouwerFromGCircuit (inst, w)) := by
  by_cases hd : inst.dim = 0
  · have hgrid (p : Fin inst.dim → ℕ) : encodeGridPoint p = [] :=
      List.eq_nil_of_length_eq_zero (by simp [hd])
    simp only [decodeBrouwerFromGCircuit, hd, ↓reduceIte]
    split_ifs with hemp
    · exact (brouwerF1_true_cons _ _).mpr
        ((BrouwerF1Instance.isPanchromaticSimplexWitness_iff _ _).mpr ⟨by simp [hd], fun c => by
          rw [BrouwerF1Instance.evalColorBits, hgrid, List.isEmpty_iff.mp hemp]
          exact (List.eq_nil_of_length_eq_zero (by simp [encodeColorBits, hd])).symm,
          fun _ _ i => (hd ▸ i).elim0⟩)
    · refine (brouwerF1_false_cons _ _).mpr ((BrouwerF1Instance.isViolationWitness_iff _ _).mpr
        ⟨by simp [hd], fun hval => ?_⟩)
      have hlen := ((BrouwerF1Instance.isValidAt_iff _ _).mp hval).1.length_eq
      simp [BrouwerF1Instance.evalColorBits, hgrid, hd, List.isEmpty_iff.not.mp hemp] at hlen
  · obtain ⟨-, xs, rfl, -, hsat⟩ :=
      (poly3GCircuit_of_wellFormed (compileBrouwerToGCircuit_wellFormed inst) w).mp hw
    let good := (List.range (HOf inst)).filter (isGoodSampleB inst.dim (HOf inst) (KOf inst) xs)
    simp only [decodeBrouwerFromGCircuit, hd, ↓reduceIte, (Decoder.list Decoder.rat).decode_enc xs]
    cases hfind : good.find? (fun k => !isValidSampleB inst inst.dim (HOf inst) (KOf inst) xs k)
      with
    | some k =>
      have hk_lt := List.mem_range.mp (List.mem_filter.mp (List.mem_of_find?_eq_some hfind)).1
      have hword := sampleWord_eq_encodeGridPoint (d := inst.dim) (H := HOf inst) (K := KOf inst)
        (xs := xs) (k := ⟨k, hk_lt⟩)
      refine (brouwerF1_false_cons _ _).mpr ((BrouwerF1Instance.isViolationWitness_iff _ _).mpr
        ⟨by rw [hword, length_encodeGridPoint], fun hval => absurd
          ((isValidSampleB_eq_true_iff (xs := xs) (k := ⟨k, hk_lt⟩)).mpr <| by
            simpa only [hword, decodeGridPoint_encodeGridPoint
              (p := samplePt (KOf inst) (fun i => vNode (HOf inst) i.val) (fun v => xs.getD v 0)
                ⟨k, hk_lt⟩) (fun _ => truncCoord_lt _)] using hval)
          (by simpa using List.find?_some hfind)⟩)
    | none =>
      refine (brouwerF1_true_cons _ _).mpr (decodeBrouwerFromGCircuit_panchromatic hd hsat
        fun k hk => (isValidSampleB_eq_true_iff (xs := xs) (k := k)).mp (by
          simpa using List.find?_eq_none.mp hfind k.val (List.mem_filter.mpr
            ⟨List.mem_range.mpr k.isLt,
              isGoodSampleB_eq_true_iff.mpr (Finset.mem_filter.mp hk).2⟩)))

end Soundness

/-! ### Brouwer fixed-point existence of a `Poly3GCircuit` witness -/

section LocalExistence

private noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)
private noncomputable def ramp01 (t : ℝ) : ℝ := clamp01 (3 * t - 1)

private noncomputable def evalGateReal (K : ℕ) (g : GCircuitGate) (z : Fin K → ℝ) : ℝ :=
  let z1 : ℝ := if h : g.in1 < K then z ⟨g.in1, h⟩ else 0
  let z2 : ℝ := if h : g.in2 < K then z ⟨g.in2, h⟩ else 0
  match g.kind with
  | .const => (K : ℝ) * (g.alpha : ℝ)
  | .mulConst => (g.alpha : ℝ) * z1
  | .copy => z1
  | .add => z1 + z2
  | .sub => z1 - z2
  | .lt => 1 / 2 + (K : ℝ) ^ 2 * (z2 - z1)
  | .or => max (ramp01 z1) (ramp01 z2)
  | .and => min (ramp01 z1) (ramp01 z2)
  | .not => 1 - ramp01 z1

private noncomputable def gcircuitMap (S : GCircuitCode) (z : Fin S.numNodes → ℝ)
    (v : Fin S.numNodes) : ℝ :=
  match S.gates.find? (fun g => decide (g.out = v.val)) with
  | none => 0
  | some g => clamp01 (evalGateReal S.numNodes g z)

private lemma continuous_gcircuitMap (S : GCircuitCode) : Continuous (gcircuitMap S) := by
  have hcl : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
  have hrm : Continuous ramp01 :=
    hcl.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have hc (u : ℕ) : Continuous (fun z : Fin S.numNodes → ℝ =>
      if h : u < S.numNodes then z ⟨u, h⟩ else 0) := by split_ifs <;> fun_prop
  refine continuous_pi fun v => ?_
  dsimp only [gcircuitMap]
  cases S.gates.find? (fun g => decide (g.out = v.val)) with
  | none => exact continuous_const
  | some g => exact hcl.comp (by
      unfold evalGateReal
      cases g.kind <;> dsimp only <;> fun_prop)

private lemma fixedPt_satGate_arith {K : ℕ} {g : GCircuitGate} {z : Fin K → ℝ}
    (hK : 4 ≤ K) (hz : z ∈ Set.Icc (0 : Fin K → ℝ) 1) (hwf : g.WellFormed K)
    (hxo : (if h : g.out < K then z ⟨g.out, h⟩ / (K : ℝ) else 0) =
      clamp01 (evalGateReal K g z) / (K : ℝ))
    (harith : g.kind = .const ∨ g.kind = .mulConst ∨ g.kind = .copy ∨
      g.kind = .add ∨ g.kind = .sub) :
    SatGateWith K (3 / (2 * (K : ℝ) ^ 3)) (1 / (2 * (K : ℝ) ^ 3)) g
      (fun v => if h : v < K then z ⟨v, h⟩ / (K : ℝ) else 0) := by
  set x : ℕ → ℝ := fun v => if h : v < K then z ⟨v, h⟩ / (K : ℝ) else 0
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcl {e : ℝ} (he : 0 ≤ e) : clamp01 e / (K : ℝ) = min (e / (K : ℝ)) (1 / (K : ℝ)) := by
    rw [clamp01, max_eq_right (le_min zero_le_one he), min_comm, min_div_div_right hKpos.le]
  have hsat {y : ℝ} (hy : x g.out = y) :
      y - 1 / (2 * (K : ℝ) ^ 3) ≤ x g.out ∧ x g.out ≤ y + 1 / (2 * (K : ℝ) ^ 3) :=
    hy ▸ ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩
  rcases harith with hk | hk | hk | hk | hk <;>
    simp only [GCircuitGate.wellFormed_iff, satGateWith_iff, hk] at hwf ⊢
  · exact hsat (by rw [show x g.out = _ from hxo, evalGateReal, hk,
      hcl (mul_nonneg hKpos.le (by exact_mod_cast hwf.2.1)), mul_div_cancel_left₀ _ hKpos.ne',
      min_eq_left (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).mpr hwf.2.2)])
  · exact hsat (by simp only [show x g.out = _ from hxo, evalGateReal, hk, x, hwf.2.1, ↓reduceDIte,
      hcl (mul_nonneg (Rat.cast_nonneg.mpr hwf.2.2.1) (hz.1 _)), mul_div_assoc])
  · exact hsat (by simp [show x g.out = _ from hxo, evalGateReal, hk, x, hwf.2, hcl (hz.1 _)])
  · exact hsat (by simp [show x g.out = _ from hxo, evalGateReal, hk, x, hwf.2.1, hwf.2.2.1,
      hcl (add_nonneg (hz.1 _) (hz.1 _)), add_div])
  · simp only [show x g.out = _ from hxo, evalGateReal, hk, x, hwf.2.1, hwf.2.2.1, ↓reduceDIte,
      ← sub_div, clamp01, ← min_div_div_right hKpos.le, ← max_div_div_right hKpos.le, zero_div]
    exact ⟨(sub_le_self _ (by positivity)).trans ((min_comm _ _).le.trans (le_max_right _ _)),
      (max_le (le_max_right _ _) ((min_le_right _ _).trans (le_max_left _ _))).trans
        (le_add_of_nonneg_right (by positivity))⟩

private lemma fixedPt_satGate_bool {K : ℕ} {g : GCircuitGate} {z : Fin K → ℝ}
    (hK : 4 ≤ K) (hwf : g.WellFormed K)
    (hxo : (if h : g.out < K then z ⟨g.out, h⟩ / (K : ℝ) else 0) =
      clamp01 (evalGateReal K g z) / (K : ℝ))
    (hbool : g.kind = .lt ∨ g.kind = .or ∨ g.kind = .and ∨ g.kind = .not) :
    SatGateWith K (3 / (2 * (K : ℝ) ^ 3)) (1 / (2 * (K : ℝ) ^ 3)) g
      (fun v => if h : v < K then z ⟨v, h⟩ / (K : ℝ) else 0) := by
  set x : ℕ → ℝ := fun v => if h : v < K then z ⟨v, h⟩ / (K : ℝ) else 0
  set εi : ℝ := 3 / (2 * (K : ℝ) ^ 3)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hεK : εi * (K : ℝ) ≤ 1 / 3 := by
    rw [show εi = 3 / (2 * (K : ℝ) ^ 3) from rfl, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [show (4 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK,
      sq_nonneg ((K : ℝ) - 4), mul_nonneg hKpos.le (sq_nonneg ((K : ℝ) - 4))]
  have hcl0 {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := max_eq_left ((min_le_right 1 t).trans ht)
  have hcl1 {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by simp [clamp01, ht]
  have hr {u : ℕ} {b : Bool} (hu : u < K) (hb : BoolValEps K εi b (x u)) :
      ramp01 (z ⟨u, hu⟩) = if b then 1 else 0 := by
    cases b
    · exact hcl0 (by linarith [(div_le_iff₀ hKpos).mp (by
        simpa only [x, hu, ↓reduceDIte] using ((boolValEps_false_iff _ _ _).mp hb).2)])
    · exact hcl1 (by linarith [(le_div_iff₀ hKpos).mp (by
        simpa only [x, hu, ↓reduceDIte] using ((boolValEps_true_iff _ _ _).mp hb).1),
        show (1 / (K : ℝ) - εi) * (K : ℝ) = 1 - εi * (K : ℝ) by field_simp [hKpos.ne']])
  have hbv (b : Bool) (hb : if b then 1 ≤ evalGateReal K g z else evalGateReal K g z ≤ 0) :
      BoolValEps K (1 / (2 * (K : ℝ) ^ 3)) b (x g.out) := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, boolValEps_false_iff,
      boolValEps_true_iff, show x g.out = _ from hxo] at hb ⊢ <;>
      first | simp [hcl0 hb] | simp [hcl1 hb]
  rcases hbool with hk | hk | hk | hk <;>
    simp only [GCircuitGate.wellFormed_iff, satGateWith_iff, hk] at hwf ⊢
  · refine ⟨fun h => hbv true ?_, fun h => hbv false ?_⟩ <;>
      (simp only [x, evalGateReal, hk, hwf.2.1, hwf.2.2.1, ↓reduceDIte, ↓reduceIte,
        Bool.false_eq_true] at h ⊢
       field_simp [hKpos.ne'] at h
       linarith)
  · refine ⟨fun h => hbv true ?_, fun ⟨h1, h2⟩ => hbv false ?_⟩
    · rcases h with h1 | h2 <;> simp [evalGateReal, hk, hwf.2.1, hwf.2.2.1, hr _ ‹_›]
    · simp [evalGateReal, hk, hwf.2.1, hwf.2.2.1, hr hwf.2.1 h1, hr hwf.2.2.1 h2]
  · refine ⟨fun h => hbv false ?_, fun ⟨h1, h2⟩ => hbv true ?_⟩
    · rcases h with h1 | h2 <;> simp [evalGateReal, hk, hwf.2.1, hwf.2.2.1, hr _ ‹_›]
    · simp [evalGateReal, hk, hwf.2.1, hwf.2.2.1, hr hwf.2.1 h1, hr hwf.2.2.1 h2]
  · exact ⟨fun h => hbv false (by simp [evalGateReal, hk, hwf.2, hr hwf.2 h]),
      fun h => hbv true (by simp [evalGateReal, hk, hwf.2, hr hwf.2 h])⟩

/-- Every well-formed generalized circuit has a rational `Poly3GCircuit` witness (via Brouwer's
fixed-point theorem on `[0, 1]^K` and `IsApproxSolutionWith.poly3GCircuit_roundGrid`). -/
theorem wellFormed_mem_searchDomain_poly3GCircuit {S : GCircuitCode} (hS : S.WellFormed) :
    S ∈ searchDomain Poly3GCircuit := by
  have hmaps : Set.MapsTo (gcircuitMap S) (Set.Icc 0 1) (Set.Icc 0 1) := fun z _ => by
    refine ⟨fun v => ?_, fun v => ?_⟩ <;> dsimp only [gcircuitMap] <;>
      cases S.gates.find? (fun g => decide (g.out = v.val)) <;> simp [clamp01]
  obtain ⟨z, hz, hfix⟩ := Cslib.Brouwer.exists_isFixedPt_cube hmaps
    (continuous_gcircuitMap S).continuousOn
  set x : ℕ → ℝ := fun v => if h : v < S.numNodes then z ⟨v, h⟩ / (S.numNodes : ℝ) else 0
  obtain ⟨hS1, hSnodup, hSwf⟩ := (GCircuitCode.wellFormed_iff S).mp hS
  have hKpos : (0 : ℝ) < (S.numNodes : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨_, IsApproxSolutionWith.poly3GCircuit_roundGrid hS
    ((isApproxSolutionWith_iff S _ _ x).mpr ⟨fun v hv => ⟨by
        simpa only [x, hv, ↓reduceDIte] using div_nonneg (hz.1 ⟨v, hv⟩) hKpos.le, by
        simpa only [x, hv, ↓reduceDIte, Pi.one_apply] using (div_le_div_of_nonneg_right
          (hz.2 ⟨v, hv⟩) hKpos.le).trans
          (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 / (2 * (S.numNodes : ℝ) ^ 3) by positivity))⟩,
      fun g hg => ?_⟩)⟩
  have hgo := ((GCircuitGate.wellFormed_iff _ _).mp (hSwf g hg)).1
  have hxo : x g.out = clamp01 (evalGateReal S.numNodes g z) / (S.numNodes : ℝ) := by
    rcases hf : S.gates.find? (fun g' => decide (g'.out = g.out)) with _ | g'
    · exact False.elim (by simpa using List.find?_eq_none.mp hf g hg)
    · have heq := (List.nodup_map_iff_inj_on hSnodup.of_map).mp hSnodup g'
        (List.mem_of_find?_eq_some hf) g hg (by simpa using List.find?_some hf)
      simpa only [gcircuitMap, hf, heq, x, hgo, ↓reduceDIte] using
        congrArg (· / (S.numNodes : ℝ)) (congrFun hfix ⟨g.out, hgo⟩).symm
  cases hk : g.kind with
  | const | mulConst | copy | add | sub =>
    exact fixedPt_satGate_arith hS1 hz (hSwf g hg) hxo (by simp [hk])
  | lt | or | and | not => exact fixedPt_satGate_bool hS1 (hSwf g hg) hxo (by simp [hk])

end LocalExistence

end GCircuit

/-! ### Main reduction theorem (CDT Lemma 5.6) -/

open GCircuit

/-- **Polynomial-time search reduction from `BrouwerF1` to `Poly3GCircuit`** (Lemma 5.6 and
Section 8 of [ChenDengTeng2009]). -/
theorem BrouwerF1_searchReducible_Poly3GCircuit :
    SearchReducible encBrouwerF1 encGCircuit BrouwerF1 Poly3GCircuit :=
  ⟨compileBrouwerToGCircuit, decodeBrouwerFromGCircuit, compileBrouwerToGCircuit_polytime,
    decodeBrouwerFromGCircuit_polytime,
    fun inst _ =>
      wellFormed_mem_searchDomain_poly3GCircuit (compileBrouwerToGCircuit_wellFormed inst),
    decodeBrouwerFromGCircuit_sound⟩

/-! ### Inline boundary and non-vacuity witnesses -/

section Witnesses

private example : compileBrouwerToGCircuit ⟨0, ([], [])⟩ = ⟨4, []⟩ ∧
    decodeBrouwerFromGCircuit (⟨0, ([], [])⟩, encList encRat [0, 0, 0, 0]) = [true] ∧
    BrouwerF1 ⟨0, ([], [])⟩ [true] := by
  refine ⟨rfl, rfl, ?_⟩
  rw [brouwerF1_true_cons, BrouwerF1Instance.isPanchromaticSimplexWitness_iff]
  refine ⟨rfl, fun c => ?_, fun _ _ i => i.elim0⟩
  fin_cases c
  rfl

private example :
    decodeBrouwerFromGCircuit (⟨0, ([(.const true, [])], [0])⟩, encList encRat [0, 0, 0, 0]) =
      [false] ∧ BrouwerF1 ⟨0, ([(.const true, [])], [0])⟩ [false] := by
  refine ⟨rfl, ?_⟩
  rw [brouwerF1_false_cons, BrouwerF1Instance.isViolationWitness_iff]
  refine ⟨rfl, fun hval => ?_⟩
  have hlen := ((BrouwerF1Instance.isValidAt_iff _ _).mp hval).1.length_eq
  simp [BrouwerF1Instance.evalColorBits, evalCircuitOutputs, evalOutputs] at hlen

private example :
    (compileBrouwerToGCircuit
      ⟨1, ([(.or, [0, 1]), (.or, [3, 2]), (.not, [4])], [5, 4])⟩).WellFormed :=
  compileBrouwerToGCircuit_wellFormed _

end Witnesses

end Cslib.Complexity
