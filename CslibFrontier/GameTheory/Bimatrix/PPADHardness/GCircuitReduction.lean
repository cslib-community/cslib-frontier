/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.GCircuit.Basic
public import CslibFrontier.GameTheory.Bimatrix.PPADHardness.ClassL
public import CslibFrontier.GameTheory.Bimatrix.PPADHardness.WellSupported
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-time reduction from `Poly3GCircuit` to `PolyBimatrixNash` and `BimatrixNash`

This module completes Section 6 (Lemma 5.7) and Appendix B (Theorem 4.7) of Chen, Deng, and Teng
[ChenDengTeng2009] (pp. 21-26 and 50-51): it compiles any well-formed generalized circuit `S` of
`K` nodes into the `[0, 1]`-normalized `2K × 2K` Class `L` bimatrix game
`gcircuitToNormBimatrixCode S`, extracts a `1 / K ^ 3`-approximate rational solution of `O(K log K)`
bit-length from any `PolyBimatrixNash 13 1` witness via CDT Lemma 2.2 (`approxToWellSupported`) and
`1 / (8 * K ^ 3)` dyadic grid rounding (`roundGridList`), and deduces `PPAD` membership, totality,
and arbitrary inverse-polynomial existence for generalized circuits.

## Reduction chain and parameter budget

For a well-formed `K`-node circuit `S` (`4 ≤ K`, `N = 2 * K ≥ 8`), the Class `L` game `G_S` at
`M = 4 * K ^ 3` has all rational entries bounded in absolute value by `B = N ^ 3 = 8 * K ^ 3`
(`abs_gcircuitEntry_le`), so affine normalization `q ↦ (q + B) / (2 * B)` produces a positively
normalized square game `Ḡ_S`. Because `1 / N ^ 13 ≤ 1 / (2 * N ^ 12) = (2 / N ^ 6) ^ 2 / 8`,
applying `approxToWellSupported` at `ε = 2 / N ^ 6` yields a `(2 / N ^ 6)`-WSNE of `Ḡ_S`, hence
an `ε₀ = 1 / (2 * K ^ 3)`-WSNE of `G_S`, hence a `(3 * ε₀, ε₀)`-solution of `S` by CDT Lemma 6.4
(`gcircuitGame_isApproxSolutionWith`), which `GCircuit.IsApproxSolutionWith.poly3GCircuit_roundGrid`
rounds to a valid `Poly3GCircuit` witness.

## Main definitions

* `Cslib.GameTheory.BimatrixCode.normEntry`,
  `Cslib.GameTheory.BimatrixCode.gcircuitToNormBimatrixCode`: `[0, 1]`-normalized `2K × 2K`
  Class `L` game `Ḡ_S`.
* `Cslib.GameTheory.BimatrixCode.extractGCircuitFromPoly13`: polynomial-time dyadic-rounded
  extractor from `PolyBimatrixNash 13 1` witnesses to `Poly3GCircuit` witnesses.

## Main results

* `Cslib.GameTheory.BimatrixCode.extractGCircuitFromPoly13_sound`: every `PolyBimatrixNash 13 1`
  witness of `gcircuitToNormBimatrixCode S` extracts to a `Poly3GCircuit` witness of `S`.
* `Cslib.GameTheory.BimatrixCode.Poly3GCircuit_searchReducible_Poly13Bimatrix`: polynomial-time
  search reduction `Poly3GCircuit ≤ PolyBimatrixNash 13 1` (CDT Lemma 5.7, using `M = 4 * K ^ 3`
  and `Poly_{13}-Bimatrix` so `1 / (8 * K ^ 3)` dyadic grid rounding preserves polynomial witness
  length).
* `Cslib.GameTheory.BimatrixCode.Poly3GCircuit_searchReducible_BimatrixNash`: polynomial-time
  search reduction `Poly3GCircuit ≤ BimatrixNash`.
* `Cslib.GameTheory.BimatrixCode.Poly3GCircuit_mem_PPAD`,
  `Cslib.GameTheory.BimatrixCode.Poly3GCircuit_mem_TFNP`,
  `Cslib.GameTheory.BimatrixCode.Poly3GCircuit_isTotalSearch`: `PPAD` membership and totality.
* `Cslib.GameTheory.BimatrixCode.exists_isApproxSolution_pow`: every well-formed generalized
  circuit has a rational `1 / K ^ c`-approximate solution for every `3 ≤ c` (CDT Theorem 4.7,
  Appendix B).

## References

* [X. Chen, X. Deng, and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
  Equilibria*][ChenDengTeng2009], Section 5 (Lemma 5.7), Section 6 (pp. 22-26), and Appendix B
  (Theorem 4.7, pp. 50-51).
* Reuses in-repo `TFNP`, rational encodings/decoders, and polynomial-time arithmetic authored by
  Christian Reitwiessner, Edward Lockhart, Karn Seth, and Samuel Schlesinger.
-/

public section

namespace Cslib.GameTheory.BimatrixCode

open Finset Matrix
open Cslib.Complexity Cslib.Complexity.GCircuit Cslib.GameTheory.BimatrixGame
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Executable Class `L` and `[0, 1]`-normalized compilers -/

/-- Normalize a rational entry `q` with `|q| ≤ B` into `[0, 1]` via `(q + B) / (2 * B)`. -/
@[expose] def normEntry (B q : ℚ) : ℚ :=
  (q + B) / (2 * B)

/-- Executable raw `2K × 2K` Class `L` bimatrix game `G_S` for a generalized circuit `S`. -/
private def gcircuitToBimatrixCode (S : GCircuitCode) : BimatrixCode :=
  let N := 2 * S.numNodes
  let matA := (List.range N).map fun i =>
    (List.range N).map fun j =>
      gcircuitEntryA S (i / 2) (decide (i % 2 = 1)) (j / 2) (decide (j % 2 = 1))
  let matB := (List.range N).map fun i =>
    (List.range N).map fun j =>
      gcircuitEntryB S (i / 2) (decide (i % 2 = 1)) (j / 2) (decide (j % 2 = 1))
  ⟨matA, matB⟩

/-- Executable `[0, 1]`-normalized `2K × 2K` bimatrix game `Ḡ_S` (CDT Section 6.1) on well-formed
generalized circuits, returning the trivial `1 × 1` zero game on malformed circuits. -/
def gcircuitToNormBimatrixCode (S : GCircuitCode) : BimatrixCode :=
  if S.wellFormedB then
    let N := 2 * S.numNodes
    let B : ℚ := (N : ℚ) * (N : ℚ) * (N : ℚ)
    let raw := gcircuitToBimatrixCode S
    ⟨raw.matA.map (fun row => row.map (normEntry B)),
     raw.matB.map (fun row => row.map (normEntry B))⟩
  else ⟨[[0]], [[0]]⟩

/-- Executable polynomial-time extractor from a `PolyBimatrixNash 13 1` witness of
`gcircuitToNormBimatrixCode S` to a `Poly3GCircuit` witness of `S`. -/
def extractGCircuitFromPoly13 (p : GCircuitCode × List Bool) : List Bool :=
  let S := p.1
  if S.wellFormedB then
    let c := gcircuitToNormBimatrixCode S
    let N : ℚ := (2 * S.numNodes : ℚ)
    let eps : ℚ := 2 / (N * N * N * N * N * N)
    let s0 := strategyPairDecoder.decode p.2
    let s := approxToWellSupported c eps s0
    encList encRat (roundGridList S.numNodes fun v => s.x.getD (2 * v) 0)
  else []

/-! ### Polynomial-time computability of compiler and extractor -/

section PolyTime

private def gateUsesSwapB (k : GateKind) : Bool :=
  encGateKind_const_matches k || encGateKind_lt_matches k || encGateKind_not_matches k

private lemma gateUsesSwapB_eq (k : GateKind) : gateUsesSwapB k = gateUsesSwap k := by
  cases k <;> simp [gateUsesSwapB, gateUsesSwap, encGateKind_const_matches,
    encGateKind_lt_matches, encGateKind_not_matches]

private def gateLEntryExec (g : GCircuitGate) (r : ℕ) (rb : Bool) (c : ℕ) (cb : Bool) : ℚ :=
  if decide (r = g.out) && decide (c = g.out) then
    if gateUsesSwapB g.kind then
      if rb != cb then 1 else 0
    else
      if rb == cb then 1 else 0
  else 0

private lemma gateLEntryExec_eq (g : GCircuitGate) (r : ℕ) (rb : Bool) (c : ℕ) (cb : Bool) :
    gateLEntryExec g r rb c cb = gateLEntry g r rb c cb := by
  simp only [gateLEntryExec, gateLEntry, gateUsesSwapB_eq, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, beq_iff_eq]

private def gateREntryExec (K : ℕ) (g : GCircuitGate) (r : ℕ) (rb : Bool) (c : ℕ) (cb : Bool) :
    ℚ :=
  if decide (c = g.out) then
    if encGateKind_const_matches g.kind then
      if !cb then (if decide (r = g.out) && !rb then 1 else 0) else g.alpha
    else if encGateKind_mulConst_matches g.kind then
      if !cb then (if decide (r = g.in1) && !rb then g.alpha else 0)
      else (if decide (r = g.out) && !rb then 1 else 0)
    else if encGateKind_copy_matches g.kind then
      if !cb then (if decide (r = g.in1) && !rb then 1 else 0)
      else (if decide (r = g.out) && !rb then 1 else 0)
    else if encGateKind_add_matches g.kind then
      if !cb then (if (decide (r = g.in1) || decide (r = g.in2)) && !rb then 1 else 0)
      else (if decide (r = g.out) && !rb then 1 else 0)
    else if encGateKind_sub_matches g.kind then
      if !cb then (if decide (r = g.in1) && !rb then 1 else 0)
      else (if (decide (r = g.in2) || decide (r = g.out)) && !rb then 1 else 0)
    else if encGateKind_lt_matches g.kind then
      if !cb then (if decide (r = g.in1) && !rb then 1 else 0)
      else (if decide (r = g.in2) && !rb then 1 else 0)
    else if encGateKind_or_matches g.kind then
      if !cb then (if (decide (r = g.in1) || decide (r = g.in2)) && !rb then 1 else 0)
      else (1 : ℚ) / (2 * (K : ℚ))
    else if encGateKind_and_matches g.kind then
      if !cb then (if (decide (r = g.in1) || decide (r = g.in2)) && !rb then 1 else 0)
      else (3 : ℚ) / (2 * (K : ℚ))
    else
      if !cb then (if decide (r = g.in1) && !rb then 1 else 0)
      else (if decide (r = g.in1) && rb then 1 else 0)
  else 0

private lemma gateREntryExec_eq (K : ℕ) (g : GCircuitGate) (r : ℕ) (rb : Bool) (c : ℕ) (cb : Bool) :
    gateREntryExec K g r rb c cb = gateREntry K g r rb c cb := by
  cases hk : g.kind <;> cases cb <;> cases rb <;>
    simp [gateREntryExec, gateREntry, hk, encGateKind_const_matches, encGateKind_mulConst_matches,
      encGateKind_copy_matches, encGateKind_add_matches, encGateKind_sub_matches,
      encGateKind_lt_matches, encGateKind_or_matches, encGateKind_and_matches]

@[local fun_prop]
private theorem gcircuitWellFormedB_polytime :
    ComputableInPolyTime GCircuitCode.wellFormedB encGCircuit encBool := by
  have _ : ComputableInPolyTime
      (fun p : GCircuitCode × GCircuitGate => GCircuitCode.wellFormedGateB p.1.numNodes p.2)
      (encProd encGCircuit encGCircuitGate) encBool := by
    have _ : ComputableInPolyTime (fun p : GCircuitCode × GCircuitGate => (p.1.numNodes : ℚ))
        (encProd encGCircuit encGCircuitGate) encRat :=
      rat_natCast.comp (unary_to_binary.comp (encGCircuit_numNodes_polyTime (fst _ _)))
    have _ : ComputableInPolyTime (fun p : GCircuitCode × GCircuitGate => p.1.numNodes)
        (encProd encGCircuit encGCircuitGate) encNat :=
      unary_to_binary.comp (encGCircuit_numNodes_polyTime (fst _ _))
    polytime [GCircuitCode.wellFormedGateB]
  polytime [GCircuitCode.wellFormedB]

@[local fun_prop]
private theorem gateLEntry_polytime {α : Type} {encIn : α ↪ List Bool}
    {g : α → GCircuitGate} {r c : α → ℕ} {rb cb : α → Bool}
    (hg : ComputableInPolyTime g encIn encGCircuitGate)
    (hr : ComputableInPolyTime r encIn encNat) (hrb : ComputableInPolyTime rb encIn encBool)
    (hc : ComputableInPolyTime c encIn encNat) (hcb : ComputableInPolyTime cb encIn encBool) :
    ComputableInPolyTime (fun a => gateLEntry (g a) (r a) (rb a) (c a) (cb a)) encIn encRat :=
  (show ComputableInPolyTime (fun a => gateLEntryExec (g a) (r a) (rb a) (c a) (cb a))
      encIn encRat by polytime [gateLEntryExec, gateUsesSwapB]).of_enc_eq fun a =>
    congrArg encRat (gateLEntryExec_eq _ _ _ _ _).symm

@[local fun_prop]
private theorem gateREntry_polytime {α : Type} {encIn : α ↪ List Bool}
    {K : α → ℕ} {g : α → GCircuitGate} {r c : α → ℕ} {rb cb : α → Bool}
    (hK : ComputableInPolyTime K encIn encUnary)
    (hg : ComputableInPolyTime g encIn encGCircuitGate)
    (hr : ComputableInPolyTime r encIn encNat) (hrb : ComputableInPolyTime rb encIn encBool)
    (hc : ComputableInPolyTime c encIn encNat) (hcb : ComputableInPolyTime cb encIn encBool) :
    ComputableInPolyTime (fun a => gateREntry (K a) (g a) (r a) (rb a) (c a) (cb a))
      encIn encRat := by
  have _ : ComputableInPolyTime (fun a => (K a : ℚ)) encIn encRat :=
    rat_natCast.comp (unary_to_binary.comp hK)
  exact (show ComputableInPolyTime
      (fun a => gateREntryExec (K a) (g a) (r a) (rb a) (c a) (cb a))
      encIn encRat by polytime [gateREntryExec]).of_enc_eq fun a =>
    congrArg encRat (gateREntryExec_eq _ _ _ _ _ _).symm

private theorem gcircuitEntries_polytime {α : Type} {encIn : α ↪ List Bool}
    {S : α → GCircuitCode} {r c : α → ℕ} {rb cb : α → Bool}
    (hS : ComputableInPolyTime S encIn encGCircuit)
    (hr : ComputableInPolyTime r encIn encNat) (hrb : ComputableInPolyTime rb encIn encBool)
    (hc : ComputableInPolyTime c encIn encNat) (hcb : ComputableInPolyTime cb encIn encBool) :
    ComputableInPolyTime (fun a => gcircuitEntryA (S a) (r a) (rb a) (c a) (cb a)) encIn encRat ∧
      ComputableInPolyTime (fun a => gcircuitEntryB (S a) (r a) (rb a) (c a) (cb a))
        encIn encRat := by
  have _ : ComputableInPolyTime (fun a => ((S a).numNodes : ℚ)) encIn encRat :=
    rat_natCast.comp (unary_to_binary.comp (encGCircuit_numNodes_polyTime hS))
  have _ : ComputableInPolyTime (fun _ : α => (3 : ℕ)) encIn encUnary := const 3
  exact ⟨by polytime [gcircuitEntryA], by polytime [gcircuitEntryB]⟩

@[local fun_prop]
private theorem gcircuitToBimatrixCode_polytime :
    ComputableInPolyTime gcircuitToBimatrixCode encGCircuit encBimatrix := by
  obtain ⟨hA, hB⟩ := gcircuitEntries_polytime
    (S := fun p : (GCircuitCode × ℕ) × ℕ => p.1.1)
    (r := fun p : (GCircuitCode × ℕ) × ℕ => p.1.2 / 2)
    (rb := fun p : (GCircuitCode × ℕ) × ℕ => decide (p.1.2 % 2 = 1))
    (c := fun p : (GCircuitCode × ℕ) × ℕ => p.2 / 2)
    (cb := fun p : (GCircuitCode × ℕ) × ℕ => decide (p.2 % 2 = 1))
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  polytime [gcircuitToBimatrixCode]

/-- Compiling a generalized circuit into its `[0, 1]`-normalized bimatrix code runs in polynomial
time. -/
@[fun_prop]
theorem gcircuitToNormBimatrixCode_polytime :
    ComputableInPolyTime gcircuitToNormBimatrixCode encGCircuit encBimatrix := by
  have _ : ComputableInPolyTime (fun S : GCircuitCode => ((2 * S.numNodes : ℕ) : ℚ))
      encGCircuit encRat :=
    rat_natCast.comp (unary_to_binary.comp (by polytime :
      ComputableInPolyTime (fun S : GCircuitCode => 2 * S.numNodes) encGCircuit encUnary))
  polytime [gcircuitToNormBimatrixCode, normEntry]

/-- Extracting a `Poly3GCircuit` witness from a `PolyBimatrixNash 13 1` witness runs in polynomial
time. -/
theorem extractGCircuitFromPoly13_polytime :
    ComputableInPolyTime extractGCircuitFromPoly13 (encProd encGCircuit encBits) encBits := by
  have _ : ComputableInPolyTime (fun xs : List ℚ => encList encRat xs) (encList encRat) encBits :=
    of_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun p : GCircuitCode × List Bool =>
      strategyPairDecoder.decode p.2) (encProd encGCircuit encBits) encWitness :=
    strategyPairDecoder.computableInPolyTime.comp (snd encGCircuit encBits)
  have _ : ComputableInPolyTime (fun p : GCircuitCode × List Bool => ((2 * p.1.numNodes : ℕ) : ℚ))
      (encProd encGCircuit encBits) encRat :=
    rat_natCast.comp (unary_to_binary.comp (by polytime :
      ComputableInPolyTime (fun p : GCircuitCode × List Bool => 2 * p.1.numNodes)
        (encProd encGCircuit encBits) encUnary))
  have _ : ComputableInPolyTime (fun p : GCircuitCode × List Bool => (p.1.numNodes : ℚ))
      (encProd encGCircuit encBits) encRat :=
    rat_natCast.comp (unary_to_binary.comp (encGCircuit_numNodes_polyTime (fst _ _)))
  have _ : ComputableInPolyTime (fun p : GCircuitCode × List Bool =>
      (roundGridList p.1.numNodes fun v =>
        (approxToWellSupported (gcircuitToNormBimatrixCode p.1)
          (2 / ((2 * (p.1.numNodes : ℚ)) * (2 * (p.1.numNodes : ℚ)) * (2 * (p.1.numNodes : ℚ)) *
            (2 * (p.1.numNodes : ℚ)) * (2 * (p.1.numNodes : ℚ)) * (2 * (p.1.numNodes : ℚ))))
          (strategyPairDecoder.decode p.2)).x.getD (2 * v) 0))
      (encProd encGCircuit encBits) (encList encRat) := by
    have _ : ComputableInPolyTime (fun q : ℚ => (⌊q⌋ : ℤ)) encRat encIntBin :=
      rat_floor.of_enc_eq fun q =>
        congrArg encIntBin (Int.floor_eq_iff.2 ⟨Rat.floor_le q,
          by simpa only [Int.cast_add, Int.cast_one] using Rat.lt_floor_add_one q⟩).symm
    have _ : ComputableInPolyTime (fun _ : (GCircuitCode × List Bool) × ℕ => (3 : ℕ))
        (encProd (encProd encGCircuit encBits) encNat) encUnary := const 3
    polytime [roundGridList, roundGridVal]
  polytime [extractGCircuitFromPoly13]

end PolyTime

/-! ### Reindexing bridge and soundness of the `Poly3GCircuit ≤ Poly13Bimatrix` reduction -/

private def finPairEquiv (K : ℕ) : (Fin K × Bool) ≃ Fin (2 * K) where
  toFun p := ⟨2 * p.1.val + if p.2 then 1 else 0, by
    cases p.2
    · simp
    · simp; omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
  left_inv p := by
    rcases p with ⟨⟨v, hv⟩, b⟩
    cases b
    · ext
      · simp
      · simp
    · ext
      · simp; omega
      · simp
  right_inv i := by
    ext
    simp only [decide_eq_true_eq]
    split_ifs <;> omega

private lemma finPairEquiv_div_mod (K : ℕ) (p : Fin K × Bool) :
    (finPairEquiv K p).val / 2 = p.1.val ∧
      decide ((finPairEquiv K p).val % 2 = 1) = p.2 := by
  rcases p with ⟨v, b⟩
  cases b
  · simp [finPairEquiv]
  · simp [finPairEquiv]; omega

private lemma isWellSupportedNash_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (G : BimatrixGame β β) {ε : ℝ} {x y : β → ℝ}
    (hws : G.IsWellSupportedNash ε x y) :
    (⟨fun i j => G.A (e i) (e j), fun i j => G.B (e i) (e j)⟩ :
      BimatrixGame α α).IsWellSupportedNash ε (x ∘ e) (y ∘ e) := by
  obtain ⟨hx, hy, hws1, hws2⟩ := isWellSupportedNash_iff.1 hws
  have hAy (i : α) :
      ((fun a b => G.A (e a) (e b)) *ᵥ (y ∘ e)) i = (G.A *ᵥ y) (e i) := by
    simpa [Matrix.mulVec, dotProduct] using Equiv.sum_comp e fun b => G.A (e i) b * y b
  have hxB (j : α) :
      ((x ∘ e) ᵥ* (fun a b => G.B (e a) (e b))) j = (x ᵥ* G.B) (e j) := by
    simpa [Matrix.vecMul, dotProduct] using Equiv.sum_comp e fun a => x a * G.B a (e j)
  rw [isWellSupportedNash_iff]
  exact ⟨(isMixedStrategy_comp_equiv e x).2 hx, (isMixedStrategy_comp_equiv e y).2 hy,
    fun i i' hlt => hws1 (e i) (e i') (by simpa only [hAy] using hlt),
    fun j j' hlt => hws2 (e j) (e j') (by simpa only [hxB] using hlt)⟩

/-- `gcircuitToNormBimatrixCode S` has `2 * S.numNodes` rows on every well-formed circuit `S`. -/
@[simp, scoped grind =]
theorem rows_gcircuitToNormBimatrixCode {S : GCircuitCode} (hS : S.WellFormed) :
    (gcircuitToNormBimatrixCode S).rows = 2 * S.numNodes := by
  simp [gcircuitToNormBimatrixCode, S.wellFormed_iff_wellFormedB.1 hS,
    gcircuitToBimatrixCode, rows]

/-- `gcircuitToNormBimatrixCode S` has `2 * S.numNodes` columns on every well-formed circuit `S`. -/
@[simp, scoped grind =]
theorem cols_gcircuitToNormBimatrixCode {S : GCircuitCode} (hS : S.WellFormed) :
    (gcircuitToNormBimatrixCode S).cols = 2 * S.numNodes := by
  obtain ⟨hK4, -, -⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  have hwb := S.wellFormed_iff_wellFormedB.1 hS
  have hNpos : 0 < 2 * S.numNodes := by omega
  simp only [gcircuitToNormBimatrixCode, hwb, ite_true, gcircuitToBimatrixCode, cols, List.map_map]
  cases hn : 2 * S.numNodes with
  | zero => omega
  | succ m => simp [List.range_succ_eq_map]

/-- `gcircuitToNormBimatrixCode S` is positively normalized on every well-formed circuit `S`. -/
theorem gcircuitToNormBimatrixCode_isPosNormalized {S : GCircuitCode} (hS : S.WellFormed) :
    (gcircuitToNormBimatrixCode S).IsPosNormalized := by
  obtain ⟨hK4, -, -⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  have hwb := S.wellFormed_iff_wellFormedB.1 hS
  have hrows := rows_gcircuitToNormBimatrixCode hS
  have hcols := cols_gcircuitToNormBimatrixCode hS
  have hBpow : ((2 * S.numNodes : ℕ) : ℚ) * ((2 * S.numNodes : ℕ) : ℚ) *
      ((2 * S.numNodes : ℕ) : ℚ) = (2 * (S.numNodes : ℚ)) ^ 3 := by
    push_cast
    ring
  have hBpos : (0 : ℚ) < (2 * (S.numNodes : ℚ)) ^ 3 := by positivity
  have hnorm_mem {q : ℚ} (hq : |q| ≤ (2 * (S.numNodes : ℚ)) ^ 3) :
      0 ≤ normEntry ((2 * (S.numNodes : ℚ)) ^ 3) q ∧
        normEntry ((2 * (S.numNodes : ℚ)) ^ 3) q ≤ 1 := by
    have habs := abs_le.1 hq
    exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
  rw [isPosNormalized_iff]
  refine ⟨⟨by omega, by omega,
      by simp [gcircuitToNormBimatrixCode, hwb, gcircuitToBimatrixCode, rows],
      fun r hr => ?_, fun r hr => ?_⟩, by omega, fun r hr q hq => ?_, fun r hr q hq => ?_⟩
  · simp only [gcircuitToNormBimatrixCode, hwb, ite_true, gcircuitToBimatrixCode,
      List.mem_map] at hr
    obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hr
    simp [hcols]
  · simp only [gcircuitToNormBimatrixCode, hwb, ite_true, gcircuitToBimatrixCode,
      List.mem_map] at hr
    obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hr
    simp [hcols]
  · simp only [gcircuitToNormBimatrixCode, hwb, ite_true, gcircuitToBimatrixCode, hBpow,
      List.mem_map, List.mem_range] at hr
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hr
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := hq
    exact hnorm_mem (abs_gcircuitEntry_le hS
      (⟨i / 2, by omega⟩, decide (i % 2 = 1)) (⟨j / 2, by omega⟩, decide (j % 2 = 1))).1
  · simp only [gcircuitToNormBimatrixCode, hwb, ite_true, gcircuitToBimatrixCode, hBpow,
      List.mem_map, List.mem_range] at hr
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hr
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := hq
    exact hnorm_mem (abs_gcircuitEntry_le hS
      (⟨i / 2, by omega⟩, decide (i % 2 = 1)) (⟨j / 2, by omega⟩, decide (j % 2 = 1))).2

/-- Entry formula for the `[0, 1]`-normalized simulation game `gcircuitToNormBimatrixCode S`. -/
theorem gcircuitToNormBimatrixCode_entry {S : GCircuitCode} (hS : S.WellFormed)
    (i : Fin (gcircuitToNormBimatrixCode S).rows) (j : Fin (gcircuitToNormBimatrixCode S).cols) :
    (gcircuitToNormBimatrixCode S).toMatA i j =
        normEntry ((2 * (S.numNodes : ℚ)) ^ 3)
          (gcircuitEntryA S (i.val / 2) (decide (i.val % 2 = 1))
            (j.val / 2) (decide (j.val % 2 = 1))) ∧
      (gcircuitToNormBimatrixCode S).toMatB i j =
        normEntry ((2 * (S.numNodes : ℚ)) ^ 3)
          (gcircuitEntryB S (i.val / 2) (decide (i.val % 2 = 1))
            (j.val / 2) (decide (j.val % 2 = 1))) := by
  have hwb := S.wellFormed_iff_wellFormedB.1 hS
  have hi : i.val < 2 * S.numNodes := rows_gcircuitToNormBimatrixCode hS ▸ i.isLt
  have hj : j.val < 2 * S.numNodes := cols_gcircuitToNormBimatrixCode hS ▸ j.isLt
  have hBpow : ((2 * S.numNodes : ℕ) : ℚ) * ((2 * S.numNodes : ℕ) : ℚ) *
      ((2 * S.numNodes : ℕ) : ℚ) = (2 * (S.numNodes : ℚ)) ^ 3 := by
    push_cast
    ring
  constructor <;>
    · simp only [gcircuitToNormBimatrixCode, hwb, ite_true, gcircuitToBimatrixCode,
        toMatA, toMatB, hBpow]
      rw [List.getD_map_of_lt _ _ [] [] (by simp [hi]),
        List.getD_eq_getElem _ [] (by simp [hi]), List.getElem_map, List.getElem_range,
        List.getD_map_of_lt _ _ 0 0 (by simp [hj]),
        List.getD_eq_getElem _ 0 (by simp [hj]), List.getElem_map, List.getElem_range]

private lemma wsne_gcircuitGame_of_norm {S : GCircuitCode} (hS : S.WellFormed)
    {s : StrategyPair}
    (hws : (gcircuitToNormBimatrixCode S).toGame.IsWellSupportedNash
      (2 / (2 * (S.numNodes : ℝ)) ^ 6) (strategyVec s.x) (strategyVec s.y)) :
    (gcircuitGame S).IsWellSupportedNash (1 / (2 * (S.numNodes : ℝ) ^ 3))
      (fun p => (s.x.getD (finPairEquiv S.numNodes p).val 0 : ℝ))
      (fun q => (s.y.getD (finPairEquiv S.numNodes q).val 0 : ℝ)) := by
  obtain ⟨hK4, -, -⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  obtain ⟨hx, hy, hws1, hws2⟩ := isWellSupportedNash_iff.1 hws
  have hrows := rows_gcircuitToNormBimatrixCode hS
  have hcols := cols_gcircuitToNormBimatrixCode hS
  set c := gcircuitToNormBimatrixCode S
  set K := S.numNodes
  set B : ℝ := (2 * (K : ℝ)) ^ 3
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  let e : (Fin K × Bool) ≃ Fin c.rows := (finPairEquiv K).trans (finCongr hrows.symm)
  let eCol : Fin c.rows ≃ Fin c.cols := finCongr (hrows.trans hcols.symm)
  have hws_sq : (⟨fun i j => c.toGame.A i (eCol j), fun i j => c.toGame.B i (eCol j)⟩ :
      BimatrixGame (Fin c.rows) (Fin c.rows)).IsWellSupportedNash
      (2 / (2 * (K : ℝ)) ^ 6) (strategyVec s.x) (strategyVec s.y ∘ eCol) := by
    have hAy (i : Fin c.rows) :
        ((fun a b => c.toGame.A a (eCol b)) *ᵥ (strategyVec s.y ∘ eCol)) i =
          (c.toGame.A *ᵥ strategyVec s.y) i := by
      simpa [Matrix.mulVec, dotProduct] using
        Equiv.sum_comp eCol fun b => c.toGame.A i b * strategyVec s.y b
    rw [isWellSupportedNash_iff]
    exact ⟨hx, (isMixedStrategy_comp_equiv eCol (strategyVec s.y)).2 hy,
      fun i i' hlt => hws1 i i' (by simpa only [hAy] using hlt),
      fun j j' hlt => hws2 (eCol j) (eCol j') hlt⟩
  have hre := isWellSupportedNash_reindex e _ hws_sq
  have hGeq : (⟨fun p q => c.toGame.A (e p) (eCol (e q)),
      fun p q => c.toGame.B (e p) (eCol (e q))⟩ : BimatrixGame (Fin K × Bool) (Fin K × Bool)) =
      ⟨(2 * B)⁻¹ • ((gcircuitGame S).addConst B).A,
       (2 * B)⁻¹ • ((gcircuitGame S).addConst B).B⟩ := by
    congr 1 <;> ext p q <;>
      · have hdp := finPairEquiv_div_mod K p
        have hdq := finPairEquiv_div_mod K q
        have hE := gcircuitToNormBimatrixCode_entry hS (e p) (eCol (e q))
        change c.toMatA (e p) (eCol (e q)) = _ ∧ c.toMatB (e p) (eCol (e q)) = _ at hE
        simp only [toGame, Matrix.map_apply, hE.1, hE.2]
        simp only [e, eCol, Equiv.trans_apply, finCongr_apply, Fin.val_cast, hdp.1, hdp.2,
          hdq.1, hdq.2, normEntry, gcircuitGame, addConst_A_apply, addConst_B_apply,
          Matrix.smul_apply, smul_eq_mul, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
          Rat.cast_ofNat, Rat.cast_natCast, B]
        ring
  have heps_eq : (2 * B)⁻¹ * (1 / (2 * (K : ℝ) ^ 3)) = 2 / (2 * (K : ℝ)) ^ 6 := by
    dsimp only [B]
    field_simp [hKpos.ne']
  rw [hGeq, ← heps_eq, isWellSupportedNash_smul_iff (inv_pos.2 (by positivity)),
    isWellSupportedNash_addConst] at hre
  exact hre

private lemma wsne_of_poly13_witness {S : GCircuitCode} (hS : S.WellFormed) {s0 : StrategyPair}
    (hrat : (gcircuitToNormBimatrixCode S).IsRationalPolyApproxNash 13 1 s0.x s0.y) :
    let eps : ℚ := 2 / ((2 * (S.numNodes : ℚ)) * (2 * (S.numNodes : ℚ)) *
      (2 * (S.numNodes : ℚ)) * (2 * (S.numNodes : ℚ)) * (2 * (S.numNodes : ℚ)) *
      (2 * (S.numNodes : ℚ)))
    let s := approxToWellSupported (gcircuitToNormBimatrixCode S) eps s0
    (gcircuitGame S).IsWellSupportedNash (1 / (2 * (S.numNodes : ℝ) ^ 3))
      (fun p => (s.x.getD (finPairEquiv S.numNodes p).val 0 : ℝ))
      (fun q => (s.y.getD (finPairEquiv S.numNodes q).val 0 : ℝ)) := by
  obtain ⟨hK4, -, -⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  have hpn := gcircuitToNormBimatrixCode_isPosNormalized hS
  have hrows := rows_gcircuitToNormBimatrixCode hS
  have hrat_u := (isRationalPolyApproxNash_iff 13 1 _ _ _).1 hrat
  have hN8 : (8 : ℝ) ≤ 2 * (S.numNodes : ℝ) := by
    exact_mod_cast (by omega : 8 ≤ 2 * S.numNodes)
  have hNpos : (0 : ℝ) < 2 * (S.numNodes : ℝ) := by linarith
  set eps : ℚ := 2 / ((2 * (S.numNodes : ℚ)) * (2 * (S.numNodes : ℚ)) *
    (2 * (S.numNodes : ℚ)) * (2 * (S.numNodes : ℚ)) * (2 * (S.numNodes : ℚ)) *
    (2 * (S.numNodes : ℚ)))
  have heps_cast : (eps : ℝ) = 2 / (2 * (S.numNodes : ℝ)) ^ 6 := by
    dsimp only [eps]
    push_cast
    ring
  have htol : 1 / ((gcircuitToNormBimatrixCode S).rows : ℝ) ^ 13 ≤ (eps : ℝ) ^ 2 / 8 := by
    rw [hrows, heps_cast, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (2 / (2 * (S.numNodes : ℝ)) ^ 6) ^ 2 / 8 =
        1 / (2 * (2 * (S.numNodes : ℝ)) ^ 12) by
          field_simp [hNpos.ne']
          ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 * (S.numNodes : ℝ)) ^ 13 =
        (2 * (S.numNodes : ℝ)) * (2 * (S.numNodes : ℝ)) ^ 12 := by ring
    nlinarith [pow_pos hNpos 12]
  have heps_nn : (0 : ℚ) ≤ eps := by
    dsimp only [eps]
    positivity
  obtain ⟨-, -, hws⟩ := approxToWellSupported_spec hpn heps_nn
    hrat_u.1 hrat_u.2.1 (hrat.toGame_isApproxNash_nat.mono htol)
  exact wsne_gcircuitGame_of_norm hS (heps_cast ▸ hws)

/-- Every `PolyBimatrixNash 13 1` witness for `gcircuitToNormBimatrixCode S` extracts via
`extractGCircuitFromPoly13` to a valid `Poly3GCircuit` witness for `S`. -/
theorem extractGCircuitFromPoly13_sound {S : GCircuitCode} {w : List Bool}
    (hw : PolyBimatrixNash 13 1 (gcircuitToNormBimatrixCode S) w) :
    Poly3GCircuit S (extractGCircuitFromPoly13 (S, w)) := by
  by_cases hwb : S.wellFormedB = true
  · have hS : S.WellFormed := S.wellFormed_iff_wellFormedB.2 hwb
    rw [polyBimatrixNash_of_isPosNormalized (gcircuitToNormBimatrixCode_isPosNormalized hS)] at hw
    obtain ⟨-, s0, rfl, hrat⟩ := hw
    have hws_game := wsne_of_poly13_witness hS hrat
    set eps : ℚ := 2 / ((2 * (S.numNodes : ℚ)) * (2 * (S.numNodes : ℚ)) *
      (2 * (S.numNodes : ℚ)) * (2 * (S.numNodes : ℚ)) * (2 * (S.numNodes : ℚ)) *
      (2 * (S.numNodes : ℚ)))
    set s := approxToWellSupported (gcircuitToNormBimatrixCode S) eps s0
    have hsolR : IsApproxSolutionWith S (3 / (2 * (S.numNodes : ℝ) ^ 3))
        (1 / (2 * (S.numNodes : ℝ) ^ 3)) (fun v => (s.x.getD (2 * v) 0 : ℝ)) :=
      gcircuitGame_isApproxSolutionWith hS hws_game (fun v => (s.x.getD (2 * v) 0 : ℝ))
        fun u hu => by simp [nodeVal, finPairEquiv, s]
    have hsolQ : IsApproxSolutionWith S (3 / (2 * (S.numNodes : ℚ) ^ 3))
        (1 / (2 * (S.numNodes : ℚ) ^ 3)) (fun v => s.x.getD (2 * v) 0) := by
      rw [← isApproxSolutionWith_ratCast_iff (F := ℝ)]
      simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast,
        Rat.cast_one] using hsolR
    have hextr : extractGCircuitFromPoly13 (S, encWitness s0) =
        encList encRat (roundGridList S.numNodes fun v => s.x.getD (2 * v) 0) := by
      simp only [extractGCircuitFromPoly13, hwb, ite_true, strategyPairDecoder.decode_enc]
      rfl
    rw [hextr]
    exact hsolQ.poly3GCircuit_roundGrid hS
  · have hnot : ¬ S.WellFormed := fun h => hwb (S.wellFormed_iff_wellFormedB.1 h)
    rw [poly3GCircuit_of_not_wellFormed hnot]
    simp only [extractGCircuitFromPoly13, Bool.eq_false_iff.2 hwb, Bool.false_eq_true, ite_false]

/-- **CDT Lemma 5.7:** `Poly3GCircuit` search-reduces in native multi-tape Turing-machine
polynomial time to `PolyBimatrixNash 13 1` (`Poly_{13}-Bimatrix`). While CDT's printed Lemma 5.7
states `Poly_{12}-Bimatrix`, this formalization uses `M = 4 * K ^ 3` and `PolyBimatrixNash 13 1`
(`1 / N ^ 13 ≤ 1 / (2 * N ^ 12)`) so `1 / (8 * K ^ 3)` dyadic grid rounding preserves polynomial
witness length. -/
theorem Poly3GCircuit_searchReducible_Poly13Bimatrix :
    SearchReducible encGCircuit encBimatrix Poly3GCircuit (PolyBimatrixNash 13 1) :=
  .of_isTotalSearch (PolyBimatrixNash_isTotalSearch 13 1)
    gcircuitToNormBimatrixCode_polytime extractGCircuitFromPoly13_polytime
    fun _ _ hw => extractGCircuitFromPoly13_sound hw

/-- **`Poly3GCircuit` search-reduces in polynomial time to exact `BimatrixNash`.** -/
theorem Poly3GCircuit_searchReducible_BimatrixNash :
    SearchReducible encGCircuit encBimatrix Poly3GCircuit BimatrixNash :=
  Poly3GCircuit_searchReducible_Poly13Bimatrix.trans
    (PolyBimatrixNash_searchReducible_BimatrixNash 13 1)

/-- **`Poly3GCircuit` is in `PPAD`.** -/
theorem Poly3GCircuit_mem_PPAD : Poly3GCircuit ∈ PPAD encGCircuit :=
  Poly3GCircuit_searchReducible_BimatrixNash.mem_PPAD Poly3GCircuit_mem_FNP BimatrixNash_mem_PPAD

/-- **`Poly3GCircuit` is in `TFNP`.** -/
theorem Poly3GCircuit_mem_TFNP : Poly3GCircuit ∈ TFNP encGCircuit :=
  PPAD_subset_TFNP Poly3GCircuit_mem_PPAD

/-- **`Poly3GCircuit` is a total search problem** (every generalized circuit admits a polynomially
bounded rational `1 / K ^ 3`-approximate solution). -/
theorem Poly3GCircuit_isTotalSearch : IsTotalSearch Poly3GCircuit :=
  Poly3GCircuit_mem_TFNP.2

/-- **CDT Theorem 4.7 (all integer exponents `3 ≤ c`):** every well-formed generalized circuit `S`
with `K` nodes admits a rational `1 / K ^ c`-approximate solution for every `3 ≤ c` (both odd and
even exponents, closing Appendix B's Boolean input-margin monotonicity gap via the wide
`1 / (5 * K)` input margin of `gcircuitGame_isApproxSolutionWith_wide`). -/
theorem exists_isApproxSolution_pow {S : GCircuitCode} (hS : S.WellFormed) {c : ℕ} (hc : 3 ≤ c) :
    ∃ xs : List ℚ, xs.length = S.numNodes ∧
      IsApproxSolution S ((1 : ℚ) / (S.numNodes : ℚ) ^ c) (fun v => xs.getD v 0) := by
  obtain ⟨hK4, -, -⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  have hK1 : 1 ≤ S.numNodes := by omega
  set m : ℕ := S.numNodes ^ c
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ hK1
  set S' := S.padNodes m
  have hS' : S'.WellFormed := hS.padNodes hm1
  obtain ⟨w, hw⟩ := PolyBimatrixNash_isTotalSearch 13 1 (gcircuitToNormBimatrixCode S')
  rw [polyBimatrixNash_of_isPosNormalized (gcircuitToNormBimatrixCode_isPosNormalized hS')] at hw
  obtain ⟨-, s0, -, hrat⟩ := hw
  have hws_game := wsne_of_poly13_witness hS' hrat
  set eps : ℚ := 2 / ((2 * (S'.numNodes : ℚ)) * (2 * (S'.numNodes : ℚ)) *
    (2 * (S'.numNodes : ℚ)) * (2 * (S'.numNodes : ℚ)) * (2 * (S'.numNodes : ℚ)) *
    (2 * (S'.numNodes : ℚ)))
  set s := approxToWellSupported (gcircuitToNormBimatrixCode S') eps s0
  have hwide := (gcircuitGame_isApproxSolutionWith_wide hS' hws_game
    (fun v => (s.x.getD (2 * v) 0 : ℝ)) fun u hu => by simp [nodeVal, finPairEquiv, s]).of_padNodes
    hm1
  have hK4R : (4 : ℝ) ≤ (S.numNodes : ℝ) := by exact_mod_cast hK4
  have hout : (m : ℝ) * (1 / (2 * (S'.numNodes : ℝ) ^ 3)) ≤ 1 / (S.numNodes : ℝ) ^ c := by
    rw [GCircuitCode.numNodes_padNodes, Nat.cast_mul, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (S.numNodes : ℝ) ^ (2 * c) ≤ (S.numNodes : ℝ) ^ (3 * c + 3) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hid1 : (m : ℝ) * (S.numNodes : ℝ) ^ c = (S.numNodes : ℝ) ^ (2 * c) := by
      simp only [m, Nat.cast_pow]
      ring
    have hid2 : 2 * ((m : ℝ) * (S.numNodes : ℝ)) ^ 3 = 2 * (S.numNodes : ℝ) ^ (3 * c + 3) := by
      simp only [m, Nat.cast_pow]
      ring
    linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (S.numNodes : ℝ)) (2 * c)]
  have hin : (1 : ℝ) / (S.numNodes : ℝ) ^ c ≤ (m : ℝ) * (1 / (5 * (S'.numNodes : ℝ))) := by
    rw [GCircuitCode.numNodes_padNodes, Nat.cast_mul]
    have hKm : (m : ℝ) * (1 / (5 * ((m : ℝ) * (S.numNodes : ℝ)))) = 1 / (5 * (S.numNodes : ℝ)) := by
      have hmne : (m : ℝ) ≠ 0 := by positivity
      field_simp [hmne]
    rw [hKm, div_le_div_iff₀ (by positivity) (by positivity)]
    have hKc : (S.numNodes : ℝ) ^ 3 ≤ (S.numNodes : ℝ) ^ c := pow_le_pow_right₀ (by linarith) hc
    have hK3 : (S.numNodes : ℝ) ^ 3 = (S.numNodes : ℝ) * (S.numNodes : ℝ) ^ 2 := by ring
    nlinarith
  have hW : IsApproxSolutionWith S ((1 : ℚ) / (S.numNodes : ℚ) ^ c)
      ((1 : ℚ) / (S.numNodes : ℚ) ^ c) (fun v => (m : ℚ) * s.x.getD (2 * v) 0) := by
    rw [← isApproxSolutionWith_ratCast_iff (F := ℝ)]
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, Rat.cast_mul] using
      hwide.mono hin hout
  set xs : List ℚ := (List.range S.numNodes).map fun v => (m : ℚ) * s.x.getD (2 * v) 0
  have hget (v : ℕ) (hv : v < S.numNodes) : xs.getD v 0 = (m : ℚ) * s.x.getD (2 * v) 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [xs, hv]), List.getElem_map, List.getElem_range]
  exact ⟨xs, by simp [xs], hW.of_approx (δ := 0) hS (by simp) (by simp)
    (fun v hv => (hget v hv).symm ▸ (((isApproxSolutionWith_iff _ _ _ _).1 hW).1 v hv).1)
    (fun v hv => by
      rw [hget v hv, sub_self, abs_zero])⟩

/-! ### Inline boundary and non-vacuity witnesses -/

section Witnesses

-- Non-vacuous 4-node circuit compiles to an `8 × 8` positively normalized bimatrix game, while
-- a malformed `0`-node circuit compiles to the trivial `1 × 1` zero game.
private abbrev sampleRedCircuit : GCircuitCode :=
  ⟨4, [⟨.const, 0, 0, 0, 1 / 4⟩, ⟨.copy, 0, 0, 1, 0⟩]⟩

private example :
    (gcircuitToNormBimatrixCode sampleRedCircuit).IsPosNormalized ∧
      (gcircuitToNormBimatrixCode sampleRedCircuit).rows = 8 ∧
      (gcircuitToNormBimatrixCode sampleRedCircuit).cols = 8 ∧
      (gcircuitToNormBimatrixCode ⟨0, []⟩).rows = 1 := by
  have hwf : sampleRedCircuit.WellFormed := by
    rw [GCircuitCode.wellFormed_iff]
    refine ⟨by decide, by decide, fun g hg => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rw [GCircuitGate.wellFormed_iff] <;> norm_num [sampleRedCircuit]
  exact ⟨gcircuitToNormBimatrixCode_isPosNormalized hwf,
    rows_gcircuitToNormBimatrixCode hwf,
    cols_gcircuitToNormBimatrixCode hwf,
    by decide⟩

end Witnesses

end Cslib.GameTheory.BimatrixCode
