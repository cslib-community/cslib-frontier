/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

import CslibFrontier.DataStructure.HashFamily.WordRAM.KWise
import CslibFrontier.DataStructure.HashFamily.WordRAM.Tabulation
import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic

/-!
# Concrete interpreter and non-vacuity tests for `Hashing.KWise` and `Hashing.Tabulation`

Verifies concrete `Cslib.WordRAM.Code.eval` execution (with boundary sentinels) and theorem-level
non-vacuity for:
1. `Cslib.DataStructure.HashFamily.WordRAM.KWise`:
   - `k = 2, b = 1, L = 2` (`n_max = 8, U = 4, M = 2`, `2 × 2` multi-limb multiplication over
     `TrinomialField 0` = `X ^ 2 + X + 1`);
   - `k = 2, b = 2, L = 1` (`n_max = 64, U = 4, M = 2`, single-limb multiplication over
     `TrinomialField 0`);
   - `k = 2, t = 1, q = 6, b = 2, L = 3` (`n_max = 64, U = 16, M = 3`, `3 × 3` multi-limb
     multiplication over `TrinomialField 1` = `X ^ 6 + X ^ 3 + 1`);
   - `k = 5, U = 1000, M = 10, n_max = 64, w = 64` non-vacuity witness for
     `initTableCode_execWithin` and `isKWiseIndependentHash_eval`.
2. `Cslib.DataStructure.HashFamily.WordRAM.Tabulation.RandomTable` (`M = 3` concrete `Code.eval` +
   `M = 4, base = 10, w = 16` non-vacuity witness).
3. `Cslib.DataStructure.HashFamily.WordRAM.Tabulation.TabulatedOddStride` (`d = 3, b = 1, M = 3`
   concrete `Code.eval` & full-cycle `probeSeq` + `n_max = 16, d = 4, M = 5, w = 16` witness).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMKWiseHash

open Cslib Cslib.Probability Cslib.WordRAM
open Cslib.DataStructure Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.HashFamily.WordRAM.Tabulation

/-! ## Helper for compacting interpreter state between `Code.eval` calls -/

/-- Rebuild a natural number from `0` and `Nat.succ` so that `Function.update` closures in its
originating expression are eliminated during kernel reduction. -/
def forceNat : ℕ → Option ℕ
  | 0 => some 0
  | n + 1 => (forceNat n).map Nat.succ

/-- Eagerly force every element of a list of natural numbers via `forceNat`. -/
def forceList : List ℕ → Option (List ℕ)
  | [] => some []
  | x :: xs =>
    match forceNat x, forceList xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

/-- Tabulate registers `0..r - 1` and memory `0..memCap - 1` into flat lists between interpreter
calls so `Function.update` closures do not accumulate across steps. -/
def compactData {r : ℕ} (memCap : ℕ) (d : Data r) : Option (Data r) := do
  let rs ← forceList ((List.finRange r).map d.regs)
  let ms ← forceList ((List.range memCap).map d.mem)
  let tail ← forceNat (d.mem memCap)
  pure
    { regs := fun i => rs.getD i.val 0
      mem := fun a => if a < memCap then ms.getD a 0 else tail }

/-! ## 1. `KWise`: concrete `Code.eval` execution matching unchunked trinomial Horner evaluation -/

/-- Sample `2`-tuple of coefficients in `Fin 4` (`t = 0`, `q = 2`, `2 ^ q = 4`). -/
def sampleCoeffs2 : Fin 2 → Fin 4
  | ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨_, _⟩ => ⟨2, by decide⟩

/-- Computable unchunked reference Horner evaluator for `k = 2` over `TrinomialField t` using
`clmulFuel 6` and `reduceTrinomialCode` directly (without limb splitting), masked to `M` bits. -/
def trinomialHornerRef2 (t M : ℕ) (c : Fin 2 → Fin (2 ^ (2 * 3 ^ t))) (u : ℕ) : ℕ :=
  let a1 := (c ⟨1, by decide⟩).val
  let a0 := reduceTrinomialCode t (clmulFuel 6 a1 u) ^^^ (c ⟨0, by decide⟩).val
  a0 &&& (2 ^ M - 1)

/-- Run `KWise.initTableCode 2` with `(base, n_max, U, M)` in registers `0..3`, populate `c`, and
evaluate `KWise.evalCode 2` via `Code.eval` on `us`, verifying that boundary sentinels at
`base - 1` and `base + KWise.space n_max 2` are preserved. -/
def runKWiseEval2 {n : ℕ} (w fuel n_max U M base : ℕ) (c : Fin 2 → Fin n) (us : List ℕ) :
    Option (List ℕ × ℕ × ℕ) := do
  let sp := KWise.space n_max 2
  let d0 : Data 18 :=
    ((((((Data.init [] : Data 18).set 0 base).set 1 n_max).set 2 U).set 3 M).write
      (base - 1) 77).write (base + sp) 88
  let (d1, _) ← (KWise.initTableCode 2).eval w fuel d0
  let d1' := (d1.write (base + 8) (c ⟨0, by decide⟩).val).write (base + 9) (c ⟨1, by decide⟩).val
  let d2 ← compactData (base + sp + 2) d1'
  let sLo ← forceNat (d2.mem (base - 1))
  let sHi ← forceNat (d2.mem (base + sp))
  let outs ← us.mapM (fun u => do
    let dIn := (d2.set 0 base).set KWise.regKey u
    let (dOut, _) ← (KWise.evalCode 2).eval w fuel dIn
    if dOut.mem (base - 1) = sLo ∧ dOut.mem (base + sp) = sHi then
      forceNat (dOut.regs KWise.regOut)
    else
      none)
  pure (outs, sLo, sHi)

/-- Concrete `Code.eval` test at `k = 2, b = 1, L = 2` (`n_max = 8`, `U = 4`, `M = 2`, `base = 10`):
`KWise.initTableCode 2` builds the `4`-entry carryless multiplication table and metadata, and
`KWise.evalCode 2` (performing `2 × 2` multi-limb chunk multiplication) matches
`trinomialHornerRef2 0 2 sampleCoeffs2 u` on `u ∈ [0, 3]` while preserving boundary sentinels. -/
theorem kwise_eval2_b1_concrete :
    runKWiseEval2 16 16 8 4 2 10 sampleCoeffs2 [0, 3] =
      some ([0, 3].map (trinomialHornerRef2 0 2 sampleCoeffs2), 77, 88) := by
  decide +kernel

/-- Concrete `Code.eval` test at `k = 2, b = 2, L = 1` (`n_max = 64`, `U = 4`, `M = 2`, `base = 4`):
`KWise.initTableCode 2` builds the `16`-entry carryless multiplication table, and `KWise.evalCode 2`
(single-limb regime) matches `trinomialHornerRef2 0 2 sampleCoeffs2 u` on `u ∈ [0, 3]` while
preserving boundary sentinels at addresses `3` (`77`) and `30` (`88`). -/
theorem kwise_eval2_b2_concrete :
    runKWiseEval2 16 32 64 4 2 4 sampleCoeffs2 [0, 3] =
      some ([0, 3].map (trinomialHornerRef2 0 2 sampleCoeffs2), 77, 88) := by
  decide +kernel

/-- Sample `2`-tuple of coefficients in `Fin 64` (`t = 1`, `q = 6`, `2 ^ q = 64`) for testing
`k = 2` with `3 × 3` multi-limb multiplication over `TrinomialField 1` (`X ^ 6 + X ^ 3 + 1`). -/
def sampleCoeffs2T1 : Fin 2 → Fin 64
  | ⟨0, _⟩ => ⟨13, by decide⟩
  | ⟨_, _⟩ => ⟨42, by decide⟩

/-- Concrete `Code.eval` test at `k = 2, t = 1, q = 6, b = 2, L = 3` (`n_max = 64`, `U = 16`,
`M = 3`, `base = 4`, `3 × 3` multi-limb multiplication over `X ^ 6 + X ^ 3 + 1`):
`KWise.evalCode 2` matches `trinomialHornerRef2 1 3 sampleCoeffs2T1` on `u ∈ [5, 11]` while
preserving boundary sentinels at addresses `3` (`77`) and `30` (`88`). -/
theorem kwise_eval2_t1_b2_L3_concrete :
    runKWiseEval2 16 32 64 16 3 4 sampleCoeffs2T1 [5, 11] =
      some ([5, 11].map (trinomialHornerRef2 1 3 sampleCoeffs2T1), 77, 88) := by
  decide +kernel

/-- Non-vacuity witness for `KWise.initTableCode_execWithin`, `KWise.initCode_execRandWithin`, and
`KWise.isKWiseIndependentHash_eval` at `k = 5, U = 1000, M = 10, n_max = 64, w = 64`. -/
theorem kwise_five_wise_wordram_nonvacuous :
    ∃ x y : Data 18,
      ExecWithin 64 (KWise.initTableCode 5) x y (KWise.initTableSteps 64 1000 10) ∧
      KWise.TableRep 0 (KWise.chunkBits 64) 1000 10 5 y.mem ∧
      (∀ (T : Finset (Fin 1000)), Finset.card T ≤ 5 →
        ((KWise.resampleComp 0 1000 10 5 y).eval).map
            (fun z => T.restrict (KWise.evalHashOut 64 0 5 1000 10 z.1)) =
          PMF.uniformOfFintype (T → Fin (2 ^ 10))) := by
  let x : Data 18 := ((((Data.init [] : Data 18).set 0 0).set 1 64).set 2 1000).set 3 10
  have hw : 2 * trinomialDeg 1000 10 ≤ 64 := by
    have hclog : Nat.clog 2 (max 1000 2) ≤ 10 := (Nat.clog_le_iff_le_pow one_lt_two).mpr (by decide)
    have hdeg := trinomialDeg_le_three_mul 1000 10
    omega
  have hfit_sp : Fits 64 (0 + KWise.space 64 5) := by
    rw [fits_iff]; dsimp [KWise.space, KWise.spaceFromB, KWise.chunkBits]; decide
  obtain ⟨y, hy_exec, hy_tab, hy0, -⟩ :=
    KWise.initTableCode_execWithin (x := x) (by decide) (by decide) (by decide) (by decide)
      hfit_sp (by rw [fits_iff]; decide) (by rw [fits_iff]; decide)
      (KWise.fits_two_pow_trinomialDeg hw)
  exact ⟨x, y, hy_exec, hy_tab, fun T hT =>
    KWise.isKWiseIndependentHash_eval hy_tab hy0 hw hfit_sp hT⟩

/-! ## 2. `RandomTable`: concrete `Code.eval` execution and theorem instantiations -/

/-- Populate `Z = [6, 3, 7, 1, 5, 0, 4, 2]` at `base = 4` (`M = 3`) and run
`RandomTable.lookupCode` and `RandomTable.xorLookupCode` via `Code.eval`. -/
def runRandomTableLookups : Option (List ℕ × List ℕ) := do
  let base := 4
  let d0 : Data 6 :=
    (((((((((Data.init [] : Data 6).write 4 6).write 5 3).write 6 7).write 7 1).write
      8 5).write 9 0).write 10 4).write 11 2)
  let lookups ← ([0, 2, 4, 7] : List ℕ).mapM (fun idx => do
    let dIn := (d0.set RandomTable.regBase base).set RandomTable.regIdx idx
    let (dOut, _) ← RandomTable.lookupCode.eval 16 8 dIn
    forceNat (dOut.regs RandomTable.regOut))
  let xorLookups ← ([(5, 0), (5, 2), (3, 4), (7, 7)] : List (ℕ × ℕ)).mapM (fun (f, g) => do
    let dIn := ((d0.set RandomTable.regBase base).set RandomTable.regIdx g).set
      RandomTable.regOut f
    let (dOut, _) ← RandomTable.xorLookupCode.eval 16 8 dIn
    forceNat (dOut.regs RandomTable.regOut))
  pure (lookups, xorLookups)

/-- Concrete `Code.eval` verification of `RandomTable.lookupCode` (`Z[idx]`) and
`RandomTable.xorLookupCode` (`f ^^^ Z[g]`). -/
theorem randomTable_lookup_and_xorLookup_concrete :
    runRandomTableLookups =
      some ([6, 7, 5, 2], [5 ^^^ 6, 5 ^^^ 7, 3 ^^^ 5, 7 ^^^ 2]) := by
  decide

/-- Non-vacuity witness for `RandomTable.resampleCode_execRandWithin` at `M = 4, w = 16`. -/
theorem randomTable_wordram_nonvacuous :
    ∃ x : Data 6, ExecRandWithin 16 RandomTable.resampleCode x
      (fun y =>
        RandomTable.Rep 10 4 (RandomTable.extractTable 10 4 y.mem) y.mem ∧
        y.regs RandomTable.regBase = 10 ∧
        (∀ a, (a < 10 ∨ 10 + 16 ≤ a) → y.mem a = x.mem a))
      87 16 :=
  ⟨((Data.init [] : Data 6).set RandomTable.regBase 10).set RandomTable.regM 4,
    RandomTable.resampleCode_execRandWithin (by decide) (by decide)
      (by rw [fits_iff]; decide) (by rw [fits_iff]; decide)⟩

/-! ## 3. `TabulatedOddStride`: concrete `Code.eval` execution and full-cycle permutation test -/

/-- Sample flat `3 * 2 ^ 1 = 6`-entry character table `T : Fin 6 → Fin 8` (`d = 3`, `b = 1`,
`M = 3`). -/
def sampleFlatCharTable : Fin 6 → Fin 8
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨0, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨_, _⟩ => ⟨2, by decide⟩

/-- Populate the 4 header words `(b = 1, 2 ^ b = 2, 2 ^ b - 1 = 1, 2 ^ M - 1 = 7)` and the 6
entries of `sampleFlatCharTable` starting at `base = 2` (addresses `2..11`) and run
`TabulatedOddStride.evalCode 3` via `Code.eval` on keys `u ∈ [0, 3, 5, 7]`. -/
def runTabulatedOddStrideEval : Option (List ℕ) := do
  let base := 2
  let d0 : Data 9 :=
    (((((((((((Data.init [] : Data 9).write 2 1).write 3 2).write 4 1).write 5 7).write
      6 1).write 7 3).write 8 2).write 9 0).write 10 3).write 11 2)
  ([0, 3, 5, 7] : List ℕ).mapM (fun u => do
    let dIn := (d0.set TabulatedOddStride.regBase base).set TabulatedOddStride.regKey u
    let (dOut, _) ← (TabulatedOddStride.evalCode 3).eval 16 16 dIn
    forceNat (dOut.regs TabulatedOddStride.regOut))

/-- Concrete `Code.eval` verification of `TabulatedOddStride.evalCode 3`: on keys
`u ∈ [0, 3, 5, 7]`, `evalCode 3` matches
`(TabulatedOddStride.tabulatedOddStride 1 3 3 sampleFlatCharTable u).val` and always produces an odd
stride in `{1, 3, 5, 7}`. -/
theorem tabulatedOddStride_evalCode_matches_spec :
    runTabulatedOddStrideEval =
      some ([0, 3, 5, 7].map (fun u =>
        (TabulatedOddStride.tabulatedOddStride 1 3 3 sampleFlatCharTable u).val)) ∧
    ∀ u : ℕ,
      (TabulatedOddStride.tabulatedOddStride 1 3 3 sampleFlatCharTable u).val % 2 = 1 := by
  refine ⟨by decide, fun u => TabulatedOddStride.odd_oddStride (by decide) _⟩

/-- Full-cycle permutation property on `Fin 8` (`M = 3`): for every starting slot `h₁ : ℕ` and
every raw tabulation sum `tab : ℕ`, the linear probe sequence `i ↦ probeSeq 3 h₁ tab i` is a
bijection on `Fin 8` (and concretely visits all `8` slots without repetition). -/
theorem tabulatedOddStride_probeSeq_full_cycle (h₁ tab : ℕ) :
    Function.Bijective (TabulatedOddStride.probeSeq 3 h₁ tab) ∧
    ((List.finRange 8).map (fun i =>
      (TabulatedOddStride.probeSeq 3 3
        (TabulatedOddStride.simpleTab 1 3 3 sampleFlatCharTable 5).val i).val)).Nodup :=
  ⟨TabulatedOddStride.bijective_probeSeq 3 h₁ tab, by decide⟩

/-- Non-vacuity witness for `TabulatedOddStride.initCode_execRandWithin` at
`n_max = 16, d = 4, M = 5, base = 0, w = 16`. -/
theorem tabulatedOddStride_wordram_nonvacuous :
    ∃ x : Data 9, ExecRandWithin 16 (TabulatedOddStride.initCode 4) x
      (fun y =>
        TabulatedOddStride.Rep 0 (TabulatedOddStride.charBits 16) 4 5
          (TabulatedOddStride.extractTable 0 (TabulatedOddStride.charBits 16) 4 5 y.mem) y.mem ∧
        y.regs TabulatedOddStride.regBase = 0 ∧
        (∀ a, (a < 0 ∨ 0 + TabulatedOddStride.space 16 4 ≤ a) → y.mem a = x.mem a))
      (4 * Nat.log 2 (max 16 2) + 5 * (4 * 2 ^ TabulatedOddStride.charBits 16) + 30)
      (4 * 2 ^ TabulatedOddStride.charBits 16) :=
  ⟨(((Data.init [] : Data 9).set TabulatedOddStride.regBase 0).set
      TabulatedOddStride.regKey 16).set TabulatedOddStride.regOut 5,
    TabulatedOddStride.initCode_execRandWithin (by decide) (by decide) (by decide)
      (by rw [fits_iff]; decide)
      (by rw [fits_iff]
          dsimp [TabulatedOddStride.space, TabulatedOddStride.spaceFromB,
            TabulatedOddStride.charBits]
          decide)
      (by rw [fits_iff]; decide) (by rw [fits_iff]; decide)⟩

end CslibFrontierTests.WordRAMKWiseHash
