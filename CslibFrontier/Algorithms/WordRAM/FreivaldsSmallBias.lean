/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Algorithms.WordRAM.FreivaldsSmallBias.ModulusSearch
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.NatLog
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.Freivalds.SmallBias
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.Freivalds
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Probability.SmallBias.Powering

/-!
# Derandomized Freivalds' Verifier on the Randomized Word RAM

`Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyProgram` implements the small-bias
derandomization of Freivalds' matrix-product verifier over `𝔽₂` (`ZMod 2`) using `O(log n)` random
bits, false-acceptance probability at most `2 / 3`, and worst-case `O(n²)` running time
([ODonnell2014, §6.6, Exercise 6.25(b), p. 166]; [AlonGoldreichHastadPeralta1992, §5, Construction 3
and Proposition 3, p. 10]; [NaorNaor1993, §7.1]).

On input `encode A B C`, storing the dimension `n` followed by the row-major `0`/`1` entries of
`A, B, C : Matrix (Fin n) (Fin n) (ZMod 2)` (with no caller-supplied advice or field modulus):

1. `setupCode` reads `n`, computes `ℓ = degree n = Nat.log 2 (3 * n) + 1` via
   `Cslib.WordRAM.NatLog.shiftLoop_exec` and `2 ^ ℓ = 1 <<< ℓ`, and lays out disjoint scratch
   buffers for `x, y, z, w` and the `2 * ℓ` seed bits;
2. `findModulusCode` (in `ModulusSearch.lean`) finds the least-code monic irreducible binary
   polynomial `leastIrreducible ℓ` in `[2 ^ ℓ, 2 ^ (ℓ + 1))` by binary-polynomial trial division
   over divisors of degree `1 ≤ d ≤ ℓ / 2`; because `2 ^ ℓ ≤ 6 * n + 2` and
   `2 ^ (ℓ / 2) * ℓ ≤ 2 ^ ℓ`, this exhaustive search completes in `O((2 ^ ℓ)²) = O(n²)`
   instructions with no advice table;
3. `sampleSeedCode` samples `2 * ℓ = O(log n)` independent uniform bits via `rand one`
   (`Cslib.WordRAM.sampleBits`);
4. `genPoweringVecCode` unpacks the seed into `r, s ∈ BinaryField ℓ` and computes the AGHP powering
   probe vector `x_i = ⟨bits (r ^ i), bits s⟩` (`i < n`) iteratively in `O(n * ℓ) = O(n log n)`
   instructions using shift-and-XOR binary-field multiplication modulo `leastIrreducible ℓ`;
5. `checkVecCode` reuses `Cslib.Algorithms.WordRAM.Freivalds.mulVecCode` three times to evaluate
   `y = B *ᵥ x`, `z = A *ᵥ y`, and `w = C *ᵥ x` over `ZMod 2`, and checks `z = w` in `O(n²)`
   instructions.

Whenever `Fits w (wordBound n)` holds (`wordBound n = O(n²)`, so `O(log n)` word bits suffice),
`verifyProgram_spec` proves:

* **Worst-case `O(n²)` instruction bound:** every execution path halts cleanly within
  `verifyTime n` instructions, with explicit quadratic upper bound `verifyTime_le`;
* **`O(log n)` randomness budget:** every path executes at most `randomBits n = 2 * degree n`
  `rand` instructions (`rand one`, consuming at most `2 * (Nat.log 2 (3 * n) + 1)` entropy bits
  under `RandBitsBounded`);
* **Exact distributional bridge:** `RandCfg.accepts` has exact law
  `(PMF.uniformOfFintype (BitString (2 * degree n))).map (fun σ => check A B C (bit ∘
  poweringBits (BinaryField.equivBits (degree_ne_zero n)) n σ))`, yielding perfect completeness
  (`1` when `A * B = C`) and false-acceptance probability at most `2 / 3` when `A * B ≠ C`.

## Main definitions

* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.degree`,
  `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.randomBits`: field degree `⌊log₂(3 n)⌋ + 1` and
  random-bit count `2 * degree n`.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.encode`: input word layout for `n × n` matrices over
  `ZMod 2`.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.wordBound`: `O(n²)` word-value bound.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyCode`,
  `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyProgram`: structured and compiled randomized
  word-RAM verifier.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyTime`: explicit worst-case instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyTime_le`: explicit quadratic bound `O(n²)` on
  `verifyTime n`.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyProgram_law`: worst-case halting, `2 * ℓ`
  `rand`-call and entropy-bit bounds, and exact distributional equality with the AGHP powering
  verifier.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyProgram_spec`: end-to-end O'Donnell Exercise
  6.25(b) specification (halting in `O(n²)` time, `O(log n)` random bits, completeness `1`, and
  false-acceptance probability at most `2 / 3`).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.6, Exercise 6.25(b), p. 166][ODonnell2014]
* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*, §5, Construction 3 & Proposition 3,
  p. 10][AlonGoldreichHastadPeralta1992]
* [J. Naor, M. Naor, *Small-bias probability spaces: efficient constructions and applications*,
  §7.1][NaorNaor1993]
-/

public section

namespace Cslib.Algorithms.WordRAM.FreivaldsSmallBias

open scoped Matrix ENNReal Polynomial
open Cslib Cslib.BitString Cslib.WordRAM Cslib.WordRAM.Block Cslib.Probability Reg
open Cslib.Algorithms.Lean.Freivalds (check check_eq_decide)
open Cslib.Algorithms.WordRAM.Freivalds (encodeMatrix length_encodeMatrix mem_encodeMatrix_lt
  MatrixAt matrixAt_of_holdsList VecAt readVec readVec_of_vecAt mulVecCode mulVecCode_spec)

/-! ### Parameters, input encoding, and word bounds -/

/-- Binary-field degree `ℓ = ⌊log₂(3 n)⌋ + 1` for verifying `n × n` `𝔽₂`-matrix products with
small-bias error at most `1 / 3`. -/
@[expose, wram_arith]
def degree (n : ℕ) : ℕ := Nat.log 2 (3 * n) + 1

/-- Number of uniform random bits drawn by the verifier: `2 * degree n = O(log n)`. -/
@[expose, wram_arith]
def randomBits (n : ℕ) : ℕ := 2 * degree n

/-- `degree n` is always positive. -/
theorem degree_ne_zero (n : ℕ) : degree n ≠ 0 := by
  wram_omega

/-- `3 * n < 2 ^ degree n` for every `n : ℕ`. -/
theorem three_mul_lt_two_pow_degree (n : ℕ) : 3 * n < 2 ^ degree n := by
  unfold degree
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 * n)

/-- `2 ^ degree n ≤ 6 * n + 2` for every `n : ℕ`. -/
theorem two_pow_degree_le (n : ℕ) : 2 ^ degree n ≤ 6 * n + 2 := by
  unfold degree
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  · rw [pow_succ']
    have hlog : 2 ^ Nat.log 2 (3 * n) ≤ 3 * n := Nat.pow_log_le_self 2 (by omega)
    omega

/-- Explicit `O(log n)` bound on the number of random bits drawn by `verifyProgram`. -/
theorem randomBits_le (n : ℕ) : randomBits n ≤ 2 * Nat.log 2 n + 6 := by
  unfold randomBits degree
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  · have h1 : Nat.log 2 (3 * n) ≤ Nat.log 2 (4 * n) := Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (4 * n) = Nat.log 2 n + 2 := by
      have h4 : 4 * n = n * 2 * 2 := by omega
      rw [h4, Nat.log_mul_base (by decide) (by omega), Nat.log_mul_base (by decide) hn]
    omega

/-- Input word list `n :: (encodeMatrix A ++ encodeMatrix B ++ encodeMatrix C)` for square
`n × n` matrices over `ZMod 2`. -/
@[expose]
def encode {n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2)) : List ℕ :=
  n :: (encodeMatrix A ++ encodeMatrix B ++ encodeMatrix C)

/-- Length of the encoded triple of `n × n` matrices: `1 + 3 * n ^ 2`. -/
@[simp]
theorem length_encode {n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (encode A B C).length = 1 + 3 * (n * n) := by
  simp only [encode, List.length_cons, List.length_append, length_encodeMatrix]
  omega

/-- Sufficient `O(n²)` upper bound on every constant, counter, memory address, and intermediate
value computed by `verifyProgram`. -/
@[expose, wram_arith]
def wordBound (n : ℕ) : ℕ :=
  3 * n * n + 16 * n + 2 * degree n + 16

/-- Fitting `wordBound n` in `w` bits guarantees `InputFits w (encode A B C)`. -/
theorem inputFits_encode {w n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (hw : Fits w (wordBound n)) :
    InputFits w (encode A B C) := by
  unfold wordBound at hw
  refine ⟨by rw [length_encode]; fits, fun v hv => ?_⟩
  simp only [encode, List.mem_cons, List.mem_append] at hv
  rcases hv with rfl | ((hA | hB) | hC)
  · fits
  · have := mem_encodeMatrix_lt A hA; fits
  · have := mem_encodeMatrix_lt B hB; fits
  · have := mem_encodeMatrix_lt C hC; fits

/-! ### Structured subroutines (Phases 1, 3, 4, 5) -/

private def setupCode : Code .standard 28 := ram[
  zero ← #0;
  one ← #1;
  qReg ← #2;
  nReg ← *one;
  s0 ← #3;
  s0 ← s0 * nReg;
  lDegReg ← zero;
  ⟪.loop (.lt one s0) ram[s0 ← s0 >>> one; lDegReg ← lDegReg + one]⟫;
  lDegReg ← lDegReg + one;
  twoPowL ← one <<< lDegReg;
  aBase ← #2;
  s0 ← nReg * nReg;
  bBase ← aBase + s0;
  cBase ← bBase + s0;
  xBase ← cBase + s0;
  yBase ← xBase + nReg;
  zBase ← yBase + nReg;
  wBase ← zBase + nReg;
  seedBase ← wBase + nReg ]

private def sampleSeedCode : Code .standard 28 := ram[
  s0 ← lDegReg + lDegReg;
  ⟪sampleBits zero one seedBase s0 s1 s2 s3⟫ ]

private def unpackBitsBody (baseReg valReg bitPosReg jReg addrReg tmpReg : Fin 28) :
    Code .standard 28 := ram[
  addrReg ← baseReg + jReg;
  tmpReg ← *addrReg;
  if tmpReg = one then [ valReg ← valReg + bitPosReg ] else [ valReg ← valReg ];
  bitPosReg ← bitPosReg + bitPosReg;
  jReg ← jReg + one ]

private def unpackBitsCode (baseReg valReg bitPosReg jReg addrReg tmpReg : Fin 28) :
    Code .standard 28 := ram[
  valReg ← zero;
  bitPosReg ← one;
  jReg ← zero;
  ⟪.loop (.lt jReg lDegReg) (unpackBitsBody baseReg valReg bitPosReg jReg addrReg tmpReg)⟫ ]

private def dotBitsBody : Code .standard 28 := ram[
  s7 ← s4 &&& one;
  s5 ← s5 ^^^ s7;
  s4 ← s4 >>> one;
  s6 ← s6 + one ]

private def dotBitsCode : Code .standard 28 := ram[
  s4 ← s2 &&& s1;
  s5 ← zero;
  s6 ← zero;
  ⟪.loop (.lt s6 lDegReg) dotBitsBody⟫;
  s7 ← xBase + s3;
  *s7 ← s5 ]

private def fieldMulBody : Code .standard 28 := ram[
  s8 ← s6 &&& one;
  if s8 = one then [ s4 ← s4 ^^^ s5 ] else [ s4 ← s4 ];
  s5 ← s5 + s5;
  if s5 < twoPowL then [ s5 ← s5 ] else [ s5 ← s5 ^^^ modReg ];
  s6 ← s6 >>> one;
  s7 ← s7 + one ]

private def fieldMulCode : Code .standard 28 := ram[
  s4 ← zero;
  s5 ← s2;
  s6 ← s0;
  s7 ← zero;
  ⟪.loop (.lt s7 lDegReg) fieldMulBody⟫;
  s2 ← s4 ]

private def genPoweringBody : Code .standard 28 := ram[
  ⟪dotBitsCode⟫;
  ⟪fieldMulCode⟫;
  s3 ← s3 + one ]

private def genPoweringVecCode : Code .standard 28 := ram[
  ⟪unpackBitsCode seedBase s0 s4 s5 s6 s7⟫;
  s8 ← seedBase + lDegReg;
  ⟪unpackBitsCode s8 s1 s4 s5 s6 s7⟫;
  s2 ← one;
  s3 ← zero;
  ⟪.loop (.lt s3 nReg) genPoweringBody⟫ ]

private def vecEqBody : Code .standard 28 := ram[
  s5 ← zBase + s3;
  s6 ← *s5;
  s5 ← wBase + s3;
  s7 ← *s5;
  if s6 = s7 then [ allOk ← allOk ] else [ allOk ← zero ];
  s3 ← s3 + one ]

private def vecEqCode : Code .standard 28 := ram[
  allOk ← one;
  s3 ← zero;
  ⟪.loop (.lt s3 nReg) vecEqBody⟫ ]

private def checkVecCode : Code .standard 28 := ram[
  s0 ← bBase; s1 ← xBase; s2 ← yBase; s3 ← nReg; s4 ← nReg;
  ⟪mulVecCode⟫;
  s0 ← aBase; s1 ← yBase; s2 ← zBase; s3 ← nReg; s4 ← nReg;
  ⟪mulVecCode⟫;
  s0 ← cBase; s1 ← xBase; s2 ← wBase; s3 ← nReg; s4 ← nReg;
  ⟪mulVecCode⟫;
  ⟪vecEqCode⟫ ]

/-- Complete structured small-bias Freivalds verifier over `ZMod 2`. -/
def verifyCode : Code .standard 28 := ram[
  ⟪setupCode⟫;
  ⟪findModulusCode⟫;
  ⟪sampleSeedCode⟫;
  ⟪genPoweringVecCode⟫;
  ⟪checkVecCode⟫ ]

/-- Compiled flat randomized word-RAM program returning `allOk` (`1` accept, `0` reject). -/
def verifyProgram : Program .standard 28 := verifyCode.program allOk

/-- Worst-case instruction bound of `verifyProgram` on `n × n` matrices over `ZMod 2`. -/
@[expose]
def verifyTime (n : ℕ) : ℕ :=
  let ℓ := degree n
  (4 * ℓ + 20) +
  (2 ^ ℓ * (64 * 2 ^ ℓ + 32) + 10) +
  (12 * ℓ + 4) +
  (n * (26 * ℓ + 24) + 24 * ℓ + 18) +
  (36 * n ^ 2 + 40 * n + 34) + 4

/-- Explicit quadratic bound `O(n²)` on `verifyTime n` for every `n : ℕ`. -/
theorem verifyTime_le (n : ℕ) : verifyTime n ≤ 2496 * n ^ 2 + 2084 * n + 490 := by
  unfold verifyTime
  dsimp only
  have h2 : 2 ^ degree n ≤ 6 * n + 2 := two_pow_degree_le n
  have hℓ : degree n ≤ 6 * n + 2 := (Nat.lt_two_pow_self (n := degree n)).le.trans h2
  have h2sq : 2 ^ degree n * 2 ^ degree n ≤ (6 * n + 2) * (6 * n + 2) := Nat.mul_le_mul h2 h2
  have hnℓ : n * degree n ≤ n * (6 * n + 2) := Nat.mul_le_mul_left n hℓ
  nlinarith

/-! ### Persistent frame structures -/

private structure SetupFrame {n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Data 28) : Prop where
  zero_eq : x.regs zero = 0
  one_eq : x.regs one = 1
  qReg_eq : x.regs qReg = 2
  nReg_eq : x.regs nReg = n
  lDegReg_eq : x.regs lDegReg = degree n
  twoPowL_eq : x.regs twoPowL = 2 ^ degree n
  aBase_eq : x.regs aBase = 2
  bBase_eq : x.regs bBase = 2 + n * n
  cBase_eq : x.regs cBase = 2 + 2 * (n * n)
  xBase_eq : x.regs xBase = 2 + 3 * (n * n)
  yBase_eq : x.regs yBase = 2 + 3 * (n * n) + n
  zBase_eq : x.regs zBase = 2 + 3 * (n * n) + 2 * n
  wBase_eq : x.regs wBase = 2 + 3 * (n * n) + 3 * n
  seedBase_eq : x.regs seedBase = 2 + 3 * (n * n) + 4 * n
  hA : HoldsList 2 (encodeMatrix A) x.mem
  hB : HoldsList (2 + n * n) (encodeMatrix B) x.mem
  hC : HoldsList (2 + 2 * (n * n)) (encodeMatrix C) x.mem

private structure ModFrame {n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Data 28) : Prop extends SetupFrame A B C x where
  mod_lo : 2 ^ degree n ≤ x.regs modReg
  mod_hi : x.regs modReg < 2 ^ (degree n + 1)
  mod_eq : polyOfCode (x.regs modReg) = leastIrreducible (degree n)

private theorem SetupFrame.of_preserved {n : ℕ} {A B C : Matrix (Fin n) (Fin n) (ZMod 2)}
    {x y : Data 28} (hx : SetupFrame A B C x)
    (hregs : ∀ i : Fin 28, i.val < 16 → i ≠ modReg → y.regs i = x.regs i)
    (hmem : ∀ a < 2 + 3 * (n * n), y.mem a = x.mem a) : SetupFrame A B C y := by
  have hlenA := length_encodeMatrix A
  have hlenB := length_encodeMatrix B
  have hlenC := length_encodeMatrix C
  exact ⟨(hregs zero (by decide) (by decide)).trans hx.zero_eq,
    (hregs one (by decide) (by decide)).trans hx.one_eq,
    (hregs qReg (by decide) (by decide)).trans hx.qReg_eq,
    (hregs nReg (by decide) (by decide)).trans hx.nReg_eq,
    (hregs lDegReg (by decide) (by decide)).trans hx.lDegReg_eq,
    (hregs twoPowL (by decide) (by decide)).trans hx.twoPowL_eq,
    (hregs aBase (by decide) (by decide)).trans hx.aBase_eq,
    (hregs bBase (by decide) (by decide)).trans hx.bBase_eq,
    (hregs cBase (by decide) (by decide)).trans hx.cBase_eq,
    (hregs xBase (by decide) (by decide)).trans hx.xBase_eq,
    (hregs yBase (by decide) (by decide)).trans hx.yBase_eq,
    (hregs zBase (by decide) (by decide)).trans hx.zBase_eq,
    (hregs wBase (by decide) (by decide)).trans hx.wBase_eq,
    (hregs seedBase (by decide) (by decide)).trans hx.seedBase_eq,
    fun idx => (hmem (2 + idx.val) (by have := idx.isLt; dsimp only at this; omega)).trans
      (hx.hA idx),
    fun idx => (hmem (2 + n * n + idx.val) (by have := idx.isLt; dsimp only at this; omega)).trans
      (hx.hB idx),
    fun idx => (hmem (2 + 2 * (n * n) + idx.val)
      (by have := idx.isLt; dsimp only at this; omega)).trans (hx.hC idx)⟩

private theorem ModFrame.of_preserved {n : ℕ} {A B C : Matrix (Fin n) (Fin n) (ZMod 2)}
    {x y : Data 28} (hx : ModFrame A B C x)
    (hregs : ∀ i : Fin 28, i.val < 16 → y.regs i = x.regs i)
    (hmem : ∀ a < 2 + 3 * (n * n), y.mem a = x.mem a) : ModFrame A B C y :=
  ⟨hx.toSetupFrame.of_preserved (fun i hi _ => hregs i hi) hmem,
    (hregs modReg (by decide)) ▸ hx.mod_lo,
    (hregs modReg (by decide)) ▸ hx.mod_hi,
    (hregs modReg (by decide)) ▸ hx.mod_eq⟩

/-! ### Phase 1 and Phase 2 frame specifications -/

private theorem setupCode_spec {w n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (hw : Fits w (wordBound n)) :
    ∃ y, ExecWithin w setupCode (Data.init (encode A B C)) y (4 * degree n + 20) ∧
      SetupFrame A B C y := by
  let mem0 := (Data.init (encode A B C) : Data 28).mem
  have hm1 : (Data.init (encode A B C) : Data 28).mem 1 = n := rfl
  have hin : HoldsList 1 (n :: (encodeMatrix A ++ encodeMatrix B ++ encodeMatrix C)) mem0 :=
    Block.holdsList_init (encode A B C)
  simp only [holdsList_cons_iff, holdsList_append_iff, List.length_append,
    length_encodeMatrix] at hin
  obtain ⟨-, ⟨hA, hB⟩, hC⟩ := hin
  have h2pow : 2 ^ degree n ≤ 6 * n + 2 := two_pow_degree_le n
  have hℓle : degree n ≤ 6 * n + 2 := (Nat.lt_two_pow_self (n := degree n)).le.trans h2pow
  unfold wordBound at hw
  unfold setupCode
  wram_exec * [hm1]
  wram_call (NatLog.shiftLoop_exec (r := 28) (w := w) (n := 3 * n)
      (one := one) (rem := s0) (idx := lDegReg) (by decide) (by decide) (by decide)
      (by wram_simp) (by wram_simp) (by wram_simp) (by fits))
    with y₁ ⟨hy₁_mem, hy₁_idx, hy₁_regs⟩
  have hshift : 1 <<< (Nat.log 2 (3 * n) + 1) = 2 ^ degree n := by
    simp [degree, Nat.shiftLeft_eq]
  wram_exec * [hy₁_idx, hshift, hy₁_regs zero (by decide) (by decide),
    hy₁_regs one (by decide) (by decide), hy₁_regs qReg (by decide) (by decide),
    hy₁_regs nReg (by decide) (by decide)]
  have hy₁_0 : y₁.regs zero = 0 := by rw [hy₁_regs zero (by decide) (by decide)]; wram_simp
  have hy₁_1 : y₁.regs one = 1 := by rw [hy₁_regs one (by decide) (by decide)]; wram_simp
  have hy₁_q : y₁.regs qReg = 2 := by rw [hy₁_regs qReg (by decide) (by decide)]; wram_simp
  have hy₁_n : y₁.regs nReg = n := by rw [hy₁_regs nReg (by decide) (by decide)]; wram_simp
  refine ⟨by unfold degree; omega, ?_⟩
  refine ⟨by wram_simp [hy₁_0], by wram_simp [hy₁_1], by wram_simp [hy₁_q],
    by wram_simp [hy₁_n], by wram_simp [degree], by wram_simp, by wram_simp, by wram_simp,
    by wram_simp; ring, by wram_simp; ring, by wram_simp; ring,
    by wram_simp; ring, by wram_simp; ring, by wram_simp; ring, ?_, ?_, ?_⟩
  · simpa [hy₁_mem, mem0] using hA
  · simpa [hy₁_mem, mem0] using hB
  · rw [show 1 + 1 + (n * n + n * n) = 2 + 2 * (n * n) by omega] at hC
    simpa [hy₁_mem, mem0] using hC

private theorem findModulusCode_spec_frame {w n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Data 28) (hx : SetupFrame A B C x) (hw : Fits w (wordBound n)) :
    ∃ y, ExecWithin w findModulusCode x y (2 ^ degree n * (64 * 2 ^ degree n + 32) + 10) ∧
      ModFrame A B C y := by
  have h2pow_le : 2 ^ degree n ≤ 6 * n + 2 := two_pow_degree_le n
  have h2pow1_fit : Fits w (2 ^ (degree n + 1)) := by
    unfold wordBound at hw; rw [pow_succ']; fits
  obtain ⟨y, hy_exec, hym, hlo, hhi, heq, hpres⟩ :=
    findModulusCode_spec (degree_ne_zero n) h2pow1_fit x
      hx.zero_eq hx.one_eq hx.lDegReg_eq hx.twoPowL_eq
  exact ⟨y, hy_exec, ⟨hx.of_preserved hpres fun a _ => congrFun hym a, hlo, hhi, heq⟩⟩

/-! ### Phase 3 proof: `sampleSeedCode_law` -/

private theorem sampleSeedCode_law {w n : ℕ} {A B C : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hw : Fits w (wordBound n)) {x : Data 28} (hx : ModFrame A B C x) :
    ExecRandLaw w sampleSeedCode x
      (fun y => ModFrame A B C y ∧
        (∀ i < 2 * degree n, y.mem (2 + 3 * (n * n) + 4 * n + i) ≤ 1))
      (12 * degree n + 4) (2 * degree n)
      (fun y => bitsAt y.mem (2 + 3 * (n * n) + 4 * n) (2 * degree n))
      (PMF.uniformOfFintype (BitString (2 * degree n))) := by
  unfold wordBound at hw
  have hstep1 : ExecWithin (B := .standard) w (ram[s0 ← lDegReg + lDegReg]) x
      (x.set s0 (2 * degree n)) 1 :=
    WP.execWithin (B := .standard) (c := ram[s0 ← lDegReg + lDegReg]) (by
      wram_exec * [hx.lDegReg_eq]
      congr 1
      omega)
  have hsb := sampleBits_law (r := 28) (w := w)
    (base := 2 + 3 * (n * n) + 4 * n) (n := 2 * degree n)
    (zero := zero) (one := one) (baseReg := seedBase) (nReg := s0)
    (cnt := s1) (val := s2) (addr := s3) (by decide) (by fits) (by fits)
    (x := x.set s0 (2 * degree n))
    (by simp only [Data.set_regs, Function.update_of_ne (by decide : zero ≠ s0), hx.zero_eq])
    (by simp only [Data.set_regs, Function.update_of_ne (by decide : one ≠ s0), hx.one_eq])
    (by
      simp only [Data.set_regs, Function.update_of_ne (by decide : seedBase ≠ s0),
        hx.seedBase_eq])
    (by simp only [Data.set_regs, Function.update_self])
  have hseq := ExecRandLaw.seq_det hstep1 hsb
  change ExecRandLaw w sampleSeedCode x _ _ _ _ _ at hseq
  refine hseq.mono (fun y ⟨hyb, hym, hyr⟩ => ⟨?_, hyb⟩) (by omega) le_rfl
  refine hx.of_preserved (fun i hi => ?_) (fun a ha => hym a (by omega))
  have hne1 : i ≠ s1 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
  have hne2 : i ≠ s2 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
  have hne3 : i ≠ s3 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
  have hne0 : i ≠ s0 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
  rw [hyr i hne1 hne2 hne3, Data.set_regs, Function.update_of_ne hne0]

/-! ### Phase 4 proof: `genPoweringVecCode_spec` -/

private theorem unpackBitsBody_step {w ℓ base j : ℕ}
    {baseReg valReg bitPosReg jReg addrReg tmpReg : Fin 28}
    (hnd : [one, baseReg, valReg, bitPosReg, jReg, addrReg, tmpReg].Nodup)
    (hj : j < ℓ) (hw_base : Fits w (base + ℓ)) (hw_pow : Fits w (2 ^ ℓ))
    (y : Data 28) (hy1 : y.regs one = 1) (hyb : y.regs baseReg = base)
    (hj_eq : y.regs jReg = j) (hbp : y.regs bitPosReg = 2 ^ j)
    (hval_lt : y.regs valReg < 2 ^ j) (hcell_le : y.mem (base + j) ≤ 1)
    (htb : ∀ t < j, (y.regs valReg).testBit t = decide (y.mem (base + t) = 1)) :
    ∃ z, ExecWithin w (unpackBitsBody baseReg valReg bitPosReg jReg addrReg tmpReg) y z 8 ∧
      z.mem = y.mem ∧ z.regs jReg = j + 1 ∧ z.regs bitPosReg = 2 ^ (j + 1) ∧
      z.regs valReg < 2 ^ (j + 1) ∧
      (∀ t < j + 1, (z.regs valReg).testBit t = decide (y.mem (base + t) = 1)) ∧
      ∀ i : Fin 28, i ≠ valReg → i ≠ bitPosReg → i ≠ jReg → i ≠ addrReg → i ≠ tmpReg →
        z.regs i = y.regs i := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨h1b, h1v, h1bp, h1j, h1a, h1t⟩, ⟨hbv, hbbp, hbj, hba, hbt⟩,
    ⟨hvbp, hvj, hva, hvt⟩, ⟨hbpj, hbpa, hbpt⟩, ⟨hja, hjt⟩, hat, -⟩ := hnd
  have hpow_le : 2 ^ (j + 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hj
  have hfit_addr : Fits w (base + j) := hw_base.of_le (by omega)
  have hfit_j1 : Fits w (j + 1) := hw_base.of_le (by omega)
  by_cases h1 : y.mem (base + j) = 1
  · have hadd_lt : y.regs valReg + 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ']; omega
    wram_exec * [unpackBitsBody, hj_eq, hyb, hy1, hbp, h1, hfit_addr, hfit_j1,
      hw_pow.of_le hpow_le, hw_pow.of_le (le_trans hadd_lt.le hpow_le),
      hba, hja, hva, hbpa, h1a, hbt, hjt, hvt, hbpt, h1t, hat, hvbp, hvj, hbpj, h1v, h1bp, h1j]
    refine ⟨rfl, by wram_simp [hj_eq, h1j, hbpj, hvj, hja, hjt],
      by wram_simp [hbp, pow_succ']; omega, by wram_simp [hadd_lt], fun t ht => ?_,
      fun i hiv hib hij hia hit => by wram_simp [hiv, hib, hij, hia, hit]⟩
    wram_simp [add_two_pow_testBit hval_lt]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt'
    · simp [h1]
    · simp [htb t hlt', Nat.ne_of_lt hlt']
  · wram_exec * [unpackBitsBody, hj_eq, hyb, hy1, hbp, h1, hfit_addr, hfit_j1,
      hw_pow.of_le hpow_le,
      hba, hja, hva, hbpa, h1a, hbt, hjt, hvt, hbpt, h1t, hat, hvbp, hvj, hbpj, h1v, h1bp, h1j]
    refine ⟨rfl, by wram_simp [hj_eq, h1j, hbpj, hvj, hja, hjt],
      by wram_simp [hbp, pow_succ']; omega,
      by wram_simp; exact lt_of_lt_of_le hval_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)),
      fun t ht => ?_, fun i hiv hib hij hia hit => by wram_simp [hiv, hib, hij, hia, hit]⟩
    wram_simp
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt'
    · simp [Nat.testBit_lt_two_pow hval_lt, h1]
    · exact htb t hlt'

private theorem unpackBitsCode_spec {w ℓ base : ℕ}
    {baseReg valReg bitPosReg jReg addrReg tmpReg : Fin 28}
    (hnd : [zero, one, lDegReg, baseReg, valReg, bitPosReg, jReg, addrReg, tmpReg].Nodup)
    (hw_base : Fits w (base + ℓ)) (hw_pow : Fits w (2 ^ ℓ))
    (x : Data 28) (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hl : x.regs lDegReg = ℓ) (hb : x.regs baseReg = base)
    (hbits : ∀ j < ℓ, x.mem (base + j) ≤ 1) :
    ∃ y, ExecWithin w (unpackBitsCode baseReg valReg bitPosReg jReg addrReg tmpReg) x y
        (10 * ℓ + 6) ∧
      y.mem = x.mem ∧
      y.regs valReg = (BitString.equivFin ℓ (bitsAt x.mem base ℓ)).val ∧
      ∀ i : Fin 28, i ≠ valReg → i ≠ bitPosReg → i ≠ jReg → i ≠ addrReg → i ≠ tmpReg →
        y.regs i = x.regs i := by
  have hnd1 : [one, baseReg, valReg, bitPosReg, jReg, addrReg, tmpReg].Nodup := by
    have h1 := (List.nodup_cons.1 hnd).2
    have h2 := (List.nodup_cons.1 h1).2
    refine List.nodup_cons.2 ⟨fun hm => (List.nodup_cons.1 h1).1 (List.mem_cons_of_mem _ hm),
      (List.nodup_cons.1 h2).2⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨_, _, _, hzv, hzbp, _, _, _⟩, ⟨_, _, h1v, h1bp, h1j, h1a, h1t⟩,
    ⟨_, hlv, hlbp, hlj, hla, hlt⟩, ⟨hbv, hbbp, hbj, hba, hbt⟩,
    ⟨hvbp, hvj, _, _⟩, ⟨hbpj, _, _⟩, _⟩ := hnd
  let P (j : ℕ) (y : Data 28) : Prop :=
    y.mem = x.mem ∧ y.regs bitPosReg = 2 ^ j ∧ y.regs valReg < 2 ^ j ∧
    (∀ t < j, (y.regs valReg).testBit t = decide (x.mem (base + t) = 1)) ∧
    ∀ i : Fin 28, i ≠ valReg → i ≠ bitPosReg → i ≠ jReg → i ≠ addrReg → i ≠ tmpReg →
      y.regs i = x.regs i
  let d1 : Data 28 := x.set valReg 0
  let d2 : Data 28 := d1.set bitPosReg 1
  let initD : Data 28 := d2.set jReg 0
  have hinit1 : ExecWithin (B := .standard) w (.op (.copy valReg zero)) x d1 1 :=
    WP.execWithin (B := .standard) (c := .op (.copy valReg zero)) (by wram_exec * [hz]; rfl)
  have hinit2 : ExecWithin (B := .standard) w (.op (.copy bitPosReg one)) d1 d2 1 :=
    WP.execWithin (B := .standard) (c := .op (.copy bitPosReg one)) (by wram_exec * [ho, h1v]; rfl)
  have hinit3 : ExecWithin (B := .standard) w (.op (.copy jReg zero)) d2 initD 1 :=
    WP.execWithin (B := .standard) (c := .op (.copy jReg zero))
      (by wram_exec * [hz, hzv, hzbp]; rfl)
  have hinit_j : initD.regs jReg = 0 := by simp [initD, Data.set_regs]
  have hP0 : P (initD.regs jReg) initD := by
    rw [hinit_j]
    exact ⟨rfl, by simp [initD, d2, Data.set_regs, hbpj],
      by simp [initD, d2, d1, Data.set_regs, hvj, hvbp], fun _ ht => by omega,
      fun i hiv hib hij _ _ => by simp [initD, d2, d1, Data.set_regs, hiv, hib, hij]⟩
  obtain ⟨y, hy_exec, ⟨hym, _, hval_lt, htb, hpres⟩, _⟩ := ExecWithin.loop_count (B := .standard)
    (w := w) P (N := ℓ) (T := 8) (index := jReg) (limit := lDegReg)
    (body := unpackBitsBody baseReg valReg bitPosReg jReg addrReg tmpReg)
    (fun y ⟨_, _, _, _, hp⟩ => (hp lDegReg hlv hlbp hlj hla hlt).trans hl)
    (fun y ⟨hym, hbp, hvl, htb, hp⟩ hlt' => by
      obtain ⟨z, hze, hzm, hzj, hzbp', hzvl, hztb, hzp⟩ :=
        unpackBitsBody_step hnd1 hlt' hw_base hw_pow y
          ((hp one h1v h1bp h1j h1a h1t).trans ho) ((hp baseReg hbv hbbp hbj hba hbt).trans hb)
          rfl hbp hvl (hym ▸ hbits _ hlt') (hym ▸ htb)
      exact ⟨z, hze, ⟨hzm.trans hym, hzbp', hzvl, hym ▸ hztb,
        fun i hiv hib hij hia hit => (hzp i hiv hib hij hia hit).trans
          (hp i hiv hib hij hia hit)⟩, hzj⟩)
    (by rw [hinit_j]; exact Nat.zero_le ℓ) hP0
  rw [hinit_j, Nat.sub_zero] at hy_exec
  have hbits_eq : (BitString.equivFin ℓ).symm ⟨y.regs valReg, hval_lt⟩ = bitsAt x.mem base ℓ := by
    ext t; rw [BitString.equivFin_symm_apply]; exact htb t.val t.isLt
  have hval_eq : y.regs valReg = (BitString.equivFin ℓ (bitsAt x.mem base ℓ)).val := by
    simpa using congrArg (fun u => (BitString.equivFin ℓ u).val) hbits_eq
  exact ⟨y, (hinit1.seq (hinit2.seq (hinit3.seq hy_exec))).mono (by omega), hym, hval_eq, hpres⟩

private theorem dotBitsCode_spec {w n ℓ uCode sCode i : ℕ}
    (hu : uCode < 2 ^ ℓ) (hs : sCode < 2 ^ ℓ) (hi : i < n)
    (hw_x : Fits w (2 + 3 * (n * n) + n)) (hw_pow : Fits w (2 ^ ℓ)) (x : Data 28)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hl : x.regs lDegReg = ℓ)
    (hxBase : x.regs xBase = 2 + 3 * (n * n))
    (hs1 : x.regs s1 = sCode) (hs2 : x.regs s2 = uCode) (hs3 : x.regs s3 = i) :
    ∃ y, ExecWithin w dotBitsCode x y (8 * ℓ + 8) ∧
      y.mem = Function.update x.mem (2 + 3 * (n * n) + i)
        (((BitString.equivFin ℓ).symm ⟨uCode, hu⟩ ⬝ᵥ
          (BitString.equivFin ℓ).symm ⟨sCode, hs⟩).toNat) ∧
      ∀ r : Fin 28, r.val < 20 → y.regs r = x.regs r := by
  let uVec : BitString ℓ := (BitString.equivFin ℓ).symm ⟨uCode, hu⟩
  let sVec : BitString ℓ := (BitString.equivFin ℓ).symm ⟨sCode, hs⟩
  let partDot (j : ℕ) : Bool :=
    (Finset.univ.filter fun t : Fin ℓ => t.val < j).sum fun t => uVec t && sVec t
  have hpart0 : (partDot 0).toNat = 0 := by simp [partDot, Bool.zero_eq_false]
  let P (j : ℕ) (y : Data 28) : Prop :=
    y.mem = x.mem ∧ y.regs s4 = (uCode &&& sCode) / 2 ^ j ∧ y.regs s5 = (partDot j).toNat
  have hand_le : uCode &&& sCode ≤ uCode := Nat.and_le_left
  unfold dotBitsCode
  wram_exec * [hz, hs1, hs2, hw_pow.of_le (le_trans hand_le hu.le)]
  wram_loop_count P limit ℓ cost 6 [hl, Nat.zero_le, hpart0]
  · intro j hj v_r m_r hj_eq ⟨hym, hs4_eq, hs5_eq⟩
    have hbit : ((uCode &&& sCode) / 2 ^ j) &&& 1 = (uVec ⟨j, hj⟩ && sVec ⟨j, hj⟩).toNat := by
      rw [Nat.and_one_is_mod]
      have htb : (uCode &&& sCode).testBit j = (uVec ⟨j, hj⟩ && sVec ⟨j, hj⟩) := by
        simp [uVec, sVec, Nat.testBit_and]
      rw [Nat.testBit_eq_decide_div_mod_eq] at htb
      rcases Nat.mod_two_eq_zero_or_one ((uCode &&& sCode) / 2 ^ j) with h0 | h1
      · simp [h0] at htb; cases hu' : uVec ⟨j, hj⟩ <;> cases hs' : sVec ⟨j, hj⟩ <;> simp_all
      · simp [h1] at htb; cases hu' : uVec ⟨j, hj⟩ <;> cases hs' : sVec ⟨j, hj⟩ <;> simp_all
    have hshr : ((uCode &&& sCode) / 2 ^ j) >>> 1 = (uCode &&& sCode) / 2 ^ (j + 1) := by
      rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.div_div_eq_div_mul, ← pow_succ]
    have hxor : (partDot j).toNat ^^^ (uVec ⟨j, hj⟩ && sVec ⟨j, hj⟩).toNat =
        (partDot (j + 1)).toNat := by
      have hfilt : (Finset.univ.filter fun t : Fin ℓ => t.val < j + 1) =
          insert ⟨j, hj⟩ (Finset.univ.filter fun t : Fin ℓ => t.val < j) := by
        ext t; simp [Fin.ext_iff]; omega
      have hnotmem : (⟨j, hj⟩ : Fin ℓ) ∉ Finset.univ.filter (fun t : Fin ℓ => t.val < j) := by simp
      have hstep : partDot (j + 1) = xor (partDot j) (uVec ⟨j, hj⟩ && sVec ⟨j, hj⟩) := by
        simp only [partDot, hfilt, Finset.sum_insert hnotmem, Bool.add_eq_xor, Bool.xor_comm]
      rw [hstep]
      cases partDot j <;> cases (uVec ⟨j, hj⟩ && sVec ⟨j, hj⟩) <;> rfl
    have hfit_xor : Fits w ((partDot j).toNat ^^^ (uVec ⟨j, hj⟩ && sVec ⟨j, hj⟩).toNat) := by
      rw [hxor]; exact hw_pow.of_le (le_trans (Bool.toNat_le _) Nat.one_le_two_pow)
    wram_exec * [dotBitsBody, ho, hj_eq, hs4_eq, hs5_eq, hbit, hshr, hfit_xor]
    refine ⟨by wram_simp [hj_eq], by wram_simp [hym], by wram_simp, by wram_simp [hxor]⟩
  · intro v_r m_r _ ⟨hym, _, hs5_eq⟩
    wram_exec * [hxBase, hs3, hs5_eq, hw_x]
    have hfull : partDot ℓ = uVec ⬝ᵥ sVec := by simp [partDot, dotProduct, Bool.mul_eq_and]
    refine ⟨by wram_simp [hym, hfull]; rfl, fun r hr => by
      fin_cases r <;> first | exact absurd hr (by decide) | wram_simp⟩

private theorem fieldMul_acc_mk {ℓ uCode rCode j s4v s5v : ℕ}
    (hcur : AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode s5v) =
      AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode uCode) *
        (AdjoinRoot.root (leastIrreducible ℓ)) ^ j)
    (hres : AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode s4v) =
      AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode uCode) *
        AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (rCode % 2 ^ j))) :
    AdjoinRoot.mk (leastIrreducible ℓ)
        (polyOfCode (if (rCode / 2 ^ j) % 2 = 1 then s4v ^^^ s5v else s4v)) =
      AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode uCode) *
        AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (rCode % 2 ^ (j + 1))) := by
  rw [polyOfCode_mod_two_pow_succ]
  split_ifs with h1
  · rw [map_add, mul_add, polyOfCode_xor, map_add, hres, hcur, map_pow, AdjoinRoot.mk_X]
  · simp only [add_zero, hres]

private theorem fieldMul_red_step {ℓ gCode uCode j s5v : ℕ}
    (hg_lo : 2 ^ ℓ ≤ gCode) (hg_hi : gCode < 2 ^ (ℓ + 1))
    (hg_eq : polyOfCode gCode = leastIrreducible ℓ)
    (hs5_lt : s5v < 2 ^ ℓ) (hge : ¬(s5v + s5v < 2 ^ ℓ))
    (hcur : AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode s5v) =
      AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode uCode) *
        (AdjoinRoot.root (leastIrreducible ℓ)) ^ j) :
    (s5v + s5v) ^^^ gCode < 2 ^ ℓ ∧
      AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode ((s5v + s5v) ^^^ gCode)) =
        AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode uCode) *
          (AdjoinRoot.root (leastIrreducible ℓ)) ^ (j + 1) := by
  have hdoub_lt : s5v + s5v < 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
  refine ⟨xor_lt_two_pow_of_ge (Nat.le_of_not_lt hge) hdoub_lt hg_lo hg_hi, ?_⟩
  rw [polyOfCode_xor, map_add, show s5v + s5v = 2 * s5v by omega, polyOfCode_two_mul, map_mul,
    AdjoinRoot.mk_X, hcur, hg_eq, AdjoinRoot.mk_self, add_zero]
  ring

private theorem fieldMulBody_step {w ℓ gCode uCode rCode j : ℕ}
    (hg_lo : 2 ^ ℓ ≤ gCode) (hg_hi : gCode < 2 ^ (ℓ + 1))
    (hg_eq : polyOfCode gCode = leastIrreducible ℓ) (hr : rCode < 2 ^ ℓ) (hj : j < ℓ)
    (hw : Fits w (2 ^ (ℓ + 1))) (y : Data 28)
    (ho : y.regs one = 1) (htwo : y.regs twoPowL = 2 ^ ℓ) (hmod : y.regs modReg = gCode)
    (hj_eq : y.regs s7 = j) (hs4_lt : y.regs s4 < 2 ^ ℓ) (hs5_lt : y.regs s5 < 2 ^ ℓ)
    (hs6_eq : y.regs s6 = rCode / 2 ^ j)
    (hcur_mk : AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (y.regs s5)) =
      AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode uCode) *
        (AdjoinRoot.root (leastIrreducible ℓ)) ^ j)
    (hres_mk : AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (y.regs s4)) =
      AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode uCode) *
        AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (rCode % 2 ^ j))) :
    ∃ z, ExecWithin w fieldMulBody y z 12 ∧
      z.mem = y.mem ∧ z.regs s7 = j + 1 ∧ z.regs s4 < 2 ^ ℓ ∧ z.regs s5 < 2 ^ ℓ ∧
      z.regs s6 = rCode / 2 ^ (j + 1) ∧
      AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (z.regs s5)) =
        AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode uCode) *
          (AdjoinRoot.root (leastIrreducible ℓ)) ^ (j + 1) ∧
      AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (z.regs s4)) =
        AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode uCode) *
          AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (rCode % 2 ^ (j + 1))) ∧
      ∀ r : Fin 28, r.val < 20 → z.regs r = y.regs r := by
  have hbit : (rCode / 2 ^ j) &&& 1 = (rCode / 2 ^ j) % 2 := Nat.and_one_is_mod _
  have hshr : (rCode / 2 ^ j) >>> 1 = rCode / 2 ^ (j + 1) := by
    rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.div_div_eq_div_mul, ← pow_succ]
  have hdoub_lt : y.regs s5 + y.regs s5 < 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
  have hdoub_mk : AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (y.regs s5 + y.regs s5)) =
      AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode uCode) *
        (AdjoinRoot.root (leastIrreducible ℓ)) ^ (j + 1) := by
    rw [show y.regs s5 + y.regs s5 = 2 * y.regs s5 by omega, polyOfCode_two_mul, map_mul,
      AdjoinRoot.mk_X, hcur_mk]
    ring
  have hxor_lt : y.regs s4 ^^^ y.regs s5 < 2 ^ ℓ := Nat.xor_lt_two_pow hs4_lt hs5_lt
  have hfit_lt : ∀ v < 2 ^ ℓ, Fits w v := fun v hv =>
    hw.of_le (le_trans hv.le (Nat.pow_le_pow_right (by decide) (Nat.le_succ ℓ)))
  have hfit_j1 : Fits w (j + 1) :=
    hw.of_le (le_trans (by omega : j + 1 ≤ ℓ + 1) Nat.lt_two_pow_self.le)
  have hfit_shr : Fits w (rCode / 2 ^ (j + 1)) :=
    hfit_lt _ (lt_of_le_of_lt (Nat.div_le_self _ _) hr)
  have hacc := fieldMul_acc_mk hcur_mk hres_mk
  by_cases h1 : (rCode / 2 ^ j) % 2 = 1 <;> by_cases hlt : y.regs s5 + y.regs s5 < 2 ^ ℓ
  · simp only [h1, ↓reduceIte] at hacc
    wram_exec * [fieldMulBody, ho, htwo, hj_eq, hs6_eq, hbit, h1, hlt, hshr, hfit_j1, hfit_shr,
      hfit_lt _ hxor_lt, hw.of_le hdoub_lt.le]
    exact ⟨rfl, by wram_simp, by wram_simp [hxor_lt], by wram_simp [hlt], by wram_simp,
      by wram_simp [hdoub_mk], by wram_simp [hacc], fun r hr => by
        fin_cases r <;> first | exact absurd hr (by decide) | wram_simp⟩
  · simp only [h1, ↓reduceIte] at hacc
    have ⟨hred_lt, hred_mk⟩ := fieldMul_red_step hg_lo hg_hi hg_eq hs5_lt hlt hcur_mk
    wram_exec * [fieldMulBody, ho, htwo, hmod, hj_eq, hs6_eq, hbit, h1, hlt, hshr, hfit_j1,
      hfit_shr, hfit_lt _ hxor_lt, hw.of_le hdoub_lt.le, hfit_lt _ hred_lt]
    exact ⟨rfl, by wram_simp, by wram_simp [hxor_lt], by wram_simp [hred_lt], by wram_simp,
      by wram_simp [hred_mk], by wram_simp [hacc], fun r hr => by
        fin_cases r <;> first | exact absurd hr (by decide) | wram_simp⟩
  · simp only [h1, ↓reduceIte] at hacc
    wram_exec * [fieldMulBody, ho, htwo, hj_eq, hs6_eq, hbit, h1, hlt, hshr, hfit_j1, hfit_shr,
      hw.of_le hdoub_lt.le]
    exact ⟨rfl, by wram_simp, by wram_simp [hs4_lt], by wram_simp [hlt], by wram_simp,
      by wram_simp [hdoub_mk], by wram_simp [hacc], fun r hr => by
        fin_cases r <;> first | exact absurd hr (by decide) | wram_simp⟩
  · simp only [h1, ↓reduceIte] at hacc
    have ⟨hred_lt, hred_mk⟩ := fieldMul_red_step hg_lo hg_hi hg_eq hs5_lt hlt hcur_mk
    wram_exec * [fieldMulBody, ho, htwo, hmod, hj_eq, hs6_eq, hbit, h1, hlt, hshr, hfit_j1,
      hfit_shr, hw.of_le hdoub_lt.le, hfit_lt _ hred_lt]
    exact ⟨rfl, by wram_simp, by wram_simp [hs4_lt], by wram_simp [hred_lt], by wram_simp,
      by wram_simp [hred_mk], by wram_simp [hacc], fun r hr => by
        fin_cases r <;> first | exact absurd hr (by decide) | wram_simp⟩

private theorem fieldMulCode_spec {w ℓ gCode uCode rCode : ℕ}
    (hg_lo : 2 ^ ℓ ≤ gCode) (hg_hi : gCode < 2 ^ (ℓ + 1))
    (hg_eq : polyOfCode gCode = leastIrreducible ℓ)
    (hu : uCode < 2 ^ ℓ) (hr : rCode < 2 ^ ℓ) (hw : Fits w (2 ^ (ℓ + 1))) (x : Data 28)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hl : x.regs lDegReg = ℓ)
    (htwo : x.regs twoPowL = 2 ^ ℓ) (hmod : x.regs modReg = gCode)
    (hs0 : x.regs s0 = rCode) (hs2 : x.regs s2 = uCode) :
    ∃ y, ExecWithin w fieldMulCode x y (14 * ℓ + 8) ∧
      y.mem = x.mem ∧
      y.regs s2 < 2 ^ ℓ ∧
      AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (y.regs s2)) =
        AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode uCode) *
          AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode rCode) ∧
      ∀ r : Fin 28, r.val < 20 → r ≠ s2 → y.regs r = x.regs r := by
  let P (j : ℕ) (y : Data 28) : Prop :=
    y.mem = x.mem ∧ y.regs s4 < 2 ^ ℓ ∧ y.regs s5 < 2 ^ ℓ ∧ y.regs s6 = rCode / 2 ^ j ∧
    AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (y.regs s5)) =
      AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode uCode) *
        (AdjoinRoot.root (leastIrreducible ℓ)) ^ j ∧
    AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (y.regs s4)) =
      AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode uCode) *
        AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (rCode % 2 ^ j))
  unfold fieldMulCode
  wram_exec * [hz, hs0, hs2]
  wram_loop_count P limit ℓ cost 12 [hl, Nat.zero_le, Nat.two_pow_pos ℓ, hu, polyOfCode_zero,
    map_zero, mul_zero, mul_one, pow_zero, Nat.div_one, Nat.mod_one]
  · intro j hj v_r m_r hj_eq ⟨hym, hs4_lt, hs5_lt, hs6_eq, hcur_mk, hres_mk⟩
    wram_call (fieldMulBody_step hg_lo hg_hi hg_eq hr hj hw _)
      [ho, htwo, hmod, hj_eq, hs4_lt, hs5_lt, hs6_eq, hcur_mk, hres_mk]
      with z ⟨hzm, hzs7, hzs4, hzs5, hzs6, hzcur, hzres, _⟩
    exact ⟨le_rfl, hzs7, by wram_simp [hzm, hym], hzs4, hzs5, hzs6, hzcur, hzres⟩
  · intro v_r m_r _ ⟨hym, hs4_lt, _, _, _, hres_mk⟩
    wram_exec
    refine ⟨by wram_simp [hym], by wram_simp [hs4_lt], ?_, fun r hr hne => by
      fin_cases r <;> first | exact absurd hr (by decide) | exact absurd rfl hne | wram_simp⟩
    wram_simp
    rw [Nat.mod_eq_of_lt hr] at hres_mk
    exact hres_mk

private theorem poweringSeedEquiv_eq_pair {ℓ : ℕ} (hℓ : ℓ ≠ 0) (σ : BitString (2 * ℓ)) :
    let rBits : BitString ℓ := fun j => σ ⟨j.val, by omega⟩
    let sBits : BitString ℓ := fun j => σ ⟨ℓ + j.val, by omega⟩
    poweringSeedEquiv (BinaryField.equivBits hℓ) σ =
      (AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (BitString.equivFin ℓ rBits).val),
       AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (BitString.equivFin ℓ sBits).val)) := by
  dsimp only
  simp only [poweringSeedEquiv, Equiv.trans_apply, Equiv.prodCongr_apply]
  have hfst : (BinaryField.equivBits hℓ).symm
      (fun j : Fin ℓ => σ ((finCongr (two_mul ℓ)).symm (Fin.castAdd ℓ j))) =
      AdjoinRoot.mk (leastIrreducible ℓ)
        (polyOfCode (BitString.equivFin ℓ (fun j : Fin ℓ => σ ⟨j.val, by omega⟩)).val) := by
    rw [← BinaryField.equivFin_symm_eq_mk_polyOfCode hℓ, BinaryField.equivFin,
      Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    exact congrArg (BinaryField.equivBits hℓ).symm (funext fun _ => rfl)
  have hsnd : (BinaryField.equivBits hℓ).symm
      (fun j : Fin ℓ => σ ((finCongr (two_mul ℓ)).symm (Fin.natAdd ℓ j))) =
      AdjoinRoot.mk (leastIrreducible ℓ)
        (polyOfCode (BitString.equivFin ℓ (fun j : Fin ℓ => σ ⟨ℓ + j.val, by omega⟩)).val) := by
    rw [← BinaryField.equivFin_symm_eq_mk_polyOfCode hℓ, BinaryField.equivFin,
      Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    exact congrArg (BinaryField.equivBits hℓ).symm (funext fun _ => rfl)
  exact Prod.ext hfst hsnd

private theorem equivFin_symm_eq_equivBits {ℓ c : ℕ} (hℓ : ℓ ≠ 0) (hc : c < 2 ^ ℓ) :
    (BitString.equivFin ℓ).symm ⟨c, hc⟩ =
      BinaryField.equivBits hℓ (AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode c)) := by
  rw [← BinaryField.equivFin_symm_eq_mk_polyOfCode hℓ ⟨c, hc⟩, BinaryField.equivFin,
    Equiv.symm_trans_apply]
  exact ((BinaryField.equivBits hℓ).apply_symm_apply _).symm

private theorem poweringSeedEquiv_bitsAt {ℓ : ℕ} (hℓ : ℓ ≠ 0) (mem : ℕ → ℕ) (sAddr : ℕ) :
    poweringSeedEquiv (BinaryField.equivBits hℓ) (bitsAt mem sAddr (2 * ℓ)) =
      (AdjoinRoot.mk (leastIrreducible ℓ)
        (polyOfCode (BitString.equivFin ℓ (bitsAt mem sAddr ℓ)).val),
       AdjoinRoot.mk (leastIrreducible ℓ)
        (polyOfCode (BitString.equivFin ℓ (bitsAt mem (sAddr + ℓ) ℓ)).val)) := by
  rw [poweringSeedEquiv_eq_pair hℓ]
  have hr : (fun j : Fin ℓ => bitsAt mem sAddr (2 * ℓ) ⟨j.val, by omega⟩) = bitsAt mem sAddr ℓ := by
    ext j; simp [bitsAt]
  have hs : (fun j : Fin ℓ => bitsAt mem sAddr (2 * ℓ) ⟨ℓ + j.val, by omega⟩) =
      bitsAt mem (sAddr + ℓ) ℓ := by
    ext j; simp [bitsAt, Nat.add_assoc]
  rw [hr, hs]

private theorem genPoweringBody_step {w n i : ℕ} {A B C : Matrix (Fin n) (Fin n) (ZMod 2)}
    {x y : Data 28} (hx : ModFrame A B C x) (hw : Fits w (wordBound n)) (hlt : i < n)
    {rBits sBits : BitString (degree n)}
    (hpres : ∀ r : Fin 28, r.val < 16 → y.regs r = x.regs r)
    (hr0 : y.regs s0 = (BitString.equivFin (degree n) rBits).val)
    (hs1 : y.regs s1 = (BitString.equivFin (degree n) sBits).val)
    (hi_eq : y.regs s3 = i) (hu_lt : y.regs s2 < 2 ^ degree n)
    (hu_mk : AdjoinRoot.mk (leastIrreducible (degree n)) (polyOfCode (y.regs s2)) =
      (AdjoinRoot.mk (leastIrreducible (degree n))
        (polyOfCode (BitString.equivFin (degree n) rBits).val)) ^ i) :
    let hℓ := degree_ne_zero n
    let rField : BinaryField (degree n) :=
      AdjoinRoot.mk (leastIrreducible (degree n))
        (polyOfCode (BitString.equivFin (degree n) rBits).val)
    let sField : BinaryField (degree n) :=
      AdjoinRoot.mk (leastIrreducible (degree n))
        (polyOfCode (BitString.equivFin (degree n) sBits).val)
    ∃ z, ExecWithin w genPoweringBody y z (26 * degree n + 22) ∧
      (∀ r : Fin 28, r.val < 16 → z.regs r = x.regs r) ∧
      z.regs s0 = (BitString.equivFin (degree n) rBits).val ∧
      z.regs s1 = (BitString.equivFin (degree n) sBits).val ∧
      z.regs s2 < 2 ^ degree n ∧ z.regs s3 = i + 1 ∧
      AdjoinRoot.mk (leastIrreducible (degree n)) (polyOfCode (z.regs s2)) = rField ^ (i + 1) ∧
      z.mem = Function.update y.mem (2 + 3 * (n * n) + i)
        (powering (BinaryField.equivBits hℓ) n (rField, sField) ⟨i, hlt⟩).toNat := by
  dsimp only
  let ℓ := degree n
  have hℓ : ℓ ≠ 0 := degree_ne_zero n
  have h2pow_le : 2 ^ ℓ ≤ 6 * n + 2 := two_pow_degree_le n
  unfold wordBound at hw
  have h2pow1_fit : Fits w (2 ^ (ℓ + 1)) := by rw [pow_succ']; fits
  have h2pow_fit : Fits w (2 ^ ℓ) :=
    h2pow1_fit.of_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ ℓ))
  have hy0 := (hpres zero (by decide)).trans hx.zero_eq
  have hy1 := (hpres one (by decide)).trans hx.one_eq
  have hyl := (hpres lDegReg (by decide)).trans hx.lDegReg_eq
  have hy2p := (hpres twoPowL (by decide)).trans hx.twoPowL_eq
  have hymod := hpres modReg (by decide)
  obtain ⟨z₁, hz₁_exec, hz₁_mem, hz₁_regs⟩ :=
    dotBitsCode_spec hu_lt (BitString.equivFin ℓ sBits).isLt hlt (by fits) h2pow_fit y
      hy0 hy1 hyl ((hpres xBase (by decide)).trans hx.xBase_eq) hs1 rfl hi_eq
  have hdot_eq : ((BitString.equivFin ℓ).symm ⟨y.regs s2, hu_lt⟩ ⬝ᵥ
      (BitString.equivFin ℓ).symm
        ⟨(BitString.equivFin ℓ sBits).val, (BitString.equivFin ℓ sBits).isLt⟩) =
      powering (BinaryField.equivBits hℓ) n
        (AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (BitString.equivFin ℓ rBits).val),
         AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (BitString.equivFin ℓ sBits).val))
        ⟨i, hlt⟩ := by
    rw [equivFin_symm_eq_equivBits hℓ hu_lt,
      equivFin_symm_eq_equivBits hℓ (BitString.equivFin ℓ sBits).isLt, powering, hu_mk]
  obtain ⟨z₂, hz₂_exec, hz₂_mem, hz₂_u_lt, hz₂_u_mk, hz₂_regs⟩ :=
    fieldMulCode_spec (hymod ▸ hx.mod_lo) (hymod ▸ hx.mod_hi) (hymod ▸ hx.mod_eq)
      hu_lt (BitString.equivFin ℓ rBits).isLt h2pow1_fit z₁
      ((hz₁_regs zero (by decide)).trans hy0) ((hz₁_regs one (by decide)).trans hy1)
      ((hz₁_regs lDegReg (by decide)).trans hyl) ((hz₁_regs twoPowL (by decide)).trans hy2p)
      ((hz₁_regs modReg (by decide)).trans hymod) ((hz₁_regs s0 (by decide)).trans hr0)
      (hz₁_regs s2 (by decide))
  have hz₂_1 := (hz₂_regs one (by decide) (by decide)).trans ((hz₁_regs one (by decide)).trans hy1)
  have hz₂_s3 := (hz₂_regs s3 (by decide) (by decide)).trans ((hz₁_regs s3 (by decide)).trans hi_eq)
  have hinc : ExecWithin (B := .standard) w (ram[s3 ← s3 + one]) z₂ (z₂.set s3 (i + 1)) 1 :=
    WP.execWithin (B := .standard) (c := ram[s3 ← s3 + one]) (by wram_exec * [hz₂_1, hz₂_s3]; rfl)
  refine ⟨z₂.set s3 (i + 1), (hz₁_exec.seq (hz₂_exec.seq hinc)).mono (by omega), fun r hr => ?_,
    ?_, ?_, by simpa [Data.set_regs, show s2 ≠ s3 by decide] using hz₂_u_lt,
    by simp [Data.set_regs],
    by simpa [Data.set_regs, show s2 ≠ s3 by decide, pow_succ, hu_mk] using hz₂_u_mk,
    by rw [Data.set_mem, hz₂_mem, hz₁_mem, hdot_eq]⟩
  · have hne3 : r ≠ s3 := ne_of_val_lt (Nat.lt_of_lt_of_le hr (by decide))
    have hne2 : r ≠ s2 := ne_of_val_lt (Nat.lt_of_lt_of_le hr (by decide))
    rw [Data.set_regs, Function.update_of_ne hne3]
    exact (hz₂_regs r (by omega) hne2).trans ((hz₁_regs r (by omega)).trans (hpres r hr))
  · rw [Data.set_regs, Function.update_of_ne (by decide)]
    exact (hz₂_regs s0 (by decide) (by decide)).trans ((hz₁_regs s0 (by decide)).trans hr0)
  · rw [Data.set_regs, Function.update_of_ne (by decide)]
    exact (hz₂_regs s1 (by decide) (by decide)).trans ((hz₁_regs s1 (by decide)).trans hs1)

private def GenPoweringInv {n : ℕ} (x : Data 28) (i : ℕ) (y : Data 28) : Prop :=
  let ℓ := degree n
  let xAddr := 2 + 3 * (n * n)
  let sAddr := xAddr + 4 * n
  let rField : BinaryField ℓ := AdjoinRoot.mk (leastIrreducible ℓ)
    (polyOfCode (BitString.equivFin ℓ (bitsAt x.mem sAddr ℓ)).val)
  let xVec : BitString n :=
    poweringBits (BinaryField.equivBits (degree_ne_zero n)) n (bitsAt x.mem sAddr (2 * ℓ))
  (∀ r : Fin 28, r.val < 16 → y.regs r = x.regs r) ∧
    y.regs s0 = (BitString.equivFin ℓ (bitsAt x.mem sAddr ℓ)).val ∧
    y.regs s1 = (BitString.equivFin ℓ (bitsAt x.mem (sAddr + ℓ) ℓ)).val ∧
    y.regs s2 < 2 ^ ℓ ∧
    AdjoinRoot.mk (leastIrreducible ℓ) (polyOfCode (y.regs s2)) = rField ^ i ∧
    (∀ a, ¬(xAddr ≤ a ∧ a < xAddr + i) → y.mem a = x.mem a) ∧
    (∀ (j : ℕ) (hj : j < n), j < i → y.mem (xAddr + j) = (xVec ⟨j, hj⟩).toNat)

private theorem genPoweringLoop_init {w n : ℕ} {A B C : Matrix (Fin n) (Fin n) (ZMod 2)}
    {x y₂ : Data 28} (hx : ModFrame A B C x)
    (hy₂_xmem : y₂.mem = x.mem) (hy₂_pres : ∀ i : Fin 28, i.val < 16 → y₂.regs i = x.regs i)
    (hy₂_r : y₂.regs s0 =
      (BitString.equivFin (degree n) (bitsAt x.mem (2 + 3 * (n * n) + 4 * n) (degree n))).val)
    (hy₂_s : y₂.regs s1 = (BitString.equivFin (degree n)
      (bitsAt x.mem (2 + 3 * (n * n) + 4 * n + degree n) (degree n))).val) :
    let initLoop : Data 28 := (y₂.set s2 1).set s3 0
    ExecWithin (B := .standard) w (.op (.copy s2 one)) y₂ (y₂.set s2 1) 1 ∧
      ExecWithin (B := .standard) w (.op (.copy s3 zero)) (y₂.set s2 1) initLoop 1 ∧
      GenPoweringInv (n := n) x 0 initLoop := by
  refine ⟨WP.execWithin (B := .standard) (c := .op (.copy s2 one)) ?_,
    WP.execWithin (B := .standard) (c := .op (.copy s3 zero)) ?_,
    fun r hr => ?_, ?_, ?_, ?_, ?_, fun a _ => congrFun hy₂_xmem a, fun _ _ hj => by omega⟩
  · wram_exec * [(hy₂_pres one (by decide)).trans hx.one_eq]
    rfl
  · wram_exec * [(hy₂_pres zero (by decide)).trans hx.zero_eq]
    rfl
  · simp only [Data.set_regs,
      Function.update_of_ne (ne_of_val_lt (j := s3) (Nat.lt_of_lt_of_le hr (by decide))),
      Function.update_of_ne (ne_of_val_lt (j := s2) (Nat.lt_of_lt_of_le hr (by decide))),
      hy₂_pres r hr]
  · simp only [Data.set_regs, Function.update_of_ne (by decide : s0 ≠ s3),
      Function.update_of_ne (by decide : s0 ≠ s2), hy₂_r]
  · simp only [Data.set_regs, Function.update_of_ne (by decide : s1 ≠ s3),
      Function.update_of_ne (by decide : s1 ≠ s2), hy₂_s]
  · simp only [Data.set_regs, Function.update_of_ne (by decide : s2 ≠ s3), Function.update_self]
    exact Nat.one_lt_two_pow (degree_ne_zero n)
  · simp only [Data.set_regs, Function.update_of_ne (by decide : s2 ≠ s3), Function.update_self,
      polyOfCode_one, map_one, pow_zero]

private theorem genPoweringLoop_spec {w n : ℕ} {A B C : Matrix (Fin n) (Fin n) (ZMod 2)}
    {x y₂ : Data 28} (hx : ModFrame A B C x) (hw : Fits w (wordBound n))
    (hy₂_xmem : y₂.mem = x.mem) (hy₂_pres : ∀ i : Fin 28, i.val < 16 → y₂.regs i = x.regs i)
    (hy₂_r : y₂.regs s0 =
      (BitString.equivFin (degree n) (bitsAt x.mem (2 + 3 * (n * n) + 4 * n) (degree n))).val)
    (hy₂_s : y₂.regs s1 = (BitString.equivFin (degree n)
      (bitsAt x.mem (2 + 3 * (n * n) + 4 * n + degree n) (degree n))).val) :
    let σ := bitsAt x.mem (2 + 3 * (n * n) + 4 * n) (2 * degree n)
    let xVec := poweringBits (BinaryField.equivBits (degree_ne_zero n)) n σ
    ∃ y, ExecWithin w (ram[s2 ← one; s3 ← zero; ⟪.loop (.lt s3 nReg) genPoweringBody⟫])
        y₂ y (n * (26 * degree n + 24) + 5) ∧
      ModFrame A B C y ∧
      (∀ i < n, y.mem (2 + 3 * (n * n) + i) ≤ 1) ∧
      bitsAt y.mem (2 + 3 * (n * n)) n = xVec := by
  dsimp only
  let ℓ := degree n
  have hℓ : ℓ ≠ 0 := degree_ne_zero n
  let xAddr := 2 + 3 * (n * n)
  let sAddr := xAddr + 4 * n
  let xVec : BitString n := poweringBits (BinaryField.equivBits hℓ) n (bitsAt x.mem sAddr (2 * ℓ))
  let initLoop : Data 28 := (y₂.set s2 1).set s3 0
  obtain ⟨hstep1, hstep2, hP0⟩ := genPoweringLoop_init (w := w) hx hy₂_xmem hy₂_pres hy₂_r hy₂_s
  obtain ⟨y, hy_exec, ⟨hpres, _, _, _, _, hout, hpre⟩, _⟩ :=
    ExecWithin.loop_count (w := w) (GenPoweringInv (n := n) x) (N := n) (T := 26 * ℓ + 22)
      (index := s3) (limit := nReg) (body := genPoweringBody)
      (fun y hy => (hy.1 nReg (by decide)).trans hx.nReg_eq)
      (fun y ⟨hpres, hr0, hs1, hu_lt, hu_mk, hout, hpre⟩ hlt => by
        obtain ⟨z, hz_exec, hz_pres, hz_r, hz_s, hz_u, hz_s3, hz_mk, hz_mem⟩ :=
          genPoweringBody_step hx hw hlt hpres hr0 hs1 rfl hu_lt hu_mk
        rw [← poweringSeedEquiv_bitsAt hℓ x.mem sAddr] at hz_mem
        refine ⟨z, hz_exec, ⟨hz_pres, hz_r, hz_s, hz_u, hz_mk, fun a ha => ?_, fun j hj hji => ?_⟩,
          hz_s3⟩
        · rw [hz_mem, Function.update_of_ne (by omega)]
          exact hout a (by omega)
        · rw [hz_mem]
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hji) with rfl | hlt'
          · simp only [Function.update_self]
            rfl
          · rw [Function.update_of_ne (by omega)]
            exact hpre j hj hlt')
      (by simp only [Data.set_regs, Function.update_self]; exact Nat.zero_le n) hP0
  have hinit_s3 : initLoop.regs s3 = 0 := by
    simp only [initLoop, Data.set_regs, Function.update_self]
  rw [hinit_s3, Nat.sub_zero] at hy_exec
  refine ⟨y, (hstep1.seq (hstep2.seq hy_exec)).mono ?_,
    hx.of_preserved hpres fun a ha => hout a (by omega), fun i hi => ?_, funext fun i => ?_⟩
  · have h24 : 26 * ℓ + 22 + 2 = 26 * ℓ + 24 := by omega
    rw [h24]
    omega
  · rw [hpre i hi hi]
    exact Bool.toNat_le _
  · change decide (y.mem (xAddr + i.val) = 1) = xVec i
    rw [hpre i.val i.isLt i.isLt]
    change decide ((xVec i).toNat = 1) = xVec i
    cases xVec i <;> rfl

private theorem genPoweringVecCode_spec {w n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Data 28) (hx : ModFrame A B C x)
    (hseed : ∀ i < 2 * degree n, x.mem (2 + 3 * (n * n) + 4 * n + i) ≤ 1)
    (hw : Fits w (wordBound n)) :
    let σ := bitsAt x.mem (2 + 3 * (n * n) + 4 * n) (2 * degree n)
    let xVec := poweringBits (BinaryField.equivBits (degree_ne_zero n)) n σ
    ∃ y, ExecWithin w genPoweringVecCode x y (n * (26 * degree n + 24) + 24 * degree n + 18) ∧
      ModFrame A B C y ∧
      (∀ i < n, y.mem (2 + 3 * (n * n) + i) ≤ 1) ∧
      bitsAt y.mem (2 + 3 * (n * n)) n = xVec := by
  dsimp only
  set ℓ := degree n
  have h2pow_le : 2 ^ ℓ ≤ 6 * n + 2 := two_pow_degree_le n
  have h2pow_fit : Fits w (2 ^ ℓ) := by unfold wordBound at hw; fits
  set sAddr := 2 + 3 * (n * n) + 4 * n
  have hw_s1 : Fits w (sAddr + ℓ) := by unfold wordBound at hw; fits
  have hw_s2 : Fits w (sAddr + ℓ + ℓ) := by unfold wordBound at hw; fits
  obtain ⟨y₁, hy₁_exec, hy₁_mem, hy₁_r, hy₁_regs⟩ :=
    unpackBitsCode_spec (w := w) (ℓ := ℓ) (base := sAddr)
      (baseReg := seedBase) (valReg := s0) (bitPosReg := s4) (jReg := s5) (addrReg := s6)
      (tmpReg := s7) (by decide) hw_s1 h2pow_fit x hx.zero_eq hx.one_eq hx.lDegReg_eq
      hx.seedBase_eq (fun j hj => hseed j (by omega))
  have hy₁_sb : y₁.regs seedBase = sAddr :=
    (hy₁_regs seedBase (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hx.seedBase_eq
  have hy₁_l : y₁.regs lDegReg = ℓ :=
    (hy₁_regs lDegReg (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hx.lDegReg_eq
  have hstep_s8 : ExecWithin (B := .standard) w (ram[s8 ← seedBase + lDegReg]) y₁
      (y₁.set s8 (sAddr + ℓ)) 1 :=
    WP.execWithin (B := .standard) (c := ram[s8 ← seedBase + lDegReg])
      (by wram_exec * [hy₁_sb, hy₁_l]; rfl)
  obtain ⟨y₂, hy₂_exec, hy₂_mem, hy₂_s, hy₂_regs⟩ :=
    unpackBitsCode_spec (w := w) (ℓ := ℓ) (base := sAddr + ℓ)
      (baseReg := s8) (valReg := s1) (bitPosReg := s4) (jReg := s5) (addrReg := s6)
      (tmpReg := s7) (by decide) hw_s2 h2pow_fit (y₁.set s8 (sAddr + ℓ))
      (by simp only [Data.set_regs, Function.update_of_ne (by decide : zero ≠ s8),
        hy₁_regs zero (by decide) (by decide) (by decide) (by decide) (by decide), hx.zero_eq])
      (by simp only [Data.set_regs, Function.update_of_ne (by decide : one ≠ s8),
        hy₁_regs one (by decide) (by decide) (by decide) (by decide) (by decide), hx.one_eq])
      (by simp only [Data.set_regs, Function.update_of_ne (by decide : lDegReg ≠ s8), hy₁_l])
      (by simp only [Data.set_regs, Function.update_self])
      (fun j hj => by simpa [hy₁_mem, Nat.add_assoc] using hseed (ℓ + j) (by omega))
  have hy₂_xmem : y₂.mem = x.mem := by simpa [hy₁_mem] using hy₂_mem
  have hy₂_r : y₂.regs s0 = (BitString.equivFin ℓ (bitsAt x.mem sAddr ℓ)).val := by
    rw [hy₂_regs s0 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [Data.set_regs, Function.update_of_ne (by decide : s0 ≠ s8), hy₁_r]
  have hy₂_s' : y₂.regs s1 = (BitString.equivFin ℓ (bitsAt x.mem (sAddr + ℓ) ℓ)).val := by
    simpa [hy₁_mem] using hy₂_s
  have hy₂_pres : ∀ i : Fin 28, i.val < 16 → y₂.regs i = x.regs i := fun i hi => by
    have hne1 : i ≠ s1 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    have hne4 : i ≠ s4 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    have hne5 : i ≠ s5 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    have hne6 : i ≠ s6 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    have hne7 : i ≠ s7 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    have hne8 : i ≠ s8 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    have hne0 : i ≠ s0 := ne_of_val_lt (Nat.lt_of_lt_of_le hi (by decide))
    rw [hy₂_regs i hne1 hne4 hne5 hne6 hne7, Data.set_regs, Function.update_of_ne hne8]
    exact hy₁_regs i hne0 hne4 hne5 hne6 hne7
  obtain ⟨y, hy_exec, hy_mod, hy_bits, hy_vec⟩ :=
    genPoweringLoop_spec hx hw hy₂_xmem hy₂_pres hy₂_r hy₂_s'
  exact ⟨y, (hy₁_exec.seq (hstep_s8.seq (hy₂_exec.seq hy_exec))).mono (by omega),
    hy_mod, hy_bits, hy_vec⟩

/-! ### Phase 5 proof: `checkVecCode_spec` -/

private theorem vecEqCode_spec {w n zAddr wAddr : ℕ}
    (zvec wvec : Fin n → ZMod 2) (x : Data 28)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hn : x.regs nReg = n)
    (hzPtr : x.regs zBase = zAddr) (hwPtr : x.regs wBase = wAddr)
    (hzv : VecAt x.mem zAddr zvec) (hwv : VecAt x.mem wAddr wvec)
    (hw_z : Fits w (zAddr + n)) (hw_w : Fits w (wAddr + n)) :
    ∃ y, ExecWithin w vecEqCode x y (10 * n + 4) ∧
      y.mem = x.mem ∧
      y.regs allOk = (decide (zvec = wvec)).toNat := by
  let P (j : ℕ) (y : Data 28) : Prop :=
    y.mem = x.mem ∧ y.regs allOk = (decide (∀ i : Fin n, i.val < j → zvec i = wvec i)).toNat
  unfold vecEqCode
  wram_exec * [hz, ho]
  wram_loop_count P limit n cost 8 [hn, decide_true, Bool.toNat_true, Nat.zero_le]
  · intro j hj v_r m_r hj_eq ⟨hym, hyok⟩
    have hzj : m_r (zAddr + j) = (zvec ⟨j, hj⟩).val := by rw [hym]; exact hzv ⟨j, hj⟩
    have hwj : m_r (wAddr + j) = (wvec ⟨j, hj⟩).val := by rw [hym]; exact hwv ⟨j, hj⟩
    by_cases heq : (zvec ⟨j, hj⟩).val = (wvec ⟨j, hj⟩).val
    · have hzweq : zvec ⟨j, hj⟩ = wvec ⟨j, hj⟩ := ZMod.val_injective 2 heq
      wram_exec * [vecEqBody, hj_eq, hzPtr, hwPtr, hzj, hwj, heq, ho, hyok]
      refine ⟨by wram_simp [hj_eq], by wram_simp [hym], ?_⟩
      wram_simp
      congr 1
      refine decide_eq_decide.2 ⟨fun hprev i hi => ?_, fun hnext i hi => hnext i (by omega)⟩
      by_cases hij : i.val = j
      · have h_eq : i = ⟨j, hj⟩ := Fin.ext hij
        subst h_eq
        exact hzweq
      · exact hprev i (by omega)
    · have hzwne : zvec ⟨j, hj⟩ ≠ wvec ⟨j, hj⟩ := fun h => heq (congrArg ZMod.val h)
      wram_exec * [vecEqBody, hj_eq, hzPtr, hwPtr, hzj, hwj, heq, hz, ho]
      refine ⟨by wram_simp [hj_eq], by wram_simp [hym], ?_⟩
      wram_simp
      have hnot : ¬∀ i : Fin n, i.val < j + 1 → zvec i = wvec i := fun hall =>
        hzwne (hall ⟨j, hj⟩ (Nat.lt_succ_self j))
      rw [decide_eq_false hnot]
      rfl
  · intro v_r m_r _ ⟨hym, hyok⟩
    refine ⟨by ring_nf; omega, hym, ?_⟩
    rw [hyok]
    congr 1
    exact decide_eq_decide.2 ⟨fun h => funext fun i => h i i.isLt, fun h i _ => congrFun h i⟩

private theorem readVec_eq_bit_comp_bitsAt {n : ℕ} {mem : ℕ → ℕ} {base : ℕ}
    (hbits : ∀ j < n, mem (base + j) ≤ 1) :
    readVec 2 mem base n = bit ∘ bitsAt mem base n := by
  funext j
  have hj := hbits j.val j.isLt
  simp only [readVec, bitsAt, Function.comp_apply]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with h0 | h1
  · simp [h0, bit_false]
  · simp [h1, bit_true]

private theorem checkVecCode_spec {w n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Data 28) (hx : SetupFrame A B C x)
    (hbits : ∀ j < n, x.mem (2 + 3 * (n * n) + j) ≤ 1)
    (hw : Fits w (wordBound n)) :
    let σ := bitsAt x.mem (2 + 3 * (n * n)) n
    ∃ y, ExecWithin w checkVecCode x y (36 * n ^ 2 + 40 * n + 34) ∧
      y.regs allOk = (check A B C (bit ∘ σ)).toNat := by
  intro σ
  unfold wordBound at hw
  have hlenA := length_encodeMatrix A
  have hlenB := length_encodeMatrix B
  have hlenC := length_encodeMatrix C
  set xAddr := 2 + 3 * (n * n)
  set yAddr := xAddr + n
  set zAddr := xAddr + 2 * n
  set wAddr := xAddr + 3 * n
  have hxvec : readVec 2 x.mem xAddr n = bit ∘ σ := readVec_eq_bit_comp_bitsAt hbits
  have hx_fit : ∀ j < n, Fits w (x.mem (xAddr + j)) := fun j hj =>
    (by fits : Fits w 1).of_le (hbits j hj)
  unfold checkVecCode
  wram_exec * [hx.bBase_eq, hx.xBase_eq, hx.yBase_eq, hx.nReg_eq]
  wram_call (mulVecCode_spec (w := w) (q := 2) (mBase := 2 + n * n) (vBase := xAddr)
      (oBase := yAddr) B _)
    [hx.zero_eq, hx.one_eq, hx.qReg_eq, matrixAt_of_holdsList hx.hB, hx_fit]
    with y₁ ⟨hy₁_vec, hy₁_out, _⟩
  wram_simp [hxvec] at hy₁_vec hy₁_out
  have hy₁_frame : SetupFrame A B C y₁ := by
    have : ∀ a < xAddr, y₁.mem a = x.mem a := fun a ha => hy₁_out a (by omega)
    struct_frame hx
  wram_exec * [hy₁_frame.aBase_eq, hy₁_frame.yBase_eq, hy₁_frame.zBase_eq, hy₁_frame.nReg_eq]
  wram_call (mulVecCode_spec (w := w) (q := 2) (mBase := 2) (vBase := yAddr) (oBase := zAddr) A _)
    [hy₁_frame.zero_eq, hy₁_frame.one_eq, hy₁_frame.qReg_eq, matrixAt_of_holdsList hy₁_frame.hA,
      fun j hj => (by fits : Fits w 2).of_le (le_of_lt (hy₁_vec ⟨j, hj⟩ ▸ ZMod.val_lt _))]
    with y₂ ⟨hy₂_vec, hy₂_out, _⟩
  wram_simp [readVec_of_vecAt hy₁_vec] at hy₂_vec hy₂_out
  have hy₂_frame : SetupFrame A B C y₂ := by
    have : ∀ a < xAddr, y₂.mem a = y₁.mem a := fun a ha => hy₂_out a (by omega)
    struct_frame hy₁_frame
  have hy₂_xvec : readVec 2 y₂.mem xAddr n = bit ∘ σ := by
    funext i
    simp only [readVec]
    rw [hy₂_out _ (by omega), hy₁_out _ (by omega)]
    exact congrFun hxvec i
  have hy₂_xfit : ∀ j < n, Fits w (y₂.mem (xAddr + j)) := fun j hj => by
    rw [hy₂_out _ (by omega), hy₁_out _ (by omega)]
    exact hx_fit j hj
  wram_exec * [hy₂_frame.cBase_eq, hy₂_frame.xBase_eq, hy₂_frame.wBase_eq, hy₂_frame.nReg_eq]
  wram_call (mulVecCode_spec (w := w) (q := 2) (mBase := 2 + 2 * (n * n)) (vBase := xAddr)
      (oBase := wAddr) C _)
    [hy₂_frame.zero_eq, hy₂_frame.one_eq, hy₂_frame.qReg_eq, matrixAt_of_holdsList hy₂_frame.hC,
      hy₂_xfit]
    with y₃ ⟨hy₃_vec, hy₃_out, _⟩
  wram_simp [hy₂_xvec] at hy₃_vec hy₃_out
  have hy₃_frame : SetupFrame A B C y₃ := by
    have : ∀ a < xAddr, y₃.mem a = y₂.mem a := fun a ha => hy₃_out a (by omega)
    struct_frame hy₂_frame
  have hy₃_zvec : VecAt y₃.mem zAddr (A *ᵥ (B *ᵥ (bit ∘ σ))) := fun i => by
    rw [hy₃_out _ (by omega)]; exact hy₂_vec i
  wram_call (vecEqCode_spec (w := w) (A *ᵥ (B *ᵥ (bit ∘ σ))) (C *ᵥ (bit ∘ σ)) _
      hy₃_frame.zero_eq hy₃_frame.one_eq hy₃_frame.nReg_eq hy₃_frame.zBase_eq hy₃_frame.wBase_eq
      hy₃_zvec hy₃_vec (by fits) (by fits))
    with y₄ ⟨_, hy₄_ok⟩
  refine ⟨by ring_nf; omega, by rw [hy₄_ok, check]⟩

/-! ### Small-bias soundness over `ZMod 2` -/

private theorem rank_pos_of_ne {n : ℕ} {M N : Matrix (Fin n) (Fin n) (ZMod 2)} (h : M ≠ N) :
    1 ≤ (M - N).rank := by
  by_contra hr0
  have h0 : Module.finrank (ZMod 2) (LinearMap.range (M - N).mulVecLin) = 0 := by
    rw [Matrix.finrank_range_mulVecLin]
    omega
  have hlin : (M - N).mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
  apply h
  refine sub_eq_zero.mp (Matrix.ext fun i j => ?_)
  have hv := congrFun (LinearMap.congr_fun hlin (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hv

private theorem powering_accept_le_two_thirds {n : ℕ}
    {A B C : Matrix (Fin n) (Fin n) (ZMod 2)} (h : A * B ≠ C) :
    (((PMF.uniformOfFintype (BitString (2 * degree n))).map fun σ =>
      check A B C (bit ∘ poweringBits (BinaryField.equivBits (degree_ne_zero n)) n σ)) true) ≤
      (2 / 3 : ℝ≥0∞) := by
  let e : Unit × Fin n ≃ Fin n := Equiv.punitProd (Fin n)
  let g : BitString (2 * degree n) → Unit × Fin n → Bool :=
    fun σ p => poweringBits (BinaryField.equivBits (degree_ne_zero n)) n σ (e p)
  have hε : ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ degree n ≤ 1 / 3 := by
    have hlt : 3 * (n - 1) ≤ 2 ^ degree n := le_trans (by omega) (three_mul_lt_two_pow_degree n).le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by simpa [mul_comm] using hlt : (n - 1) * 3 ≤ 1 * 2 ^ degree n)
  have hbias : IsSmallBias (1 / 3 : ℝ) ((PMF.uniformOfFintype _).map g) := fun S hS => by
    have hb := (isSmallBias_poweringBits (BinaryField.equivBits (degree_ne_zero n)) n).mono
      hε (S.map e.toEmbedding) hS.map
    simpa only [g, bias_uniformOfFintype_map, chi_eq_prod_signVal,
      Finset.prod_map, Equiv.coe_toEmbedding] using hb
  have hprob := Cslib.Probability.prob_forall_mulVec_eq_le_of_smallBias hbias (A * B) C
  rw [Fintype.card_unique, one_mul, PMF.toOuterMeasure_map_apply] at hprob
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (A * B - C).rank := by
    exact_mod_cast (by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (rank_pos_of_ne h) :
        2 ≤ 2 ^ (A * B - C).rank)
  have hbound : (1 + ((2 : ℝ) ^ (A * B - C).rank - 1) * (1 / 3)) /
      (2 : ℝ) ^ (A * B - C).rank ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have heq : ((PMF.uniformOfFintype (BitString (2 * degree n))).map fun σ =>
      check A B C (bit ∘ poweringBits (BinaryField.equivBits (degree_ne_zero n)) n σ)) true =
      (PMF.uniformOfFintype (BitString (2 * degree n))).toOuterMeasure
        (g ⁻¹' {x | ∀ t : Unit, (A * B) *ᵥ (fun j => bit (x (t, j))) =
          C *ᵥ (fun j => bit (x (t, j)))}) := by
    rw [Probability.PMF.map_apply_eq_toOuterMeasure]
    congr 1
    ext σ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, check_eq_decide, decide_eq_true_eq,
      Unique.forall_iff]
    rfl
  rw [heq]
  have h23 : (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2 / 3 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h23, ← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (hprob.trans hbound)

/-! ### End-to-end compiled program specifications -/

/-- Structured execution law of `verifyCode` from `Data.init (encode A B C)`. -/
theorem verifyCode_law {w n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (hw : Fits w (wordBound n)) :
    ExecRandLaw w verifyCode (Data.init (encode A B C))
      (fun y => y.regs Freivalds.Reg.allOk = (decide (y.regs Freivalds.Reg.allOk = 1)).toNat)
      (verifyTime n - 2) (randomBits n)
      (fun y => decide (y.regs Freivalds.Reg.allOk = 1))
      ((PMF.uniformOfFintype (BitString (2 * degree n))).map fun σ =>
        check A B C (bit ∘ poweringBits (BinaryField.equivBits (degree_ne_zero n)) n σ)) := by
  obtain ⟨y₁, hy₁, hframe₁⟩ := setupCode_spec A B C hw
  obtain ⟨y₂, hy₂, hframe₂⟩ := findModulusCode_spec_frame A B C y₁ hframe₁ hw
  have hsample := sampleSeedCode_law hw hframe₂
  have hcomb := ExecRandLaw.seq
    (c₁ := sampleSeedCode)
    (c₂ := ram[⟪genPoweringVecCode⟫; ⟪checkVecCode⟫])
    (Q := fun y => y.regs allOk = (decide (y.regs allOk = 1)).toNat)
    (f := fun y => decide (y.regs allOk = 1))
    (κ := fun σ => PMF.pure
      (check A B C (bit ∘ poweringBits (BinaryField.equivBits (degree_ne_zero n)) n σ)))
    (T₂ := (n * (26 * degree n + 24) + 24 * degree n + 18) + (36 * n ^ 2 + 40 * n + 34))
    (R₂ := 0) hsample
    (fun y ⟨hyf, hyseed⟩ => by
      obtain ⟨z₁, hz₁, hz₁_frame, hz₁_bits, hz₁_vec⟩ :=
        genPoweringVecCode_spec A B C y hyf hyseed hw
      obtain ⟨z₂, hz₂, hz₂_ok⟩ := checkVecCode_spec A B C z₁ hz₁_frame.toSetupFrame hz₁_bits hw
      have hobs : decide (z₂.regs allOk = 1) =
          check A B C (bit ∘ poweringBits (BinaryField.equivBits (degree_ne_zero n)) n
            (bitsAt y.mem (2 + 3 * (n * n) + 4 * n) (2 * degree n))) := by
        rw [hz₂_ok, hz₁_vec]
        cases check A B C _ <;> rfl
      have hpost : z₂.regs allOk = (decide (z₂.regs allOk = 1)).toNat := by
        rw [hobs, hz₂_ok, hz₁_vec]
      exact (ExecRandLaw.of_execWithin (f := fun z => decide (z.regs allOk = 1))
        (hz₁.seq hz₂) hpost).congr_law (by rw [hobs]))
  have hfull := ExecRandLaw.seq_det hy₁ (ExecRandLaw.seq_det hy₂ hcomb)
  change ExecRandLaw w verifyCode (Data.init (encode A B C)) _ _ _ _ _ at hfull
  refine (hfull.congr_law ?_).mono (fun _ h => h) ?_ (by wram_omega)
  · rw [← PMF.bind_pure_comp]; rfl
  · unfold verifyTime; dsimp only; omega

private theorem tailCode_exec {w n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (hw : Fits w (wordBound n)) (y : Data 28) (hyf : ModFrame A B C y)
    (hyseed : ∀ i < 2 * degree n, y.mem (2 + 3 * (n * n) + 4 * n + i) ≤ 1) :
    let tailCode : Code .standard 28 := ram[⟪genPoweringVecCode⟫; ⟪checkVecCode⟫]
    ExecRand w tailCode y (codeComp w tailCode y) ∧
      ∃ z₂ t_tail, t_tail ≤ (n * (26 * degree n + 24) + 24 * degree n + 18) +
          (36 * n ^ 2 + 40 * n + 34) ∧
        codeComp w tailCode y = pure (z₂, t_tail) := by
  dsimp only
  obtain ⟨w₁, hw₁, hw₁_frame, hw₁_bits, _⟩ := genPoweringVecCode_spec A B C y hyf hyseed hw
  obtain ⟨w₂, hw₂, _⟩ := checkVecCode_spec A B C w₁ hw₁_frame.toSetupFrame hw₁_bits hw
  obtain ⟨t_tail, ht_tail, he_tail⟩ := hw₁.seq hw₂
  have hrand : ExecRand w ram[⟪genPoweringVecCode⟫; ⟪checkVecCode⟫] y (pure (w₂, t_tail)) :=
    he_tail.execRand
  exact ⟨hrand.codeComp_eq ▸ hrand, w₂, t_tail, ht_tail, hrand.codeComp_eq⟩

private theorem randBitsBounded_verifyProgram {w n T : ℕ}
    (A B C : Matrix (Fin n) (Fin n) (ZMod 2)) (hw : Fits w (wordBound n))
    (hT : verifyTime n ≤ T) :
    RandBitsBounded w verifyProgram (State.init (encode A B C)) T (randomBits n) := by
  obtain ⟨y₁, ⟨t₁, ht₁, he₁⟩, hframe₁⟩ := setupCode_spec A B C hw
  obtain ⟨y₂, ⟨t₂, ht₂, he₂⟩, hframe₂⟩ := findModulusCode_spec_frame A B C y₁ hframe₁ hw
  obtain ⟨ms, hms, hqs, hsups, -⟩ := sampleSeedCode_law hw hframe₂
  let tailCode : Code .standard 28 := ram[⟪genPoweringVecCode⟫; ⟪checkVecCode⟫]
  have htail (z₁ : Data 28 × ℕ) (hz₁ : z₁ ∈ ms.support) :=
    let ⟨⟨hyf, hyseed⟩, _⟩ := hsups z₁ hz₁
    tailCode_exec A B C hw z₁.1 hyf hyseed
  let cont (z₁ : Data 28 × ℕ) : ProbComp (Data 28 × ℕ) := do
    let z₂ ← codeComp w tailCode z₁.1
    pure (z₂.1, z₁.2 + z₂.2)
  let ml : ProbComp (Data 28 × ℕ) := ms >>= cont
  have hml : ExecRand w (ram[⟪sampleSeedCode⟫; ⟪tailCode⟫]) y₂ ml :=
    ExecRand.seq hms fun z₁ hz₁ => (htail z₁ hz₁).1
  have hseq : ExecRand w verifyCode (Data.init (encode A B C))
      ((fun z => (z.1, t₁ + (t₂ + z.2))) <$> ml) := by
    simpa only [verifyCode, Functor.map_map] using he₁.seqRand (he₂.seqRand hml)
  have hrun := hseq.runRand_program allOk (T := T) fun z hz => by
    obtain ⟨z₀, hz₀, rfl⟩ := Cslib.OracleComp.mem_supportWith_map_iff.mp hz
    obtain ⟨z₁, hz₁, hz₂⟩ := Cslib.OracleComp.mem_supportWith_bind_iff.mp hz₀
    obtain ⟨z₂, hz₂_mem, hz₂_eq⟩ := Cslib.OracleComp.mem_supportWith_bind_iff.mp hz₂
    have hpair := Cslib.OracleComp.eq_of_mem_supportWith_pure hz₂_eq
    subst hpair
    have ht_s := (hsups z₁ hz₁).2
    obtain ⟨w₂, t_tail, ht_tail, hcode⟩ := (htail z₁ hz₁).2
    rw [hcode] at hz₂_mem
    have hz₂_eq' := Cslib.OracleComp.eq_of_mem_supportWith_pure hz₂_mem
    subst hz₂_eq'
    unfold verifyTime at hT; dsimp only at hT; omega
  have hsat_ms : Cslib.OracleComp.QueriesSatisfy (· = 1) ms :=
    hms.queriesSatisfy_eq_of_usesRandSrc hframe₂.one_eq (by decide) (by decide)
  have hcost_ms : Cslib.OracleComp.IsCostBounded unifBitCost ms (randomBits n) := by
    have hmul := Cslib.OracleComp.IsQueryBounded.isCostBounded_mul
      (cost := unifBitCost) (c := 1) (p := (· = 1)) hqs hsat_ms
      fun u hu => by subst hu; decide
    simpa only [Nat.mul_one, randomBits] using hmul
  have hcost_ml : Cslib.OracleComp.IsCostBounded unifBitCost ml (randomBits n) := by
    have hbind := Cslib.OracleComp.IsCostBounded.bind_on_support (next := cont) hcost_ms
      fun z₁ hz₁ => by
        obtain ⟨w₂, t_tail, _, hcode⟩ := (htail z₁ hz₁).2
        change Cslib.OracleComp.IsCostBounded unifBitCost
          (do let z₂ ← codeComp w tailCode z₁.1; pure (z₂.1, z₁.2 + z₂.2)) 0
        rw [hcode]
        exact (Cslib.OracleComp.IsCostBounded.pure _ 0).bind fun _ => .pure _ 0
    simpa only [Nat.add_zero] using hbind
  rw [RandBitsBounded, verifyProgram, State.init, hrun, Functor.map_map,
    Cslib.OracleComp.isCostBounded_map_iff]
  exact hcost_ml

/-- **Exact distributional law of `verifyProgram`:** at any word width `w` with
`Fits w (wordBound n)` and fuel `T ≥ verifyTime n`, `verifyProgram` halts cleanly on every path,
makes at most `randomBits n = 2 * degree n` `rand` calls (`2 * degree n` entropy bits), and its
halting acceptance bit has the exact distribution of the AGHP powering Freivalds check. -/
theorem verifyProgram_law {w n T : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (hw : Fits w (wordBound n)) (hT : verifyTime n ≤ T) :
    RandHaltsWithin w verifyProgram (State.init (encode A B C)) T ∧
      RandCallsBounded w verifyProgram (State.init (encode A B C)) T (randomBits n) ∧
      RandBitsBounded w verifyProgram (State.init (encode A B C)) T (randomBits n) ∧
      (evalRand w verifyProgram T (State.init (encode A B C))).map RandCfg.accepts =
        (PMF.uniformOfFintype (BitString (2 * degree n))).map fun σ =>
          check A B C (bit ∘ poweringBits (BinaryField.equivBits (degree_ne_zero n)) n σ) := by
  have hT' : verifyTime n - 2 + 1 ≤ T := by
    unfold verifyTime at hT ⊢; dsimp only at hT ⊢; omega
  have hbits := randBitsBounded_verifyProgram A B C hw hT
  rw [show verifyProgram = verifyCode.program allOk from rfl] at hbits ⊢
  obtain ⟨hhalt, hcalls, -, hlaw⟩ :=
    (verifyCode_law A B C hw).program allOk (T' := T) hT' RandCfg.accepts (fun _ _ => rfl)
  exact ⟨hhalt, hcalls, hbits, hlaw⟩

/-- **Derandomized Freivalds' verifier on the randomized Word RAM**
([ODonnell2014, §6.6, Exercise 6.25(b), p. 166]): on `n × n` matrices `A, B, C` over `ZMod 2`,
at any word width `w` with `Fits w (wordBound n)` (`O(log n)` bits) and fuel `T ≥ verifyTime n`
(`O(n²)` instructions by `verifyTime_le`), `verifyProgram`:

1. halts cleanly within `T` instructions on every path;
2. uses at most `randomBits n = 2 * (Nat.log 2 (3 * n) + 1) = O(log n)` `rand` calls and entropy
   bits;
3. accepts with probability `1` when `A * B = C`;
4. accepts with probability at most `2 / 3` when `A * B ≠ C`. -/
theorem verifyProgram_spec {w n T : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (hw : Fits w (wordBound n)) (hT : verifyTime n ≤ T) :
    RandHaltsWithin w verifyProgram (State.init (encode A B C)) T ∧
      RandCallsBounded w verifyProgram (State.init (encode A B C)) T (randomBits n) ∧
      RandBitsBounded w verifyProgram (State.init (encode A B C)) T (randomBits n) ∧
      (A * B = C →
        (evalRand w verifyProgram T (State.init (encode A B C))).map RandCfg.accepts =
          PMF.pure true) ∧
      (A * B ≠ C →
        ((evalRand w verifyProgram T (State.init (encode A B C))).map RandCfg.accepts) true ≤
          2 / 3) := by
  obtain ⟨hhalt, hcalls, hbits, hlaw⟩ := verifyProgram_law A B C hw hT
  refine ⟨hhalt, hcalls, hbits, fun heq => ?_, fun hne => ?_⟩
  · rw [hlaw]
    simp only [check_eq_decide, heq, decide_true]
    exact PMF.map_const _ _
  · rw [hlaw]
    exact powering_accept_le_two_thirds hne

end Cslib.Algorithms.WordRAM.FreivaldsSmallBias
