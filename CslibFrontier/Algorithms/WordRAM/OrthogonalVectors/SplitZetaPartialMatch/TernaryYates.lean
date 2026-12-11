/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Basic
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Radix
public import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split-ternary-zeta preprocessing: mixed-radix scatter and ternary Yates butterfly

Implements and verifies the preprocessing phase of the split-ternary-zeta `#PartialMatch`
Word-RAM solver:

1. **Mixed-radix butterfly arithmetic:** maps each pass index `p < (3 ^ d₁ * 2 ^ d₂) / 3` to the
   three-way butterfly triple `(ternIdx0, ternIdx1, ternIdx2)` for digit `0`, `1`, and `⋆` (`2`)
   at ternary coordinate `pass < d₁`.
2. **Pass invariant (`MatchesSplitPass`):** a `Prop`-valued `structure` recording that the low
   `pass` ternary digits may hold wildcards (`2`), higher ternary digits `< d₁` hold only exact
   bits `< 2`, and the `d₂` low binary coordinates match `x` exactly.
3. **Word-RAM scatter and ternary Yates passes:** `pmScatterBody`, `pmTernPassBody`, and
   `pmTernOuterStep`, together with `Realizes .exact` certificates and the combined
   `pmScatter_ternYates_spec` invariant.

## Main definitions

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal.symCodeNat`: encodes `WildcardSym` as
  `0, 1, 2`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal.MatchesSplitPass`: mixed-radix table entry
  invariant after `pass` ternary wildcard passes.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal.pmScatterBody`, `pmTernOuterStep`:
  database scatter and ternary butterfly Word-RAM subroutines.

## Implementation notes

* `MatchesSplitPass` and all safety predicates (`PMScatterBodySafe`, `PMTernPassBodySafe`,
  `PMTernOuterStepSafe`) are `Prop`-valued `structure`s with named fields, avoiding positional
  `∧`-projection chains in butterfly and realization proofs.
* `ternIdx1_eq` and `ternIdx2_eq` provide direct definitional rewrite rules for butterfly offsets.
-/

public section

namespace Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal

open Cslib.BitString Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.FramedLoop

/-! ## 1. Wildcard codes, ternary butterfly indexing, and `MatchesSplitPass` -/

/-- Numeric code for a `WildcardSym` (`0 ↦ 0`, `1 ↦ 1`, `⋆ ↦ 2`). -/
@[expose] def symCodeNat : WildcardSym → ℕ
  | .zero => 0
  | .one => 1
  | .star => 2

/-- Every numeric wildcard code is strictly below `3`. -/
theorem symCodeNat_lt_three (s : WildcardSym) : symCodeNat s < 3 := by
  cases s <;> decide

/-- Index of the `0`-branch cell for triple `p` at ternary butterfly stride `step`. -/
@[local wram_arith] def ternIdx0 (step p : ℕ) : ℕ :=
  (p / step) * (3 * step) + p % step

@[local wram_arith] private def ternIdx1 (step p : ℕ) : ℕ :=
  ternIdx0 step p + step

@[local wram_arith] private def ternIdx2 (step p : ℕ) : ℕ :=
  ternIdx0 step p + 2 * step

private theorem ternIdx1_eq (step p : ℕ) : ternIdx1 step p = ternIdx0 step p + 1 * step := by
  simp [ternIdx1]

private theorem ternIdx2_eq (step p : ℕ) : ternIdx2 step p = ternIdx0 step p + 2 * step :=
  rfl

private theorem ternIdx_eq_block (step p t : ℕ) :
    ternIdx0 step p + t * step = step * (3 * (p / step) + t) + p % step := by
  unfold ternIdx0
  ring

private theorem ternIdx2_lt_table {d1 d2 pass p : ℕ} (hpass : pass < d1)
    (hp : p < (3 ^ d1 * 2 ^ d2) / 3) :
    ternIdx2 (3 ^ pass * 2 ^ d2) p < 3 ^ d1 * 2 ^ d2 := by
  set step := 3 ^ pass * 2 ^ d2
  have hstep_pos : 0 < step := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hpow_d1 : 3 ^ d1 = 3 * 3 ^ (d1 - 1) := by
    calc 3 ^ d1 = 3 ^ ((d1 - 1) + 1) := by
          congr 1
          omega
      _ = 3 * 3 ^ (d1 - 1) := pow_succ' 3 (d1 - 1)
  have htbl_eq : 3 ^ d1 * 2 ^ d2 = 3 * (3 ^ (d1 - 1) * 2 ^ d2) := by
    rw [hpow_d1]
    ring
  have hpow_split : 3 ^ (d1 - 1) = 3 ^ pass * 3 ^ (d1 - 1 - pass) := by
    calc 3 ^ (d1 - 1) = 3 ^ (pass + (d1 - 1 - pass)) := by
          congr 1
          omega
      _ = 3 ^ pass * 3 ^ (d1 - 1 - pass) := pow_add 3 pass (d1 - 1 - pass)
  have hthird : (3 ^ d1 * 2 ^ d2) / 3 = step * 3 ^ (d1 - 1 - pass) := by
    rw [htbl_eq, Nat.mul_div_right _ (by decide), hpow_split]
    dsimp [step]
    ring
  have hq : p / step < 3 ^ (d1 - 1 - pass) :=
    Nat.div_lt_of_lt_mul (by rwa [← hthird])
  have hrem : p % step < step := Nat.mod_lt p hstep_pos
  have hfull : step * (3 * 3 ^ (d1 - 1 - pass)) = 3 ^ d1 * 2 ^ d2 := by
    rw [htbl_eq, ← Nat.mul_div_right (3 ^ (d1 - 1) * 2 ^ d2) (by decide : 0 < 3), ← htbl_eq,
      hthird]
    ring
  have hle : step * (3 * (p / step) + 3) ≤ 3 ^ d1 * 2 ^ d2 := by
    rw [← hfull]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [ternIdx2_eq, ternIdx_eq_block]
  have hsplit_step : step * (3 * (p / step) + 3) = step * (3 * (p / step) + 2) + step := by ring
  dsimp only [step] at *
  linarith

private theorem ternDigit_block {pass q u t : ℕ} (hu : u < 3 ^ pass) (ht : t < 3) (r : ℕ) :
    ((3 ^ pass * (3 * q + t) + u) / 3 ^ r) % 3 =
      if r < pass then (u / 3 ^ r) % 3
      else if r = pass then t
      else (q / 3 ^ (r - pass - 1)) % 3 := by
  split_ifs with hlt heq
  · have hsplit : 3 ^ pass = 3 * 3 ^ (pass - 1 - r) * 3 ^ r := by
      calc 3 ^ pass = 3 ^ (1 + (pass - 1 - r) + r) := by
            congr 1
            omega
        _ = 3 ^ 1 * 3 ^ (pass - 1 - r) * 3 ^ r := by rw [pow_add, pow_add]
        _ = 3 * 3 ^ (pass - 1 - r) * 3 ^ r := by rw [pow_one]
    have hrew : 3 ^ pass * (3 * q + t) + u =
        u + ((3 * q + t) * 3 ^ (pass - 1 - r) * 3) * 3 ^ r := by
      rw [hsplit]
      ring
    rw [hrew, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_right]
  · subst heq
    have hcomm1 : 3 ^ r * (3 * q + t) + u = u + (3 * q + t) * 3 ^ r := by ring
    have hcomm2 : 3 * q + t = t + q * 3 := by ring
    rw [hcomm1, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hu, zero_add,
      hcomm2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  · have hsplit : 3 ^ r = 3 ^ pass * (3 * 3 ^ (r - pass - 1)) := by
      calc 3 ^ r = 3 ^ (pass + (1 + (r - pass - 1))) := by
            congr 1
            omega
        _ = 3 ^ pass * (3 ^ 1 * 3 ^ (r - pass - 1)) := by rw [pow_add, pow_add]
        _ = 3 ^ pass * (3 * 3 ^ (r - pass - 1)) := by rw [pow_one]
    have hcomm1 : 3 ^ pass * (3 * q + t) + u = u + (3 * q + t) * 3 ^ pass := by ring
    have hcomm2 : 3 * q + t = t + q * 3 := by ring
    rw [hsplit, ← Nat.div_div_eq_div_mul, hcomm1,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hu, zero_add,
      ← Nat.div_div_eq_div_mul, hcomm2, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt ht,
      zero_add]

private theorem ternIdx_mod_div_pow2 (d2 pass p t : ℕ) :
    (ternIdx0 (3 ^ pass * 2 ^ d2) p + t * (3 ^ pass * 2 ^ d2)) % 2 ^ d2 =
      (p % (3 ^ pass * 2 ^ d2)) % 2 ^ d2 ∧
    (ternIdx0 (3 ^ pass * 2 ^ d2) p + t * (3 ^ pass * 2 ^ d2)) / 2 ^ d2 =
      3 ^ pass * (3 * (p / (3 ^ pass * 2 ^ d2)) + t) + (p % (3 ^ pass * 2 ^ d2)) / 2 ^ d2 ∧
    (p % (3 ^ pass * 2 ^ d2)) / 2 ^ d2 < 3 ^ pass := by
  set step := 3 ^ pass * 2 ^ d2
  have hp2 : 0 < 2 ^ d2 := Nat.two_pow_pos d2
  have hstep_pos : 0 < step := Nat.mul_pos (Nat.pow_pos (by decide)) hp2
  have hrem_lt : p % step < 3 ^ pass * 2 ^ d2 := Nat.mod_lt p hstep_pos
  have heq : ternIdx0 step p + t * step =
      (p % step) + (3 ^ pass * (3 * (p / step) + t)) * 2 ^ d2 := by
    rw [ternIdx_eq_block]
    dsimp only [step]
    ring
  refine ⟨?_, ?_, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  · rw [heq, Nat.add_mul_mod_self_right]
  · rw [heq, Nat.add_mul_div_right _ _ hp2, add_comm]

private theorem exists_ternIdx2_iff {d1 d2 pass idx : ℕ} (hpass : pass < d1)
    (hidx : idx < 3 ^ d1 * 2 ^ d2) :
    (∃ p < (3 ^ d1 * 2 ^ d2) / 3, ternIdx2 (3 ^ pass * 2 ^ d2) p = idx) ↔
      ((idx / 2 ^ d2) / 3 ^ pass) % 3 = 2 := by
  set step := 3 ^ pass * 2 ^ d2
  have hp2 : 0 < 2 ^ d2 := Nat.two_pow_pos d2
  have hp3 : 0 < 3 ^ pass := Nat.pow_pos (by decide)
  have hstep_pos : 0 < step := Nat.mul_pos hp3 hp2
  constructor
  · rintro ⟨p, _, rfl⟩
    obtain ⟨_, hdiv, hu_lt⟩ := ternIdx_mod_div_pow2 d2 pass p 2
    change (((ternIdx0 step p + 2 * step) / 2 ^ d2) / 3 ^ pass) % 3 = 2
    rw [hdiv, ternDigit_block hu_lt (by decide) pass]
    simp
  · intro hdig
    -- Decompose `idx = alpha * 2 ^ d2 + beta` and split `alpha` at ternary digit `pass`.
    let alpha := idx / 2 ^ d2
    let beta := idx % 2 ^ d2
    have hidx_eq : 2 ^ d2 * alpha + beta = idx := Nat.div_add_mod idx (2 ^ d2)
    have hbeta_lt : beta < 2 ^ d2 := Nat.mod_lt idx hp2
    have halpha_lt : alpha < 3 ^ d1 :=
      Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    let b := alpha / 3 ^ pass
    let u := alpha % 3 ^ pass
    have halpha_eq : 3 ^ pass * b + u = alpha := Nat.div_add_mod alpha (3 ^ pass)
    have hu_lt : u < 3 ^ pass := Nat.mod_lt alpha hp3
    let q := b / 3
    have hb_eq : b = 3 * q + 2 := by
      have : b % 3 = 2 := hdig
      omega
    have hpow_split : 3 ^ pass * (3 * 3 ^ (d1 - 1 - pass)) = 3 ^ d1 := by
      calc 3 ^ pass * (3 * 3 ^ (d1 - 1 - pass))
          = 3 ^ (pass + (1 + (d1 - 1 - pass))) := by
            rw [pow_add, pow_add, pow_one]
        _ = 3 ^ d1 := by
            congr 1
            omega
    have hb_lt : b < 3 * 3 ^ (d1 - 1 - pass) :=
      Nat.div_lt_of_lt_mul (by rwa [hpow_split])
    have hq_lt : q < 3 ^ (d1 - 1 - pass) := by omega
    let low := u * 2 ^ d2 + beta
    have hlow_lt : low < step := by
      dsimp [low, step]
      have hmul : (u + 1) * 2 ^ d2 ≤ 3 ^ pass * 2 ^ d2 := Nat.mul_le_mul_right _ hu_lt
      have hexp : (u + 1) * 2 ^ d2 = u * 2 ^ d2 + 2 ^ d2 := by ring
      linarith
    -- Reassemble the preimage `p = q * step + low`.
    refine ⟨q * step + low, ?_, ?_⟩
    · have htbl_eq : 3 ^ d1 * 2 ^ d2 = 3 * (step * 3 ^ (d1 - 1 - pass)) := by
        dsimp [step]
        calc 3 ^ d1 * 2 ^ d2 = (3 ^ pass * (3 * 3 ^ (d1 - 1 - pass))) * 2 ^ d2 := by
              rw [hpow_split]
          _ = 3 * (3 ^ pass * 2 ^ d2 * 3 ^ (d1 - 1 - pass)) := by ring
      rw [htbl_eq, Nat.mul_div_right _ (by decide)]
      have hmul : (q + 1) * step ≤ 3 ^ (d1 - 1 - pass) * step := Nat.mul_le_mul_right _ hq_lt
      have h1 : (q + 1) * step = q * step + step := by ring
      have h2 : 3 ^ (d1 - 1 - pass) * step = step * 3 ^ (d1 - 1 - pass) := by ring
      linarith
    · have hp_div : (q * step + low) / step = q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hstep_pos, Nat.div_eq_of_lt hlow_lt, zero_add]
      have hp_mod : (q * step + low) % step = low := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlow_lt]
      rw [ternIdx2_eq, ternIdx_eq_block, hp_div, hp_mod]
      dsimp [step, low]
      calc 3 ^ pass * 2 ^ d2 * (3 * q + 2) + (u * 2 ^ d2 + beta)
          = 2 ^ d2 * (3 ^ pass * b + u) + beta := by
            rw [hb_eq]
            ring
        _ = idx := by rw [halpha_eq, hidx_eq]

/-- Mixed-radix table invariant after `pass` ternary wildcard passes: coordinates `k ∈ [pass, d1)`
hold exact bits `< 2`, coordinates `k < d1` match `x` whenever not wildcard (`2`), and the low
`d2` binary coordinates agree with `x` at offsets `d1 + j`. -/
structure MatchesSplitPass (d1 d2 pass idx : ℕ) (x : List Bool) : Prop where
  /-- Unprocessed ternary digits `k ∈ [pass, d1)` are non-wildcard (`< 2`). -/
  noStarTail : ∀ k, pass ≤ k → k < d1 → ((idx / 2 ^ d2) / 3 ^ k) % 3 < 2
  /-- Every ternary coordinate `k < d1` is either wildcard (`2`) or equals `x_k`. -/
  leftMatches : ∀ k < d1, ((idx / 2 ^ d2) / 3 ^ k) % 3 = 2 ∨
    (x.getD k false).toNat = ((idx / 2 ^ d2) / 3 ^ k) % 3
  /-- Every binary coordinate `j < d2` matches `x_{d1 + j}` exactly. -/
  rightMatches : ∀ j < d2, (x.getD (d1 + j) false).toNat = ((idx % 2 ^ d2) / 2 ^ j) % 2

instance (d1 d2 pass idx : ℕ) (x : List Bool) : Decidable (MatchesSplitPass d1 d2 pass idx x) :=
  decidable_of_iff
    ((∀ k, pass ≤ k → k < d1 → ((idx / 2 ^ d2) / 3 ^ k) % 3 < 2) ∧
      (∀ k < d1, ((idx / 2 ^ d2) / 3 ^ k) % 3 = 2 ∨
        (x.getD k false).toNat = ((idx / 2 ^ d2) / 3 ^ k) % 3) ∧
      (∀ j < d2, (x.getD (d1 + j) false).toNat = ((idx % 2 ^ d2) / 2 ^ j) % 2))
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun h => ⟨h.noStarTail, h.leftMatches, h.rightMatches⟩⟩

/-! ## 2. Word-RAM subroutines and `Realizes` certificates -/

/-- Environment for database scatter (`pmScatterBody`). -/
structure PMScatterEnv where
  /-- Effective dimension `d = d1 + d2`. -/
  d : ℕ
  /-- Number of ternary-zeta left coordinates. -/
  d1 : ℕ
  /-- Number of binary right coordinates. -/
  d2 : ℕ
  /-- Base address of the flat database vector block. -/
  dataBase : ℕ
  /-- Precomputed `2 ^ d2`. -/
  pow2D2 : ℕ
  /-- Base address of the `3 ^ d1 * 2 ^ d2` frequency table. -/
  baseG : ℕ

/-- Word encoding of `PMScatterEnv`. -/
word_enc_structure encPMScatterEnv : PMScatterEnv where
  d : wordWords, d1 : wordWords, d2 : wordWords, dataBase : wordWords,
  pow2D2 : wordWords, baseG : wordWords

instance : WordEncoding PMScatterEnv := ⟨6, encPMScatterEnv⟩

/-- Scatter database vector `i` into its mixed-radix cell `baseG + ternX * 2 ^ d2 + binX`. -/
def pmScatterBody (x : PMScatterEnv × ℕ) : Memory.Prog Unit := do
  let env := Prod.fst x
  let i := Prod.snd x
  let _ ← Memory.read 0
  let vecBase ← pure (env.dataBase + i * env.d)
  let ternX ← radixEncodeProg ⟨3, env.d1, vecBase⟩
  let rightBase ← pure (vecBase + env.d1)
  let binX ← radixEncodeProg ⟨2, env.d2, rightBase⟩
  let cell ← pure (env.baseG + (ternX * env.pow2D2 + binX))
  let cur ← Memory.read cell
  Memory.write cell (cur + 1)

/-- Ternary left-half index computed by the first `radixEncodeProg` call in `pmScatterBody`. -/
abbrev pmScatterTernX (x : PMScatterEnv × ℕ) (s : Memory.State) : ℕ :=
  (Memory.spec 0).clientResult s (radixEncodeProg ⟨3, x.1.d1, x.1.dataBase + x.2 * x.1.d⟩)

/-- Memory state after the left-half `radixEncodeProg` call in `pmScatterBody`. -/
abbrev pmScatterS1 (x : PMScatterEnv × ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState s (radixEncodeProg ⟨3, x.1.d1, x.1.dataBase + x.2 * x.1.d⟩)

/-- Binary right-half index computed by the second `radixEncodeProg` call in `pmScatterBody`. -/
abbrev pmScatterBinX (x : PMScatterEnv × ℕ) (s : Memory.State) : ℕ :=
  (Memory.spec 0).clientResult (pmScatterS1 x s)
    (radixEncodeProg ⟨2, x.1.d2, x.1.dataBase + x.2 * x.1.d + x.1.d1⟩)

/-- Memory state after both `radixEncodeProg` calls in `pmScatterBody`. -/
abbrev pmScatterS2 (x : PMScatterEnv × ℕ) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (pmScatterS1 x s)
    (radixEncodeProg ⟨2, x.1.d2, x.1.dataBase + x.2 * x.1.d + x.1.d1⟩)

/-- Word-width safety for one iteration of `pmScatterBody`. -/
structure PMScatterBodySafe (w : ℕ) (x : PMScatterEnv × ℕ) (s : Memory.State) : Prop where
  /-- The radix base `3` fits in a word. -/
  fitsThree : Fits w 3
  /-- The right-half start address fits in a word. -/
  rightBaseFits : Fits w (x.1.dataBase + x.2 * x.1.d + x.1.d1)
  /-- Packing the `d1` left bits in base `3` is word-safe. -/
  leftRadixSafe : RadixEncodeSafe w ⟨3, x.1.d1, x.1.dataBase + x.2 * x.1.d⟩ s
  /-- Packing the `d2` right bits in base `2` is word-safe. -/
  rightRadixSafe : RadixEncodeSafe w
    ⟨2, x.1.d2, x.1.dataBase + x.2 * x.1.d + x.1.d1⟩ (pmScatterS1 x s)
  /-- Target table cell address fits in a word. -/
  cellFits : Fits w (x.1.baseG + (pmScatterTernX x s * x.1.pow2D2 + pmScatterBinX x s))
  /-- Incremented frequency count fits in a word. -/
  incFits : Fits w ((pmScatterS2 x s).mem
    (x.1.baseG + (pmScatterTernX x s * x.1.pow2D2 + pmScatterBinX x s)) + 1)

private theorem pmScatterBody_realizes :
    Realizes .exact pmScatterBody WordEncoding.encode WordEncoding.encode
      PMScatterBodySafe (fun _ _ => 0) := by
  unfold pmScatterBody
  realize [radixEncodeProg_realizes]
  all_goals
    first
    | exact h.fitsThree
    | exact h.fitsThree.of_le (by omega)
    | exact h.rightBaseFits
    | exact h.rightBaseFits.of_le (Nat.le_add_right _ _)
    | exact h.leftRadixSafe
    | exact h.rightRadixSafe
    | exact h.cellFits
    | exact h.incFits

/-- Exact-basis realization certificate for `forRangeProg pmScatterBody`. -/
theorem forRangeProg_pmScatterBody_realizes :
    Realizes .exact (fun p : PMScatterEnv × ℕ => forRangeProg pmScatterBody p.1 p.2)
      (appendWords encPMScatterEnv wordWords) WordEncoding.encode
      (fun w p s => forRangeSafe pmScatterBody PMScatterBodySafe w p.1 p.2 s)
      (fun _ _ => 0) :=
  realizes_forRangeProg pmScatterBody_realizes (fun _ _ => by prog_cost [pmScatterBody])

/-- Pair of a base address and stride, shared by ternary butterfly and suffix-shift loops. -/
structure BaseStepEnv where
  /-- Base memory address of the array. -/
  baseF : ℕ
  /-- Step or stride value. -/
  step : ℕ

/-- Word encoding of `BaseStepEnv`. -/
word_enc_structure encBaseStepEnv : BaseStepEnv where
  baseF : wordWords, step : wordWords

instance : WordEncoding BaseStepEnv := ⟨2, encBaseStepEnv⟩

/-- Environment for the outer ternary butterfly loop (`pmTernOuterStep`). -/
structure BaseHalfEnv where
  /-- Base memory address of the mixed-radix table. -/
  baseF : ℕ
  /-- Number of triples `(3 ^ d1 * 2 ^ d2) / 3` updated per pass. -/
  half : ℕ

/-- Word encoding of `BaseHalfEnv`. -/
word_enc_structure encBaseHalfEnv : BaseHalfEnv where
  baseF : wordWords, half : wordWords

instance : WordEncoding BaseHalfEnv := ⟨2, encBaseHalfEnv⟩

/-- Butterfly step `p` of a single ternary pass: write `G[a2] := G[a0] + G[a1]`. -/
def pmTernPassBody (x : BaseStepEnv × ℕ) : Memory.Prog Unit := do
  let env := Prod.fst x
  let p := Prod.snd x
  let a0 ← pure (env.baseF + ternIdx0 env.step p)
  let a1 ← pure (a0 + env.step)
  let a2 ← pure (a1 + env.step)
  let v0 ← Memory.read a0
  let v1 ← Memory.read a1
  Memory.write a2 (v0 + v1)

/-- Word-width safety for one ternary butterfly triple update (`pmTernPassBody`). -/
structure PMTernPassBodySafe (w : ℕ) (x : BaseStepEnv × ℕ) (s : Memory.State) : Prop where
  /-- Current butterfly stride is nonzero. -/
  stepNeZero : x.1.step ≠ 0
  /-- Triple stride `3 * step` fits in a word. -/
  threeStepFits : Fits w (3 * x.1.step)
  /-- Wildcard destination cell address fits in a word. -/
  addr2Fits : Fits w (x.1.baseF + ternIdx0 x.1.step x.2 + x.1.step + x.1.step)
  /-- Sum of the `0`-branch and `1`-branch counts fits in a word. -/
  sumFits : Fits w (s.mem (x.1.baseF + ternIdx0 x.1.step x.2) +
    s.mem (x.1.baseF + ternIdx0 x.1.step x.2 + x.1.step))

private theorem pmTernPassBody_realizes :
    Realizes .exact pmTernPassBody WordEncoding.encode WordEncoding.encode
      PMTernPassBodySafe (fun _ _ => 0) := by
  unfold pmTernPassBody ternIdx0
  realize
  all_goals
    first
    | exact h.stepNeZero
    | exact h.threeStepFits
    | exact h.addr2Fits
    | exact h.addr2Fits.of_le (Nat.le_add_right _ _)
    | exact h.addr2Fits.of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    | exact h.sumFits

/-- One full ternary wildcard pass at stride `x.2`, returning the next stride `3 * x.2`. -/
def pmTernOuterStep (x : BaseHalfEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let step := Prod.snd x
  let _ ← Memory.read 0
  forRangeProg pmTernPassBody ⟨env.baseF, step⟩ env.half
  pure (3 * step)

/-- Word-width safety for one outer ternary butterfly pass (`pmTernOuterStep`). -/
structure PMTernOuterStepSafe (w : ℕ) (x : BaseHalfEnv × ℕ) (s : Memory.State) : Prop where
  /-- The multiplier `3` fits in a word. -/
  fitsThree : Fits w 3
  /-- Every inner triple update in the pass is word-safe. -/
  passSafe : forRangeSafe pmTernPassBody PMTernPassBodySafe w ⟨x.1.baseF, x.2⟩ x.1.half s
  /-- The updated stride `3 * step` fits in a word. -/
  nextStepFits : Fits w (3 * x.2)

/-- Exact-basis realization certificate for `pmTernOuterStep`. -/
theorem pmTernOuterStep_realizes :
    Realizes .exact pmTernOuterStep (appendWords encBaseHalfEnv wordWords) wordWords
      PMTernOuterStepSafe (fun _ _ => 0) := by
  unfold pmTernOuterStep
  realize [realizes_forRangeProg pmTernPassBody_realizes
    (fun _ _ => by prog_cost [pmTernPassBody])]
  · exact h.passSafe
  · exact h.nextStepFits

/-! ## 3. `FramedTriple` specifications for scatter and ternary Yates passes -/

private theorem matchesSplitPass_zero_iff {d1 d2 idx : ℕ} (hidx : idx < 3 ^ d1 * 2 ^ d2)
    (x : List Bool) :
    MatchesSplitPass d1 d2 0 idx x ↔
      packRadix 3 d1 (fun k => (x.getD k false).toNat) * 2 ^ d2 +
        packRadix 2 d2 (fun j => (x.getD (d1 + j) false).toNat) = idx := by
  have hp2_pos : 0 < 2 ^ d2 := Nat.two_pow_pos d2
  let tx := packRadix 3 d1 (fun k => (x.getD k false).toNat)
  let bx := packRadix 2 d2 (fun j => (x.getD (d1 + j) false).toNat)
  have hbx_lt : bx < 2 ^ d2 := packRadix_lt _ fun j _ => by cases x.getD (d1 + j) false <;> decide
  have hidx_div_lt : idx / 2 ^ d2 < 3 ^ d1 :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hidx)
  have hidx_mod_lt : idx % 2 ^ d2 < 2 ^ d2 := Nat.mod_lt idx hp2_pos
  have hpair_eq : tx * 2 ^ d2 + bx = idx ↔ tx = idx / 2 ^ d2 ∧ bx = idx % 2 ^ d2 := by
    constructor
    · rintro rfl
      rw [Nat.add_comm (tx * 2 ^ d2) bx, Nat.add_mul_div_right _ _ hp2_pos,
        Nat.div_eq_of_lt hbx_lt, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbx_lt]
      exact ⟨rfl, rfl⟩
    · rintro ⟨htx, hbx⟩
      rw [htx, hbx]
      have hdm := Nat.div_add_mod idx (2 ^ d2)
      have hcomm : (idx / 2 ^ d2) * 2 ^ d2 = 2 ^ d2 * (idx / 2 ^ d2) := by ring
      linarith
  rw [hpair_eq,
    packRadix_eq_iff_digits (by decide) (fun k _ => by cases x.getD k false <;> decide) hidx_div_lt,
    packRadix_eq_iff_digits (by decide) (fun j _ => by cases x.getD (d1 + j) false <;> decide)
      hidx_mod_lt]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, h.rightMatches⟩
    rcases h.leftMatches k hk with h2 | heq
    · have := h.noStarTail k (Nat.zero_le k) hk
      omega
    · exact heq
  · rintro ⟨hleft, hright⟩
    refine ⟨fun k _ hk => ?_, fun k hk => Or.inr (hleft k hk), hright⟩
    rw [← hleft k hk]
    cases x.getD k false <;> decide

private theorem pmScatter_spec (db : List (List Bool)) (d d1 d2 dataBase baseG : ℕ)
    (hd_eq : d1 + d2 = d) {w : ℕ} (s₅ : Memory.State)
    (hfr_G : baseG + 3 ^ d1 * 2 ^ d2 ≤ s₅.frontier)
    (hdata_lt : dataBase + db.length * d ≤ baseG)
    (hzero : ∀ idx < 3 ^ d1 * 2 ^ d2, s₅.mem (baseG + idx) = 0)
    (hmem_db : ∀ i (hi : i < db.length), ∀ k < d,
      s₅.mem (dataBase + i * d + k) = (db[i].getD k false).toNat)
    (hfit_3 : Fits w 3) (hfit_G : Fits w (baseG + 3 ^ d1 * 2 ^ d2))
    (hfit_n2 : Fits w (db.length + 2)) :
    forRangeSafe pmScatterBody PMScatterBodySafe w
      ⟨d, d1, d2, dataBase, 2 ^ d2, baseG⟩ db.length s₅ ∧
      Memory.FramedTriple w s₅
        (forRangeProg pmScatterBody ⟨d, d1, d2, dataBase, 2 ^ d2, baseG⟩ db.length)
        ((d + 3) * db.length) (Set.Ico baseG (baseG + 3 ^ d1 * 2 ^ d2)) fun _ t =>
          t.frontier = s₅.frontier ∧
          ∀ idx < 3 ^ d1 * 2 ^ d2, t.mem (baseG + idx) =
            db.countP fun x => decide (MatchesSplitPass d1 d2 0 idx x) := by
  set tableSize := 3 ^ d1 * 2 ^ d2
  have hp3_pos : 1 ≤ 3 ^ d1 := Nat.one_le_pow d1 3 (by decide)
  have hp2_pos : 1 ≤ 2 ^ d2 := Nat.one_le_two_pow
  refine forRangeProg_framed (c := d + 3)
    (fun i t => t.frontier = s₅.frontier ∧
      ∀ idx < tableSize, t.mem (baseG + idx) =
        (db.take i).countP fun x => decide (MatchesSplitPass d1 d2 0 idx x))
    ⟨rfl, fun idx hidx => by simp [hzero idx hidx]⟩
    (fun i hi t ⟨ht_fr, ht_arr⟩ ⟨_, hframe⟩ => ?_)
    fun t ⟨ht_fr, harr⟩ _ =>
      ⟨ht_fr, fun idx hidx => by rw [harr idx hidx, List.take_of_length_le le_rfl]⟩
  -- Phase 1: encode left `d1` bits in base `3` and right `d2` bits in base `2`.
  let vecBase := dataBase + i * d
  have hvec_end : vecBase + d ≤ baseG := by
    have : (i + 1) * d ≤ db.length * d := Nat.mul_le_mul_right d hi
    dsimp [vecBase]
    linarith
  have hvec_mem : ∀ k < d, t.mem (vecBase + k) = (db[i].getD k false).toNat := fun k hk => by
    rw [hframe (vecBase + k) (by region_omega) (by region_omega)]
    exact hmem_db i hi k hk
  let ternX := packRadix 3 d1 (fun k => (db[i].getD k false).toNat)
  let binX := packRadix 2 d2 (fun j => (db[i].getD (d1 + j) false).toNat)
  have hp3_le : 3 ^ d1 ≤ 3 ^ d1 * 2 ^ d2 := Nat.le_mul_of_pos_right _ hp2_pos
  have hp2_le : 2 ^ d2 ≤ 3 ^ d1 * 2 ^ d2 := Nat.le_mul_of_pos_left _ hp3_pos
  obtain ⟨hr1_safe, hr1_ft', hr1_res, hr1_st⟩ := radixEncode_from_mem (w := w) (mult := 3)
    (len := d1) (base := vecBase) (fun k => (db[i].getD k false).toNat) t (by omega)
    (by omega) (fun k hk => hvec_mem k (by omega))
    (fun k _ => by cases db[i].getD k false <;> decide) (by fits) (by fits)
  obtain ⟨hr2_safe, hr2_ft', hr2_res, hr2_st⟩ := radixEncode_from_mem (w := w) (mult := 2)
    (len := d2) (base := vecBase + d1) (fun j => (db[i].getD (d1 + j) false).toNat) t (by omega)
    (by omega)
    (fun j hj => by
      rw [Nat.add_assoc]
      exact hvec_mem _ (by omega))
    (fun j _ => by cases db[i].getD (d1 + j) false <;> decide) (by fits) (by fits)
  -- Phase 2: bound `idxX = ternX * 2 ^ d2 + binX < tableSize` and step `pmScatterBody`.
  have htern_lt : ternX < 3 ^ d1 := packRadix_lt _ fun k _ => by cases db[i].getD k false <;> decide
  have hbin_lt : binX < 2 ^ d2 :=
    packRadix_lt _ fun j _ => by cases db[i].getD (d1 + j) false <;> decide
  let idxX := ternX * 2 ^ d2 + binX
  have hidx_lt : idxX < tableSize := by
    have hmul : (ternX + 1) * 2 ^ d2 ≤ 3 ^ d1 * 2 ^ d2 := Nat.mul_le_mul_right _ htern_lt
    have hexp : (ternX + 1) * 2 ^ d2 = ternX * 2 ^ d2 + 2 ^ d2 := by ring
    dsimp [idxX, tableSize]
    linarith
  have hcur_le : t.mem (baseG + idxX) ≤ i := by
    rw [ht_arr idxX hidx_lt]
    exact List.countP_le_length.trans (by simp [hi.le])
  have hs_step : PMScatterBodySafe w (⟨d, d1, d2, dataBase, 2 ^ d2, baseG⟩, i) t := by
    constructor
    · exact hfit_3
    · dsimp only
      fits
    · exact hr1_safe
    · dsimp only [pmScatterS1]
      rw [hr1_st]
      exact hr2_safe
    · dsimp only [pmScatterTernX, pmScatterBinX, pmScatterS1]
      rw [hr1_res, hr1_st, hr2_res]
      fits
    · dsimp only [pmScatterTernX, pmScatterBinX, pmScatterS1, pmScatterS2]
      rw [hr1_res, hr1_st, hr2_res, hr2_st]
      fits
  refine ⟨hs_step, ?_⟩
  unfold pmScatterBody
  simp only [pure_bind]
  framed_walk
  refine ⟨ht_fr, fun idx hidx => ?_⟩
  dsimp only
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.countP_append,
    List.countP_singleton]
  by_cases hidx_eq : idx = idxX
  · subst hidx_eq
    rw [Function.update_self, ht_arr idxX hidx_lt,
      decide_eq_true ((matchesSplitPass_zero_iff hidx_lt _).mpr rfl)]
    simp
  · rw [Function.update_of_ne (by region_omega), ht_arr idx hidx,
      decide_eq_false (mt (matchesSplitPass_zero_iff hidx _).mp (Ne.symm hidx_eq))]
    simp

private theorem three_mul_ternStep_le {d1 d2 pass : ℕ} (hpass : pass < d1) :
    3 * (3 ^ pass * 2 ^ d2) ≤ 3 ^ d1 * 2 ^ d2 := by
  have h3 : 3 ^ (pass + 1) ≤ 3 ^ d1 := Nat.pow_le_pow_right (by decide) hpass
  rw [pow_succ'] at h3
  calc 3 * (3 ^ pass * 2 ^ d2) = (3 * 3 ^ pass) * 2 ^ d2 := by ring
    _ ≤ 3 ^ d1 * 2 ^ d2 := Nat.mul_le_mul_right _ h3

private theorem matchesSplitPass_succ_countP_ternIdx2 (db : List (List Bool))
    {d1 d2 pass p : ℕ} (hpass : pass < d1) :
    (db.countP fun x => decide (MatchesSplitPass d1 d2 (pass + 1)
        (ternIdx2 (3 ^ pass * 2 ^ d2) p) x)) =
      (db.countP fun x => decide (MatchesSplitPass d1 d2 pass
          (ternIdx0 (3 ^ pass * 2 ^ d2) p) x)) +
        (db.countP fun x => decide (MatchesSplitPass d1 d2 pass
          (ternIdx1 (3 ^ pass * 2 ^ d2) p) x)) := by
  set step := 3 ^ pass * 2 ^ d2
  -- Extract the binary low part and all ternary digits for `ternIdx0 step p + t * step`.
  have hmod_div (t : ℕ) (ht : t < 3) :
      (ternIdx0 step p + t * step) % 2 ^ d2 = p % 2 ^ d2 ∧
      ∀ r, (((ternIdx0 step p + t * step) / 2 ^ d2) / 3 ^ r) % 3 =
        if r < pass then ((p % step) / 2 ^ d2 / 3 ^ r) % 3
        else if r = pass then t
        else ((p / step) / 3 ^ (r - pass - 1)) % 3 := by
    obtain ⟨hmod, hdiv, hu_lt⟩ := ternIdx_mod_div_pow2 d2 pass p t
    exact ⟨hmod.trans (Nat.mod_mod_of_dvd p (dvd_mul_left (2 ^ d2) (3 ^ pass))), fun r => by
      rw [hdiv]
      exact ternDigit_block (q := p / step) hu_lt ht r⟩
  -- Transport between the wildcard cell `t = 2` and the exact bit cells `t ∈ {0, 1}`.
  have hstep_fwd {x : List Bool} {t : ℕ} (ht : t < 2) (hbit : (x.getD pass false).toNat = t)
      (h : MatchesSplitPass d1 d2 (pass + 1) (ternIdx2 step p) x) :
      MatchesSplitPass d1 d2 pass (ternIdx0 step p + t * step) x := by
    obtain ⟨hmod2, hdig2⟩ := hmod_div 2 (by decide)
    obtain ⟨hmodt, hdigt⟩ := hmod_div t (by omega)
    refine ⟨fun k hk1 hk2 => ?_, fun k hk => ?_, ?_⟩
    · rw [hdigt k]
      by_cases hkp : k = pass
      · subst hkp
        simp [ht]
      · have h2 := h.noStarTail k (by omega) hk2
        rw [ternIdx2_eq, hdig2 k] at h2
        simpa only [hkp, ↓reduceIte] using h2
    · rw [hdigt k]
      by_cases hkp : k = pass
      · subst hkp
        right
        simp only [lt_irrefl, ↓reduceIte]
        exact hbit
      · have h2 := h.leftMatches k hk
        rw [ternIdx2_eq, hdig2 k] at h2
        simpa only [hkp, ↓reduceIte] using h2
    · rw [hmodt, ← hmod2]
      exact h.rightMatches
  have hstep_bwd {x : List Bool} {t : ℕ} (ht : t < 2)
      (h : MatchesSplitPass d1 d2 pass (ternIdx0 step p + t * step) x) :
      MatchesSplitPass d1 d2 (pass + 1) (ternIdx2 step p) x := by
    obtain ⟨hmod2, hdig2⟩ := hmod_div 2 (by decide)
    obtain ⟨hmodt, hdigt⟩ := hmod_div t (by omega)
    refine ⟨fun k hk1 hk2 => ?_, fun k hk => ?_, ?_⟩
    · have hkp : k ≠ pass := by omega
      have ht' := h.noStarTail k (by omega) hk2
      rw [hdigt k] at ht'
      rw [ternIdx2_eq, hdig2 k]
      simpa only [hkp, ↓reduceIte] using ht'
    · rw [ternIdx2_eq, hdig2 k]
      by_cases hkp : k = pass
      · subst hkp
        left
        simp
      · have ht' := h.leftMatches k hk
        rw [hdigt k] at ht'
        simpa only [hkp, ↓reduceIte] using ht'
    · rw [ternIdx2_eq, hmod2, ← hmodt]
      exact h.rightMatches
  -- Partition matching vectors by their `pass`-th bit (`false ↦ t = 0`, `true ↦ t = 1`).
  refine countP_disjoint_or db _ _ _ (fun x _ => ⟨fun h => ?_, ?_⟩) (fun x _ => ?_)
  · cases hx : x.getD pass false
    · left
      simpa using hstep_fwd (t := 0) (by decide) (congrArg Bool.toNat hx) h
    · right
      simpa [ternIdx1] using hstep_fwd (t := 1) (by decide) (congrArg Bool.toNat hx) h
  · rintro (h0 | h1)
    · exact hstep_bwd (t := 0) (by decide) (by simpa using h0)
    · exact hstep_bwd (t := 1) (by decide) (by simpa [ternIdx1] using h1)
  · rintro ⟨h0, h1⟩
    have hc0 := h0.leftMatches pass hpass
    have hc1 := h1.leftMatches pass hpass
    have hd0 := (hmod_div 0 (by decide)).2 pass
    have hd1 := (hmod_div 1 (by decide)).2 pass
    simp only [zero_mul, add_zero, one_mul, lt_irrefl, ↓reduceIte] at hd0 hd1
    rw [hd0] at hc0
    rw [ternIdx1_eq, one_mul, hd1] at hc1
    omega

private theorem pmTernPass_spec (db : List (List Bool)) (d1 d2 baseG pass : ℕ)
    (hpass : pass < d1) {w : ℕ} (t : Memory.State)
    (ht_fr : baseG + 3 ^ d1 * 2 ^ d2 ≤ t.frontier)
    (ht_arr : ∀ idx < 3 ^ d1 * 2 ^ d2,
      t.mem (baseG + idx) = db.countP fun x => decide (MatchesSplitPass d1 d2 pass idx x))
    (hfit_G : Fits w (baseG + 3 ^ d1 * 2 ^ d2)) (hfit_db : Fits w db.length) :
    forRangeSafe pmTernPassBody PMTernPassBodySafe w
      ⟨baseG, 3 ^ pass * 2 ^ d2⟩ ((3 ^ d1 * 2 ^ d2) / 3) t ∧
      Memory.FramedTriple w t
        (forRangeProg pmTernPassBody ⟨baseG, 3 ^ pass * 2 ^ d2⟩ ((3 ^ d1 * 2 ^ d2) / 3))
        (3 * ((3 ^ d1 * 2 ^ d2) / 3)) (Set.Ico baseG (baseG + 3 ^ d1 * 2 ^ d2)) fun _ t' =>
          t'.frontier = t.frontier ∧
          ∀ idx < 3 ^ d1 * 2 ^ d2, t'.mem (baseG + idx) =
            db.countP fun x => decide (MatchesSplitPass d1 d2 (pass + 1) idx x) := by
  set step := 3 ^ pass * 2 ^ d2
  set third := (3 ^ d1 * 2 ^ d2) / 3
  have hstep_pos : 0 < step := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos d2)
  refine forRangeProg_framed
    (fun p u => u.frontier = t.frontier ∧
      ∀ idx < 3 ^ d1 * 2 ^ d2, u.mem (baseG + idx) =
        if ∃ r < p, ternIdx2 step r = idx then
          db.countP fun x => decide (MatchesSplitPass d1 d2 (pass + 1) idx x)
        else db.countP fun x => decide (MatchesSplitPass d1 d2 pass idx x))
    ⟨rfl, fun idx hidx => by simpa using ht_arr idx hidx⟩
    (fun p hp u ⟨hu_fr, hu_arr⟩ _ => ?_)
    fun t' ⟨ht'_fr, harr'⟩ _ =>
      ⟨ht'_fr, fun idx hidx => by
        rw [harr' idx hidx]
        simp only [third, step, exists_ternIdx2_iff hpass hidx]
        by_cases hdig2 : ((idx / 2 ^ d2) / 3 ^ pass) % 3 = 2
        · simp [hdig2]
        · rw [ite_eq_right hdig2]
          refine List.countP_congr fun x _ => ?_
          simp only [decide_eq_true_eq]
          constructor
          · intro h
            exact ⟨fun k _ hk2 => h.noStarTail k (by omega) hk2, h.leftMatches, h.rightMatches⟩
          · intro h
            refine ⟨fun k hk1 hk2 => ?_, h.leftMatches, h.rightMatches⟩
            by_cases hk_eq : k = pass
            · subst hk_eq
              have hlt3 : ((idx / 2 ^ d2) / 3 ^ k) % 3 < 3 := Nat.mod_lt _ (by decide)
              omega
            · exact h.noStarTail k (by omega) hk2⟩
  -- Phase 1: source cells `ternIdx0` and `ternIdx1` are untouched by earlier `r < p`.
  have hi2_lt : ternIdx2 step p < 3 ^ d1 * 2 ^ d2 := ternIdx2_lt_table hpass hp
  have hi1_lt : ternIdx1 step p < 3 ^ d1 * 2 ^ d2 := by wram_omega
  have hi0_lt : ternIdx0 step p < 3 ^ d1 * 2 ^ d2 := by wram_omega
  have hnot_other (t_val : ℕ) (ht_lt : t_val < 2) :
      ¬∃ r < p, ternIdx2 step r = ternIdx0 step p + t_val * step := by
    rintro ⟨r, _, heq⟩
    obtain ⟨_, hdiv2, hu2⟩ := ternIdx_mod_div_pow2 d2 pass r 2
    obtain ⟨_, hdiv_t, hut⟩ := ternIdx_mod_div_pow2 d2 pass p t_val
    have hd2 := ternDigit_block (q := r / (3 ^ pass * 2 ^ d2)) (t := 2) hu2 (by decide) pass
    have hdt := ternDigit_block (q := p / (3 ^ pass * 2 ^ d2)) (t := t_val) hut (by omega) pass
    simp only [lt_irrefl, ↓reduceIte] at hd2 hdt
    have hcongr : (((ternIdx0 step r + 2 * step) / 2 ^ d2) / 3 ^ pass) % 3 =
        (((ternIdx0 step p + t_val * step) / 2 ^ d2) / 3 ^ pass) % 3 := by
      rw [ternIdx2_eq] at heq
      rw [heq]
    rw [hdiv2, hdiv_t, hd2, hdt] at hcongr
    omega
  have hno0 : ¬∃ r < p, ternIdx2 step r = ternIdx0 step p := by
    simpa using hnot_other 0 (by decide)
  have hno1 : ¬∃ r < p, ternIdx2 step r = ternIdx1 step p := by
    simpa [ternIdx1] using hnot_other 1 (by decide)
  have hmem0 : u.mem (baseG + ternIdx0 step p) =
      db.countP fun x => decide (MatchesSplitPass d1 d2 pass (ternIdx0 step p) x) := by
    simpa [hno0] using hu_arr _ hi0_lt
  have hmem1 : u.mem (baseG + ternIdx1 step p) =
      db.countP fun x => decide (MatchesSplitPass d1 d2 pass (ternIdx1 step p) x) := by
    simpa [hno1] using hu_arr _ hi1_lt
  -- Phase 2: step `pmTernPassBody` and update the invariant at `ternIdx2 step p`.
  have hsum_eq : u.mem (baseG + ternIdx0 step p) + u.mem (baseG + ternIdx1 step p) =
      db.countP fun x => decide (MatchesSplitPass d1 d2 (pass + 1) (ternIdx2 step p) x) := by
    rw [hmem0, hmem1, matchesSplitPass_succ_countP_ternIdx2 db hpass]
  have hsum_le : u.mem (baseG + ternIdx0 step p) + u.mem (baseG + ternIdx1 step p) ≤ db.length :=
    hsum_eq ▸ List.countP_le_length
  have h3step_le : 3 * step ≤ 3 ^ d1 * 2 ^ d2 := three_mul_ternStep_le hpass
  have ha2_eq : baseG + ternIdx0 step p + step + step = baseG + ternIdx2 step p := by wram_omega
  have ha1_eq : baseG + ternIdx0 step p + step = baseG + ternIdx1 step p := by wram_omega
  have ha0_fr : baseG + ternIdx0 step p < u.frontier := by omega
  have ha1_fr : baseG + ternIdx0 step p + step < u.frontier := by omega
  have ha2_fr : baseG + ternIdx0 step p + step + step < u.frontier := by omega
  have hfit_sum : Fits w (u.mem (baseG + ternIdx0 step p) +
      u.mem (baseG + ternIdx0 step p + step)) := ha1_eq.symm ▸ hfit_db.of_le hsum_le
  have hpass_step : PMTernPassBodySafe w (⟨baseG, step⟩, p) u := by
    constructor
    · exact Nat.ne_of_gt hstep_pos
    · dsimp only
      exact hfit_G.of_le (by omega)
    · dsimp only
      exact hfit_G.of_le (by omega)
    · dsimp only
      exact hfit_sum
  refine ⟨hpass_step, ?_⟩
  unfold pmTernPassBody
  simp only [pure_bind]
  framed_triple
  refine ⟨hu_fr, fun idx hidx => ?_⟩
  dsimp only
  rw [ha2_eq, ha1_eq]
  by_cases hidx_eq : idx = ternIdx2 step p
  · subst hidx_eq
    rw [Function.update_self, hsum_eq, ite_eq_left ⟨p, Nat.lt_succ_self p, rfl⟩]
  · rw [Function.update_of_ne (by omega), hu_arr idx hidx]
    simp only [Nat.exists_lt_succ_right, Ne.symm hidx_eq, or_false]

private theorem pmTernYates_spec (db : List (List Bool)) (d1 d2 baseG : ℕ) {w : ℕ}
    (s₆ : Memory.State) (hs₆_fr : baseG + 3 ^ d1 * 2 ^ d2 ≤ s₆.frontier)
    (hs₆_arr : ∀ idx < 3 ^ d1 * 2 ^ d2,
      s₆.mem (baseG + idx) = db.countP fun x => decide (MatchesSplitPass d1 d2 0 idx x))
    (hfit_3 : Fits w 3) (hfit_G : Fits w (baseG + 3 ^ d1 * 2 ^ d2)) (hfit_db : Fits w db.length) :
    iterationSafe pmTernOuterStep PMTernOuterStepSafe w
      ⟨baseG, (3 ^ d1 * 2 ^ d2) / 3⟩ d1 (2 ^ d2) s₆ ∧
      Memory.FramedTriple w s₆
        (iterate pmTernOuterStep ⟨baseG, (3 ^ d1 * 2 ^ d2) / 3⟩ d1 (2 ^ d2))
        ((1 + 3 * ((3 ^ d1 * 2 ^ d2) / 3)) * d1) (Set.Ico baseG (baseG + 3 ^ d1 * 2 ^ d2))
        fun _ t =>
          t.frontier = s₆.frontier ∧
          ∀ idx < 3 ^ d1 * 2 ^ d2, t.mem (baseG + idx) =
            db.countP fun x => decide (MatchesSplitPass d1 d2 d1 idx x) := by
  set third := (3 ^ d1 * 2 ^ d2) / 3
  refine Memory.FramedTriple.iterate (w := w)
    (fun pass step t => step = 3 ^ pass * 2 ^ d2 ∧ t.frontier = s₆.frontier ∧
      ∀ idx < 3 ^ d1 * 2 ^ d2, t.mem (baseG + idx) =
        db.countP fun x => decide (MatchesSplitPass d1 d2 pass idx x))
    ⟨by simp, rfl, hs₆_arr⟩
    (fun pass hpass step t ⟨hstep, ht_fr, ht_arr⟩ _ => ?_)
    fun _ t ⟨_, ht_fr, harr⟩ _ => ⟨ht_fr, harr⟩
  subst step
  obtain ⟨hpass_safe, hpass_ft⟩ := pmTernPass_spec db d1 d2 baseG pass hpass t (by omega)
    ht_arr hfit_G hfit_db
  obtain ⟨_, t', -, -, hpass_eq, -, ht'_fr, ht'_arr⟩ := hpass_ft.exists_eq
  have h3step_le : 3 * (3 ^ pass * 2 ^ d2) ≤ 3 ^ d1 * 2 ^ d2 := three_mul_ternStep_le hpass
  have htbl_pos : 1 ≤ 3 ^ d1 * 2 ^ d2 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos d2)
  have houter_safe : PMTernOuterStepSafe w (⟨baseG, third⟩, 3 ^ pass * 2 ^ d2) t := by
    constructor
    · exact hfit_3
    · exact hpass_safe
    · dsimp only
      fits
  refine ⟨houter_safe, ?_⟩
  unfold pmTernOuterStep
  framed_triple
  refine ⟨?_, ht'_fr.trans ht_fr, ht'_arr⟩
  rw [pow_succ']
  ring

/-- Combined specification for database scatter followed by all `d1` ternary wildcard passes. -/
theorem pmScatter_ternYates_spec (I : PartialMatchInstance) (d1 dataBase baseG : ℕ)
    {w : ℕ} (s₀ s₅ : Memory.State) (hd1 : d1 ≤ pmEffectiveDim I)
    (hs₅_mem : s₅.mem = clear s₀.mem baseG (3 ^ d1 * 2 ^ (pmEffectiveDim I - d1)))
    (hs₅_fr : baseG + 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1) ≤ s₅.frontier)
    (hbaseG : baseG = dataBase + (I.db.length + I.queries.length) * pmEffectiveDim I)
    (hmem_db : ∀ i (hi : i < I.db.length), ∀ k < pmEffectiveDim I,
      s₀.mem (dataBase + i * pmEffectiveDim I + k) = (I.db[i].getD k false).toNat)
    (hfit_3 : Fits w 3)
    (hfit_G : Fits w (baseG + 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1)))
    (hfit_n : Fits w (I.db.length + 2)) :
    forRangeSafe pmScatterBody PMScatterBodySafe w
        ⟨pmEffectiveDim I, d1, pmEffectiveDim I - d1, dataBase,
          2 ^ (pmEffectiveDim I - d1), baseG⟩ I.db.length s₅ ∧
      iterationSafe pmTernOuterStep PMTernOuterStepSafe w
        ⟨baseG, (3 ^ d1 * 2 ^ (pmEffectiveDim I - d1)) / 3⟩ d1 (2 ^ (pmEffectiveDim I - d1))
        ((Memory.spec 0).clientState s₅
          (forRangeProg pmScatterBody
            ⟨pmEffectiveDim I, d1, pmEffectiveDim I - d1, dataBase,
              2 ^ (pmEffectiveDim I - d1), baseG⟩ I.db.length)) ∧
      Memory.FramedTriple w s₅
        (forRangeProg pmScatterBody
          ⟨pmEffectiveDim I, d1, pmEffectiveDim I - d1, dataBase,
            2 ^ (pmEffectiveDim I - d1), baseG⟩ I.db.length)
        ((pmEffectiveDim I + 3) * I.db.length)
        (Set.Ico baseG (baseG + 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1)))
        (fun _ t => t.frontier = s₅.frontier ∧
          ∀ idx < 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1), t.mem (baseG + idx) =
            I.db.countP fun x => decide (MatchesSplitPass d1 (pmEffectiveDim I - d1) 0 idx x)) ∧
      Memory.FramedTriple w
        ((Memory.spec 0).clientState s₅
          (forRangeProg pmScatterBody
            ⟨pmEffectiveDim I, d1, pmEffectiveDim I - d1, dataBase,
              2 ^ (pmEffectiveDim I - d1), baseG⟩ I.db.length))
        (iterate pmTernOuterStep ⟨baseG, (3 ^ d1 * 2 ^ (pmEffectiveDim I - d1)) / 3⟩ d1
          (2 ^ (pmEffectiveDim I - d1)))
        ((1 + 3 * ((3 ^ d1 * 2 ^ (pmEffectiveDim I - d1)) / 3)) * d1)
        (Set.Ico baseG (baseG + 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1)))
        (fun _ t =>
          t.frontier = ((Memory.spec 0).clientState s₅
            (forRangeProg pmScatterBody
              ⟨pmEffectiveDim I, d1, pmEffectiveDim I - d1, dataBase,
                2 ^ (pmEffectiveDim I - d1), baseG⟩ I.db.length)).frontier ∧
          ∀ idx < 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1), t.mem (baseG + idx) =
            I.db.countP fun x => decide (MatchesSplitPass d1 (pmEffectiveDim I - d1) d1 idx x)) ∧
      ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s₅
            (forRangeProg pmScatterBody
              ⟨pmEffectiveDim I, d1, pmEffectiveDim I - d1, dataBase,
                2 ^ (pmEffectiveDim I - d1), baseG⟩ I.db.length))
          (iterate pmTernOuterStep ⟨baseG, (3 ^ d1 * 2 ^ (pmEffectiveDim I - d1)) / 3⟩ d1
            (2 ^ (pmEffectiveDim I - d1)))).frontier = s₅.frontier ∧
      (∀ idx < 3 ^ d1 * 2 ^ (pmEffectiveDim I - d1),
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s₅
            (forRangeProg pmScatterBody
              ⟨pmEffectiveDim I, d1, pmEffectiveDim I - d1, dataBase,
                2 ^ (pmEffectiveDim I - d1), baseG⟩ I.db.length))
          (iterate pmTernOuterStep ⟨baseG, (3 ^ d1 * 2 ^ (pmEffectiveDim I - d1)) / 3⟩ d1
            (2 ^ (pmEffectiveDim I - d1)))).mem (baseG + idx) =
        I.db.countP fun x => decide (MatchesSplitPass d1 (pmEffectiveDim I - d1) d1 idx x)) ∧
      (∀ addr < baseG,
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s₅
            (forRangeProg pmScatterBody
              ⟨pmEffectiveDim I, d1, pmEffectiveDim I - d1, dataBase,
                2 ^ (pmEffectiveDim I - d1), baseG⟩ I.db.length))
          (iterate pmTernOuterStep ⟨baseG, (3 ^ d1 * 2 ^ (pmEffectiveDim I - d1)) / 3⟩ d1
            (2 ^ (pmEffectiveDim I - d1)))).mem addr = s₀.mem addr) := by
  set d := pmEffectiveDim I
  set d2 := d - d1
  set tableSize := 3 ^ d1 * 2 ^ d2
  set pSc := forRangeProg pmScatterBody ⟨d, d1, d2, dataBase, 2 ^ d2, baseG⟩ I.db.length
  set s₆ := (Memory.spec 0).clientState s₅ pSc
  set pYt := iterate pmTernOuterStep ⟨baseG, tableSize / 3⟩ d1 (2 ^ d2)
  set s₇ := (Memory.spec 0).clientState s₆ pYt
  -- Phase 1: run database scatter into the zero-initialized table at `baseG`.
  obtain ⟨hsc_safe, hsc⟩ := pmScatter_spec I.db d d1 d2 dataBase baseG
    (Nat.add_sub_of_le hd1) s₅ hs₅_fr
    (by
      rw [hbaseG, Nat.add_mul]
      omega)
    (fun idx hidx => by
      rw [hs₅_mem]
      exact clear_of_owns (by wram_omega))
    (fun i hi k hk => by
      have hlt : dataBase + i * d + k < baseG := by
        have := Nat.succ_mul i d ▸ Nat.mul_le_mul_right d hi
        rw [hbaseG, Nat.add_mul]
        omega
      rw [hs₅_mem]
      exact (clear_of_not_owns (by wram_omega)).trans (hmem_db i hi k hk))
    hfit_3 hfit_G hfit_n
  have hsc_mod := hsc.modifies
  rw [clientState_width] at hsc_mod
  have hsc_post := hsc.post
  rw [clientState_width] at hsc_post
  -- Phase 2: run `d1` in-place ternary wildcard passes and check preservation below `baseG`.
  obtain ⟨hyt_safe, hyt⟩ := pmTernYates_spec I.db d1 d2 baseG s₆
    (hsc_post.1.symm ▸ hs₅_fr) hsc_post.2 hfit_3 hfit_G (by fits)
  have hyt_mod := hyt.modifies
  rw [clientState_width] at hyt_mod
  have hyt_post := hyt.post
  rw [clientState_width] at hyt_post
  refine ⟨hsc_safe, hyt_safe, hsc, hyt, hyt_post.1.trans hsc_post.1, hyt_post.2,
    fun addr haddr => ?_⟩
  have hs₆_fr : s₆.frontier = s₅.frontier := hsc_post.1
  have h1 := hyt_mod.2 addr (by omega) (by region_omega)
  have h2 := hsc_mod.2 addr (by omega) (by region_omega)
  rw [h1, h2, hs₅_mem]
  exact clear_of_not_owns (by wram_omega)

end Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal
