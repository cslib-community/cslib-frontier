/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.FlipHeadBit
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete security transfers and separations for `flipHeadBit`

This module lifts `Cslib.Crypto.flipHeadBit` (`CslibFrontier/Crypto/Computational/FlipHeadBit.lean`)
to finite-resource concrete security:

1. **Uniform invariance and word-length accounting:**
   - `length_flipHeadBit_eq_max`: `(flipHeadBit w).length = max 1 w.length`.
   - `map_flipHeadBit_uniformList`: flipping the leading bit leaves `BitString.uniformList (n + 1)`
     invariant (whereas at `n = 0`, `BitString.uniformList 0 = PMF.pure []` maps to
     `PMF.pure [true]`).
2. **Concrete PPT and halting-step runtime transfer:**
   - `flipHeadDistinguisher` (`isPPT_flipHeadDistinguisher`) and machine-independent halting-step
     transfer `exists_computesInTime_flipHeadDistinguisher`.
3. **Concrete `Game.WithinTimeUpTo` transfer:**
   - `indistinguishableWithin_map_flipHeadBit_withinTimeUpTo`: transfers
     `Game.IndistinguishableWithin` under `PMF.map flipHeadBit` for `Game.WithinTimeUpTo` when
     `1 ≤ auxLen n`.
4. **Pointwise distinguishing advantages:**
   - Explicit `0`-coin `headBitDistinguisher` (`isPPT_headBitDistinguisher`) giving `advantage = 0`
     on uniform `(n + 1)`-bit strings (`advantage_headBitDistinguisher_flipHeadBit_uniform_zero`),
     `advantage = 1` at the `n = 0` empty-word boundary
     (`advantage_headBitDistinguisher_flipHeadBit_zero_vs_uniform`), `advantage = 1` vs predictable
     head-false distributions (`advantage_headBitDistinguisher_flipHeadBit_of_headFalse`), and
     `advantage = 1 / 2` vs `BitString.uniformList len` (`1 ≤ len`) in
     `advantage_headBitDistinguisher_flipHeadBit_of_headFalse_vs_uniform`.

## Main definitions

* `Cslib.Crypto.flipHeadDistinguisher`: preprocess the challenge word with `flipHeadBit` before
  invoking an adversary.
* `Cslib.Crypto.headBitDistinguisher`: explicit `0`-coin distinguisher reading `word.headD false`.

## Main results

* `Cslib.Crypto.length_flipHeadBit_eq_max`: `(flipHeadBit w).length = max 1 w.length`.
* `Cslib.Crypto.map_flipHeadBit_uniformList`: `BitString.uniformList (n + 1)` is invariant under
  `PMF.map flipHeadBit`.
* `Cslib.Crypto.isPPT_flipHeadDistinguisher`,
  `Cslib.Crypto.exists_computesInTime_flipHeadDistinguisher`: uniform strict PPT and
  machine-independent halting-step runtime transfer for `flipHeadDistinguisher`.
* `Cslib.Crypto.indistinguishableWithin_map_flipHeadBit_withinTimeUpTo`: concrete
  `Game.WithinTimeUpTo` security transfer under `PMF.map flipHeadBit` for `1 ≤ auxLen n`.
* `Cslib.Crypto.isPPT_headBitDistinguisher`: uniform strict PPT certificate for
  `headBitDistinguisher`.
* `Cslib.Crypto.advantage_headBitDistinguisher_flipHeadBit_uniform_zero`,
  `Cslib.Crypto.advantage_headBitDistinguisher_flipHeadBit_zero_vs_uniform`,
  `Cslib.Crypto.advantage_headBitDistinguisher_flipHeadBit_of_headFalse`,
  `Cslib.Crypto.advantage_headBitDistinguisher_flipHeadBit_of_headFalse_vs_uniform`: exact
  distinguishing advantages (`0`, `1`, `1`, and `1 / 2`).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

section UniformAndLength

/-- Flipping the head bit maps `[]` to `[true]` (length `1`) and preserves positive lengths. -/
@[simp] theorem length_flipHeadBit_eq_max (w : List Bool) :
    (flipHeadBit w).length = max 1 w.length := by
  cases w with
  | nil => rfl
  | cons _ tl => simp [flipHeadBit]

/-- On nonempty uniform bit strings `BitString.uniformList (n + 1)`, flipping the leading bit leaves
the distribution invariant. -/
theorem map_flipHeadBit_uniformList (n : ℕ) :
    (BitString.uniformList (n + 1)).map flipHeadBit = BitString.uniformList (n + 1) := by
  have hnot : (PMF.uniformOfFintype Bool).map Bool.not = PMF.uniformOfFintype Bool := by
    let e : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    exact PMF.uniformOfFintype_map_equiv e
  conv_lhs => rw [BitString.uniformList_succ, PMF.map_bind]
  conv_rhs => rw [BitString.uniformList_succ, ← hnot, PMF.bind_map]
  congr 1
  funext b
  simp only [PMF.map_comp, Function.comp_def, flipHeadBit, List.headD_cons, List.tail_cons]

end UniformAndLength

section DistinguisherAndRuntime

/-- Preprocess the challenge word with `flipHeadBit` before invoking `adversary`. -/
@[expose] def flipHeadDistinguisher (adversary : Distinguisher) : Distinguisher :=
  fun n word => adversary n (flipHeadBit word)

/-- Uniform strict PPT certificate for `flipHeadDistinguisher`. -/
@[program_certificate]
theorem isPPT_flipHeadDistinguisher {adversary : Distinguisher} (h : IsPPT encBool adversary) :
    IsPPT encBool (flipHeadDistinguisher adversary) := by
  unfold flipHeadDistinguisher
  ppt

/-- Explicit machine-independent halting-step runtime transfer for `flipHeadDistinguisher`:
there exist fixed polynomial constants `c d` (independent of `A`) such that any halting `TA`-step
realization of `A` yields a halting realization of `flipHeadDistinguisher A` within
`c * (n + m + 1) ^ d + TA n (max 1 m)` steps. -/
theorem exists_computesInTime_flipHeadDistinguisher :
    ∃ c d : ℕ, ∀ (A : Distinguisher) (TA : ℕ → ℕ → ℕ),
      ComputesInTime encBool TA A →
        ComputesInTime encBool (fun n m => c * (n + m + 1) ^ d + TA n (max 1 m))
          (flipHeadDistinguisher A) := by
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, flipHeadBit p.2))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    fun_prop
  obtain ⟨tp, sp, htp, _, hc⟩ := hprep.exists_bounds
  obtain ⟨ct, dt, htle⟩ := polynomiallyBounded_iff_le.mp htp
  refine ⟨2 * ct * 2 ^ dt + 4, dt, fun A TA hA => ?_⟩
  refine (ComputesInTimeOn.preprocess hA.on hc).mono fun p => ?_
  have hlen : (encProd encUnary encBits p).length + 1 ≤ 2 * (p.1 + p.2.length + 1) := by
    enc_len
  have h1 : tp (encProd encUnary encBits p).length ≤ ct * (2 * (p.1 + p.2.length + 1)) ^ dt :=
    (htle _).trans (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left hlen dt))
  have hpow1 : 1 ≤ (p.1 + p.2.length + 1) ^ dt := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hbp : 2 * tp (encProd encUnary encBits p).length + 4 ≤
      (2 * ct * 2 ^ dt + 4) * (p.1 + p.2.length + 1) ^ dt := by
    calc 2 * tp (encProd encUnary encBits p).length + 4
        ≤ 2 * (ct * (2 * (p.1 + p.2.length + 1)) ^ dt) + 4 := by omega
      _ = 2 * ct * 2 ^ dt * (p.1 + p.2.length + 1) ^ dt + 4 := by
          rw [Nat.mul_pow]; ring
      _ ≤ (2 * ct * 2 ^ dt + 4) * (p.1 + p.2.length + 1) ^ dt := by
          nlinarith
  simp only [length_flipHeadBit_eq_max]
  omega

end DistinguisherAndRuntime

section ConcreteWithinTransfers

/-- **Concrete `Game.WithinTimeUpTo` transfer under `flipHeadBit`**: whenever `1 ≤ auxLen n`,
there exist fixed polynomial constants `c d` (independent of any adversary) preserving
`WithinTimeUpTo encBool auxLen` security under `PMF.map flipHeadBit` with additive runtime slack
`c * (n + auxLen n + 1) ^ d`. -/
theorem indistinguishableWithin_map_flipHeadBit_withinTimeUpTo
    {X Y : ℕ → PMF (List Bool)} (auxLen : ℕ → ℕ) (haux : ∀ n, 1 ≤ auxLen n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hXY : Game.IndistinguishableWithin
      (fun adv n => distinguishingGame (X n) (adv n))
      (fun adv n => distinguishingGame (Y n) (adv n))
      (Game.WithinTimeUpTo encBool auxLen) ε) :
    ∃ c d : ℕ, Game.IndistinguishableWithin
      (fun adv n => distinguishingGame ((X n).map flipHeadBit) (adv n))
      (fun adv n => distinguishingGame ((Y n).map flipHeadBit) (adv n))
      (Game.WithinTimeUpTo encBool auxLen)
      (fun n t => ε n (c * (n + auxLen n + 1) ^ d + t)) := by
  obtain ⟨c, d, htime⟩ := exists_computesInTime_flipHeadDistinguisher
  refine ⟨c, d, ?_⟩
  simpa only [one_mul, add_zero] using hXY.of_reduction flipHeadDistinguisher
    (fun n t => c * (n + auxLen n + 1) ^ d + t) (fun _ _ => 1) (fun _ _ => 0)
    (fun n t adv ⟨T, hT, hcomp⟩ => by
      refine ⟨fun k m => c * (k + m + 1) ^ d + T k (max 1 m), fun m hm => ?_, htime adv T hcomp⟩
      refine Nat.add_le_add ?_ (hT (max 1 m) (Nat.max_le.mpr ⟨haux n, hm⟩))
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
    fun n _ adv _ => by
      simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
        Function.comp_def, flipHeadDistinguisher, one_mul, add_zero]
      rfl

end ConcreteWithinTransfers

section Separations

/-- Explicit `0`-coin distinguisher inspecting the leading bit (`false` on `[]`). -/
@[expose] def headBitDistinguisher : Distinguisher :=
  fun _ word => pure (word.headD false)

/-- `headBitDistinguisher` is uniform strict PPT. -/
@[program_certificate]
theorem isPPT_headBitDistinguisher : IsPPT encBool headBitDistinguisher := by
  unfold headBitDistinguisher
  ppt

/-- On uniform `(n + 1)`-bit strings, `headBitDistinguisher` attains exact advantage `0` between
`(BitString.uniformList (n + 1)).map flipHeadBit` and `BitString.uniformList (n + 1)`. -/
theorem advantage_headBitDistinguisher_flipHeadBit_uniform_zero (n : ℕ) :
    Game.advantage
      (distinguishingGame ((BitString.uniformList (n + 1)).map flipHeadBit)
        (headBitDistinguisher (n + 1)))
      (distinguishingGame (BitString.uniformList (n + 1)) (headBitDistinguisher (n + 1))) = 0 := by
  rw [map_flipHeadBit_uniformList, Game.advantage_self]

/-- **Length-`0` boundary separation**: at `length = 0`, flipping the head bit maps `[]` to
`[true]`, so `headBitDistinguisher` separates `(BitString.uniformList 0).map flipHeadBit` from
`BitString.uniformList 0` with exact `advantage = 1`. -/
theorem advantage_headBitDistinguisher_flipHeadBit_zero_vs_uniform :
    Game.advantage
      (distinguishingGame ((BitString.uniformList 0).map flipHeadBit) (headBitDistinguisher 0))
      (distinguishingGame (BitString.uniformList 0) (headBitDistinguisher 0)) = 1 := by
  have hgame1 : distinguishingGame ((BitString.uniformList 0).map flipHeadBit)
      (headBitDistinguisher 0) = PMF.pure true := by
    simp [distinguishingGame_eq_bind, headBitDistinguisher, flipHeadBit]
  have hgame2 : distinguishingGame (BitString.uniformList 0) (headBitDistinguisher 0) =
      PMF.pure false := by
    simp [distinguishingGame_eq_bind, BitString.uniformList_zero, headBitDistinguisher]
  rw [hgame1, hgame2]
  simp [Game.succProbability]

private theorem distinguishingGame_map_flipHeadBit_headBit_eq_true
    {X : PMF (List Bool)} {n : ℕ}
    (hfalse : ∀ w ∈ X.support, w.headD false = false) :
    distinguishingGame (X.map flipHeadBit) (headBitDistinguisher n) = PMF.pure true := by
  rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map]
  exact (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
    fun w hwX => by
      simp only [Function.comp_def, headBitDistinguisher, flipHeadBit, ProbComp.eval_pure,
        List.headD_cons, hfalse w hwX, Bool.not_false]).trans (PMF.bind_const _ _)

/-- **Predictable-head separation (`= 1`)**: whenever every word in `X.support` has leading bit
`false` (`w.headD false = false`), `headBitDistinguisher` distinguishes `X.map flipHeadBit` from
`X` with exact `advantage = 1`. -/
theorem advantage_headBitDistinguisher_flipHeadBit_of_headFalse
    (X : PMF (List Bool)) (n : ℕ) (hfalse : ∀ w ∈ X.support, w.headD false = false) :
    Game.advantage
      (distinguishingGame (X.map flipHeadBit) (headBitDistinguisher n))
      (distinguishingGame X (headBitDistinguisher n)) = 1 := by
  have h1 := distinguishingGame_map_flipHeadBit_headBit_eq_true (n := n) hfalse
  have h2 : distinguishingGame X (headBitDistinguisher n) = PMF.pure false := by
    rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
    exact (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun w hwX => by
        simp only [headBitDistinguisher, ProbComp.eval_pure, hfalse w hwX]).trans
      (PMF.bind_const _ _)
  rw [h1, h2]
  simp [Game.succProbability]

/-- **Predictable-head vs uniform separation (`= 1 / 2`)**: whenever every word in `X.support` has
leading bit `false` and `1 ≤ len`, `headBitDistinguisher` separates `X.map flipHeadBit` from
`BitString.uniformList len` with exact `advantage = 1 / 2`. -/
theorem advantage_headBitDistinguisher_flipHeadBit_of_headFalse_vs_uniform
    (X : PMF (List Bool)) (len n : ℕ) (hlen : 1 ≤ len)
    (hfalse : ∀ w ∈ X.support, w.headD false = false) :
    Game.advantage
      (distinguishingGame (X.map flipHeadBit) (headBitDistinguisher n))
      (distinguishingGame (BitString.uniformList len) (headBitDistinguisher n)) = 1 / 2 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hlen)
  have h1 := distinguishingGame_map_flipHeadBit_headBit_eq_true (n := n) hfalse
  have h2 : distinguishingGame (BitString.uniformList len) (headBitDistinguisher n) =
      PMF.uniformOfFintype Bool := by
    rw [hm, distinguishingGame_eq_bind, BitString.uniformList_succ, PMF.monad_bind_eq_bind,
      PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, headBitDistinguisher, ProbComp.eval_pure,
      List.headD_cons, PMF.bind_const, PMF.bind_pure]
  rw [h1, h2]
  apply NNReal.eq
  change (Game.guessingAdvantage (PMF.pure true) : ℝ) = 1 / 2
  rw [Game.coe_guessingAdvantage]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one,
    NNReal.coe_one]
  norm_num

end Separations

end Cslib.Crypto
