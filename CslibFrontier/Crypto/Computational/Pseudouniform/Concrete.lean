/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pseudouniform
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.Linarith

/-!
# Concrete game security, truncation transfers, and PPT breaks for `Pseudouniform`

`CslibFrontier.Crypto.Computational.Pseudouniform` develops uniform asymptotic equivalences
between `Pseudouniform` functions, one-wayness, and one-bit-stretch pseudorandom generators via
`truncPRG` and Goldreich–Levin. This module adds concrete `Game.IndistinguishableWithin` and
`Game.SuccWithin` bounds, machine-time reductions, and certified `IsPPT` distinguishing breaks:

* **Concrete-to-asymptotic bridges:** `Pseudouniform.of_indistinguishableWithin_timeBounded` and
  `PseudorandomGenerator.of_indistinguishableWithin_timeBounded` lift `Game.WithinTimeUpTo`
  indistinguishability bounds with negligible error along polynomial schedules directly to
  `Pseudouniform` and `PseudorandomGenerator`.
* **Exact `truncPRG` transfer:** `truncPrefixDistinguisher` preserves distinguishing advantage
  between `prgRealGame (truncPRG g)` / `prgIdealGame id` and `prgRealGame g` / `prgIdealGame len`
  with unit factor `1` (`advantage_prg_truncPRG_eq`), yielding both an arbitrary-`Within` reduction
  (`truncPRG_indistinguishableWithin_of_reduction`) and an unconditional `Game.WithinTimeUpTo`
  time-mapped transfer (`truncPRG_indistinguishableWithin_withinTimeUpTo`).
* **One-wayness of `truncPRG` and Goldreich–Levin PRG step helpers:** `truncInvertDist1` and
  `truncInvertDist2` yield the pointwise inversion bound `succProbability_inversionGame_truncPRG_le`
  and conditional `Game.SuccWithin` step `truncPRG_inversion_succWithin_of_reduction_le`, while
  `glPadDistinguisher` gives the concrete Goldreich–Levin hybrid step
  `goldreichLevinPRG_indistinguishableWithin_of_reduction_le`. Under #5285 and #11120, these
  reduction helpers take explicit `Within` admissibility premises for the constructed adversaries.
* **Certified `IsPPT` distinguishing attacks:** `allFalseDist` (advantage `1 - 2 ^ (-length n)`
  against zero-constant outputs) and `headFalseDist` (advantage `1 / 2` against first-bit-false
  outputs) are certified `IsPPT encBool` and refute `Game.IndistinguishableWithin` for every
  resource class `Within` that admits them (`not_indistinguishableWithin_allFalse`,
  `not_indistinguishableWithin_headFalse`).

## Main definitions

* `Cslib.Crypto.truncPrefixDistinguisher`: prefix-slicing PRG distinguisher for `truncPRG`.
* `Cslib.Crypto.truncInvertDist1`, `Cslib.Crypto.truncInvertDist2`: PRG distinguishers built from
  a `truncPRG` inverter.
* `Cslib.Crypto.glPadDistinguisher`: padding distinguisher for the Goldreich–Levin PRG hybrid.
* `Cslib.Crypto.allFalseDist`, `Cslib.Crypto.headFalseDist`: certified `IsPPT` distinguishers for
  zero-constant and zero-headed word generators.

## Main results

* `Cslib.Crypto.Pseudouniform.of_indistinguishableWithin_timeBounded` and
  `Cslib.Crypto.PseudorandomGenerator.of_indistinguishableWithin_timeBounded`:
  concrete-to-asymptotic lifts from `Game.WithinTimeUpTo`.
* `Cslib.Crypto.advantage_prg_truncPRG_eq`,
  `Cslib.Crypto.truncPRG_indistinguishableWithin_of_reduction`,
  `Cslib.Crypto.truncPRG_indistinguishableWithin_withinTimeUpTo`: concrete `truncPRG`
  indistinguishability transfers without advantage inflation.
* `Cslib.Crypto.succProbability_inversionGame_truncPRG_le`,
  `Cslib.Crypto.truncPRG_inversion_succWithin_of_reduction_le`: concrete one-wayness bound for
  `truncPRG`.
* `Cslib.Crypto.advantage_hardCoreIdeal_padded_le`,
  `Cslib.Crypto.goldreichLevinPRG_indistinguishableWithin_of_reduction_le`: concrete Goldreich–Levin
  PRG composition step.
* `Cslib.Crypto.isPPT_allFalseDist`, `Cslib.Crypto.advantage_prg_allFalseDist_eq`,
  `Cslib.Crypto.not_indistinguishableWithin_allFalse`, `Cslib.Crypto.isPPT_headFalseDist`,
  `Cslib.Crypto.advantage_prg_headFalseDist_eq`,
  `Cslib.Crypto.not_indistinguishableWithin_headFalse`:
  certified PPT breaks and `Game.IndistinguishableWithin` refutations.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.BitString Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section ConcreteBridges

/-- Lift a `Game.WithinTimeUpTo encBool id` indistinguishability bound with negligible error along
every polynomially bounded clock schedule to `Pseudouniform`. -/
theorem Pseudouniform.of_indistinguishableWithin_timeBounded {g : List Bool → List Bool}
    (hpoly : ComputableInPolyTime g encBits encBits)
    (hlen : ∀ v : List Bool, (g v).length = v.length)
    (ε : ℕ → ℕ → ℝ≥0)
    (hsec : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame g D n))
      (fun D n => ProbComp.eval (prgIdealGame id D n))
      (Game.WithinTimeUpTo encBool id) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    Pseudouniform g := by
  refine ⟨hpoly, hlen, fun D hD => ?_⟩
  have hind := Game.Indistinguishable.of_timeBounded_upTo id PolynomiallyBounded.id ε hsec hneg
  simpa only [eval_prgRealGame, eval_prgIdealGame, id_eq] using hind D hD

/-- Lift a `Game.WithinTimeUpTo encBool length` indistinguishability bound with negligible error
along every polynomially bounded clock schedule to `PseudorandomGenerator`. -/
theorem PseudorandomGenerator.of_indistinguishableWithin_timeBounded
    {g : List Bool → List Bool} {length : ℕ → ℕ}
    (hpoly : ComputableInPolyTime g encBits encBits)
    (hlen : ∀ v : List Bool, (g v).length = length v.length)
    (hstretch : ∀ n, n < length n)
    (ε : ℕ → ℕ → ℝ≥0)
    (hsec : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame g D n))
      (fun D n => ProbComp.eval (prgIdealGame length D n))
      (Game.WithinTimeUpTo encBool length) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n (T n))) :
    PseudorandomGenerator g length := by
  obtain ⟨c, d, hbound⟩ := PolyBounded.exists_le (PRG.polyTime_length hpoly hlen).polyBounded
  have hplen : PolynomiallyBounded length := by
    refine PolynomiallyBounded.of_forall_le c d fun n => ?_
    simpa [encUnary_apply] using hbound n
  have hind := Game.Indistinguishable.of_timeBounded_upTo length hplen ε hsec hneg
  refine PseudorandomGenerator.of_indistinguishable hpoly hlen hstretch fun D hD => ?_
  simpa only [eval_prgRealGame, eval_prgIdealGame] using hind D hD

end ConcreteBridges

section Truncation

/-- Distinguisher lifting a `truncPRG` test to the full generator by reading only the first `n`
bits of the challenge word. -/
@[expose] noncomputable def truncPrefixDistinguisher (adversary : Distinguisher) : Distinguisher :=
  fun n word => adversary n (word.take n)

/-- Slicing the `n`-bit prefix preserves uniform strict PPT admissibility. -/
@[program_certificate]
theorem isPPT_truncPrefixDistinguisher {adversary : Distinguisher} (ha : IsPPT encBool adversary) :
    IsPPT encBool (truncPrefixDistinguisher adversary) := by
  unfold truncPrefixDistinguisher
  ppt

/-- Running `adversary` in the real game of `truncPRG g` has the exact same law as running
`truncPrefixDistinguisher adversary` in the real game of `g`. -/
theorem eval_prgRealGame_truncPRG (g : List Bool → List Bool) (adversary : Distinguisher)
    (n : ℕ) :
    ProbComp.eval (prgRealGame (truncPRG g) adversary n) =
      ProbComp.eval (prgRealGame g (truncPrefixDistinguisher adversary) n) := by
  simp only [prgRealGame, truncPrefixDistinguisher, ProbComp.eval_bind, BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
  rw [truncPRG, BitString.length_of_mem_support_uniformList hv]

/-- Whenever `n ≤ length n`, running `adversary` on uniform `n`-bit words has the same law as
running `truncPrefixDistinguisher adversary` on uniform `length n`-bit words. -/
theorem eval_prgIdealGame_id_truncPrefix (length : ℕ → ℕ) (adversary : Distinguisher) {n : ℕ}
    (hle : n ≤ length n) :
    ProbComp.eval (prgIdealGame id adversary n) =
      ProbComp.eval (prgIdealGame length (truncPrefixDistinguisher adversary) n) := by
  simp only [eval_prgIdealGame, distinguishingGame_eq_bind, id_eq, ← BitString.uniformList_take hle,
    PMF.monad_bind_eq_bind, PMF.bind_map]
  rfl

/-- Concrete distinguishing advantage is preserved identically (factor `1`, error `0`) when moving
between `(truncPRG g, id)` and `(g, length)` via `truncPrefixDistinguisher`. -/
theorem advantage_prg_truncPRG_eq (g : List Bool → List Bool) (length : ℕ → ℕ)
    (adversary : Distinguisher) {n : ℕ} (hle : n ≤ length n) :
    Game.advantage (ProbComp.eval (prgRealGame (truncPRG g) adversary n))
        (ProbComp.eval (prgIdealGame id adversary n)) =
      Game.advantage (ProbComp.eval (prgRealGame g (truncPrefixDistinguisher adversary) n))
        (ProbComp.eval (prgIdealGame length (truncPrefixDistinguisher adversary) n)) := by
  rw [eval_prgRealGame_truncPRG, eval_prgIdealGame_id_truncPrefix length adversary hle]

/-- Concrete `Game.IndistinguishableWithin` transfer for `truncPRG` over arbitrary resource
predicates, with zero advantage inflation. -/
theorem truncPRG_indistinguishableWithin_of_reduction
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → Distinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    (g : List Bool → List Bool) (length : ℕ → ℕ) (hle : ∀ n, n ≤ length n)
    (mapRes : ℕ → TargetResource → SourceResource)
    (ε : ℕ → SourceResource → ℝ≥0)
    (hprg : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame g D n))
      (fun D n => ProbComp.eval (prgIdealGame length D n)) SourceWithin ε)
    (hwithin : ∀ n r D, TargetWithin n r D →
      SourceWithin n (mapRes n r) (truncPrefixDistinguisher D)) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame (truncPRG g) D n))
      (fun D n => ProbComp.eval (prgIdealGame id D n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    Game.IndistinguishableWithin.of_reduction hprg truncPrefixDistinguisher mapRes
      (fun _ _ => 1) (fun _ _ => 0) hwithin fun n _ D _ => by
        rw [one_mul, add_zero, advantage_prg_truncPRG_eq g length D (hle n)]

/-- Explicit machine-time concrete transfer for `truncPRG`: there exist fixed prefix-slicing
constants `(c, d)` such that any `Game.WithinTimeUpTo encBool length` security bound transfers to
`Game.WithinTimeUpTo encBool id` with polynomial clock overhead and zero advantage inflation. -/
theorem truncPRG_indistinguishableWithin_withinTimeUpTo :
    ∃ c d : ℕ, ∀ (g : List Bool → List Bool) (length : ℕ → ℕ) (_ : ∀ n, n ≤ length n)
      (ε : ℕ → ℕ → ℝ≥0),
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (prgRealGame g D n))
        (fun D n => ProbComp.eval (prgIdealGame length D n))
        (Game.WithinTimeUpTo encBool length) ε →
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (prgRealGame (truncPRG g) D n))
        (fun D n => ProbComp.eval (prgIdealGame id D n))
        (Game.WithinTimeUpTo encBool id)
        (fun n t => ε n (2 * (c * (2 * (n + length n + 1)) ^ d) + t + 4)) := by
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, p.2.take p.1))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    fun_prop
  obtain ⟨tf, sf, htf, _, k, State, hfin, tm, htm⟩ := hprep
  obtain ⟨c, d, hle_tf⟩ := polynomiallyBounded_iff_le.mp htf
  refine ⟨c, d, fun g length hle ε hprg => ?_⟩
  refine truncPRG_indistinguishableWithin_of_reduction g length hle
    (fun n t => 2 * (c * (2 * (n + length n + 1)) ^ d) + t + 4) ε hprg ?_
  intro n t D ⟨T, hT, hcomp⟩
  have hpre := hcomp.on.preprocess ⟨k, State, hfin, tm, htm⟩
  let T' : ℕ → ℕ → ℕ := fun n' m' => 2 * (c * (2 * (n' + m' + 1)) ^ d) + T n' (min m' n') + 4
  have hT' : ComputesInTime encBool T' (truncPrefixDistinguisher D) := by
    refine hpre.mono fun p => ?_
    have hsize : (encProd encUnary encBits p).length + 1 ≤ 2 * (p.1 + p.2.length + 1) := by
      enc_len
    have h1 : tf (encProd encUnary encBits p).length ≤ c * (2 * (p.1 + p.2.length + 1)) ^ d :=
      (hle_tf _).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsize d))
    have h2 : T p.1 (p.2.take p.1).length ≤ T p.1 (min p.2.length p.1) := by
      rw [List.length_take, min_comm]
    have hsum := Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
    have h4 := Nat.add_le_add_right hsum 4
    simpa only [T', Nat.add_assoc] using h4
  refine ⟨T', fun m hm => ?_, hT'⟩
  have hm1 : 2 * (c * (2 * (n + m + 1)) ^ d) ≤ 2 * (c * (2 * (n + length n + 1)) ^ d) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (by omega)) d))
  have hm2 : T n (min m n) ≤ t := hT (min m n) (Nat.min_le_right m n)
  dsimp only [T']
  omega

/-- First distinguisher reducing inversion of `truncPRG g` to distinguishing `g` from uniform. -/
@[expose] noncomputable def truncInvertDist1 (g : List Bool → List Bool) (A : Inverter) :
    Distinguisher :=
  fun n w => do
    let cand ← A n (w.take n)
    return truncPRG g cand == w.take n

/-- Second distinguisher reducing inversion of `truncPRG g` to distinguishing `g` from uniform by
checking consistency with the `(n + 1)`-th bit. -/
@[expose] noncomputable def truncInvertDist2 (g : List Bool → List Bool) (A : Inverter) :
    Distinguisher :=
  fun n w => do
    let cand ← A n (w.take n)
    return decide (cand.length = n) && ((g cand).take (n + 1) == w.take (n + 1))

/-- `truncInvertDist1` is uniformly strict PPT whenever `g` and `A` are efficient. -/
@[program_certificate]
theorem isPPT_truncInvertDist1 {g : List Bool → List Bool} {A : Inverter}
    (hg : ComputableInPolyTime g encBits encBits) (hA : IsPPT encBits A) :
    IsPPT encBool (truncInvertDist1 g A) := by
  have htr : ComputableInPolyTime (truncPRG g) encBits encBits := polyTime_truncPRG hg
  unfold truncInvertDist1
  ppt

/-- `truncInvertDist2` is uniformly strict PPT whenever `g` and `A` are efficient. -/
@[program_certificate]
theorem isPPT_truncInvertDist2 {g : List Bool → List Bool} {A : Inverter}
    (hg : ComputableInPolyTime g encBits encBits) (hA : IsPPT encBits A) :
    IsPPT encBool (truncInvertDist2 g A) := by
  unfold truncInvertDist2
  ppt

private theorem uniformList_apply_len (n : ℕ) (word : List Bool) :
    BitString.uniformList n word = if word.length = n then (2 ^ n)⁻¹ else 0 := by
  split_ifs with h
  · subst h
    rw [BitString.uniformList, PMF.map_apply, tsum_eq_single word.get]
    · simp [PMF.uniformOfFintype_apply]
    · intro r hr
      simp only [ite_eq_right_iff]
      exact fun heq => absurd (List.ofFn_injective (by rw [← heq, List.ofFn_get])) hr
  · exact PMF.apply_eq_zero_iff _ _ |>.2 fun hw =>
      h (BitString.length_of_mem_support_uniformList hw)

private theorem eval_prgIdealGame_of_take_eq {length : ℕ → ℕ} {adversary : Distinguisher}
    {n k : ℕ} (hk : k ≤ length n) (hread : ∀ w, adversary n (w.take k) = adversary n w) :
    ProbComp.eval (prgIdealGame length adversary n) =
      (BitString.uniformList k).bind fun w => ProbComp.eval (adversary n w) := by
  rw [eval_prgIdealGame, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
    ← BitString.uniformList_take hk, PMF.bind_map]
  simp only [Function.comp_def, hread]

private theorem eval_prgRealGame_truncInvertDist1 (g : List Bool → List Bool) (A : Inverter)
    (n : ℕ) :
    ProbComp.eval (prgRealGame g (truncInvertDist1 g A) n) =
      ProbComp.eval (inversionGame (truncPRG g) A n) := by
  simp only [prgRealGame, inversionGame, inversionExperiment, truncInvertDist1,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
  simp [truncPRG, BitString.length_of_mem_support_uniformList hv]

private theorem eval_prgIdealGame_truncInvertDist1 (g : List Bool → List Bool)
    {length : ℕ → ℕ} (hstretch : ∀ n, n < length n) (A : Inverter) (n : ℕ) :
    ProbComp.eval (prgIdealGame length (truncInvertDist1 g A) n) =
      (BitString.uniformList n).bind fun y =>
        (ProbComp.eval (A n y)).map fun cand => truncPRG g cand == y := by
  rw [eval_prgIdealGame_of_take_eq (hstretch n).le fun w => by
    simp [truncInvertDist1, List.take_take]]
  refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
  simp [truncInvertDist1, PMF.map,
    List.take_of_length_le (BitString.length_of_mem_support_uniformList hy).le]

private theorem eval_prgIdealGame_truncInvertDist2 (g : List Bool → List Bool)
    {length : ℕ → ℕ} (hlen : ∀ v, (g v).length = length v.length)
    (hstretch : ∀ n, n < length n) (A : Inverter) (n : ℕ) :
    ProbComp.eval (prgIdealGame length (truncInvertDist2 g A) n) =
      (ProbComp.eval (prgIdealGame length (truncInvertDist1 g A) n)).bind fun c =>
        (PMF.uniformOfFintype Bool).map (c && ·) := by
  rw [eval_prgIdealGame_of_take_eq (hstretch n) fun w => by
    simp [truncInvertDist2, List.take_take],
    eval_prgIdealGame_truncInvertDist1 g hstretch A n, BitString.uniformList_snoc,
    PMF.bind_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
  have hy := BitString.length_of_mem_support_uniformList hy
  simp only [truncInvertDist2, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
    Function.comp_def, List.take_left' hy,
    List.take_of_length_le (show (y ++ [_]).length ≤ n + 1 by simp [hy])]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun cand => ?_)
  have hbit (b : Bool) : (decide (cand.length = n) && (List.take (n + 1) (g cand) == y ++ [b])) =
      (truncPRG g cand == y && ((g cand).getD n false == b)) := by
    by_cases hc : cand.length = n
    · have hlt : n < (g cand).length := by rw [hlen, hc]; exact hstretch n
      simp only [hc, decide_true, Bool.true_and, truncPRG, List.take_add_one,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.toList_some,
        Option.getD_some, List.concat_beq_concat]
    · have hne : truncPRG g cand ≠ y := fun h =>
        hc (by rw [← truncPRG_length hlen hstretch cand, h, hy])
      simp [hc, hne]
  simp only [hbit, ← PMF.bind_pure_comp]
  exact PMF.uniformOfFintype_bind_bijective
    (Function.Involutive.bijective fun b => by cases (g cand).getD n false <;> cases b <;> rfl)
    fun _ => rfl

/-- Exact pointwise inversion-probability bound for `truncPRG g` in terms of `truncInvertDist1` and
`truncInvertDist2`: `succProb ≤ adv(D₁) + 2 · adv(D₂)`. -/
theorem succProbability_inversionGame_truncPRG_le {g : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ v, (g v).length = length v.length) (hstretch : ∀ n, n < length n)
    (A : Inverter) (n : ℕ) :
    Game.succProbability (ProbComp.eval (inversionGame (truncPRG g) A n)) ≤
      Game.advantage (ProbComp.eval (prgRealGame g (truncInvertDist1 g A) n))
        (ProbComp.eval (prgIdealGame length (truncInvertDist1 g A) n)) +
      2 * Game.advantage (ProbComp.eval (prgRealGame g (truncInvertDist2 g A) n))
        (ProbComp.eval (prgIdealGame length (truncInvertDist2 g A) n)) := by
  have hi1_le : ProbComp.eval (prgIdealGame length (truncInvertDist1 g A) n) true ≤
      ProbComp.eval (prgRealGame g (truncInvertDist2 g A) n) true := by
    simp only [eval_prgIdealGame_truncInvertDist1 g hstretch A n, prgRealGame, truncInvertDist2,
      ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
    calc ((BitString.uniformList n).bind fun y =>
          (ProbComp.eval (A n y)).map fun cand => truncPRG g cand == y) true
        = ∑' v, BitString.uniformList n v * ProbComp.eval (A n (truncPRG g v)) v := by
          simp only [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          refine tsum_congr fun v => ?_
          rw [tsum_eq_single (truncPRG g v) fun y hy => by simp [Ne.symm hy]]
          simp [uniformList_apply_len, truncPRG_length hlen hstretch]
      _ ≤ _ := by
          rw [PMF.bind_apply]
          refine tsum_le_tsum fun v => ?_
          by_cases hv : v.length = n
          · gcongr
            rw [PMF.bind_apply]
            refine le_trans ?_ (le_tsum _ v)
            simp [truncPRG, hv]
          · simp [uniformList_apply_len, hv]
  have hhalf : ProbComp.eval (prgIdealGame length (truncInvertDist2 g A) n) true =
      ProbComp.eval (prgIdealGame length (truncInvertDist1 g A) n) true / 2 := by
    rw [eval_prgIdealGame_truncInvertDist2 g hlen hstretch A n]
    simp [PMF.bind_apply, PMF.uniformOfFintype_apply, div_eq_mul_inv]
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, Game.coe_advantage, Game.coe_advantage]
  simp only [Game.coe_succProbability, eval_prgRealGame_truncInvertDist1, hhalf,
    ENNReal.toReal_div, ENNReal.toReal_ofNat]
  refine le_trans ?_
    (add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two))
  linarith [ENNReal.toReal_mono (PMF.apply_ne_top _ _) hi1_le]

/-- Step helper: transfers concrete PRG `Game.IndistinguishableWithin` on `g` to `Game.SuccWithin`
inversion security of `truncPRG g` with factor `3` loss, given reduction admissibility premises
`hwithin₁` and `hwithin₂` for `truncInvertDist1` and `truncInvertDist2`. -/
theorem truncPRG_inversion_succWithin_of_reduction_le
    {PRGResource InvResource : Type*}
    {PRGWithin : ℕ → PRGResource → Distinguisher → Prop}
    {InvWithin : ℕ → InvResource → Inverter → Prop}
    {g : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ v, (g v).length = length v.length) (hstretch : ∀ n, n < length n)
    (mapRes : ℕ → InvResource → PRGResource) (ε : ℕ → PRGResource → ℝ≥0)
    (hprg : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame g D n))
      (fun D n => ProbComp.eval (prgIdealGame length D n)) PRGWithin ε)
    (hwithin₁ : ∀ n r A, InvWithin n r A → PRGWithin n (mapRes n r) (truncInvertDist1 g A))
    (hwithin₂ : ∀ n r A, InvWithin n r A → PRGWithin n (mapRes n r) (truncInvertDist2 g A)) :
    Game.SuccWithin (fun A n => ProbComp.eval (inversionGame (truncPRG g) A n)) InvWithin
      (fun n r => 3 * ε n (mapRes n r)) := by
  intro n r A hA
  have h1 := hprg n (mapRes n r) (truncInvertDist1 g A) (hwithin₁ n r A hA)
  have h2 := hprg n (mapRes n r) (truncInvertDist2 g A) (hwithin₂ n r A hA)
  calc
    Game.succProbability (ProbComp.eval (inversionGame (truncPRG g) A n))
      ≤ Game.advantage (ProbComp.eval (prgRealGame g (truncInvertDist1 g A) n))
          (ProbComp.eval (prgIdealGame length (truncInvertDist1 g A) n)) +
        2 * Game.advantage (ProbComp.eval (prgRealGame g (truncInvertDist2 g A) n))
          (ProbComp.eval (prgIdealGame length (truncInvertDist2 g A) n)) :=
        succProbability_inversionGame_truncPRG_le hlen hstretch A n
    _ ≤ ε n (mapRes n r) + 2 * ε n (mapRes n r) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 zero_le)
    _ = 3 * ε n (mapRes n r) := by ring

end Truncation

section GoldreichLevinPRG

/-- Distinguisher for the Goldreich–Levin hybrid step: appends a `k + spare`-bit random string and
one fair coin to `u`, then invokes `adversary (2 * k + spare)`. -/
@[expose] noncomputable def glPadDistinguisher (adversary : Distinguisher) (spare : ℕ) :
    Distinguisher :=
  fun k u => do
    let z ← BitString.sampleList (k + spare)
    let b ← BitString.sampleList 1
    adversary (2 * k + spare) (u ++ z ++ b)

/-- `glPadDistinguisher` preserves uniform strict PPT admissibility. -/
@[program_certificate]
theorem isPPT_glPadDistinguisher {adversary : Distinguisher}
    (ha : IsPPT encBool adversary) (spare : ℕ) :
    IsPPT encBool (glPadDistinguisher adversary spare) := by
  unfold glPadDistinguisher
  ppt

/-- Exact distributional identification of the padded Goldreich–Levin ideal experiment and uniform
`(2 * k + spare + 1)`-bit experiment with `glPadDistinguisher`. -/
theorem eval_hardCoreIdeal_padded_distinguish (g : List Bool → List Bool)
    (adversary : Distinguisher) (k spare : ℕ) (hspare : spare ≤ 1) :
    distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction g) (2 * k + spare))
        (adversary (2 * k + spare)) =
      ProbComp.eval (prgRealGame g (glPadDistinguisher adversary spare) k) ∧
    distinguishingGame (BitString.uniformList (2 * k + spare + 1))
        (adversary (2 * k + spare)) =
      ProbComp.eval (prgIdealGame id (glPadDistinguisher adversary spare) k) := by
  have hbit : (BitString.uniformList 1) = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
    rw [BitString.uniformList_succ, BitString.uniformList_zero]
    simp [PMF.map, Function.comp_def]
  constructor
  · simp only [eval_prgRealGame, distinguishingGame_eq_bind, hardCoreIdeal, generatorEnsemble,
      glPadDistinguisher]
    rw [show 2 * k + spare = k + (k + spare) by omega, BitString.uniformList_add]
    simp only [pmf_norm, BitString.eval_sampleList, hbit]
    refine PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    refine PMF.bind_congr_on_support _ _ _ fun z hz => ?_
    have hvl := BitString.length_of_mem_support_uniformList hv
    have hzl := BitString.length_of_mem_support_uniformList hz
    have hpad : GoldreichLevin.paddedFunction g (v ++ z) = g v ++ z := by
      simp only [GoldreichLevin.paddedFunction, List.length_append, hvl, hzl]
      rw [show (k + (k + spare)) / 2 = k by omega, List.take_left' hvl, List.drop_left' hvl]
    simp only [hpad]
  · simp only [eval_prgIdealGame, id_eq, distinguishingGame_eq_bind, glPadDistinguisher]
    rw [BitString.uniformList_snoc, show 2 * k + spare = k + (k + spare) by omega,
      BitString.uniformList_add]
    simp only [pmf_norm, BitString.eval_sampleList, hbit]

/-- Exact concrete advantage identity between the Goldreich–Levin `hardCoreIdeal` hybrid and
`BitString.uniformList (n + 1)` at length `n`, reducing to `glPadDistinguisher`. -/
theorem advantage_hardCoreIdeal_padded_le (g : List Bool → List Bool)
    (adversary : Distinguisher) (n : ℕ) :
    Game.advantage
        (distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction g) n) (adversary n))
        (distinguishingGame (BitString.uniformList (n + 1)) (adversary n)) ≤
      Game.advantage (ProbComp.eval (prgRealGame g (glPadDistinguisher adversary (n % 2)) (n / 2)))
        (ProbComp.eval (prgIdealGame id (glPadDistinguisher adversary (n % 2)) (n / 2))) := by
  obtain ⟨heqR, heqI⟩ :=
    eval_hardCoreIdeal_padded_distinguish g adversary (n / 2) (n % 2) (by omega)
  have hn : 2 * (n / 2) + n % 2 = n := by omega
  rw [hn] at heqR heqI
  rw [heqR, heqI]

/-- Step helper: combines concrete hard-core prediction indistinguishability for
`GoldreichLevin.paddedPredicate` and concrete pseudouniformity for `g` into concrete PRG
indistinguishability of `GoldreichLevin.generator g` with stretch `n ↦ n + 1`, taking explicit
reduction admissibility hypotheses `hwithin_hc` and `hwithin_pu`. -/
theorem goldreichLevinPRG_indistinguishableWithin_of_reduction_le
    {TargetResource HCResource PUResource : Type*}
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {HCWithin : ℕ → HCResource → Distinguisher → Prop}
    {PUWithin : ℕ → PUResource → Distinguisher → Prop}
    (g : List Bool → List Bool)
    (mapHC : ℕ → TargetResource → HCResource)
    (mapPU : ℕ → TargetResource → PUResource)
    (ε_hc : ℕ → HCResource → ℝ≥0) (ε_pu : ℕ → PUResource → ℝ≥0)
    (hhc : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval
        (predictionGame (GoldreichLevin.paddedFunction g) GoldreichLevin.paddedPredicate D n))
      (fun _ _ => PMF.uniformOfFintype Bool) HCWithin ε_hc)
    (hpu : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame g D n))
      (fun D n => ProbComp.eval (prgIdealGame id D n)) PUWithin ε_pu)
    (hwithin_hc : ∀ n r D, TargetWithin n r D →
      HCWithin n (mapHC n r) (hardCorePredictor D false) ∧
      HCWithin n (mapHC n r) (hardCorePredictor D true))
    (hwithin_pu : ∀ n r D, TargetWithin n r D →
      PUWithin (n / 2) (mapPU n r) (glPadDistinguisher D (n % 2))) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame (GoldreichLevin.generator g) D n))
      (fun D n => ProbComp.eval (prgIdealGame (fun m => m + 1) D n))
      TargetWithin (fun n r => ε_hc n (mapHC n r) + ε_pu (n / 2) (mapPU n r)) := by
  intro n r D hD
  have h1 : Game.advantage
      (ProbComp.eval (prgRealGame (GoldreichLevin.generator g) D n))
      (distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction g) n) (D n)) ≤
        ε_hc n (mapHC n r) := by
    have hadv := hardCore_advantage_le (GoldreichLevin.paddedFunction g)
      GoldreichLevin.paddedPredicate D n
    have hfalse := hhc n (mapHC n r) (hardCorePredictor D false) (hwithin_hc n r D hD).1
    have htrue := hhc n (mapHC n r) (hardCorePredictor D true) (hwithin_hc n r D hD).2
    change Game.advantage
      (ProbComp.eval (prgRealGame (GoldreichLevin.generator g) D n))
      (distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction g) n) (D n)) ≤ _ at hadv
    have hsum : (predictionAdvantage (GoldreichLevin.paddedFunction g)
        GoldreichLevin.paddedPredicate (hardCorePredictor D false) n +
        predictionAdvantage (GoldreichLevin.paddedFunction g)
        GoldreichLevin.paddedPredicate (hardCorePredictor D true) n) / 2 ≤
        ε_hc n (mapHC n r) := by
      have h2 := add_le_add hfalse htrue
      change predictionAdvantage (GoldreichLevin.paddedFunction g)
        GoldreichLevin.paddedPredicate (hardCorePredictor D false) n +
        predictionAdvantage (GoldreichLevin.paddedFunction g)
        GoldreichLevin.paddedPredicate (hardCorePredictor D true) n ≤
        ε_hc n (mapHC n r) + ε_hc n (mapHC n r) at h2
      calc
        (_ + _) / 2 ≤ (ε_hc n (mapHC n r) + ε_hc n (mapHC n r)) / 2 :=
          div_le_div_of_nonneg_right h2 zero_le_two
        _ = ε_hc n (mapHC n r) := by
          rw [← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
    exact hadv.trans hsum
  have h2 : Game.advantage
      (distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction g) n) (D n))
      (ProbComp.eval (prgIdealGame (fun m => m + 1) D n)) ≤ ε_pu (n / 2) (mapPU n r) := by
    rw [eval_prgIdealGame]
    exact (advantage_hardCoreIdeal_padded_le g D n).trans
      (hpu (n / 2) (mapPU n r) (glPadDistinguisher D (n % 2)) (hwithin_pu n r D hD))
  exact (Game.advantage_triangle _ _ _).trans (add_le_add h1 h2)

end GoldreichLevinPRG

section Attacks

/-- Explicit deterministic distinguisher accepting iff every bit of the word is `false`. -/
@[expose] def allFalseDist : Distinguisher :=
  fun _ word => pure (word.all Bool.not)

/-- `allFalseDist` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_allFalseDist : IsPPT encBool allFalseDist := by
  unfold allFalseDist
  ppt

private theorem bind_uniformList_all_not (m : ℕ) :
    (BitString.uniformList m).bind (fun w => PMF.pure (w.all Bool.not)) =
      (BitString.uniformList m).map (fun w => decide (w = List.replicate m false)) := by
  change (BitString.uniformList m).bind (PMF.pure ∘ fun w => w.all Bool.not) = _
  rw [PMF.bind_pure_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun w hw => ?_
  have hlen := BitString.length_of_mem_support_uniformList hw
  have hiff : (w.all Bool.not = true) ↔ w = List.replicate m false := by
    rw [List.all_eq_true, List.eq_replicate_iff]
    constructor
    · intro h
      refine ⟨hlen, fun b hb => ?_⟩
      simpa using h b hb
    · rintro ⟨_, h⟩ b hb
      simpa using h b hb
  rcases h : w.all Bool.not with _ | _
  · simp [hiff.not.mp (by simp [h])]
  · simp [hiff.mp h]

/-- **All-false bias attack.** For any generator `g` whose `n`-bit seeds all map to the zero word
of length `length n`, `allFalseDist` achieves exact distinguishing advantage `1 - 2 ^ (-length n)`.
-/
theorem advantage_prg_allFalseDist_eq (g : List Bool → List Bool) (length : ℕ → ℕ) (n : ℕ)
    (hconst : ∀ v, v.length = n → g v = List.replicate (length n) false) :
    Game.advantage (ProbComp.eval (prgRealGame g allFalseDist n))
        (ProbComp.eval (prgIdealGame length allFalseDist n)) =
      1 - ((2 : ℝ≥0) ^ length n)⁻¹ := by
  have hreal : ProbComp.eval (prgRealGame g allFalseDist n) = PMF.pure true := by
    simp only [prgRealGame, allFalseDist, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure]
    refine (PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _)
    simp [hconst v (BitString.length_of_mem_support_uniformList hv)]
  have hideal : ProbComp.eval (prgIdealGame length allFalseDist n) true =
      (((2 : ℝ≥0) ^ length n)⁻¹ : ℝ≥0∞) := by
    rw [eval_prgIdealGame, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
    simp only [allFalseDist, ProbComp.eval_pure]
    rw [bind_uniformList_all_not (length n), BitString.uniformList_map_apply]
    have hcard :
        (Finset.univ.filter fun r : Fin (length n) → Bool =>
          decide (List.ofFn r = List.replicate (length n) false) = true).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨fun _ => false, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
      · simp
      · intro r hr
        rw [Finset.mem_filter, decide_eq_true_eq] at hr
        funext i
        have hi := congrArg (fun l : List Bool => l[i.val]?) hr.2
        simpa [i.isLt] using hi
    rw [hcard, Nat.cast_one, one_div, ← ENNReal.coe_pow,
      ← ENNReal.coe_inv (pow_ne_zero _ two_ne_zero)]
    simp
  have hsucc : Game.succProbability (ProbComp.eval (prgIdealGame length allFalseDist n)) =
      ((2 : ℝ≥0) ^ length n)⁻¹ := by
    rw [Game.succProbability, hideal, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow,
      ENNReal.toNNReal_coe]
  have hpure : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  rw [Game.advantage, hreal, hpure, hsucc, NNReal.nndist_eq,
    tsub_eq_zero_of_le (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)), max_eq_left zero_le]

/-- Any distinguisher class `Within` admitting `allFalseDist` cannot achieve concrete advantage
strictly below `1 - 2 ^ (-length n)` against zero-constant generators at parameter `n`. -/
theorem not_indistinguishableWithin_allFalse {Resource : Type*}
    (g : List Bool → List Bool) (length : ℕ → ℕ)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource)
    (hconst : ∀ v, v.length = n → g v = List.replicate (length n) false)
    (hD : Within n r allFalseDist) (hε : ε n r < 1 - ((2 : ℝ≥0) ^ length n)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun D m => ProbComp.eval (prgRealGame g D m))
      (fun D m => ProbComp.eval (prgIdealGame length D m)) Within ε := by
  intro h
  have hle := h n r allFalseDist hD
  rw [advantage_prg_allFalseDist_eq g length n hconst] at hle
  exact not_le_of_gt hε hle

/-- Explicit deterministic distinguisher accepting iff the challenge word starts with `false`. -/
@[expose] def headFalseDist : Distinguisher :=
  fun _ word => pure (!word.headD true)

/-- `headFalseDist` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_headFalseDist : IsPPT encBool headFalseDist := by
  unfold headFalseDist
  ppt

/-- **First-bit leakage attack.** Whenever `0 < length n` and every `n`-bit seed maps to a word
whose first bit is `false`, `headFalseDist` achieves exact distinguishing advantage `1 / 2`. -/
theorem advantage_prg_headFalseDist_eq (g : List Bool → List Bool) (length : ℕ → ℕ) (n : ℕ)
    (hlen : 0 < length n) (hhead : ∀ v, v.length = n → (g v).head? = some false) :
    Game.advantage (ProbComp.eval (prgRealGame g headFalseDist n))
        (ProbComp.eval (prgIdealGame length headFalseDist n)) = 1 / 2 := by
  have hreal : ProbComp.eval (prgRealGame g headFalseDist n) = PMF.pure true := by
    simp only [prgRealGame, headFalseDist, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure]
    refine (PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _)
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp
      (hhead v (BitString.length_of_mem_support_uniformList hv))
    simp [ht]
  have hideal : ProbComp.eval (prgIdealGame length headFalseDist n) =
      PMF.uniformOfFintype Bool := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
    rw [eval_prgIdealGame, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, hm,
      BitString.uniformList_succ]
    simp only [headFalseDist, pmf_norm, List.headD_cons, PMF.bind_const]
    exact PMF.uniformOfFintype_map_equiv
      ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  have hpure : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  have hunif : Game.succProbability (PMF.uniformOfFintype Bool) = 1 / 2 := by
    rw [Game.succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]
  rw [hreal, hideal, Game.advantage, hpure, hunif, NNReal.nndist_eq,
    tsub_eq_zero_of_le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1), max_eq_left zero_le]
  exact (eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))).symm

/-- Any distinguisher class `Within` admitting `headFalseDist` cannot achieve concrete advantage
strictly below `1 / 2` against a generator whose outputs have fixed first bit `false`. -/
theorem not_indistinguishableWithin_headFalse {Resource : Type*}
    (g : List Bool → List Bool) (length : ℕ → ℕ)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hlen : 0 < length n)
    (hhead : ∀ v, v.length = n → (g v).head? = some false)
    (hD : Within n r headFalseDist) (hε : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun D m => ProbComp.eval (prgRealGame g D m))
      (fun D m => ProbComp.eval (prgIdealGame length D m)) Within ε := by
  intro h
  have hle := h n r headFalseDist hD
  rw [advantage_prg_headFalseDist_eq g length n hlen hhead] at hle
  exact not_le_of_gt hε hle

end Attacks

end Cslib.Crypto
