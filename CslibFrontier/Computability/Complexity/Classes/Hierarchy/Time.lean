/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Cutoff
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.ShortDesc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Foundations.Data.Nat.AddPow
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# The time hierarchy theorem

The deterministic time class `Cslib.Complexity.DTIME enc t` of
`CslibFrontier.Computability.Complexity.Classes.Time` consists of the problems that some machine
with
a binary alphabet and finitely many states decides within time `c₁ * t n + c₂`, for constants `c₁`
and `c₂`, on instances whose encoding under `enc` has length `n`. A bound `t` is
*time-constructible* (`Cslib.Complexity.TimeConstructible`) when such a machine computes `t n` in
binary from any word of length `n` within time `O(t n)`; so are `2 ^ n` and `(n + 1) ^ k` for
`k ≥ 2`. These definitions and their generic API are in
`CslibFrontier.Computability.Complexity.Classes.Constructible`.

## The time hierarchy theorem

The clocked diagonal `Cslib.Complexity.clockedDiagonal J` of
`CslibFrontier.Computability.Complexity.Classes.Hierarchy` runs the machine described at the start
of
its input `x` on `x` for `J x.length` steps with the universal function, and negates the verdict;
the diagonal function `Cslib.Complexity.diagonal` has the clock `2 ^ n`.
`Cslib.Complexity.timeDiagonal J` applies it only when the framed description is short,
`2 ^ |undelimit x| ≤ |x|` (`Cslib.Complexity.Diagonal.shortDesc`, in
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.ShortDesc`), and answers `false`
otherwise.
Decoding a description of `L` bits takes time polynomial in `L`, of a degree fixed by the decoder,
hence `O(2 ^ L)`, which is `O(n)` on short descriptions; padded descriptions are short.

For short descriptions, the decoded description and coded input have total length `O(n + 1)`.
In the shared run-and-verdict certificate, separate that contribution from the binary clock
length. The fourth power of the padded binary clock length alone is `O(J n + 1)`, adding one
clock factor to the quadratic clock dependence of the simulation. The stated common time and
space exponents are deliberately loose. Thus the problem decided by
`timeDiagonal J` is in `DTIME ((n + 1) ^ 5 * (J n + 1) ^ 3)` for a time-constructible clock `J`
(`Cslib.Complexity.setOf_timeDiagonal_mem_DTIME`). It is not in `DTIME f` when every `c * f n + c`
is eventually below `J n`, by the diagonal argument
(`Cslib.Complexity.setOf_timeDiagonal_notMem_DTIME`). In fact each constant need only be beaten
at arbitrarily large lengths (`Cslib.Complexity.setOf_timeDiagonal_notMem_DTIME_of_frequently_le`);
this also yields noninclusion when the bounds are incomparable at other lengths.
Hence `DTIME f ⊂ DTIME g`
[Arora and Barak, Theorem 3.1][AroraBarak09], [Sipser, Theorem 9.10][Sipser2013]:

* when such a time-constructible clock `J` has `(n + 1) ^ 5 * (J n + 1) ^ 3 ≤ g n` eventually
  (`Cslib.Complexity.DTIME_ssubset_DTIME_of_clock`);
* when `f` is time-constructible, `n ≤ f n` and `(n + 1) ^ 8 * (f n + 1) ^ 3 ≤ g n` eventually,
  with the clock `(n + 1) * f n` (`Cslib.Complexity.DTIME_ssubset_DTIME`). As `n ≤ f n`, the gap
  `(f n + 1) ^ 11 ≤ g n` suffices.

The polynomial gap is the overhead of the polynomial-certificate universal interpreter, which is
polynomial in the description and in the clock. `Hierarchy.TimePolylog` uses the `O(t log t)`
universal simulation instead and narrows the gap to a polylogarithmic factor: `g` need only
eventually exceed `n + (log (n + 1) + 1) ^ k * (J n + 1) * (log (J n + 1) + 1)` for an absolute
constant `k`, or `(f n + 1) * (log (f n + 1) + 1) ^ k` for a time-constructible `f`. The textbook
gap `f n * log (f n) = o(g n)` is `Hierarchy.TimeLittleO`, which diagonalizes over descriptions
below a slowly growing cutoff (`Hierarchy.Cutoff`, `Hierarchy.TimeCutoff`).
`Hierarchy.LogClock` reduces the clock inflation to `f n * (Nat.size (f n) + 1)`.
`Hierarchy.Polynomial` uses native padding to prove strictness between every pair of distinct
positive integer polynomial degrees, despite this interpreter overhead.

## Main definitions

* `Cslib.Complexity.timeDiagonal`: the clocked diagonal on short descriptions.

## Main results

* `Cslib.Complexity.computableInO_timeDiagonal`: the clocked diagonal is computable within the
  time of the universal machine.
* `Cslib.Complexity.setOf_timeDiagonal_mem_DTIME`,
  `Cslib.Complexity.setOf_timeDiagonal_notMem_DTIME`: the clocked diagonal is decidable within
  the time of the universal machine, and not within time `O(f)` for clocks beyond every `O(f)`.
* `Cslib.Complexity.setOf_timeDiagonal_notMem_DTIME_of_frequently_le`,
  `Cslib.Complexity.DTIME_not_subset_DTIME_of_clock`: the clock need only dominate each constant
  at arbitrarily large favorable lengths.
* `Cslib.Complexity.DTIME_ssubset_DTIME_of_clock`: the time hierarchy theorem, for a clock.
* `Cslib.Complexity.DTIME_ssubset_DTIME`: the time hierarchy theorem, for a time-constructible
  bound.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Filter

/-! ### The clocked diagonal -/

/-- **The clocked diagonal on short descriptions.** The clocked diagonal
`Cslib.Complexity.clockedDiagonal J` when the description framed at the start of `x` is short
(`Cslib.Complexity.Diagonal.shortDesc`), and `false` otherwise. -/
def timeDiagonal (J : ℕ → ℕ) (x : List Bool) : Bool :=
  if Diagonal.shortDesc x then clockedDiagonal J x else false

/-- The clocked diagonal on short descriptions is the diagonal below the cutoff `Nat.size`:
`2 ^ L ≤ n` exactly when `L < Nat.size n`. -/
theorem timeDiagonal_eq_cutDiagonal (J : ℕ → ℕ) : timeDiagonal J = cutDiagonal Nat.size J := by
  funext x
  simp only [timeDiagonal, cutDiagonal, Diagonal.shortDesc, decide_eq_true_eq, Nat.lt_size]

attribute [local irreducible] ComputableInOWithOutput Universal.decodeDesc Universal.eDesc in
open Diagonal in
/-- **The clocked diagonal is computable within the time of the universal machine**: within time
and space `O((n + 1) ^ 5 * (J n + 1) ^ 3)` on inputs of length `n`, for a time-constructible clock
`J`, charging the shortness test, decoding, the symbols, the clock, the universal run and the
test. -/
theorem computableInO_timeDiagonal {J : ℕ → ℕ} (hJ : TimeConstructible J) :
    ComputableInOWithOutput (timeDiagonal J) encBits encBool
      (fun x => (x.length + 1) ^ 5 * (J x.length + 1) ^ 3)
      fun x => (x.length + 1) ^ 5 * (J x.length + 1) ^ 3 := by
  obtain ⟨dd, ed, hdec⟩ := exists_computableInDegree_decodeDesc
  have hu : ComputableInOWithOutput undelimit encBits encBits (fun x => x.length) fun x =>
    x.length :=
    ComputableInOWithOutput.of_linear (.of_undelimit fun _ => rfl)
  have hdesc := hdec.inO.comp hu
  let input (x : List Bool) := (decodeDesc (undelimit x), x.map eBit, J x.length)
  have hpre : ComputableInOWithOutput input encBits eIn _ _ :=
    hdesc.prod (Universal.computableInO_map_eBit.prod hJ.computableInO)
  have h := computableInO_shortDesc.ite (computableInO_universal_verdict.comp hpre)
    (ComputableInOWithOutput.const (encMid := encBool) false)
  obtain ⟨cD, hcD⟩ := hdesc.length_le
  obtain ⟨cA, hcA⟩ := PolynomiallyBounded.exists_le_mul_two_pow (p := fun u => (u + 1) ^ dd)
    (by fun_prop)
  obtain ⟨C, hC⟩ := exists_pow_length_encNat_le 4
  let P := 2 * (cD * (cA + 1)) + 9
  let K := 16 * (P ^ 4 + C)
  let W (x : List Bool) := (x.length + 1) ^ 5 * (J x.length + 1) ^ 3
  have hA (x : List Bool) (hs : shortDesc x = true) :
      ((undelimit x).length + 1) ^ dd ≤ cA * (x.length + 1) :=
    (hcA _).trans (Nat.mul_le_mul_left _ ((of_decide_eq_true hs).trans (Nat.le_succ _)))
  have hT (x : List Bool) (hs : shortDesc x = true) :
      ((eIn (input x)).length + 1) ^ 4 * (J x.length + 1) ^ 2 ≤ K * W x := by
    let N := x.length + 1
    let Y := J x.length + 1
    let L := (encNat (J x.length)).length + 1
    have hD : (eDesc (decodeDesc (undelimit x))).length ≤ cD * ((cA + 1) * N) := by
      apply (hcD x).trans
      apply Nat.mul_le_mul_left
      rw [Nat.add_mul, Nat.one_mul]
      have := hA x hs
      dsimp only [N]
      simp only [encBits_apply]
      omega
    have hI : (eIn (input x)).length + 1 ≤ P * N + L := by
      have hN := length_encList_map_eBit_le x
      have hP : P * N = 2 * (cD * ((cA + 1) * N)) + 9 * N := by dsimp only [P]; ring
      dsimp only [N] at hD hP
      simp only [input, length_encProd, L, N]
      omega
    have hN : N ^ 4 ≤ N ^ 5 * Y :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hY : Y ≤ N ^ 5 * Y :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
    have hI4 : ((eIn (input x)).length + 1) ^ 4 ≤ K * (N ^ 5 * Y) := calc
      _ ≤ (P * N + L) ^ 4 := Nat.pow_le_pow_left hI 4
      _ ≤ 2 ^ 4 * ((P * N) ^ 4 + L ^ 4) := Cslib.ForMathlib.Nat.add_pow_le_two_pow_mul _ _ _
      _ ≤ 16 * (P ^ 4 * (N ^ 5 * Y) + C * (N ^ 5 * Y)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hN)
          ((hC _).trans (Nat.mul_le_mul_left _ hY)))
      _ = _ := by dsimp only [K]; ring
    exact (Nat.mul_le_mul_right (Y ^ 2) hI4).trans_eq (by dsimp only [W, N, Y]; ring)
  have hST (x : List Bool) :
      ((eIn (input x)).length + 1) ^ 2 * (J x.length + 1) ≤
        ((eIn (input x)).length + 1) ^ 4 * (J x.length + 1) ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
      (Nat.le_self_pow two_ne_zero _)
  refine h.mono (K + cA + 4) (fun x => ?_) fun x => ?_
  all_goals
    have hN : x.length + 1 ≤ W x :=
      (Nat.le_self_pow (by decide) _).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
    have hY : J x.length + 1 ≤ W x :=
      (Nat.le_self_pow (by decide) _).trans
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))
    have e : (K + cA + 4) * (W x + 1) = K * W x + cA * W x + 4 * W x + (K + cA + 4) := by ring
    change _ ≤ (K + cA + 4) * (W x + 1)
    rw [e]
    simp only [encBits_apply]
    split_ifs with hs
    · have hdec := (hA x hs).trans (Nat.mul_le_mul_left cA hN)
      have ht := hT x hs
      have hspace := (hST x).trans ht
      simp only [input] at ht hspace ⊢
      omega
    · omega

/-- **Diagonalization at arbitrarily large favorable lengths.** The clock need only dominate
each linear bound infinitely often. A description can be padded to every sufficiently large
length, so the diagonal argument does not require eventual domination or monotonicity. -/
theorem setOf_timeDiagonal_notMem_DTIME_of_frequently_le {f J : ℕ → ℕ}
    (hJ : ∀ c, ∃ᶠ n in atTop, c * f n + c ≤ J n) :
    {x | timeDiagonal J x = true} ∉ DTIME encBits f := by
  rw [timeDiagonal_eq_cutDiagonal]
  exact setOf_cutDiagonal_notMem_DTIME
    (fun L => (eventually_ge_atTop (2 ^ L)).mono fun _ h => Nat.lt_size.mpr h) hJ

/-- **The diagonal argument for time.** Eventual domination of every linear time bound is a
sufficient special case of diagonalization at arbitrarily large favorable lengths. -/
theorem setOf_timeDiagonal_notMem_DTIME {f J : ℕ → ℕ}
    (hJ : ∀ c, ∀ᶠ n in atTop, c * f n + c ≤ J n) :
    {x | timeDiagonal J x = true} ∉ DTIME encBits f :=
  setOf_timeDiagonal_notMem_DTIME_of_frequently_le fun c => (hJ c).frequently

/-- The problem of the clocked diagonal is decidable within time
`O((n + 1) ^ 5 * (J n + 1) ^ 3)`. -/
theorem setOf_timeDiagonal_mem_DTIME {J : ℕ → ℕ} (hJ : TimeConstructible J) :
    {x | timeDiagonal J x = true} ∈ DTIME encBits fun n => (n + 1) ^ 5 * (J n + 1) ^ 3 :=
  setOf_mem_DTIME_of_computableInO (computableInO_timeDiagonal hJ)
    (t := fun n => (n + 1) ^ 5 * (J n + 1) ^ 3) fun _ => le_rfl

/-! ### The time hierarchy theorem -/

/-- **Time-class noninclusion from a clock.** Infinitely many favorable lengths for each constant
suffice to separate the upper class from `DTIME f`. Unlike strict inclusion, this statement needs
no comparison between `f` and `g` at the other lengths. -/
theorem DTIME_not_subset_DTIME_of_clock {f g J : ℕ → ℕ} (hJ : TimeConstructible J)
    (hfJ : ∀ c, ∃ᶠ n in atTop, c * f n + c ≤ J n)
    (hg : ∀ᶠ n in atTop, (n + 1) ^ 5 * (J n + 1) ^ 3 ≤ g n) :
    ¬DTIME encBits g ⊆ DTIME encBits f := fun h =>
  setOf_timeDiagonal_notMem_DTIME_of_frequently_le hfJ
    (h (DTIME_mono_of_eventually_le hg (setOf_timeDiagonal_mem_DTIME hJ)))

/-- **A hierarchy for irregular bounds.** The clock must dominate the lower bound only
infinitely often for each constant. Eventual `f ≤ g` supplies the inclusion separately. -/
theorem DTIME_ssubset_DTIME_of_frequently_clock {f g J : ℕ → ℕ} (hJ : TimeConstructible J)
    (hfJ : ∀ c, ∃ᶠ n in atTop, c * f n + c ≤ J n)
    (hfg : ∀ᶠ n in atTop, f n ≤ g n)
    (hg : ∀ᶠ n in atTop, (n + 1) ^ 5 * (J n + 1) ^ 3 ≤ g n) :
    DTIME encBits f ⊂ DTIME encBits g :=
  ⟨DTIME_mono_of_eventually_le hfg, DTIME_not_subset_DTIME_of_clock hJ hfJ hg⟩

/-- **The time hierarchy theorem, for a clock.** If a time-constructible clock `J` eventually
exceeds every `c * f n + c`, then `DTIME f` is strictly contained in every `DTIME g` with
`(n + 1) ^ 5 * (J n + 1) ^ 3 ≤ g n` eventually [Arora and Barak, Theorem 3.1][AroraBarak09]. -/
theorem DTIME_ssubset_DTIME_of_clock {f g J : ℕ → ℕ} (hJ : TimeConstructible J)
    (hfJ : ∀ c, ∀ᶠ n in atTop, c * f n + c ≤ J n)
    (hg : ∀ᶠ n in atTop, (n + 1) ^ 5 * (J n + 1) ^ 3 ≤ g n) :
    DTIME encBits f ⊂ DTIME encBits g := by
  refine DTIME_ssubset_DTIME_of_frequently_clock hJ (fun c => (hfJ c).frequently) ?_ hg
  filter_upwards [hfJ 1, hg] with n h₁ h₂
  have : J n ≤ (n + 1) ^ 5 * (J n + 1) ^ 3 :=
    (Nat.le_succ _).trans ((Nat.le_self_pow (by norm_num) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))))
  omega

/-- **The time hierarchy theorem.** If `f` is time-constructible and `n ≤ f n`, then `DTIME f` is
strictly contained in every `DTIME g` with `(n + 1) ^ 8 * (f n + 1) ^ 3 ≤ g n` eventually
[Arora and Barak, Theorem 3.1][AroraBarak09], [Sipser, Theorem 9.10][Sipser2013]. The gap is the
polynomial overhead of the polynomial-certificate universal interpreter;
`Cslib.Complexity.exists_DTIME_ssubset_DTIME_polylog` narrows it to a polylogarithmic factor. -/
theorem DTIME_ssubset_DTIME {f g : ℕ → ℕ} (hf : TimeConstructible f) (hn : ∀ n, n ≤ f n)
    (hg : ∀ᶠ n in atTop, (n + 1) ^ 8 * (f n + 1) ^ 3 ≤ g n) :
    DTIME encBits f ⊂ DTIME encBits g := by
  refine DTIME_ssubset_DTIME_of_clock (hf.succ_mul hn) (fun c => ?_) (hg.mono fun n h => ?_)
  · filter_upwards [eventually_ge_atTop c] with n hc
    have := hn n
    have : c * f n ≤ n * f n := Nat.mul_le_mul_right _ hc
    rw [Nat.succ_mul]
    omega
  · refine le_trans ?_ h
    calc (n + 1) ^ 5 * ((n + 1) * f n + 1) ^ 3 ≤ (n + 1) ^ 5 * ((n + 1) * (f n + 1)) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [Nat.mul_succ]; omega) 3)
      _ = (n + 1) ^ 8 * (f n + 1) ^ 3 := by ring

end Cslib.Complexity
