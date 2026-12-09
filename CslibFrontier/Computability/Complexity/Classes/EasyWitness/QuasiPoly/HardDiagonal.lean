/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.PH.Kannan
import CslibFrontier.Computability.Circuit.Boolean.Substitution

/-!
# A padded `PSPACE` language that is hard at every large length

A language in `PSPACE` that needs more than `s n` gates at every large length `n`, for the
superpolynomial `s = padLen`, for the proof of [MurrayWilliams2018], Theorem 3.1. Kannan's language
([Kannan1981]), padded with `true`s, plays the role of `L_diag` of their Theorem 2.3 at
`s = padLen`; [MurrayWilliams2018] build `L_diag` by folklore diagonalization. A word `y` is in the
padded language when `y` followed by `padLen |y|` letters `true` is in Kannan's language. At the
padded length `N = n + padLen n`, Kannan's language reads only its first `O(log N) = O((log n) ^ 2)`
bits, which are among the first `n`, and its slice needs more than `N + 1` gates. Fixing the other
`n` inputs shows that the padded slice needs more than `padLen n` gates.

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPoly.padLen`: the padding length, `2 ^ (log₂ n + 1) ^ 2`.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.exists_padded_PSPACE_eventually_lt`: the padded
  language is in `PSPACE` and its slices need more than `padLen n` gates at all large `n`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorem 2.3
* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*, technical memo
  MIT/LCS/TM-205][Kannan1981]
-/

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM Filter

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

/-- The padding length at input length `n`: `2 ^ (⌊log₂ n⌋ + 1) ^ 2`, quasi-polynomial in `n`
and larger than every polynomial. -/
@[expose] def padLen (n : ℕ) : ℕ := 2 ^ (Nat.log 2 n + 1) ^ 2

/-- The padding is longer than the instance. -/
theorem lt_padLen (n : ℕ) : n < padLen n := by
  refine (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).trans_le ?_
  exact Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num : 2 ≠ 0) _)

/-- The padding length exceeds every polynomial: `C * (n + 1) ^ e ≤ padLen n` for all large `n`.
-/
theorem eventually_mul_pow_le_padLen (C e : ℕ) :
    ∀ᶠ n in atTop, C * (n + 1) ^ e ≤ padLen n := by
  filter_upwards [eventually_ge_atTop (2 ^ (e + C))] with n hn
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := e + C); omega
  have hL : e + C ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) hn0).2 hn
  have hlt : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  calc C * (n + 1) ^ e ≤ 2 ^ C * (2 ^ (Nat.log 2 n + 1)) ^ e :=
        Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hlt e)
    _ = 2 ^ (C + (Nat.log 2 n + 1) * e) := by rw [← pow_mul, ← pow_add]
    _ ≤ padLen n := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem polylog_le_pow (L : ℕ) (hL : 10 ≤ L) : 3 * (L + 1) ^ 2 + 6 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    rw [pow_succ 2 L]
    nlinarith [ih, sq_nonneg L]

/-- Kannan's language reads only its first `n` bits at the padded length `n + padLen n`, for all
large `n`. -/
private theorem eventually_arity_padLen_le :
    ∀ᶠ n in atTop, Kannan.arity 0 (n + padLen n) ≤ n := by
  filter_upwards [eventually_ge_atTop (2 ^ 10)] with n hn
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := 10); omega
  have hL : 10 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) hn0).2 hn
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have h1 := polylog_le_pow _ hL
  have hlt := lt_padLen n
  have hpad : padLen n * 2 = 2 ^ ((Nat.log 2 n + 1) ^ 2 + 1) := by
    exact (pow_succ 2 _).symm
  have hlog : Nat.log 2 (n + padLen n + 1) < (Nat.log 2 n + 1) ^ 2 + 2 := by
    refine Nat.log_lt_of_lt_pow (by omega) ?_
    calc n + padLen n + 1 ≤ padLen n * 2 := by omega
      _ = 2 ^ ((Nat.log 2 n + 1) ^ 2 + 1) := hpad
      _ < 2 ^ ((Nat.log 2 n + 1) ^ 2 + 2) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold Kannan.arity
  nlinarith

/-- Membership of a padded word in Kannan's language, through its first hard table. -/
private theorem padded_mem_iff {n : ℕ} {T : List Bool}
    (hT : IsFirstHardTable (Kannan.IsHard 0 (n + padLen n)) T) (u : List Bool) (hu : u.length = n) :
    u ++ List.replicate (padLen u.length) true ∈ Kannan.language 0 ↔
      MCSP.tableValue T ((u ++ List.replicate (padLen n) true).take
        (Kannan.arity 0 (n + padLen n))) = true := by
  subst hu
  change (∃ T', IsFirstHardTable
      (Kannan.IsHard 0 (u ++ List.replicate (padLen u.length) true).length) T' ∧ _) ↔ _
  simp only [List.length_append, List.length_replicate]
  exact ⟨fun ⟨T', hT', h⟩ => hT.unique (fun _ h => h.1) hT' ▸ h, fun h => ⟨T, hT, h⟩⟩

/-- **A padded `PSPACE` language that is hard at every large length**: some language `A` in
`PSPACE` pads to a language, whose word `y` is in it when `y` followed by `padLen |y|` letters
`true` is in `A`, whose slices need more than `padLen n` gates at all large `n`. Kannan's
language, padded, plays the role of `L_diag` of [MurrayWilliams2018], Theorem 2.3, at
`s = padLen`; [MurrayWilliams2018] build `L_diag` by folklore diagonalization. -/
theorem exists_padded_PSPACE_eventually_lt :
    ∃ A : Language Bool, (A : Set (List Bool)) ∈ PSPACE encBits ∧
      ∀ᶠ n in atTop, padLen n < complexity interpretation
        (single (Language.slice ({y | y ++ List.replicate (padLen y.length) true ∈ A} :
          Language Bool) n)) := by
  refine ⟨Kannan.language 0, Kannan.language_mem_PSPACE 0, ?_⟩
  have hhard : ∀ᶠ n in atTop, ∃ T, Kannan.IsHard 0 (n + padLen n) T :=
    (tendsto_atTop_mono (fun n : ℕ => Nat.le_add_right n (padLen n)) tendsto_id).eventually
      (Kannan.eventually_exists_isHard 0)
  filter_upwards [eventually_arity_padLen_le, hhard, eventually_ge_atTop 1] with n hm hT hn1
  obtain ⟨T, hT⟩ := exists_isFirstHardTable hT
  set P : Language Bool := {y | y ++ List.replicate (padLen y.length) true ∈ Kannan.language 0}
  have hfun : MCSP.tableFunction (Kannan.arity 0 (n + padLen n)) T =
      fun y => P.slice n (substitute (padInputs (Kannan.arity 0 (n + padLen n)) n) y) := by
    funext y
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    have hu : (List.ofFn (substitute (padInputs (Kannan.arity 0 (n + padLen n)) n)
        y)).length = n := List.length_ofFn
    change _ ↔ (List.ofFn _) ++ _ ∈ Kannan.language 0
    rw [padded_mem_iff hT _ hu, List.take_append_of_le_length (by rw [hu]; exact hm),
      take_ofFn_substitute_padInputs hm]
    exact Iff.rfl
  have hc := hT.1.2
  rw [hfun] at hc
  have hsub := complexity_substitute_le (padInputs (Kannan.arity 0 (n + padLen n)) n)
    (P.slice n)
  have hth : Kannan.threshold 0 (n + padLen n) = n + padLen n + 1 := by
    simp [Kannan.threshold]
  omega

end Cslib.Complexity.EasyWitness.QuasiPoly
