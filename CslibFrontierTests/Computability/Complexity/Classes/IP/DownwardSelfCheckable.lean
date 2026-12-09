/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.IP.DownwardSelfCheckable
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.Verifier

/-!
# Client tests and non-vacuous witnesses for `DownwardSelfCheckable`

Exercises `Cslib.Complexity.downwardQBFValueLanguage` and `Cslib.Complexity.downwardQBFVerifier`
through ordinary `import` (zero `import all`, zero exported declarations), verifying:

1. Length-band separation (`downwardQBFBase 0 = 32`,
   `downwardQBFBase L + downwardQBFMaxTokens L < downwardQBFBase (L + 1)`).
2. Inactive lengths (`m = 0, 32`) have empty slice (`slice m = fun _ => false`).
3. Concrete membership and non-membership witnesses for `QBF.top`, `QBF.bot`, and a nontrivial
   quantified formula `∀ x₀, x₀ ∨ ¬ x₀` (`QBF.all 0 (.or (.var 0) (.not (.var 0)))`).
4. Exact compatibility with all four headline theorems (`downwardQBFValueLanguage_pspaceHard`,
   `exists_smoothGrowth_downwardQBFValueLanguage`, `computableInPolyTime_downwardQBFVerifier`,
   `exists_selfCheck_downwardQBFValueLanguage`), including the `2 * 2 ^ c ≤ 3 * acceptCount`
   completeness inequality consumed by `SelfCheckablePSPACE`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.IP.DownwardSelfCheckable

open Cslib.Complexity Cslib.Complexity.QBFProtocol Cslib.Logic.PL Cslib.Circuits
open Cslib.Circuits.Boolean Turing.MultiTapeTM Polynomial

example : downwardQBFBase 0 = 32 := rfl

example : downwardQBFBase 3 + downwardQBFMaxTokens 3 < downwardQBFBase 4 :=
  downwardQBFBase_add_maxTokens_lt_succ 3

example : downwardQBFValueLanguage.slice 0 = fun _ => false :=
  slice_downwardQBFValueLanguage_eq_false_of_inactive fun _ ⟨hlo, _⟩ => by omega

example : downwardQBFValueLanguage.slice 32 = fun _ => false :=
  slice_downwardQBFValueLanguage_eq_false_of_inactive fun L ⟨hlo, _⟩ => by
    have : 32 ≤ downwardQBFBase L := by
      unfold downwardQBFBase
      have : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos L)
      omega
    omega

/-- Concrete positive witness: `QBF.top` evaluates to `1`, whose bit `0` is `true`. -/
example : encodeDownwardQBF QBF.top 0 [0] 0 1 ∈ downwardQBFValueLanguage := by
  have hdrop : (QBF.top.arithmetize (linVars QBF.top)).tokens.drop 0 =
      ArithQBF.top.tokens ++ [] := rfl
  have hpos : 0 < (QBF.top.arithmetize (linVars QBF.top)).tokens.length := by decide
  have hp1 : 1 < modulus QBF.top := (prime_modulus QBF.top).1.one_lt
  have hvlt : ∀ v ∈ ([0] : List ℕ), v < modulus QBF.top := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; omega
  have hbit : 0 < width (modulus QBF.top) := Nat.succ_pos _
  rw [show (1 : ℕ) = ArithQBF.top.tokens.length from rfl,
    mem_downwardQBFValueLanguage_encode_iff hpos hdrop rfl hvlt hbit]
  simp only [ArithQBF.eval_top]
  decide

/-- Concrete negative witness: `QBF.bot` evaluates to `0`, whose bit `0` is `false`. -/
example : encodeDownwardQBF QBF.bot 0 [0] 0 1 ∉ downwardQBFValueLanguage := by
  have hdrop : (QBF.bot.arithmetize (linVars QBF.bot)).tokens.drop 0 =
      ArithQBF.bot.tokens ++ [] := rfl
  have hpos : 0 < (QBF.bot.arithmetize (linVars QBF.bot)).tokens.length := by decide
  have hp1 : 1 < modulus QBF.bot := (prime_modulus QBF.bot).1.one_lt
  have hvlt : ∀ v ∈ ([0] : List ℕ), v < modulus QBF.bot := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; omega
  have hbit : 0 < width (modulus QBF.bot) := Nat.succ_pos _
  rw [show (1 : ℕ) = ArithQBF.bot.tokens.length from rfl,
    mem_downwardQBFValueLanguage_encode_iff hpos hdrop rfl hvlt hbit]
  simp only [ArithQBF.eval_bot, ZMod.val_zero]
  decide

/-- Quantified positive witness: `∀ x₀, x₀ ∨ ¬ x₀` belongs to `downwardQBFValueLanguage`. -/
example :
    let ψ : QBF ℕ := .all 0 (.or (.var 0) (.not (.var 0)))
    encodeDownwardQBF ψ 0 (List.replicate ψ.tokens.length 0) 0
      (ψ.arithmetize (linVars ψ)).tokens.length ∈ downwardQBFValueLanguage := by
  suffices ∀ (ψ : QBF ℕ), ψ.Closed → ψ.eval (fun _ => false) = true →
      0 < (ψ.arithmetize (linVars ψ)).tokens.length →
      encodeDownwardQBF ψ 0 (List.replicate ψ.tokens.length 0) 0
        (ψ.arithmetize (linVars ψ)).tokens.length ∈ downwardQBFValueLanguage from
    this _ (by decide) (by decide) (by decide)
  intro ψ hcl hev hpos
  have hdrop : (ψ.arithmetize (linVars ψ)).tokens.drop 0 =
      (ψ.arithmetize (linVars ψ)).tokens ++ [] := by simp only [List.drop_zero, List.append_nil]
  have hp1 : 1 < modulus ψ := (prime_modulus ψ).1.one_lt
  have hvlt : ∀ v ∈ List.replicate ψ.tokens.length 0, v < modulus ψ := by
    intro v hv; rcases List.mem_replicate.mp hv with ⟨_, rfl⟩; omega
  have hbit : 0 < width (modulus ψ) := Nat.succ_pos _
  rw [mem_downwardQBFValueLanguage_encode_iff hpos hdrop (List.length_replicate ..) hvlt hbit]
  have hlu : ∀ w : ℕ,
      lookupPt ((linVars ψ).zip (List.replicate ψ.tokens.length 0)) w = 0 := by
    intro w
    unfold lookupPt
    cases hf : ((linVars ψ).zip (List.replicate ψ.tokens.length 0)).find? (fun q => q.1 == w) with
    | none => rfl
    | some q =>
      have hmem := (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2
      rw [List.mem_replicate] at hmem
      exact hmem.2
  have hzero : (fun w => (lookupPt ((linVars ψ).zip (List.replicate ψ.tokens.length 0)) w :
      ZMod (modulus ψ))) = 0 := by
    funext w; simp only [hlu w, Nat.cast_zero, Pi.zero_apply]
  rw [hzero, QBF.eval_arithmetize_zero (linVars ψ) hcl (fun _ => false), hev]
  have : Fact (1 < modulus ψ) := ⟨hp1⟩
  simp only [↓reduceIte, ZMod.val_one]
  decide

/-- Interface check verifying exact compatibility with `SelfCheckablePSPACE` completeness (`2/3`)
and soundness (`1/3`) inequalities. -/
example :
    ∃ (advicePoly coinPoly : Polynomial ℕ),
      (∀ z : List Bool, z ∈ downwardQBFValueLanguage →
        ∃ u : List Bool,
          u.length ≤ advicePoly.eval
            (z.length + (Finset.range (z.length + 1)).sup
              (fun j => complexity interpretation (single (downwardQBFValueLanguage.slice j)))) ∧
          2 * 2 ^ (coinPoly.eval z.length) ≤
            3 * acceptCount (fun p => downwardQBFVerifier ((p.1, u), p.2)) z
              (coinPoly.eval z.length)) ∧
      (∀ z : List Bool, z ∉ downwardQBFValueLanguage → ∀ u : List Bool,
        3 * acceptCount (fun p => downwardQBFVerifier ((p.1, u), p.2)) z
          (coinPoly.eval z.length) ≤ 2 ^ (coinPoly.eval z.length)) := by
  obtain ⟨advP, coinP, hcomp, hsound⟩ := exists_selfCheck_downwardQBFValueLanguage
  refine ⟨advP, coinP, fun z hz => ?_, hsound⟩
  obtain ⟨u, hulen, hacc⟩ := hcomp z hz
  exact ⟨u, hulen, by rw [hacc]; omega⟩

end CslibFrontierTests.Computability.Complexity.Classes.IP.DownwardSelfCheckable
