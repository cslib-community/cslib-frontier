/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.QPMA
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Verifier
public import CslibFrontier.Computability.MCSP.Basic
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.DerandomizerAgree
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.HardTable
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.ArthurTestSize
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Budget
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.DerandomizerSize
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.EncLen

/-!
# Derandomizing quasi-polynomial Merlin–Arthur with a guessed hard witness

A step after the easy-witness lemma for `NQuasiP`
[Murray and Williams, 2018][MurrayWilliams2018], Lemma 4.1, not that lemma: its derandomization,
after [Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]. Suppose that
every language in `NQuasiP` has circuits of size `2 ^ (c (log₂ n + 1) ^ κ)` for some `c`, and let
`M` be a quasi-polynomial Merlin–Arthur protocol with advice
(`Cslib.Complexity.EasyWitness.QuasiPoly.QPMA`) and `s₂` a length map with
`n ≤ s₂ n ≤ 2 ^ (log₂ n + 1) ^ k`. There is an exponent `K`, fixed by `M` and `k`, with the
following property. Let `V` be a verifier of a language in `NQuasiP`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier`), with witnesses of length `ℓ x`. If for every
`c` some instance `x` has an accepted witness, but none that is the truth table of a function with
at most `2 ^ (c (log₂ |x| + 1) ^ K)` gates, then the language of `M` has circuits of size
`2 ^ (O ((log N) ^ κ))` at both the lengths `N = n` and `N = s₂ n`, for unboundedly many `n`.

A hard `x` of length `m` fixes `n = m + 2`. The language of the derandomizer
`Cslib.Complexity.EasyWitness.QuasiPoly.derandomizer` agrees with the protocol at all lengths `n'`
between `n` and `s₂ n`: Arthur's tests there have `2 ^ (K₁ (log₂ n' + 1) ^ K₂)` gates
(`Cslib.Complexity.EasyWitness.QuasiPoly.exists_test_le`) and at most `2 ^ (log₂ n' + 1) ^ M.k`
coins, with `log₂ n' + 1 ≤ (log₂ m + 2) ^ k + 1`, so the generator needs hardness
`2 ^ ((log₂ m + 1) ^ K)` (`Cslib.Complexity.EasyWitness.QuasiPoly.exists_F_exponent`), and every
table that the check accepts has it. The language is in `NQuasiP`, hence has circuits of that
size, and fixing the prefix `delimit x ++ delimit (M.advice n')` gives circuits for the
protocol.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.exists_frequently_small_pair_of_hardWitnesses`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

open Turing Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Crypto.PRG.NisanWigderson Finset

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

/-- **Agreement on a hard instance.** Let a word `w` carry an instance `x` of `V` that has an
accepted witness, but none that is the truth table of a function hard enough for the generator,
together with the advice of `M`, and let the seed bits suffice for tests of `2 ^ g |z|` gates. Then
the derandomizing language contains `w` exactly when its instance `z` is in the language of `M`. -/
private theorem mem_language_iff_of_hard {cG : ℕ} (hfool : TableGeneratorFools cG)
    (M : QPMA) (V : QuasiPolyVerifier) {g Λ : ℕ → ℕ} {w : List Bool}
    (hok : (undelimit w).length + 2 ≤ (Derandomizer.instOf w).length)
    (hadv : Derandomizer.adviceOf w = M.advice (Derandomizer.instOf w).length)
    (hseed : tableSeedLength (Nat.clog 2 (V.witnessLen (undelimit w)))
      (2 ^ g (Derandomizer.instOf w).length) (M.coinLen (Derandomizer.instOf w).length) ≤
      Λ (Derandomizer.instOf w).length)
    (hS : ∀ π : BitString (M.proofLen (Derandomizer.instOf w).length),
      complexity interpretation
        (single fun r : BitString (M.coinLen (Derandomizer.instOf w).length) =>
          M.arthur ⟨Derandomizer.instOf w, M.advice (Derandomizer.instOf w).length,
            List.ofFn π, List.ofFn r⟩) ≤ 2 ^ g (Derandomizer.instOf w).length)
    {y₀ : List Bool} (hy₀ : y₀.length = V.witnessLen (undelimit w))
    (hVy₀ : V.verify (undelimit w, y₀) = true)
    (hhard : ∀ f : BooleanFunction (Nat.clog 2 (V.witnessLen (undelimit w))),
      complexity interpretation (single f) ≤
        cG * (Nat.clog 2 (V.witnessLen (undelimit w)) + 2 ^ g (Derandomizer.instOf w).length +
          M.coinLen (Derandomizer.instOf w).length + 1) ^ cG →
      ¬ V.verify (undelimit w,
        (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen (undelimit w))) = true) :
    w ∈ (derandomizer M V g Λ).language ↔ Derandomizer.instOf w ∈ M.language := by
  set A := derandomizer M V g Λ
  have htest : ∀ (π : BitString (A.proofLen w)) (r : BitString (A.coinLen w)),
      A.test w (List.ofFn π) (List.ofFn r) = M.arthur ⟨Derandomizer.instOf w,
        M.advice (Derandomizer.instOf w).length, List.ofFn π, List.ofFn r⟩ :=
    fun π r => by rw [← hadv]; rfl
  refine A.mem_language_iff hfool (decide_eq_true hok) hseed (fun π => ?_)
    (fun T hT hchk => lt_complexity_tableFunction_of_take
      (P := fun t => V.verify (undelimit w, t) = true) hhard hT hchk) ?_
    (fun hzK => ?_) (fun hzK π => ?_)
  · simp only [htest]
    exact hS π
  · obtain ⟨T, hT, hTy⟩ := exists_take_eq hy₀
    refine ⟨T, hT, ?_⟩
    change V.verify (undelimit w, T.take (V.witnessLen (undelimit w))) = true
    rw [hTy]
    exact hVy₀
  · obtain ⟨π, hπ⟩ : ∃ π : BitString (A.proofLen w), ∀ ρ : BitString (A.coinLen w),
        M.arthur ⟨Derandomizer.instOf w, M.advice (Derandomizer.instOf w).length,
          List.ofFn π, List.ofFn ρ⟩ = true := (M.mem_language_iff _).1 hzK
    refine ⟨π, ?_⟩
    have hall : #{r : BitString (A.coinLen w) | A.test w (List.ofFn π) (List.ofFn r) = true} =
        2 ^ A.coinLen w := by
      rw [Finset.filter_true_of_mem fun (r : BitString (A.coinLen w)) _ =>
        (htest π r).trans (hπ r)]
      simp
    omega
  · simp only [htest]
    exact M.card_le_of_notMem_language hzK π

/-- The hardness that the generator needs at a length `n` with `log₂ n + 1 ≤ (τ + 1) ^ k + 1` is at
most `2 ^ τ ^ e`. -/
private theorem hardness_le (M : QPMA) {cG K₁ K₂ k e b τ n : ℕ}
    (hF : ∀ τ : ℕ, 2 ≤ τ →
      cG + cG * (τ + K₁ * ((τ + 1) ^ k + 1) ^ K₂ + ((τ + 1) ^ k + 1) ^ M.k + 2) + 4 ≤ τ ^ e)
    (hτ : 2 ≤ τ) (hb : b ≤ 2 ^ τ) (hn : Nat.log 2 n + 1 ≤ (τ + 1) ^ k + 1) :
    cG * (b + 2 ^ logBudget K₁ K₂ n + M.coinLen n + 1) ^ cG ≤ 2 ^ τ ^ e := by
  have hlb : logBudget K₁ K₂ n ≤ K₁ * ((τ + 1) ^ k + 1) ^ K₂ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn K₂)
  have hcb : M.coinLen n ≤ 2 ^ ((τ + 1) ^ k + 1) ^ M.k :=
    ((Nat.le_add_left _ _).trans (M.len_le _)).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left hn _))
  exact (Nat.le_add_right _ 2).trans
    ((hardness_le_two_pow (cG := cG) hb hlb hcb le_rfl le_rfl).trans
      (Nat.pow_le_pow_right (by norm_num) (hF τ hτ)))

/-- **Agreement from `|x| + 2` to `s₂ (|x| + 2)`.** With the budgets of the proof, a long enough
instance `x` of `V` without small witness circuits makes the derandomizing language agree with `M`
on every `z` with `|x| + 2 ≤ |z| ≤ s₂ (|x| + 2)`. -/
private theorem mem_language_iff_of_hardInstance {cG : ℕ} (hfool : TableGeneratorFools cG)
    (M : QPMA) (V : QuasiPolyVerifier) {s₂ : ℕ → ℕ} {k K₁ K₂ e eP eΛ B : ℕ}
    (hs₂ : ∀ n, s₂ n ≤ 2 ^ (Nat.log 2 n + 1) ^ k)
    (hTest : ∀ (z : List Bool) (π : Fin (M.proofLen z.length) → Bool), 2 ≤ z.length →
      complexity interpretation (single fun r : BitString (M.coinLen z.length) =>
        M.arthur ⟨z, M.advice z.length, List.ofFn π, List.ofFn r⟩) ≤
        2 ^ (K₁ * (Nat.log 2 z.length + 1) ^ K₂))
    (hF : ∀ τ : ℕ, 2 ≤ τ →
      cG + cG * (τ + K₁ * ((τ + 1) ^ k + 1) ^ K₂ + ((τ + 1) ^ k + 1) ^ M.k + 2) + 4 ≤ τ ^ e)
    (hP : ∀ u : ℕ, 2 ≤ u → ∀ b ℓ m : ℕ, b ≤ u ^ B → ℓ ≤ K₁ * u ^ K₂ → m ≤ 2 ^ u ^ M.k →
      tableSeedLength b (2 ^ ℓ) m ≤ u ^ eP)
    (heΛ : eP ≤ eΛ) {x y₀ z : List Bool}
    (hB : V.witnessLen x + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) ^ B)
    (hx : 2 ≤ x.length) (hxB : 2 ^ (4 * (B + 1) ^ 2) ≤ x.length)
    (hy₀ : y₀.length = V.witnessLen x) (hVy₀ : V.verify (x, y₀) = true)
    (hxhard : ∀ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
      complexity interpretation (single f) ≤ 2 ^ (Nat.log 2 x.length + 1) ^ e →
      ¬ V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) = true)
    (hz : x.length + 2 ≤ z.length) (hz' : z.length ≤ s₂ (x.length + 2)) :
    Derandomizer.word x (M.advice z.length) z ∈
      (derandomizer M V (logBudget K₁ K₂) (seedBudget K₁ eΛ)).language ↔ z ∈ M.language := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Nat.log 2 x.length + 1 := ⟨_, rfl⟩
  have hτ2 : 2 ≤ τ := by
    have : 1 ≤ Nat.log 2 x.length := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hτB : 4 * (B + 1) ^ 2 ≤ τ := by
    have := Nat.le_log_of_pow_le (b := 2) (by norm_num) hxB
    omega
  have hclog : Nat.clog 2 (V.witnessLen x) ≤ τ ^ B :=
    Nat.clog_le_of_le_pow (by rw [hτ]; omega)
  have hτz : τ ≤ Nat.log 2 z.length + 1 :=
    hτ ▸ Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hlogz : Nat.log 2 z.length + 1 ≤ (τ + 1) ^ k + 1 := by
    have h1 : Nat.log 2 (x.length + 2) + 1 ≤ τ + 1 := by
      have h := Nat.log_mono_right (b := 2) (show x.length + 2 ≤ x.length * 2 by omega)
      rw [Nat.log_mul_base (by norm_num) (by omega)] at h
      omega
    have h2 : z.length ≤ 2 ^ (τ + 1) ^ k :=
      hz'.trans ((hs₂ _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left h1 k)))
    have h3 := (Nat.log_mono_right (b := 2) h2).trans (Nat.log_pow (by norm_num) _).le
    omega
  have hcoin : M.coinLen z.length ≤ 2 ^ (Nat.log 2 z.length + 1) ^ M.k :=
    (Nat.le_add_left _ _).trans (M.len_le _)
  obtain ⟨w, hw⟩ : ∃ w, w = Derandomizer.word x (M.advice z.length) z := ⟨_, rfl⟩
  have hw1 : undelimit w = x := by rw [hw, Derandomizer.undelimit_word]
  have hw2 : Derandomizer.instOf w = z := by rw [hw, Derandomizer.instOf_word]
  have hw3 : Derandomizer.adviceOf w = M.advice (Derandomizer.instOf w).length := by
    rw [hw, Derandomizer.adviceOf_word, Derandomizer.instOf_word]
  rw [← hw]
  subst hw1 hw2
  refine mem_language_iff_of_hard hfool M V hz hw3 ?_ (fun π => hTest _ π (by omega)) hy₀ hVy₀
    fun f hf => hxhard f (hf.trans ?_)
  · exact (hP _ (hτ2.trans hτz) _ _ _ (hclog.trans (Nat.pow_le_pow_left hτz B)) le_rfl
      hcoin).trans (pow_le_seedBudget K₁ _ heΛ)
  · rw [← hτ]
    exact hardness_le M hF hτ2 (hclog.trans ((Nat.pow_le_pow_right (by omega)
      (Nat.le_succ B)).trans (Nat.pow_le_two_pow (by omega) hτB))) hlogz

/-- Fixing a prefix of at most `4 (n + 1) ^ K'` bits in circuits of size
`2 ^ (c (log₂ N + 1) ^ κ)` leaves circuits of the same shape at length `n`. -/
private theorem complexity_slice_le_two_pow_of_prefix {L M : Language Bool} (pre : List Bool)
    {n c κ K' : ℕ} (h : ∀ x : List Bool, x.length = n → (x ∈ L ↔ pre ++ x ∈ M))
    (hM : M ∈ SIZE fun N => 2 ^ (c * (Nat.log 2 N + 1) ^ κ))
    (hpre : pre.length + n ≤ 5 * (n + 1) ^ K') :
    complexity interpretation (single (L.slice n)) ≤
      2 ^ ((c * (K' + 4) ^ κ + 2) * (Nat.log 2 n + 1) ^ κ) := by
  have h1 := complexity_le_of_append_take M pre (le_refl n) (f := L.slice n) fun r => by
    rw [Language.slice_eq_true_iff, List.take_of_length_le (by rw [List.length_ofFn])]
    exact h _ List.length_ofFn
  have hn : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlen : pre.length + n ≤ 2 ^ (3 + (Nat.log 2 n + 1) * K') := by
    rw [pow_add, pow_mul]
    exact hpre.trans (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hn K'))
  have hlog : Nat.log 2 (pre.length + n) + 1 ≤ (K' + 4) * (Nat.log 2 n + 1) := by
    have := (Nat.log_mono_right (b := 2) hlen).trans (Nat.log_pow (by norm_num) _).le
    nlinarith
  have hX : 1 ≤ (Nat.log 2 n + 1) ^ κ := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h2 : c * (Nat.log 2 (pre.length + n) + 1) ^ κ ≤
      c * (K' + 4) ^ κ * (Nat.log 2 n + 1) ^ κ := by
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog κ)
  have h3 := (hM (pre.length + n)).trans (Nat.pow_le_pow_right (by norm_num) h2)
  rw [add_mul]
  generalize c * (K' + 4) ^ κ * (Nat.log 2 n + 1) ^ κ = a at h3 ⊢
  have h4 : 2 ^ a + 2 ≤ 2 ^ (a + 2) := by
    have := Nat.one_le_two_pow (n := a)
    rw [pow_add]
    omega
  exact (h1.trans (Nat.add_le_add_right h3 2)).trans
    (h4.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- **Derandomizing quasi-polynomial Merlin–Arthur with a guessed hard witness**, a step after
[Murray and Williams, 2018][MurrayWilliams2018], Lemma 4.1, in the manner of
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]. Suppose that every
language in `NQuasiP` has circuits of size `2 ^ (c (log₂ n + 1) ^ κ)` for some `c`. Then for every
quasi-polynomial Merlin–Arthur protocol `M` with advice and every length map `s₂` with
`n ≤ s₂ n ≤ 2 ^ (log₂ n + 1) ^ k` there is an exponent `K` such that the following holds for every
verifier `V` of a language in `NQuasiP`, with witnesses of length `ℓ x`. If for every `c` some `x`
has an accepted witness but no accepted witness that is (the first `ℓ x` bits of) the truth table
of a function with at most `2 ^ (c (log₂ |x| + 1) ^ K)` gates, then for some `C` the language of `M`
has circuits of size `2 ^ (C (log₂ N + 1) ^ κ)` at both the lengths `N = n` and `N = s₂ n`, for
unboundedly many `n`. -/
theorem exists_frequently_small_pair_of_hardWitnesses {κ : ℕ}
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits →
      ∃ c : ℕ, L ∈ SIZE fun n => 2 ^ (c * (Nat.log 2 n + 1) ^ κ))
    (M : QPMA) {s₂ : ℕ → ℕ} {k : ℕ}
    (hs₂ : ∀ n, n ≤ s₂ n ∧ s₂ n ≤ 2 ^ (Nat.log 2 n + 1) ^ k) :
    ∃ K : ℕ, ∀ V : QuasiPolyVerifier,
      (∀ c : ℕ, ∃ x y : List Bool, y.length = V.witnessLen x ∧ V.verify (x, y) = true ∧
        ∀ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
          complexity interpretation (single f) ≤ 2 ^ (c * (Nat.log 2 x.length + 1) ^ K) →
          V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) ≠ true) →
      ∃ C : ℕ, ∀ N₀ : ℕ, ∃ n ≥ N₀,
        complexity interpretation (single (M.language.slice n)) ≤
          2 ^ (C * (Nat.log 2 n + 1) ^ κ) ∧
        complexity interpretation (single (M.language.slice (s₂ n))) ≤
          2 ^ (C * (Nat.log 2 (s₂ n) + 1) ^ κ) := by
  classical
  obtain ⟨K₁, K₂, hTest⟩ := exists_test_le M
  obtain ⟨cG, hfool⟩ := exists_tableGenerator_fools
  obtain ⟨e₀, -, hF⟩ := exists_F_exponent cG K₁ K₂ M.k k
  refine ⟨e₀, fun V hfail => ?_⟩
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  obtain ⟨c₀, hsl⟩ := tableSeedLength_le
  obtain ⟨eP, hP⟩ := exists_seed_exponent c₀ B K₁ K₂ M.k hsl
  obtain ⟨eΛ, heΛ⟩ : ∃ eΛ, eΛ = eP + (K₂ + K₁) + M.k := ⟨_, rfl⟩
  set A := derandomizer M V (logBudget K₁ K₂) (seedBudget K₁ eΛ) with hA
  have hmem : A.language ∈ NQuasiP encBits :=
    Derandomizer.language_mem_NQuasiP M V _ _ (computableInPolyTime_logBudget K₁ K₂)
      (computableInPolyTime_seedBudget K₁ eΛ) (logBudget_le_seedBudget (by omega))
      (coinLen_le_two_pow_seedBudget M (by omega)) (seedBudget_le K₁ eΛ)
  obtain ⟨c', hC'⟩ := hN _ hmem
  set K' := max M.k 1
  refine ⟨c' * (K' + 4) ^ κ + 2, fun N₀ => ?_⟩
  obtain ⟨x, ⟨y₀, hy₀, hVy₀⟩, hxlen, hxhard⟩ := V.exists_large_hard
    (s := fun c x => 2 ^ (c * (Nat.log 2 x.length + 1) ^ e₀))
    (fun c x => (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))))
    (fun c c' x hc => Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hc))
    hfail 1 (max (max N₀ 2) (2 ^ (4 * (B + 1) ^ 2)))
  simp only [max_le_iff] at hxlen
  obtain ⟨⟨hN₀x, hx2⟩, hxB⟩ := hxlen
  have hmain : ∀ n : ℕ, x.length + 2 ≤ n → n ≤ s₂ (x.length + 2) →
      complexity interpretation (single (M.language.slice n)) ≤
        2 ^ ((c' * (K' + 4) ^ κ + 2) * (Nat.log 2 n + 1) ^ κ) := by
    intro n hn hns
    have hadv : (M.advice n).length ≤ (n + 1) ^ K' :=
      (M.advice_le n).trans ((Nat.pow_le_pow_left (by
        have := Nat.log_le_self 2 n
        omega) _).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    have hn1 : n + 1 ≤ (n + 1) ^ K' := Nat.le_self_pow (by omega) _
    refine complexity_slice_le_two_pow_of_prefix (delimit x ++ delimit (M.advice n))
      (fun z hz => ?_) hC'
      (by enc_len)
    subst hz
    rw [List.append_assoc]
    exact (mem_language_iff_of_hardInstance hfool M V (fun n => (hs₂ n).2) hTest hF hP
      (by omega) (hB x) hx2 hxB hy₀ hVy₀ (fun f hf => hxhard f (by rwa [one_mul])) hn hns).symm
  exact ⟨x.length + 2, by omega, hmain _ le_rfl (hs₂ _).1, hmain _ (hs₂ _).1 le_rfl⟩

end Cslib.Complexity.EasyWitness.QuasiPoly
