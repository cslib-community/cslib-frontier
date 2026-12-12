/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Quantum.QROM.FiatShamirQrom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete 2-Round Sumcheck Non-Vacuity Witness for Fiat–Shamir QROM Soundness

Exercises `Cslib.Crypto.QROM.fiat_shamir_rbr_qrom_soundness` across the module boundary on a
concrete, message-dependent 2-round Sumcheck interactive proof over `ZMod 101`
(`zModQromRange 101`, [LundFortnowKarloffNisan1992], [CMS2019]) for the zero polynomial
`g(X₀, X₁) = 0` with language `{0}`, per-round RBR soundness error `ε = 1 / 101`, and a `1`-query
quantum adversary achieving exact forging probability `1 / 101 > 0` below the proved bound
`58 / 101 < 1`.
-/

set_option linter.privateModule false

open Finset Cslib Cslib.Quantum Cslib.Crypto.QROM
open scoped BigOperators

private theorem nat_prime_101 : Nat.Prime 101 := by norm_num

private abbrev Sumcheck2Msg := ZMod 101 × ZMod 101

private abbrev Sumcheck2FSQuery :=
  (ZMod 101 × Sumcheck2Msg) ⊕ (ZMod 101 × Sumcheck2Msg × Sumcheck2Msg × ZMod 101)

private def sumcheck2IP : PublicCoinIP 2 (ZMod 101) Sumcheck2Msg (ZMod 101) where
  decide s msgs chals :=
    let p₀ := msgs 0
    let p₁ := msgs 1
    decide (p₀.1 + (p₀.1 + p₀.2) = s ∧
      p₁.1 + (p₁.1 + p₁.2) = p₀.1 + p₀.2 * chals 0 ∧
      p₁.1 + p₁.2 * chals 1 = 0)

-- `sumcheck2IP.decide` genuinely depends on the prover's messages in both rounds.
private example (c : Fin 2 → ZMod 101) :
    sumcheck2IP.decide 0 (fun _ => (0, 0)) c = true ∧
      sumcheck2IP.decide 0 (fun _ => (1, 0)) c = false ∧
      sumcheck2IP.decide 0 (fun j => if j = 0 then (0, 0) else (1, 0)) c = false := by
  have h2 : (1 + (1 + 0) : ZMod 101) ≠ 0 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [sumcheck2IP, add_zero, zero_mul, and_self, decide_true]
  · simp only [sumcheck2IP, decide_eq_false_iff_not, not_and]
    intro h; exact absurd h h2
  · simp only [sumcheck2IP, ↓reduceIte, h10, add_zero, zero_mul, decide_eq_false_iff_not, not_and]
    intro _ h; exact absurd h h2

private def sumcheck2Doomed (s : ZMod 101) : List (Sumcheck2Msg × ZMod 101) → Prop
  | [] => s ≠ 0
  | [(p₀, c₀)] => p₀.1 + (p₀.1 + p₀.2) ≠ s ∨ p₀.1 + p₀.2 * c₀ ≠ 0
  | [(p₀, c₀), (p₁, c₁)] =>
      p₀.1 + (p₀.1 + p₀.2) ≠ s ∨ p₁.1 + (p₁.1 + p₁.2) ≠ p₀.1 + p₀.2 * c₀ ∨
        p₁.1 + p₁.2 * c₁ ≠ 0
  | _ => False

private def sumcheck2GoodStep (s : ZMod 101) (pref : List (Sumcheck2Msg × ZMod 101))
    (m : Sumcheck2Msg) (c : ZMod 101) : Prop :=
  sumcheck2Doomed s (pref ++ [(m, c)])

private theorem sumcheck2_rbr :
    IPRoundByRoundSoundness sumcheck2IP ({0} : Set (ZMod 101))
      sumcheck2Doomed sumcheck2GoodStep where
  init_doomed _ hx h0 := hx (Set.mem_singleton_iff.mpr h0)
  step_doomed _ _ _ _ _ _ hg := hg
  reject_of_doomed s msgs chals hdom := by
    have hof : (List.ofFn fun j : Fin 2 => (msgs j, chals j)) =
        [(msgs 0, chals 0), (msgs 1, chals 1)] := by
      simp only [List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero]
    rw [hof] at hdom
    simp only [sumcheck2IP, decide_eq_false_iff_not]
    rintro ⟨h0, h1, h2⟩
    rcases hdom with hn0 | hn1 | hn2
    · exact hn0 h0
    · exact hn1 h1
    · exact hn2 h2

private theorem linear_sumcheck_root_unique (a b t c₁ c₂ : ZMod 101) (ht : t ≠ 0)
    (hsum : a + (a + b) = t) (h1 : a + b * c₁ = 0) (h2 : a + b * c₂ = 0) :
    c₁ = c₂ := by
  have : Fact (Nat.Prime 101) := ⟨nat_prime_101⟩
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_mul, add_zero] at h1
    rw [h1, hb0, add_zero, add_zero] at hsum
    exact ht hsum.symm
  have h1' : b * c₁ = -a := by rwa [← add_eq_zero_iff_eq_neg']
  have h2' : b * c₂ = -a := by rwa [← add_eq_zero_iff_eq_neg']
  exact mul_left_cancel₀ hb (h1'.trans h2'.symm)

open Classical in
private theorem sumcheck2_bad_card_le (s : ZMod 101) (pref : List (Sumcheck2Msg × ZMod 101))
    (m : Sumcheck2Msg) (hlen : pref.length < 2) (hdom : sumcheck2Doomed s pref) :
    ((univ.filter fun c : ZMod 101 => ¬ sumcheck2GoodStep s pref m c).card : ℝ) ≤
      (1 / 101 : ℝ) * (Fintype.card (ZMod 101) : ℝ) := by
  have hle1 : (univ.filter fun c : ZMod 101 => ¬ sumcheck2GoodStep s pref m c).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
    have hn1 := (mem_filter.mp hc₁).2
    have hn2 := (mem_filter.mp hc₂).2
    match pref with
    | [] =>
      simp only [sumcheck2GoodStep, List.nil_append, sumcheck2Doomed, not_or, not_not] at hn1 hn2
      exact linear_sumcheck_root_unique m.1 m.2 s c₁ c₂ hdom hn1.1 hn1.2 hn2.2
    | [(p₀, c₀)] =>
      simp only [sumcheck2GoodStep, List.singleton_append, sumcheck2Doomed,
        not_or, not_not] at hn1 hn2
      obtain ⟨h0, hsum1, hz1⟩ := hn1
      obtain ⟨_, _, hz2⟩ := hn2
      have ht : p₀.1 + p₀.2 * c₀ ≠ 0 := hdom.resolve_left (fun h => h h0)
      exact linear_sumcheck_root_unique m.1 m.2 (p₀.1 + p₀.2 * c₀) c₁ c₂ ht hsum1 hz1 hz2
    | _ :: _ :: _ =>
      simp only [List.length_cons] at hlen; omega
  have hcard : (Fintype.card (ZMod 101) : ℝ) = 101 := by rw [ZMod.card]; norm_num
  have hcast : ((univ.filter fun c : ZMod 101 => ¬ sumcheck2GoodStep s pref m c).card : ℝ) ≤ 1 := by
    exact_mod_cast hle1
  rw [hcard]; linarith

private def sumcheck2FsEnc :
    IPFSQuery (ZMod 101) Sumcheck2Msg (ZMod 101) → Sumcheck2FSQuery
  | (s, [m₀], []) => Sum.inl (s, m₀)
  | (s, [m₀, m₁], [c₀]) => Sum.inr (s, m₀, m₁, c₀)
  | _ => Sum.inl (0, (0, 0))

private def sumcheck2FsDecode :
    Sumcheck2FSQuery → IPFSQuery (ZMod 101) Sumcheck2Msg (ZMod 101)
  | Sum.inl (s, m₀) => (s, [m₀], [])
  | Sum.inr (s, m₀, m₁, c₀) => (s, [m₀, m₁], [c₀])

private theorem sumcheck2_fs_inv (s : ZMod 101) (ms : Fin 2 → Sumcheck2Msg)
    (j : Fin 2) (chals : Fin 2 → ZMod 101) :
    sumcheck2FsDecode (sumcheck2FsEnc (s, msgPrefix ms j, prevChals chals j)) =
      (s, msgPrefix ms j, prevChals chals j) := by
  fin_cases j <;> rfl

private def sumcheck2WitnessMsgs : Fin 2 → Sumcheck2Msg
  | 0 => (1, -1)
  | 1 => (0, 0)

private instance : DecidableEq Sumcheck2FSQuery :=
  instDecidableEqSum

private noncomputable def sumcheck2WitnessAlg :
    QuantumOracleAlg Sumcheck2FSQuery (ZMod 101) Unit where
  queries := 1
  init := ket (Sum.inl (1, (1, -1)), 0, ())
  unitary _ := LinearIsometry.id

private theorem sumcheck2Witness_run_eq (H : Sumcheck2FSQuery → ZMod 101) :
    sumcheck2WitnessAlg.run addStep H =
      ket (Sum.inl (1, (1, -1)), H (Sum.inl (1, (1, -1))), ()) := by
  simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, sumcheck2WitnessAlg,
    LinearIsometry.id_apply]
  ext ⟨x, y, w⟩
  rw [valueOracle_apply, addStep_apply, ket_apply, ket_apply]
  simp only [Prod.mk.injEq]
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  constructor
  · rintro ⟨rfl, hy, _⟩; exact ⟨rfl, sub_eq_zero.mp hy, trivial⟩
  · rintro ⟨rfl, rfl, _⟩; exact ⟨rfl, sub_self _, trivial⟩

private theorem sumcheck2Witness_verify_iff (H : Sumcheck2FSQuery → ZMod 101) :
    ipFSVerify sumcheck2IP (H ∘ sumcheck2FsEnc) 1 sumcheck2WitnessMsgs = true ↔
      H (Sum.inl (1, (1, -1))) = 1 := by
  have hc0 : ipFSChallenge (H ∘ sumcheck2FsEnc) 1 sumcheck2WitnessMsgs 0 =
      H (Sum.inl (1, (1, -1))) := rfl
  simp only [ipFSVerify, sumcheck2IP, sumcheck2WitnessMsgs, hc0, decide_eq_true_eq,
    add_neg_cancel, add_zero, zero_mul, neg_one_mul, true_and, and_true]
  constructor
  · intro h
    have : (1 : ZMod 101) - H (Sum.inl (1, (1, -1))) = 0 := by
      simpa only [sub_eq_add_neg] using h.symm
    exact (sub_eq_zero.mp this).symm
  · intro h; rw [h, add_neg_cancel]

private theorem expect_eval_eq_inv_card {ι Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq ι] [DecidableEq Y] [AddCommGroup Y] (z : ι) (y₀ : Y) :
    (𝔼 H : ι → Y, if H z = y₀ then (1 : ℝ) else 0) = 1 / (Fintype.card Y : ℝ) := by
  have hshift (c : Y) :
      (∑ H : ι → Y, if H z = c then (1 : ℝ) else 0) =
        ∑ H : ι → Y, if H z = 0 then (1 : ℝ) else 0 :=
    Fintype.sum_equiv (Equiv.subRight (fun _ => c)) _ _ fun H => by
      simp only [Equiv.subRight_apply, Pi.sub_apply, sub_eq_zero]
  have htot : (Fintype.card Y : ℝ) * (∑ H : ι → Y, if H z = 0 then (1 : ℝ) else 0) =
      (Fintype.card (ι → Y) : ℝ) := by
    calc (Fintype.card Y : ℝ) * (∑ H : ι → Y, if H z = 0 then (1 : ℝ) else 0)
        = ∑ c : Y, ∑ H : ι → Y, if H z = c then (1 : ℝ) else 0 := by
          rw [sum_congr rfl fun c _ => hshift c, sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ H : ι → Y, ∑ c : Y, if H z = c then (1 : ℝ) else 0 := sum_comm
      _ = ∑ _H : ι → Y, (1 : ℝ) :=
          sum_congr rfl fun _ _ => by simp only [sum_ite_eq, mem_univ, ↓reduceIte]
      _ = (Fintype.card (ι → Y) : ℝ) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hF : (Fintype.card (ι → Y) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h0 : (∑ H : ι → Y, if H z = 0 then (1 : ℝ) else 0) =
      (Fintype.card (ι → Y) : ℝ) / (Fintype.card Y : ℝ) :=
    eq_div_of_mul_eq hY (by rwa [mul_comm] at htot)
  rw [Fintype.expect_eq_sum_div_card, hshift y₀, h0, div_right_comm, div_self hF]

open Classical in
-- Concrete 2-round Sumcheck non-vacuity witness (`r = 2`, `q = 1`, `ε = 1/101`):
-- `0 < 1/101 = LHS ≤ RHS = 58/101 < 1`.
private example :
    let lhs := 𝔼 H : Sumcheck2FSQuery → ZMod 101,
      measureProb (sumcheck2WitnessAlg.run addStep H)
        (univ.filter fun _ => (1 : ZMod 101) ∉ ({0} : Set (ZMod 101)) ∧
          ipFSVerify sumcheck2IP (H ∘ sumcheck2FsEnc) 1 sumcheck2WitnessMsgs = true)
    let rhs := 6 * ((1 + 2 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 101) +
      2 * ((2 : ℕ) : ℝ) / (Fintype.card (ZMod 101) : ℝ)
    0 < lhs ∧ lhs = 1 / 101 ∧ lhs ≤ rhs ∧ rhs = 58 / 101 ∧ rhs < 1 := by
  have h1ne0 : (1 : ZMod 101) ∉ ({0} : Set (ZMod 101)) := by
    simp only [Set.mem_singleton_iff]
    decide
  have hlhs :
      (𝔼 H : Sumcheck2FSQuery → ZMod 101,
        measureProb (sumcheck2WitnessAlg.run addStep H)
          (univ.filter fun _ => (1 : ZMod 101) ∉ ({0} : Set (ZMod 101)) ∧
            ipFSVerify sumcheck2IP (H ∘ sumcheck2FsEnc) 1 sumcheck2WitnessMsgs = true)) =
        1 / 101 := by
    have hpt (H : Sumcheck2FSQuery → ZMod 101) :
        measureProb (sumcheck2WitnessAlg.run addStep H)
            (univ.filter fun _ => (1 : ZMod 101) ∉ ({0} : Set (ZMod 101)) ∧
              ipFSVerify sumcheck2IP (H ∘ sumcheck2FsEnc) 1 sumcheck2WitnessMsgs = true) =
          if H (Sum.inl (1, (1, -1))) = 1 then (1 : ℝ) else 0 := by
      rw [sumcheck2Witness_run_eq, measureProb_ket]
      simp only [mem_filter, mem_univ, true_and, h1ne0, not_false_eq_true,
        sumcheck2Witness_verify_iff]
    rw [expect_congr rfl fun H _ => hpt H, expect_eval_eq_inv_card, ZMod.card]
    norm_num
  have hbound := fiat_shamir_rbr_qrom_soundness (zModQromRange 101) sumcheck2_rbr
    (ε := (1 : ℝ) / 101) (by norm_num) sumcheck2_bad_card_le
    (fun _ => (1 : ZMod 101)) (fun _ => sumcheck2WitnessMsgs)
    sumcheck2FsDecode sumcheck2FsEnc (fun _ => sumcheck2_fs_inv 1 sumcheck2WitnessMsgs)
    sumcheck2WitnessAlg (norm_ket _).le 1 le_rfl
  have hrhs : 6 * ((1 + 2 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 101) +
      2 * ((2 : ℕ) : ℝ) / (Fintype.card (ZMod 101) : ℝ) = 58 / 101 := by
    rw [ZMod.card]
    norm_num
  refine ⟨hlhs ▸ by norm_num, hlhs, ?_, hrhs, hrhs ▸ by norm_num⟩
  refine (le_of_eq (expect_congr rfl fun H _ => congrArg (measureProb _) ?_)).trans hbound
  ext _
  simp only [mem_filter]
