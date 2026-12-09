/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PRGToOneWay
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.Time.Capture
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete runtime transfers and conditional reduction steps for PRG-to-OWF

Provides the machine-independent explicit halting-runtime transfer for `PRGToOneWay.test` and
caller-parameterized conditional `Game.SuccWithin` reduction steps lifting concrete PRG bounds to
`inversionGame`, building on `CslibFrontier.Crypto.Computational.PRGToOneWay` (cf. [HILL1999]).

Given a polynomial-time generator `generator` and any inverter `adversary` halting within `TA n m`
steps, `PRGToOneWay.test generator adversary` keeps `(n, word)` via
`Cslib.Probability.ComputesInTimeOn.keep_input`, evaluates `generator preimage == word`, and halts
within `2 * TA n m + c * (n + m + TA n m + 1) ^ d` steps where `c d` depend only on `generator`
(`PRGToOneWay.exists_computesInTime_test`).

The `succWithin_inversionGame_*` lemmas below are conditional algebraic reduction steps—not the
cited endpoints—taking caller-supplied resource predicates `OWFWithin`, `PRGWithin`, and
admissibility transfer `hwithin` without a `#5285` description-size certificate (`#4088`, `#5285`,
`#5293`). Instantiating `PRGWithin` or `OWFWithin` with unbounded-description computational
classes (`IsPPT`, `Game.WithinTimeUpTo`) collapses computational security under pointwise
`Game.IndistinguishableWithin`/`Game.SuccWithin`; uniform asymptotic `OneWay` security from `IsPPT`
adversaries is proven in `CslibFrontier.Crypto.Computational.PRGToOneWay`.

## Main results

* `Cslib.Crypto.PRGToOneWay.exists_computesInTime_test`: concrete halting runtime transfer for
  `PRGToOneWay.test`.
* `Cslib.Crypto.PRGToOneWay.succWithin_inversionGame_of_card_le_of_reduction_within`: conditional
  `Game.SuccWithin` transfer step from preimage counting `|P n| ≤ δ n * 2 ^ ℓ n`.
* `Cslib.Crypto.PRGToOneWay.succWithin_inversionGame_of_reduction_within`: conditional
  `Game.SuccWithin` transfer step for `2 * n ≤ ℓ n` with explicit slack `2 * (2⁻¹) ^ n`.
* `Cslib.Crypto.PRGToOneWay.succWithin_inversionGame_of_injective_of_reduction_within`: conditional
  `Game.SuccWithin` transfer step for injective `ℓ` (`n ≤ ℓ n`) with slack `(2⁻¹) ^ (ℓ n - n)`.

## References

* [J. Håstad, R. Impagliazzo, L. Levin, M. Luby,
  *A Pseudorandom Generator from Any One-Way Function*][HILL1999]
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace PRGToOneWay

/-- There exist constants `c d` depending only on `generator` (and never on the inverter `A`) such
that `PRGToOneWay.test generator A` halts within `2 * TA n m + c * (n + m + TA n m + 1) ^ d`
steps whenever `A` halts within `TA n m` steps. -/
theorem exists_computesInTime_test {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ∃ c d : ℕ, ∀ (A : Inverter) (TA : ℕ → ℕ → ℕ), ComputesInTime encBits TA A →
      ComputesInTime encBool
        (fun n m => 2 * TA n m + c * (n + m + TA n m + 1) ^ d)
        (test generator A) := by
  obtain ⟨c₀, hkeep⟩ := ComputesInTimeOn.keep_input (input := encProd encUnary encBits)
  let check : (ℕ × List Bool) × List Bool → Bool :=
    fun q => decide (generator q.2 = q.1.2)
  have hcheck : ComputableInPolyTime check
      (encProd (encProd encUnary encBits) encBits) encBool := by
    polytime [check]
  obtain ⟨tp, sp, htp, _, hc⟩ := hcheck
  obtain ⟨ct, dt, htle⟩ := polynomiallyBounded_iff_le.mp htp
  refine ⟨2 * c₀ * 2 + ct * 5 ^ dt + 4, max 1 dt, fun A TA hA => ?_⟩
  have hpair := hkeep hA.on
  have hmap := hpair.map hc (tf' := fun p => ct * (2 * (2 * p.1 + p.2.length + 1) + 1 +
      TA p.1 p.2.length + 1) ^ dt) fun p q hq => by
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hq
    rcases hq with ⟨preimage, hpre, rfl⟩
    have hpreLen : preimage.length ≤ TA p.1 p.2.length := hA.length_le p.1 p.2 hpre
    have hinLen : (encProd (encProd encUnary encBits) encBits (p, preimage)).length ≤
        2 * (2 * p.1 + p.2.length + 1) + 1 + TA p.1 p.2.length := by
      enc_len
    exact (htle _).trans (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) dt))
  have hcongr : ComputesInTime encBool (fun n m =>
      2 * (c₀ * (2 * n + m + 2) + TA n m) +
        ct * (2 * (2 * n + m + 1) + 1 + TA n m + 1) ^ dt + 4) (test generator A) :=
    (hmap.congr fun p => by
      simp only [test, check, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_comp]
      change PMF.bind _ _ = _
      congr 1; funext a; exact congrArg PMF.pure (Bool.eq_iff_iff.mpr (by simp))).mono fun p => by
      have hlen : (encProd encUnary encBits p).length + 1 ≤ 2 * p.1 + p.2.length + 2 := by enc_len
      have h1 := Nat.mul_le_mul_left c₀ hlen
      dsimp only
      omega
  refine hcongr.mono fun n m => ?_
  have hd : dt ≤ max 1 dt := le_max_right 1 dt
  have h1 : 1 ≤ max 1 dt := le_max_left 1 dt
  have hp1 : 2 * n + m + 2 ≤ 2 * (n + m + TA n m + 1) ^ max 1 dt := by
    have hpow := Nat.le_self_pow (Nat.ne_of_gt h1) (n + m + TA n m + 1)
    nlinarith [Nat.zero_le (TA n m)]
  have hp2 : (2 * (2 * n + m + 1) + 1 + TA n m + 1) ^ dt ≤
      5 ^ dt * (n + m + TA n m + 1) ^ max 1 dt := by
    have hbase : 2 * (2 * n + m + 1) + 1 + TA n m + 1 ≤ 5 * (n + m + TA n m + 1) := by omega
    calc (2 * (2 * n + m + 1) + 1 + TA n m + 1) ^ dt
        ≤ (5 * (n + m + TA n m + 1)) ^ dt := Nat.pow_le_pow_left hbase dt
      _ = 5 ^ dt * (n + m + TA n m + 1) ^ dt := Nat.mul_pow 5 _ dt
      _ ≤ 5 ^ dt * (n + m + TA n m + 1) ^ max 1 dt :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
  calc 2 * (c₀ * (2 * n + m + 2) + TA n m) +
        ct * (2 * (2 * n + m + 1) + 1 + TA n m + 1) ^ dt + 4
      ≤ 2 * TA n m + (2 * c₀ * 2 + ct * 5 ^ dt + 4) * (n + m + TA n m + 1) ^ max 1 dt := by
        have hpospow : 1 ≤ (n + m + TA n m + 1) ^ max 1 dt := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): wraps
`succProbability_uniformList_test_le` given caller-supplied reduction admissibility `hwithin`.
Instantiating `PRGWithin` or `OWFWithin` with unbounded-description computational classes
(`IsPPT`, `Game.WithinTimeUpTo`) collapses computational security under pointwise
`Game.IndistinguishableWithin`/`Game.SuccWithin`. -/
theorem succWithin_inversionGame_of_card_le_of_reduction_within
    {generator : List Bool → List Bool} {ℓ : ℕ → ℕ}
    (hlen : ∀ word, (generator word).length = ℓ word.length)
    {OWFResource PRGResource : Type*}
    {OWFWithin : ℕ → OWFResource → Inverter → Prop}
    {PRGWithin : ℕ → PRGResource → Distinguisher → Prop}
    {εPRG : ℕ → PRGResource → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame ℓ adversary n))
      PRGWithin εPRG)
    (mapRes : ℕ → OWFResource → PRGResource)
    (hwithin : ∀ n r A, OWFWithin n r A → PRGWithin n (mapRes n r) (test generator A))
    (P : ℕ → Finset (List Bool)) (hP : ∀ n (x : List Bool), ℓ x.length = ℓ n → x ∈ P n)
    {δ : ℕ → ℝ≥0} (hcard : ∀ n, ((P n).card : ℝ≥0) ≤ δ n * 2 ^ ℓ n) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (inversionGame generator adversary n))
      OWFWithin (fun n r => εPRG n (mapRes n r) + δ n) := by
  intro n r A hw
  dsimp only
  rw [inversionGame_eq_prgRealGame, eval_prgRealGame]
  have hadv := hPRG n (mapRes n r) (test generator A) (hwithin n r A hw)
  dsimp only at hadv
  rw [eval_prgRealGame, eval_prgIdealGame] at hadv
  have hideal := succProbability_uniformList_test_le hlen A n (P n) (hP n) (δ n) (hcard n)
  exact ((NNReal.le_add_nnDist _ _).trans_eq (add_comm _ _)).trans (add_le_add hadv hideal)

private theorem card_shortWords_sub_le {ℓ : ℕ → ℕ} (hdbl : ∀ n, 2 * n ≤ ℓ n) (n : ℕ) :
    ((BitString.shortWords (ℓ n - n)).card : ℝ≥0) ≤
      (2 * (2⁻¹ : ℝ≥0) ^ n) * (2 : ℝ≥0) ^ ℓ n := by
  have hlt : (BitString.shortWords (ℓ n - n)).card ≤ 2 ^ (ℓ n - n + 1) :=
    (BitString.card_shortWords_lt (ℓ n - n)).le
  have hle : n ≤ ℓ n := by have := hdbl n; omega
  have heq : (2 : ℝ≥0) ^ (ℓ n - n + 1) = (2 * (2⁻¹ : ℝ≥0) ^ n) * (2 : ℝ≥0) ^ ℓ n := by
    calc
      (2 : ℝ≥0) ^ (ℓ n - n + 1) = 2 * (2 : ℝ≥0) ^ (ℓ n - n) := by rw [pow_succ']
      _ = 2 * (2 : ℝ≥0) ^ (ℓ n - n) * ((2⁻¹ : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n) := by
          rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
      _ = (2 * (2⁻¹ : ℝ≥0) ^ n) * ((2 : ℝ≥0) ^ (ℓ n - n) * (2 : ℝ≥0) ^ n) := by ring
      _ = (2 * (2⁻¹ : ℝ≥0) ^ n) * (2 : ℝ≥0) ^ (ℓ n - n + n) := by rw [pow_add]
      _ = (2 * (2⁻¹ : ℝ≥0) ^ n) * (2 : ℝ≥0) ^ ℓ n := by rw [Nat.sub_add_cancel hle]
  calc
    ((BitString.shortWords (ℓ n - n)).card : ℝ≥0) ≤ 2 ^ (ℓ n - n + 1) := by exact_mod_cast hlt
    _ = (2 * (2⁻¹ : ℝ≥0) ^ n) * (2 : ℝ≥0) ^ ℓ n := heq

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): specializes
`succWithin_inversionGame_of_card_le_of_reduction_within` to `2 * n ≤ ℓ n` with explicit slack
`2 * (2⁻¹) ^ n`. -/
theorem succWithin_inversionGame_of_reduction_within
    {generator : List Bool → List Bool} {ℓ : ℕ → ℕ}
    (hlen : ∀ word, (generator word).length = ℓ word.length)
    (hdbl : ∀ n, 2 * n ≤ ℓ n)
    {OWFResource PRGResource : Type*}
    {OWFWithin : ℕ → OWFResource → Inverter → Prop}
    {PRGWithin : ℕ → PRGResource → Distinguisher → Prop}
    {εPRG : ℕ → PRGResource → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame ℓ adversary n))
      PRGWithin εPRG)
    (mapRes : ℕ → OWFResource → PRGResource)
    (hwithin : ∀ n r A, OWFWithin n r A → PRGWithin n (mapRes n r) (test generator A)) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (inversionGame generator adversary n))
      OWFWithin (fun n r => εPRG n (mapRes n r) + 2 * (2⁻¹ : ℝ≥0) ^ n) :=
  succWithin_inversionGame_of_card_le_of_reduction_within hlen hPRG mapRes hwithin
    (fun n => BitString.shortWords (ℓ n - n))
    (fun n x hx => BitString.mem_shortWords.mpr (by have := hdbl x.length; have := hdbl n; omega))
    (card_shortWords_sub_le hdbl)

private theorem card_wordsOfLength_sub_le {ℓ : ℕ → ℕ} (hgrow : ∀ n, n ≤ ℓ n) (n : ℕ) :
    ((BitString.wordsOfLength n).card : ℝ≥0) ≤ (2⁻¹ : ℝ≥0) ^ (ℓ n - n) * (2 : ℝ≥0) ^ ℓ n := by
  rw [BitString.card_wordsOfLength]
  have hsub : n + (ℓ n - n) = ℓ n := Nat.add_sub_of_le (hgrow n)
  refine le_of_eq ?_
  calc
    ((2 ^ n : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ n := by norm_cast
    _ = (2⁻¹ : ℝ≥0) ^ (ℓ n - n) * (2 : ℝ≥0) ^ (n + (ℓ n - n)) := by
        rw [pow_add, mul_left_comm, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
    _ = (2⁻¹ : ℝ≥0) ^ (ℓ n - n) * (2 : ℝ≥0) ^ ℓ n := by rw [hsub]

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): specializes
`succWithin_inversionGame_of_card_le_of_reduction_within` to injective `ℓ` (`n ≤ ℓ n`) with slack
`(2⁻¹) ^ (ℓ n - n)`. -/
theorem succWithin_inversionGame_of_injective_of_reduction_within
    {generator : List Bool → List Bool} {ℓ : ℕ → ℕ}
    (hlen : ∀ word, (generator word).length = ℓ word.length)
    (hinj : Function.Injective ℓ) (hgrow : ∀ n, n ≤ ℓ n)
    {OWFResource PRGResource : Type*}
    {OWFWithin : ℕ → OWFResource → Inverter → Prop}
    {PRGWithin : ℕ → PRGResource → Distinguisher → Prop}
    {εPRG : ℕ → PRGResource → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame generator adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame ℓ adversary n))
      PRGWithin εPRG)
    (mapRes : ℕ → OWFResource → PRGResource)
    (hwithin : ∀ n r A, OWFWithin n r A → PRGWithin n (mapRes n r) (test generator A)) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (inversionGame generator adversary n))
      OWFWithin (fun n r => εPRG n (mapRes n r) + (2⁻¹ : ℝ≥0) ^ (ℓ n - n)) :=
  succWithin_inversionGame_of_card_le_of_reduction_within hlen hPRG mapRes hwithin
    (fun n => BitString.wordsOfLength n)
    (fun _ _ hx => BitString.mem_wordsOfLength.mpr (hinj hx))
    (card_wordsOfLength_sub_le hgrow)

end PRGToOneWay

end Cslib.Crypto
