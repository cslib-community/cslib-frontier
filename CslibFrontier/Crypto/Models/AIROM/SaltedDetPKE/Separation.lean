/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Bounds
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith

/-!
# Unsalted Preprocessing Break and Salted Separation for `EwH`

Without a public per-key salt (`Salt = Unit`), an offline preprocessing adversary knowing the
random oracle `H : (Unit x Unit x M) -> BitString 1` can store the lookup table
`m |-> H ((), (), m) 0` in `S >= |M|` advice bits (via `BitString.fintypeEncodingOfCardLe`).
Online, using zero random-oracle queries (`T = 0`), given `ct = (m, r)` from the correct base PKE
`sepBasePKE` (`enc () m r = (m, r)`, `dec () (m, r) = some m`), the adversary checks whether
`r 0 == H ((), (), m) 0` and distinguishes real `EwH` (`Pr = 1`) from independent randomized
encryption (`Pr = 1 / 2`) with exact advantage `1 / 2`.

In contrast, with identical parameters except `Salt = BitString 12` (`M = BitString 4`,
`R = BitString 1`, `msgSamp = uniform (BitString 4)`, `S = 16`, `T = 0`), EVERY `(16, 0)`-`AI-ROM`
adversary has real-vs-rand distinguishing advantage strictly below `1 / 4` (unconditionally, with no
computational assumption on `sepBasePKE`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDetPKE.sepBasePKE`: concrete correct base PKE `enc () m r = (m, r)`.
* `Cslib.Crypto.AIROM.SaltedDetPKE.unsaltedEwHTableAdversary`: zero-RO-query preprocessing
  distinguisher against unsalted (`Salt = Unit`) `EwH` using `S >= |M|` advice bits.

## Main results

* `Cslib.Crypto.AIROM.SaltedDetPKE.sepBasePKE_correct`: exact decryption correctness of
  `sepBasePKE`.
* `Cslib.Crypto.AIROM.SaltedDetPKE.isQueryBounded_unsaltedEwHTableAdversary`: zero online queries.
* `Cslib.Crypto.AIROM.SaltedDetPKE.advantage_unsaltedEwHTableAdversary_real_rand_eq`: exact
  real-vs-rand advantage `1 / 2` on `Salt = Unit`.
* `Cslib.Crypto.AIROM.SaltedDetPKE.salted_vs_unsalted_det_pke_separation`: unconditional `T = 0`
  separation (`= 1 / 2` unsalted vs `< 1 / 4` salted with `Salt = BitString 12`).
-/

namespace Cslib.Crypto.AIROM.SaltedDetPKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-- Concrete base PKE exposing the plaintext and randomness `(m, r)` directly. -/
@[expose] public def sepBasePKE (M : Type) :
    BasePKE Unit Unit M (BitString 1) (M × BitString 1) where
  gen := pure ((), ())
  enc _ m r := (m, r)
  dec _ ct := some ct.1

/-- `sepBasePKE` satisfies exact decryption correctness. -/
public theorem sepBasePKE_correct (M : Type) : (sepBasePKE M).Correct :=
  fun _ _ _ _ => rfl

private noncomputable def unsaltedEwHTable {M : Type}
    (H : EwHDomain Unit Unit M → BitString 1) : M → Bool :=
  fun m => H ((), (), m) 0

private theorem card_msg_bool_le {M : Type} [Fintype M] [DecidableEq M] {S : ℕ}
    (hS : Fintype.card M ≤ S) : Fintype.card (M → Bool) ≤ 2 ^ S := by
  rw [Fintype.card_fun, Fintype.card_bool]
  exact Nat.pow_le_pow_right two_pos hS

/-- Zero-RO-query preprocessing distinguisher against unsalted (`Salt = Unit`) `EwH` on
`sepBasePKE M`, storing `m |-> H ((), (), m) 0` in `S >= |M|` advice bits. -/
public noncomputable def unsaltedEwHTableAdversary {M : Type} [Fintype M] [DecidableEq M] {S : ℕ}
    (hS : Fintype.card M ≤ S) :
    SaltedEwH1Adversary Unit Unit M (BitString 1) (M × BitString 1) S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (M → Bool) (card_msg_bool_le hS) (unsaltedEwHTable H)
  online σ ch :=
    open scoped Classical in
    let tbl : M → Bool :=
      Function.invFun (BitString.fintypeEncodingOfCardLe (M → Bool) (card_msg_bool_le hS)) σ
    pure (ch.ct.2 0 == tbl ch.ct.1)

/-- `unsaltedEwHTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedEwHTableAdversary {M : Type} [Fintype M]
    [DecidableEq M] {S : ℕ} (hS : Fintype.card M ≤ S) :
    (unsaltedEwHTableAdversary (M := M) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => by
    dsimp only [unsaltedEwHTableAdversary]
    exact .pure _ 0

private theorem prob_uniform_bit1_beq (b : Bool) :
    ((PMF.uniformOfFintype (Fin 1 → BitString 1)).bind fun rs =>
      PMF.pure (rs 0 0 == b)) true = (2 : ENNReal)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype]
  have hcard : Fintype.card (Fin 1 → BitString 1) = 2 := by simp [BitString]
  have hf :
      ∑ rs : Fin 1 → BitString 1,
        PMF.uniformOfFintype (Fin 1 → BitString 1) rs * PMF.pure (rs 0 0 == b) true =
      (2 : ENNReal)⁻¹ * ∑ rs : Fin 1 → BitString 1, if rs 0 0 == b then 1 else 0 := by
    simp_rw [PMF.uniformOfFintype_apply, hcard, Nat.cast_ofNat, PMF.pure_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun rs _ => by cases rs 0 0 == b <;> simp
  rw [hf]
  let rT : Fin 1 → BitString 1 := fun _ _ => true
  let rF : Fin 1 → BitString 1 := fun _ _ => false
  have hne : rT ≠ rF := fun h => Bool.false_ne_true (congrFun (congrFun h 0) 0).symm
  have huniv : (Finset.univ : Finset (Fin 1 → BitString 1)) = {rT, rF} := by
    ext rs
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hb : rs 0 0
    · right
      funext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hb]
    · left
      funext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hb]
  rw [huniv, Finset.sum_pair hne]
  cases b <;> simp [rT, rF]

/-- **Unsalted Real-vs-Rand Constant-Advantage Break.** On `Salt = Unit` and `sepBasePKE M`,
whenever `|M| <= S`, `unsaltedEwHTableAdversary` distinguishes real `EwH` from independent
randomized encryption with exact advantage `1 / 2` using zero online random-oracle queries. -/
public theorem advantage_unsaltedEwHTableAdversary_real_rand_eq
    {M : Type} [Fintype M] [DecidableEq M] {S : ℕ}
    (msgSamp : ProbComp M) (hS : Fintype.card M ≤ S) :
    (Game.advantage
      (saltedEwHPriv1Game (sepBasePKE M) msgSamp (unsaltedEwHTableAdversary hS))
      (saltedEwHRand1Game (sepBasePKE M) msgSamp (unsaltedEwHTableAdversary hS)) : ℝ) =
      1 / 2 := by
  have hinv (H : EwHDomain Unit Unit M → BitString 1) :
      Function.invFun (BitString.fintypeEncodingOfCardLe (M → Bool) (card_msg_bool_le hS))
        (BitString.fintypeEncodingOfCardLe (M → Bool) (card_msg_bool_le hS)
          (unsaltedEwHTable H)) = unsaltedEwHTable H :=
    Function.leftInverse_invFun
      (BitString.fintypeEncodingOfCardLe (M → Bool) (card_msg_bool_le hS)).injective _
  have hreal : saltedEwHPriv1Game (sepBasePKE M) msgSamp (unsaltedEwHTableAdversary hS) =
      PMF.pure true := by
    unfold saltedEwHPriv1Game saltedEwHPriv1Exp airomGame saltedEwHPrivExp
      lift1Msg lift1Online unsaltedEwHTableAdversary sepBasePKE
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_queryVec, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hinv, unsaltedEwHTable,
      beq_self_eq_true, PMF.bind_const]
  have hrand : (Game.succProbability
      (saltedEwHRand1Game (sepBasePKE M) msgSamp (unsaltedEwHTableAdversary hS)) : ℝ) = 1 / 2 := by
    rw [Game.coe_succProbability]
    unfold saltedEwHRand1Game saltedEwHRand1Exp airomGame saltedEwHRandExp
      lift1Msg lift1Online unsaltedEwHTableAdversary sepBasePKE
    simp only [run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, hinv, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]
    have hstep (H : EwHDomain Unit Unit M → BitString 1) (m : M) :
        ((PMF.uniformOfFintype (Fin 1 → BitString 1)).bind fun rs =>
          PMF.pure (rs 0 0 == unsaltedEwHTable H m)) true = 2⁻¹ :=
      prob_uniform_bit1_beq _
    have hmsg (H : EwHDomain Unit Unit M → BitString 1) :
        ((ProbComp.eval msgSamp).bind fun m =>
          (PMF.uniformOfFintype (Fin 1 → BitString 1)).bind fun rs =>
            PMF.pure (rs 0 0 == unsaltedEwHTable H m)) true = 2⁻¹ := by
      rw [PMF.bind_apply]
      simp_rw [hstep, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [PMF.bind_apply]
    simp_rw [hmsg, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    norm_num
  have hreal' : (Game.succProbability
      (saltedEwHPriv1Game (sepBasePKE M) msgSamp (unsaltedEwHTableAdversary hS)) : ℝ) = 1 := by
    simp [hreal, Game.succProbability]
  rw [Game.coe_advantage, hreal', hrand]
  norm_num

/-- **Unconditional `T = 0` Salted vs. Unsalted `EwH` Separation.** On `sepBasePKE (BitString 4)`,
`msgSamp = uniform (BitString 4)`, `S = 16`, and `T = 0` online random-oracle queries:
* Unsalted (`Salt = Unit`): `unsaltedEwHTableAdversary` breaks real-vs-rand with exact advantage
  `1 / 2`.
* Salted (`Salt = BitString 12`): every `(16, 0)`-`AI-ROM` adversary has real-vs-rand advantage
  strictly below `1 / 4` (with zero computational assumptions). -/
public theorem salted_vs_unsalted_det_pke_separation :
    let E := sepBasePKE (BitString 4)
    let msgSamp : ProbComp (BitString 4) := $ᵗ (BitString 4)
    E.Correct ∧
    (∃ (hS : Fintype.card (BitString 4) ≤ 16),
      (unsaltedEwHTableAdversary (M := BitString 4) hS).IsQueryBounded 0 ∧
      (Game.advantage (saltedEwHPriv1Game E msgSamp (unsaltedEwHTableAdversary hS))
        (saltedEwHRand1Game E msgSamp (unsaltedEwHTableAdversary hS)) : ℝ) = 1 / 2) ∧
    (∀ (A : SaltedEwH1Adversary (BitString 12) Unit (BitString 4) (BitString 1)
          (BitString 4 × BitString 1) 16),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedEwHPriv1Game E msgSamp A)
        (saltedEwHRand1Game E msgSamp A) : ℝ) < 1 / 4) := by
  intro E msgSamp
  have hS : Fintype.card (BitString 4) ≤ 16 := by simp [BitString]
  refine ⟨sepBasePKE_correct (BitString 4),
    ⟨hS, isQueryBounded_unsaltedEwHTableAdversary hS,
      advantage_unsaltedEwHTableAdversary_real_rand_eq msgSamp hS⟩,
    fun A hA => ?_⟩
  have hmax (m : BitString 4) : (ProbComp.eval msgSamp m).toReal ≤ 1 / 16 := by
    simp [msgSamp, ProbComp.eval_uniform, BitString]
  have hbd := airom_saltedEwH_priv1_real_rand_zero_le (S := 16) (P := 320) (slack := 4)
    E msgSamp hmax A hA (by norm_num) (by norm_num)
  have hcard : (Fintype.card (BitString 12) : ℝ) = 4096 := by simp [BitString]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hcard, h2pow] at hbd
  linarith

/-- Concrete non-vacuity check of decryption correctness and ciphertext injectivity on
`sepBasePKE (BitString 4)`. -/
private example (H : EwHDomain (BitString 12) Unit (BitString 4) → BitString 1)
    (a : BitString 12) (m₁ m₂ : BitString 4) :
    saltedEwHDec (sepBasePKE (BitString 4)) ()
        (saltedEwHEnc (sepBasePKE (BitString 4)) H a () m₁) = some m₁ ∧
      (saltedEwHEnc (sepBasePKE (BitString 4)) H a () m₁ =
        saltedEwHEnc (sepBasePKE (BitString 4)) H a () m₂ ↔ m₁ = m₂) := by
  have hmem : (((), ()) : Unit × Unit) ∈
      (ProbComp.eval (sepBasePKE (BitString 4)).gen).support := by
    simp [sepBasePKE]
  exact ⟨saltedEwHDec_enc _ (sepBasePKE_correct _) H a hmem m₁,
    saltedEwHEnc_eq_iff _ (sepBasePKE_correct _) H a hmem m₁ m₂⟩

end Cslib.Crypto.AIROM.SaltedDetPKE
