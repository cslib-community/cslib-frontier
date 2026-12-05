/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Malleability
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT

/-!
# Concrete AE-to-CCA Transfers, Mauling Attacks, and §9.2.1 Constant-Maul Separation

This module establishes concrete-security `Game.IndistinguishableWithin` / `Game.SuccWithin`
transfers, query/halting runtime certificates, multi-query CCA mauling breaks, and the
Boneh–Shoup Section 9.2.1 constant-maul `INDCCA ⇏ CiphertextIntegrity` separation over
`CslibFrontier/Crypto/Computational/Encryption/Authenticated.lean` and
`CslibFrontier/Crypto/Computational/Encryption/Authenticated/Malleability.lean`.

## Main definitions

* `Cslib.Crypto.SymmetricCipher.WithinEncDecQueries`: concrete `(Qe, Qd)` encryption- and
  decryption-query budget predicate on `CCAAdversary`.
* `Cslib.Crypto.SymmetricCipher.isPPTOn_constForgeEncrypt`,
  `Cslib.Crypto.SymmetricCipher.computableInPolyTime_constForgeDecrypt`,
  `Cslib.Crypto.SymmetricCipher.constForgeDecrypt`,
  `Cslib.Crypto.SymmetricCipher.constForgeDecrypt_encrypt`,
  `Cslib.Crypto.SymmetricCipher.constForgeDecrypt_eq_none`,
  `Cslib.Crypto.SymmetricCipher.constForgeExtension`: Boneh–Shoup §9.2.1 ciphertext-extension
  transformer wrapping honest ciphertexts under `[false] ++ ct` while accepting `[true]` as `0^n`.
* `Cslib.Crypto.SymmetricCipher.simConstForgeHandler`,
  `Cslib.Crypto.SymmetricCipher.simConstForgeCCA`: zero-loss query- and PPT-preserving CCA / 1CCA
  simulator for `constForgeExtension`.

## Main results

* `Cslib.Crypto.SymmetricCipher.indistinguishableWithin_ccaGame_withinEncDecQueries`,
  `Cslib.Crypto.SymmetricCipher.indistinguishableWithin_ccaOneTimeGame_withinEncDecQueries`,
  `Cslib.Crypto.SymmetricCipher.indistinguishableWithin_ccaGame_of_within`,
  `Cslib.Crypto.SymmetricCipher.indistinguishableWithin_ccaOneTimeGame_of_within`: concrete
  `(Qe, Qd)` AE ⇒ CCA and 1AE ⇒ 1CCA reductions (Boneh–Shoup Theorem 9.1).
* `Cslib.Crypto.SymmetricCipher.isQueryBounded_maulCIAdversary`,
  `Cslib.Crypto.SymmetricCipher.isQueryBounded_maulCCAAdversary`,
  `Cslib.Crypto.SymmetricCipher.computesOracleInTime_maulCIAdversary`,
  `Cslib.Crypto.SymmetricCipher.computesOracleInTime_maulCCAAdversary`: explicit query and halting
  oracle runtime certificates for `maulCIAdversary` and `maulCCAAdversary`.
* `Cslib.Crypto.SymmetricCipher.eval_ccaGame_maulCCAAdversary_eq_pure`,
  `Cslib.Crypto.SymmetricCipher.not_succWithin_ciGame_of_maul`,
  `Cslib.Crypto.SymmetricCipher.not_indistinguishableWithin_ccaGame_of_maul`: multi-query CCA
  mauling output law and concrete `SuccWithin`/`IndistinguishableWithin` refutations over arbitrary
  `{Within}` admitting the distinguisher/forger.
* `Cslib.Crypto.SymmetricCipher.advantage_ccaGame_constMaul_eq_zero`,
  `Cslib.Crypto.SymmetricCipher.eval_ciGame_constForgeExtension_eq_pure_true`,
  `Cslib.Crypto.SymmetricCipher.not_oneTimeCiphertextIntegrity_constForgeExtension`,
  `Cslib.Crypto.SymmetricCipher.indistinguishableWithin_ccaGame_constForgeExtension`,
  `Cslib.Crypto.SymmetricCipher.indistinguishableWithin_ccaOneTimeGame_constForgeExtension`,
  `Cslib.Crypto.SymmetricCipher.INDCCA.constForgeExtension`,
  `Cslib.Crypto.SymmetricCipher.OneTimeINDCCA.constForgeExtension`: Boneh–Shoup §9.2.1
  constant-maul CI vs CCA / 1CCA separation.
-/

@[expose] public section

namespace Cslib.Crypto.SymmetricCipher

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete Query-Bounded AE ⇒ CCA and 1AE ⇒ 1CCA Transfers (Boneh–Shoup Theorem 9.1) -/

/-- Concrete `(Qe, Qd)` query-budget predicate on a two-channel `CCAAdversary`: `adversary n []`
makes at most `q.1` encryption queries and at most `q.2` decryption queries. -/
def WithinEncDecQueries (n : ℕ) (q : ℕ × ℕ) (adversary : CCAAdversary) : Prop :=
  IsEncryptionQueryBounded (adversary n []) q.1 ∧
    IsDecryptionQueryBounded (adversary n []) q.2

/-- Total-query bound `WithinQueries n q` implies `WithinEncDecQueries n (q, q)`. -/
theorem withinEncDecQueries_of_withinQueries {n q : ℕ} {adversary : CCAAdversary}
    (h : Game.WithinQueries n q adversary) :
    WithinEncDecQueries n (q, q) adversary :=
  ⟨isEncryptionQueryBounded_of_isQueryBounded h, isDecryptionQueryBounded_of_isQueryBounded h⟩

private theorem nnreal_le_add_mul_of_real {a b c : ℝ≥0} (d : ℕ) {e₁ e₂ : ℝ≥0}
    (h : (a : ℝ) ≤ (b : ℝ) + 2 * (d : ℝ) * (c : ℝ)) (hb : b ≤ e₁) (hc : c ≤ e₂) :
    a ≤ e₁ + 2 * (d : ℝ≥0) * e₂ := by
  have hb' : (b : ℝ) ≤ e₁ := NNReal.coe_le_coe.mpr hb
  have hc' : (c : ℝ) ≤ e₂ := NNReal.coe_le_coe.mpr hc
  have hmul : 2 * (d : ℝ) * (c : ℝ) ≤ 2 * (d : ℝ) * e₂ :=
    mul_le_mul_of_nonneg_left hc' (by positivity)
  have hreal : (a : ℝ) ≤ (e₁ + 2 * (d : ℝ≥0) * e₂ : ℝ≥0) := by
    calc (a : ℝ) ≤ (b : ℝ) + 2 * (d : ℝ) * (c : ℝ) := h
      _ ≤ (e₁ : ℝ) + 2 * (d : ℝ) * (e₂ : ℝ) := add_le_add hb' hmul
      _ = ((e₁ + 2 * (d : ℝ≥0) * e₂ : ℝ≥0) : ℝ) := by push_cast; rfl
  exact NNReal.coe_le_coe.mp hreal

private theorem nnreal_le_add_single_mul_of_real {a b c : ℝ≥0} (d : ℕ) {e₁ e₂ : ℝ≥0}
    (h : (a : ℝ) ≤ (b : ℝ) + (d : ℝ) * (c : ℝ)) (hb : b ≤ e₁) (hc : c ≤ e₂) :
    a ≤ e₁ + (d : ℝ≥0) * e₂ := by
  have hb' : (b : ℝ) ≤ e₁ := NNReal.coe_le_coe.mpr hb
  have hc' : (c : ℝ) ≤ e₂ := NNReal.coe_le_coe.mpr hc
  have hmul : (d : ℝ) * (c : ℝ) ≤ (d : ℝ) * e₂ :=
    mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg d)
  have hreal : (a : ℝ) ≤ (e₁ + (d : ℝ≥0) * e₂ : ℝ≥0) := by
    calc (a : ℝ) ≤ (b : ℝ) + (d : ℝ) * (c : ℝ) := h
      _ ≤ (e₁ : ℝ) + (d : ℝ) * (e₂ : ℝ) := add_le_add hb' hmul
      _ = ((e₁ + (d : ℝ≥0) * e₂ : ℝ≥0) : ℝ) := by push_cast; rfl
  exact NNReal.coe_le_coe.mp hreal

/-- General concrete AE ⇒ CCA transfer over arbitrary resource predicates `WithinCCA`,
`WithinCPA`, and `WithinCI`: if every `WithinCCA n res A` makes at most `Qd n` decryption queries
and reduces to `WithinCPA` via `ccaToCPAAdversary` and `WithinCI` via `ccaToCIHiddenBitAdversary`,
then `ccaGame` advantage is bounded by `ε_cpa + 2 * dyadicSize (Qd n - 1) * ε_ci`. -/
theorem indistinguishableWithin_ccaGame_of_within
    {ResCCA ResCPA ResCI : Type*}
    {WithinCCA : ℕ → ResCCA → CCAAdversary → Prop}
    {WithinCPA : ℕ → ResCPA → OracleDistinguisher → Prop}
    {WithinCI : ℕ → ResCI → CIAdversary → Prop}
    (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (hctBound : ∀ n, E.CiphertextLengthLE n (ctBound n))
    {ε_cpa : ℕ → ResCPA → ℝ≥0} {ε_ci : ℕ → ResCI → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.cpaGame A false n))
      (fun A n => ProbComp.eval (E.cpaGame A true n)) WithinCPA ε_cpa)
    (hCI : Game.SuccWithin (fun A n => ProbComp.eval (E.ciGame A n)) WithinCI ε_ci)
    (mapCPA : ℕ → ResCCA → ResCPA) (mapCI : ℕ → ResCCA → ResCI)
    (hQd : ∀ n res A, WithinCCA n res A → IsDecryptionQueryBounded (A n []) (Qd n))
    (hMapCPA : ∀ n res A, WithinCCA n res A →
      WithinCPA n (mapCPA n res) (ccaToCPAAdversary ctBound A))
    (hMapCI : ∀ n res A, WithinCCA n res A →
      WithinCI n (mapCI n res) (ccaToCIHiddenBitAdversary ctBound Qd A)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.ccaGame A false n))
      (fun A n => ProbComp.eval (E.ccaGame A true n))
      WithinCCA
      (fun n res => ε_cpa n (mapCPA n res) +
        2 * (dyadicSize (Qd n - 1) : ℝ≥0) * ε_ci n (mapCI n res)) := by
  intro n res A hA
  set adv := Game.advantage (ProbComp.eval (E.ccaGame A false n))
    (ProbComp.eval (E.ccaGame A true n))
  set cpa := Game.advantage
    (ProbComp.eval (E.cpaGame (ccaToCPAAdversary ctBound A) false n))
    (ProbComp.eval (E.cpaGame (ccaToCPAAdversary ctBound A) true n))
  set ci := Game.succProbability
    (ProbComp.eval (E.ciGame (ccaToCIHiddenBitAdversary ctBound Qd A) n))
  have h91 : (adv : ℝ) ≤ (cpa : ℝ) + 2 * (dyadicSize (Qd n - 1) : ℝ) * (ci : ℝ) :=
    E.advantage_ccaGame_le_two_mul ctBound Qd A n (hQd n res A hA) (hctBound n)
  exact nnreal_le_add_mul_of_real (dyadicSize (Qd n - 1)) h91
    (hCPA n (mapCPA n res) _ (hMapCPA n res A hA))
    (hCI n (mapCI n res) _ (hMapCI n res A hA))

/-- General concrete 1AE ⇒ 1CCA transfer over arbitrary resource predicates `WithinCCA`,
`WithinCPA`, and `WithinCI` (one-time analogue of Theorem 9.1). -/
theorem indistinguishableWithin_ccaOneTimeGame_of_within
    {ResCCA ResCPA ResCI : Type*}
    {WithinCCA : ℕ → ResCCA → CCAAdversary → Prop}
    {WithinCPA : ℕ → ResCPA → OracleDistinguisher → Prop}
    {WithinCI : ℕ → ResCI → CIAdversary → Prop}
    (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (hctBound : ∀ n, E.CiphertextLengthLE n (ctBound n))
    {ε_cpa : ℕ → ResCPA → ℝ≥0} {ε_ci : ℕ → ResCI → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.cpaOneTimeGame A false n))
      (fun A n => ProbComp.eval (E.cpaOneTimeGame A true n)) WithinCPA ε_cpa)
    (hCI : Game.SuccWithin (fun A n => ProbComp.eval (E.ciOneTimeGame A n)) WithinCI ε_ci)
    (mapCPA : ℕ → ResCCA → ResCPA) (mapCI : ℕ → ResCCA → ResCI)
    (hQd : ∀ n res A, WithinCCA n res A → IsDecryptionQueryBounded (A n []) (Qd n))
    (hMapCPA : ∀ n res A, WithinCCA n res A →
      WithinCPA n (mapCPA n res) (ccaToCPAAdversary ctBound A))
    (hMapCI : ∀ n res A, WithinCCA n res A →
      WithinCI n (mapCI n res) (ccaToCIHiddenBitAdversary ctBound Qd A)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.ccaOneTimeGame A false n))
      (fun A n => ProbComp.eval (E.ccaOneTimeGame A true n))
      WithinCCA
      (fun n res => ε_cpa n (mapCPA n res) +
        2 * (dyadicSize (Qd n - 1) : ℝ≥0) * ε_ci n (mapCI n res)) := by
  intro n res A hA
  set adv := Game.advantage (ProbComp.eval (E.ccaOneTimeGame A false n))
    (ProbComp.eval (E.ccaOneTimeGame A true n))
  set cpa := Game.advantage
    (ProbComp.eval (E.cpaOneTimeGame (ccaToCPAAdversary ctBound A) false n))
    (ProbComp.eval (E.cpaOneTimeGame (ccaToCPAAdversary ctBound A) true n))
  set ci := Game.succProbability
    (ProbComp.eval (E.ciOneTimeGame (ccaToCIHiddenBitAdversary ctBound Qd A) n))
  have h91 : (adv : ℝ) ≤ (cpa : ℝ) + 2 * (dyadicSize (Qd n - 1) : ℝ) * (ci : ℝ) :=
    E.advantage_ccaOneTimeGame_le_two_mul ctBound Qd A n (hQd n res A hA) (hctBound n)
  exact nnreal_le_add_mul_of_real (dyadicSize (Qd n - 1)) h91
    (hCPA n (mapCPA n res) _ (hMapCPA n res A hA))
    (hCI n (mapCI n res) _ (hMapCI n res A hA))

/-- Concrete `(Qe, Qd)` AE ⇒ CCA reduction in `Game.IndistinguishableWithin` over
`WithinEncDecQueries`. -/
theorem indistinguishableWithin_ccaGame_withinEncDecQueries
    (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (hctBound : ∀ n, E.CiphertextLengthLE n (ctBound n))
    {ε_cpa ε_ci : ℕ → ℕ → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.cpaGame A false n))
      (fun A n => ProbComp.eval (E.cpaGame A true n)) Game.WithinQueries ε_cpa)
    (hCI : Game.SuccWithin (fun A n => ProbComp.eval (E.ciGame A n)) Game.WithinQueries ε_ci) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.ccaGame A false n))
      (fun A n => ProbComp.eval (E.ccaGame A true n))
      WithinEncDecQueries
      (fun n q => ε_cpa n q.1 + 2 * (dyadicSize (q.2 - 1) : ℝ≥0) * ε_ci n q.1) := by
  intro n q A hA
  dsimp only
  have h91 := E.advantage_ccaGame_le_two_mul ctBound (fun _ => q.2) A n hA.2 (hctBound n)
  exact nnreal_le_add_mul_of_real (dyadicSize (q.2 - 1)) h91
    (hCPA n q.1 (ccaToCPAAdversary ctBound A)
      (isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded ctBound A n [] hA.1))
    (hCI n q.1 (ccaToCIHiddenBitAdversary ctBound (fun _ => q.2) A)
      (isQueryBounded_ccaToCIHiddenBitAdversary_of_isEncryptionQueryBounded ctBound (fun _ => q.2)
        A n [] hA.1))

/-- Concrete `(Qe, Qd)` 1AE ⇒ 1CCA reduction in `Game.IndistinguishableWithin` over
`WithinEncDecQueries`. -/
theorem indistinguishableWithin_ccaOneTimeGame_withinEncDecQueries
    (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (hctBound : ∀ n, E.CiphertextLengthLE n (ctBound n))
    {ε_cpa ε_ci : ℕ → ℕ → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.cpaOneTimeGame A false n))
      (fun A n => ProbComp.eval (E.cpaOneTimeGame A true n)) Game.WithinQueries ε_cpa)
    (hCI : Game.SuccWithin
      (fun A n => ProbComp.eval (E.ciOneTimeGame A n)) Game.WithinQueries ε_ci) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.ccaOneTimeGame A false n))
      (fun A n => ProbComp.eval (E.ccaOneTimeGame A true n))
      WithinEncDecQueries
      (fun n q => ε_cpa n q.1 + 2 * (dyadicSize (q.2 - 1) : ℝ≥0) * ε_ci n q.1) := by
  intro n q A hA
  dsimp only
  have h91 := E.advantage_ccaOneTimeGame_le_two_mul ctBound (fun _ => q.2) A n hA.2 (hctBound n)
  exact nnreal_le_add_mul_of_real (dyadicSize (q.2 - 1)) h91
    (hCPA n q.1 (ccaToCPAAdversary ctBound A)
      (isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded ctBound A n [] hA.1))
    (hCI n q.1 (ccaToCIHiddenBitAdversary ctBound (fun _ => q.2) A)
      (isQueryBounded_ccaToCIHiddenBitAdversary_of_isEncryptionQueryBounded ctBound (fun _ => q.2)
        A n [] hA.1))

/-- Quantitative bit-guessing advantage bound in `ccaGame` under `WithinEncDecQueries`
(Boneh–Shoup equation (9.4), factor `dyadicSize (q.2 - 1)` instead of `2 * dyadicSize`). -/
theorem guessingAdvantage_guessBit_ccaGame_le_of_withinEncDecQueries
    (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (hctBound : ∀ n, E.CiphertextLengthLE n (ctBound n))
    {ε_cpa_star ε_ci : ℕ → ℕ → ℝ≥0}
    (hCPA : ∀ n q (B : OracleDistinguisher), Game.WithinQueries n q B →
      Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b => E.cpaGame B b n)) ≤
        ε_cpa_star n q)
    (hCI : Game.SuccWithin (fun A n => ProbComp.eval (E.ciGame A n)) Game.WithinQueries ε_ci)
    {n : ℕ} {q : ℕ × ℕ} {A : CCAAdversary} (hA : WithinEncDecQueries n q A) :
    Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b => E.ccaGame A b n)) ≤
      ε_cpa_star n q.1 + (dyadicSize (q.2 - 1) : ℝ≥0) * ε_ci n q.1 := by
  set adv := Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b => E.ccaGame A b n))
  set cpa := Game.guessingAdvantage (ProbComp.eval
    (Experiment.guessBit fun b => E.cpaGame (ccaToCPAAdversary ctBound A) b n))
  set ci := Game.succProbability
    (ProbComp.eval (E.ciGame (ccaToCIHiddenBitAdversary ctBound (fun _ => q.2) A) n))
  have h91 : (adv : ℝ) ≤ (cpa : ℝ) + (dyadicSize (q.2 - 1) : ℝ) * (ci : ℝ) :=
    E.guessingAdvantage_guessBit_ccaGame_le ctBound (fun _ => q.2) A n hA.2 (hctBound n)
  exact nnreal_le_add_single_mul_of_real (dyadicSize (q.2 - 1)) h91
    (hCPA n q.1 _ (isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded _ _ n [] hA.1))
    (hCI n q.1 _ (isQueryBounded_ccaToCIHiddenBitAdversary_of_isEncryptionQueryBounded
      _ (fun _ => q.2) _ n [] hA.1))

/-! ### Query and Halting Runtime Certificates for `maulCIAdversary` and `maulCCAAdversary` -/

/-- `maulCIAdversary` makes at most `1` encryption-oracle query on every input `(n, aux)`. -/
theorem isQueryBounded_maulCIAdversary (maul : ℕ → List Bool → List Bool) (bit : Bool)
    (ctBound : ℕ → ℕ) (n : ℕ) (aux : List Bool) :
    (maulCIAdversary maul bit ctBound n aux).IsQueryBounded 1 := by
  unfold maulCIAdversary
  rw [show (1 : ℕ) = 1 + 0 from rfl]
  refine OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ 0
  rw [OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- `maulCIAdversary` satisfies `Game.WithinQueries n 1` for every parameter `n`. -/
theorem withinQueries_maulCIAdversary (maul : ℕ → List Bool → List Bool) (bit : Bool)
    (ctBound : ℕ → ℕ) (n : ℕ) :
    Game.WithinQueries n 1 (maulCIAdversary maul bit ctBound) :=
  isQueryBounded_maulCIAdversary maul bit ctBound n []

/-- `maulCCAAdversary` makes at most `1` encryption query on every input `(n, aux)`. -/
theorem isEncryptionQueryBounded_maulCCAAdversary (maul : ℕ → List Bool → List Bool) (target : Bool)
    (ctBound : ℕ → ℕ) (n : ℕ) (aux : List Bool) :
    IsEncryptionQueryBounded (maulCCAAdversary maul target ctBound n aux) 1 := by
  unfold maulCCAAdversary
  rw [show (1 : ℕ) = 1 + (0 + 0) from rfl]
  refine OracleComp.IsCostBounded.bind ?_ fun _ =>
    OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ 0
  · rw [OracleComp.isCostBounded_map_iff]
    exact OracleComp.IsCostBounded.query (Sum.inr _)
  · rw [OracleComp.isCostBounded_map_iff]
    exact OracleComp.IsCostBounded.query (Sum.inr _)

/-- `maulCCAAdversary` makes at most `1` decryption query on every input `(n, aux)`. -/
theorem isDecryptionQueryBounded_maulCCAAdversary (maul : ℕ → List Bool → List Bool) (target : Bool)
    (ctBound : ℕ → ℕ) (n : ℕ) (aux : List Bool) :
    IsDecryptionQueryBounded (maulCCAAdversary maul target ctBound n aux) 1 := by
  unfold maulCCAAdversary
  rw [show (1 : ℕ) = 0 + (1 + 0) from rfl]
  refine OracleComp.IsCostBounded.bind ?_ fun _ =>
    OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ 0
  · rw [OracleComp.isCostBounded_map_iff]
    exact OracleComp.IsCostBounded.query (Sum.inr _)
  · rw [OracleComp.isCostBounded_map_iff]
    exact OracleComp.IsCostBounded.query (Sum.inr _)

/-- `maulCCAAdversary` satisfies `WithinEncDecQueries n (1, 1)` for every parameter `n`. -/
theorem withinEncDecQueries_maulCCAAdversary (maul : ℕ → List Bool → List Bool) (target : Bool)
    (ctBound : ℕ → ℕ) (n : ℕ) :
    WithinEncDecQueries n (1, 1) (maulCCAAdversary maul target ctBound) :=
  ⟨isEncryptionQueryBounded_maulCCAAdversary maul target ctBound n [],
   isDecryptionQueryBounded_maulCCAAdversary maul target ctBound n []⟩

/-- `maulCCAAdversary` makes at most `2` total oracle queries (`Game.WithinQueries n 2`). -/
theorem isQueryBounded_maulCCAAdversary (maul : ℕ → List Bool → List Bool) (target : Bool)
    (ctBound : ℕ → ℕ) (n : ℕ) (aux : List Bool) :
    (maulCCAAdversary maul target ctBound n aux).IsQueryBounded 2 := by
  unfold maulCCAAdversary
  rw [show (2 : ℕ) = 1 + (1 + 0) from rfl]
  refine OracleComp.IsCostBounded.bind ?_ fun _ =>
    OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ 0
  · rw [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · rw [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _

/-- When `maul` and `ctBound` are polynomial-time, `maulCIAdversary` has a halting
`ComputesOracleInTime` realization with a polynomially bounded clock schedule. -/
theorem computesOracleInTime_maulCIAdversary {maul : ℕ → List Bool → List Bool}
    (hmaul : ComputableInPolyTime (fun p : ℕ × List Bool => maul p.1 p.2)
      (encProd encUnary encBits) encBits)
    (bit : Bool) {ctBound : ℕ → ℕ} (hctBound : ComputableInPolyTime ctBound encUnary encUnary) :
    ∃ t : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t) ∧
      ComputesOracleInTime encBits t (maulCIAdversary maul bit ctBound) :=
  isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp
    (isOraclePPT_maulCIAdversary hmaul bit hctBound)

/-- When `maul` and `ctBound` are polynomial-time, `maulCCAAdversary` has a halting
`ComputesOracleInTime` realization with a polynomially bounded clock schedule. -/
theorem computesOracleInTime_maulCCAAdversary {maul : ℕ → List Bool → List Bool}
    (hmaul : ComputableInPolyTime (fun p : ℕ × List Bool => maul p.1 p.2)
      (encProd encUnary encBits) encBits)
    (target : Bool) {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary) :
    ∃ t : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t) ∧
      ComputesOracleInTime encBool t (maulCCAAdversary maul target ctBound) :=
  isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp
    (isOraclePPT_maulCCAAdversary hmaul target hctBound)

/-! ### Multi-Query `ccaGame` Mauling and Concrete `SuccWithin`/`IndistinguishableWithin` Breaks -/

/-- Exact distribution of `E.ccaGame (maulCCAAdversary maul target ctBound) bit n` (multi-query
counterpart to `eval_ccaOneTimeGame_maulCCAAdversary_eq_bind`). -/
theorem eval_ccaGame_maulCCAAdversary_eq_bind (E : SymmetricCipher)
    {maul : ℕ → List Bool → List Bool} (target bit : Bool) (ctBound : ℕ → ℕ) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hne : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul n ct ≠ ct) :
    ProbComp.eval (E.ccaGame (maulCCAAdversary maul target ctBound) bit n) =
      (ProbComp.eval (E.keyGen n)).bind fun k =>
        (ProbComp.eval (E.encrypt n k (List.replicate n bit))).map fun ct =>
          (List.take (n + 1) (encSilentOption encBits (E.decrypt n k (maul n ct))) ==
            encSilentOption encBits (some (List.replicate n target))) := by
  have hmsg :
      (if bit then List.replicate n true else List.replicate n false) = List.replicate n bit := by
    cases bit <;> rfl
  simp only [ccaGame, maulCCAAdversary, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  simp only [ccaOracle, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    List.length_replicate, beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.false_eq_true,
    hmsg, pmf_norm]
  rw [← PMF.bind_pure_comp]
  refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
  have hlen : ct.length ≤ ctBound n := hctBound k hk _ List.length_replicate ct hct
  have hne' : maul n ct ≠ ct := hne k hk ct hct
  simp [List.take_of_length_le hlen, hne', pmf_norm]

private theorem map_eq_pure_of_mem_support {α β : Type} (p : PMF α) {f : α → β} {b : β}
    (h : ∀ a ∈ p.support, f a = b) : p.map f = PMF.pure b := by
  rw [← PMF.bind_pure_comp]
  exact PMF.bind_eq_pure_of_forall_mem_support fun a ha => congrArg PMF.pure (h a ha)

/-- Multi-query `ccaGame` mauling evaluation: `maulCCAAdversary` recovers `bit` with probability `1`
for `bit = true` or `1 ≤ n` whenever `maul n ct ≠ ct` decrypts to `(cond target bit !bit)^n`. -/
theorem eval_ccaGame_maulCCAAdversary_eq_pure (E : SymmetricCipher)
    {maul : ℕ → List Bool → List Bool} (target bit : Bool) (ctBound : ℕ → ℕ) {n : ℕ}
    (hn : bit = true ∨ 1 ≤ n) (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hmaul : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul n ct ≠ ct ∧
          E.decrypt n k (maul n ct) = some (List.replicate n (cond target bit !bit))) :
    ProbComp.eval (E.ccaGame (maulCCAAdversary maul target ctBound) bit n) =
      PMF.pure bit := by
  rw [E.eval_ccaGame_maulCCAAdversary_eq_bind target bit ctBound n hctBound
    fun k hk ct hct => (hmaul k hk ct hct).1]
  refine PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  refine map_eq_pure_of_mem_support _ fun ct hct => ?_
  rw [(hmaul k hk ct hct).2, List.take_of_length_le
    (by simp [encSilentOption, encBits])]
  rcases hn with rfl | hn
  · cases target <;> simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases target <;> cases bit <;> simp [encSilentOption, encBits]

/-- Concrete `Game.SuccWithin` CI refutation over arbitrary `{Within}` admitting
`maulCIAdversary` (`ε < 1`). -/
theorem not_succWithin_ciGame_of_maul {Resource : Type*}
    {Within : ℕ → Resource → CIAdversary → Prop} (E : SymmetricCipher)
    {maul : ℕ → List Bool → List Bool} {bit : Bool} {ctBound : ℕ → ℕ}
    {n : ℕ} {res : Resource} {ε : ℝ≥0} (hε : ε < 1)
    (hWithin : Within n res (maulCIAdversary maul bit ctBound))
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hmaul : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul n ct ≠ ct ∧ (E.decrypt n k (maul n ct)).isSome = true) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (E.ciGame A m)) Within (fun _ _ => ε) := by
  intro hSucc
  have hBound := hSucc n res (maulCIAdversary maul bit ctBound) hWithin
  dsimp only at hBound
  rw [E.eval_ciGame_maulCIAdversary bit ctBound n hctBound hmaul] at hBound
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hBound
  exact not_le_of_gt hε hBound

/-- Concrete `Game.SuccWithin` one-time CI refutation over arbitrary `{Within}` admitting
`maulCIAdversary` (`ε < 1`). -/
theorem not_succWithin_ciOneTimeGame_of_maul {Resource : Type*}
    {Within : ℕ → Resource → CIAdversary → Prop} (E : SymmetricCipher)
    {maul : ℕ → List Bool → List Bool} {bit : Bool} {ctBound : ℕ → ℕ}
    {n : ℕ} {res : Resource} {ε : ℝ≥0} (hε : ε < 1)
    (hWithin : Within n res (maulCIAdversary maul bit ctBound))
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hmaul : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul n ct ≠ ct ∧ (E.decrypt n k (maul n ct)).isSome = true) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval (E.ciOneTimeGame A m)) Within
      (fun _ _ => ε) := by
  intro hSucc
  have hBound := hSucc n res (maulCIAdversary maul bit ctBound) hWithin
  dsimp only at hBound
  rw [E.eval_ciOneTimeGame_maulCIAdversary bit ctBound n hctBound hmaul] at hBound
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hBound
  exact not_le_of_gt hε hBound

/-- Concrete `Game.IndistinguishableWithin` multi-query CCA refutation over arbitrary `{Within}`
admitting `maulCCAAdversary` (`ε < 1`, `1 ≤ n`). -/
theorem not_indistinguishableWithin_ccaGame_of_maul {Resource : Type*}
    {Within : ℕ → Resource → CCAAdversary → Prop} (E : SymmetricCipher)
    {maul : ℕ → List Bool → List Bool} {target : Bool} {ctBound : ℕ → ℕ}
    {n : ℕ} {res : Resource} {ε : ℝ≥0} (hn : 1 ≤ n) (hε : ε < 1)
    (hWithin : Within n res (maulCCAAdversary maul target ctBound))
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hmaul : ∀ bit k, k ∈ (ProbComp.eval (E.keyGen n)).support →
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul n ct ≠ ct ∧
          E.decrypt n k (maul n ct) = some (List.replicate n (cond target bit !bit))) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (E.ccaGame A false m))
      (fun A m => ProbComp.eval (E.ccaGame A true m)) Within (fun _ _ => ε) := by
  intro hInd
  have hBound := hInd n res (maulCCAAdversary maul target ctBound) hWithin
  dsimp only at hBound
  rw [E.eval_ccaGame_maulCCAAdversary_eq_pure target false ctBound (Or.inr hn) hctBound
      (hmaul false),
    E.eval_ccaGame_maulCCAAdversary_eq_pure target true ctBound (Or.inl rfl) hctBound (hmaul true),
    Game.advantage_comm, Game.advantage_pure_false] at hBound
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hBound
  exact not_le_of_gt hε hBound

/-- Concrete `Game.IndistinguishableWithin` one-time CCA refutation over arbitrary `{Within}`
admitting `maulCCAAdversary` (`ε < 1`, `1 ≤ n`). -/
theorem not_indistinguishableWithin_ccaOneTimeGame_of_maul {Resource : Type*}
    {Within : ℕ → Resource → CCAAdversary → Prop} (E : SymmetricCipher)
    {maul : ℕ → List Bool → List Bool} {target : Bool} {ctBound : ℕ → ℕ}
    {n : ℕ} {res : Resource} {ε : ℝ≥0} (hn : 1 ≤ n) (hε : ε < 1)
    (hWithin : Within n res (maulCCAAdversary maul target ctBound))
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hmaul : ∀ bit k, k ∈ (ProbComp.eval (E.keyGen n)).support →
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul n ct ≠ ct ∧
          E.decrypt n k (maul n ct) = some (List.replicate n (cond target bit !bit))) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (E.ccaOneTimeGame A false m))
      (fun A m => ProbComp.eval (E.ccaOneTimeGame A true m)) Within (fun _ _ => ε) := by
  intro hInd
  have hBound := hInd n res (maulCCAAdversary maul target ctBound) hWithin
  dsimp only at hBound
  rw [E.eval_ccaOneTimeGame_maulCCAAdversary_eq_pure target false ctBound (Or.inr hn) hctBound
      (hmaul false),
    E.eval_ccaOneTimeGame_maulCCAAdversary_eq_pure target true ctBound (Or.inl rfl) hctBound
      (hmaul true),
    Game.advantage_comm, Game.advantage_pure_false] at hBound
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hBound
  exact not_le_of_gt hε hBound

/-! ### Boneh–Shoup §9.2.1 Constant-Maul Separation and `constForgeExtension` (`IND-CCA ⇏ CI`) -/

/-- Under a constant-mauling property (every honest ciphertext of `0^n` or `1^n` is mauled to a
distinct word decrypting to the fixed message `List.replicate n c`), `maulCCAAdversary` outputs
`PMF.pure true` in BOTH `bit = false` and `bit = true` worlds, giving CCA advantage `0` while
`maulCIAdversary` breaks CI with probability `1`. -/
theorem advantage_ccaGame_constMaul_eq_zero (E : SymmetricCipher)
    {maul : ℕ → List Bool → List Bool} (c : Bool) (ctBound : ℕ → ℕ) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hmaul : ∀ bit k, k ∈ (ProbComp.eval (E.keyGen n)).support →
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul n ct ≠ ct ∧ E.decrypt n k (maul n ct) = some (List.replicate n c)) :
    Game.advantage (ProbComp.eval (E.ccaGame (maulCCAAdversary maul c ctBound) false n))
      (ProbComp.eval (E.ccaGame (maulCCAAdversary maul c ctBound) true n)) = 0 := by
  have hev : ∀ bit,
      ProbComp.eval (E.ccaGame (maulCCAAdversary maul c ctBound) bit n) = PMF.pure true := by
    intro bit
    rw [E.eval_ccaGame_maulCCAAdversary_eq_bind c bit ctBound n hctBound
      fun k hk ct hct => (hmaul bit k hk ct hct).1]
    refine PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
    refine map_eq_pure_of_mem_support _ fun ct hct => ?_
    rw [(hmaul bit k hk ct hct).2, List.take_of_length_le (by simp [encSilentOption, encBits])]
    simp only [beq_self_eq_true]
  rw [hev false, hev true, Game.advantage_self]

/-- Decryption map for `constForgeExtension E`: `[true]` always decrypts to `0^n`, `false :: ct'`
delegates to `E.decrypt n k ct'`, and all other words reject. -/
def constForgeDecrypt (E : SymmetricCipher) (n : ℕ) (k ct : List Bool) :
    Option (List Bool) :=
  match ct with
  | [true] => some (List.replicate n false)
  | false :: ct' => E.decrypt n k ct'
  | _ => none

private theorem constForgeDecrypt_eq_ite (E : SymmetricCipher) (n : ℕ) (k ct : List Bool) :
    constForgeDecrypt E n k ct =
      if ct == [true] then some (List.replicate n false)
      else if ct.take 1 == [false] then E.decrypt n k (ct.drop 1)
      else none := by
  rcases ct with _ | ⟨b, ct'⟩
  · rfl
  · cases b
    · rfl
    · cases ct' <;> rfl

/-- Polynomial-time realizability of `constForgeDecrypt E`. -/
theorem computableInPolyTime_constForgeDecrypt (E : SymmetricCipher) :
    ComputableInPolyTime (fun ⟨n, k, ct⟩ => constForgeDecrypt E n k ct)
      (encProd encUnary (encProd encBits encBits)) (encSilentOption encBits) := by
  have hn := ComputableInPolyTime.fst encUnary (encProd encBits encBits)
  have hk := (ComputableInPolyTime.fst encBits encBits).comp
    (ComputableInPolyTime.snd encUnary (encProd encBits encBits))
  have hct := (ComputableInPolyTime.snd encBits encBits).comp
    (ComputableInPolyTime.snd encUnary (encProd encBits encBits))
  have hdec := E.computableInPolyTime_decrypt_comp hn hk
    (hct.bitsDropWithInput (ComputableInPolyTime.const 1))
  have hrep : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => some (List.replicate x.1 false))
      (encProd encUnary (encProd encBits encBits)) (encSilentOption encBits) :=
    (ComputableInPolyTime.optionSome encBits).comp
      ((ComputableInPolyTime.bitsReplicate false).comp hn)
  have htake1 : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => x.2.2.take 1 == [false])
      (encProd encUnary (encProd encBits encBits)) encBool :=
    (ComputableInPolyTime.bitsTakeWithInput hct (ComputableInPolyTime.const 1)).beq
      (ComputableInPolyTime.const [false])
  have heq : (fun ⟨n, k, ct⟩ => constForgeDecrypt E n k ct) =
      (fun x : ℕ × List Bool × List Bool =>
        if x.2.2 == [true] then some (List.replicate x.1 false)
        else if x.2.2.take 1 == [false] then E.decrypt x.1 x.2.1 (x.2.2.drop 1)
        else none) := funext fun ⟨n, k, ct⟩ => constForgeDecrypt_eq_ite E n k ct
  rw [heq]
  exact ComputableInPolyTime.ite (hct.beq (ComputableInPolyTime.const [true])) hrep
    (ComputableInPolyTime.ite htake1 hdec (ComputableInPolyTime.const none))

/-- Uniform strict-PPT realizability of `constForgeExtension E` encryption. -/
theorem isPPTOn_constForgeEncrypt (E : SymmetricCipher) :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun p : ℕ × List Bool × List Bool => (false :: ·) <$> E.encrypt p.1 p.2.1 p.2.2) :=
  IsPPTOn.map
    (E.isPPTOn_encrypt_comp (by fun_prop) (by fun_prop) (by fun_prop))
    (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) ComputableInPolyTime.id')

/-- Decryption completeness for `constForgeDecrypt E` on wrapped `E.encrypt` outputs. -/
theorem constForgeDecrypt_encrypt (E : SymmetricCipher) :
    ∀ n : ℕ, ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ msg : List Bool, msg.length = n →
        ∀ ct ∈ (ProbComp.eval ((false :: ·) <$> E.encrypt n k msg)).support,
          constForgeDecrypt E n k ct = some msg := by
  intro n k hk msg hmsg ct hct
  simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hct
  obtain ⟨ct₀, hct₀, rfl⟩ := hct
  exact E.decrypt_encrypt n k hk msg hmsg ct₀ hct₀

/-- Rejection outside `constForgeExtension E`'s ciphertext space. -/
theorem constForgeDecrypt_eq_none (E : SymmetricCipher) :
    ∀ n : ℕ, ∀ k : List Bool, ∀ ct : List Bool,
      (match ct with
        | [true] => true
        | false :: ct' => E.ctSpace n ct'
        | _ => false) = false →
      constForgeDecrypt E n k ct = none := by
  intro n k ct hct
  rcases ct with _ | ⟨b, ct'⟩
  · rfl
  · cases b
    · exact E.decrypt_eq_none_of_ctSpace_eq_false n k ct' hct
    · cases ct' with
      | nil => contradiction
      | cons _ _ => rfl

/-- Boneh–Shoup §9.2.1 separation transformer: wraps every ciphertext of `E` under `false :: ct`
while adding a single public dummy ciphertext `[true]` that always decrypts to `some (0^n)` under
every key. This preserves both concrete `(Qe, Qd)` and asymptotic `INDCCA` / `OneTimeINDCCA` with
zero loss, while allowing probability-`1` ciphertext integrity forgery. -/
def constForgeExtension (E : SymmetricCipher) : SymmetricCipher where
  keyGen := E.keyGen
  encrypt n k msg := (false :: ·) <$> E.encrypt n k msg
  decrypt := constForgeDecrypt E
  ctSpace n ct := match ct with
    | [true] => true
    | false :: ct' => E.ctSpace n ct'
    | _ => false
  keyGen_ppt := E.keyGen_ppt
  encrypt_ppt := isPPTOn_constForgeEncrypt E
  decrypt_polyTime := computableInPolyTime_constForgeDecrypt E
  decrypt_encrypt := constForgeDecrypt_encrypt E
  decrypt_eq_none_of_ctSpace_eq_false := constForgeDecrypt_eq_none E

private theorem cipherLen_constForgeExtension (E : SymmetricCipher) (ctBound : ℕ → ℕ) (n : ℕ)
    (h : E.CiphertextLengthLE n (ctBound n)) :
    (constForgeExtension E).CiphertextLengthLE n (ctBound n + 1) := by
  intro k hk msg hmsg ct hct
  simp only [constForgeExtension, ProbComp.eval_map, PMF.mem_support_map_iff] at hct
  obtain ⟨ct₀, hct₀, rfl⟩ := hct
  simpa only [List.length_cons] using Nat.succ_le_succ (h k hk msg hmsg ct₀ hct₀)

/-- `maulCIAdversary (fun _ _ => [true])` wins `ciGame` on `constForgeExtension E` with
probability `1`. -/
theorem eval_ciGame_constForgeExtension_eq_pure_true (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (bit : Bool) (n : ℕ) (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval ((constForgeExtension E).ciGame
        (maulCIAdversary (fun _ _ => [true]) bit (fun m => ctBound m + 1)) n) =
      PMF.pure true := by
  refine (constForgeExtension E).eval_ciGame_maulCIAdversary bit (fun m => ctBound m + 1) n
    (cipherLen_constForgeExtension E ctBound n hctBound) (fun _ _ ct hct => ?_)
  simp only [constForgeExtension, ProbComp.eval_map, PMF.mem_support_map_iff] at hct
  obtain ⟨ct₀, _, rfl⟩ := hct
  exact ⟨by simp, rfl⟩

/-- `constForgeExtension E` breaks `OneTimeCiphertextIntegrity` (and `CiphertextIntegrity`) for
every symmetric cipher `E`. -/
theorem not_oneTimeCiphertextIntegrity_constForgeExtension (E : SymmetricCipher) :
    ¬ (constForgeExtension E).OneTimeCiphertextIntegrity := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  refine (constForgeExtension E).not_oneTimeCiphertextIntegrity_of_maul (maul := fun _ _ => [true])
    (ComputableInPolyTime.const [true]) false 0 fun n _ _ _ ct hct => ?_
  simp only [constForgeExtension, ProbComp.eval_map, PMF.mem_support_map_iff] at hct
  obtain ⟨ct₀, _, rfl⟩ := hct
  exact ⟨by simp, rfl⟩

/-- Stateful per-query handler translating `constForgeExtension E` CCA (`oneTime = false`) or
one-time CCA (`oneTime = true`) queries into `E` oracle queries (`already : Bool` tracks whether an
encryption query has been answered when `oneTime = true`). -/
noncomputable def simConstForgeHandler (oneTime : Bool) (n ctBound : ℕ)
    (decBound : ℕ → List Bool → ℕ) (req : Bool × List Bool) :
    StateT Bool (WordOracleComp Bool) (List Bool) :=
  fun already =>
    if req.1 then
      if req.2 == [true] then
        pure (encSilentOption encBits (some (List.replicate n false)), already)
      else if req.2.take 1 == [false] then
        (·, already) <$>
          (List.take (decBound n (req.2.drop 1)) <$> ProbOracleComp.query (true, req.2.drop 1))
      else pure ([], already)
    else
      if (!oneTime || !already) &&
          ((undelimit req.2).length == n) && ((dropDelimited req.2).length == n) then
        (fun ct => (false :: ct, oneTime)) <$>
          (List.take ctBound <$> ProbOracleComp.query (false, req.2))
      else pure ([], already)

/-- Zero-loss CCA (`oneTime = false`) and 1CCA (`oneTime = true`) simulator translating
`constForgeExtension E` oracle queries to `E` oracle queries (`simConstForgeCCA`). -/
noncomputable def simConstForgeCCA (oneTime : Bool) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) : CCAAdversary :=
  fun n aux => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (simConstForgeHandler oneTime n (ctBound n) decBound))
      (adversary n aux)).run false
    return out.1

private noncomputable def ccaOracleWith (E : SymmetricCipher) (allow : List (List Bool) → Bool)
    (n : ℕ) (k : List Bool) (bit : Bool) (request : Bool × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) :=
  fun queriedCiphertexts =>
    if request.1 then
      if queriedCiphertexts.contains request.2 then
        return ([], queriedCiphertexts)
      else
        return (encSilentOption encBits (E.decrypt n k request.2), queriedCiphertexts)
    else
      let m0 := undelimit request.2
      let m1 := dropDelimited request.2
      if allow queriedCiphertexts && (m0.length == n) && (m1.length == n) then do
        let ct ← E.encrypt n k (if bit then m1 else m0)
        return (ct, ct :: queriedCiphertexts)
      else
        return ([], queriedCiphertexts)

private theorem ccaOracleWith_true_eq (E : SymmetricCipher) :
    ccaOracleWith E (fun _ => true) = E.ccaOracle := by
  funext n k bit request queried
  cases request.1 <;> rfl

private theorem ccaOracleWith_isEmpty_eq (E : SymmetricCipher) :
    ccaOracleWith E List.isEmpty = E.oneTimeCCAOracle := by
  funext n k bit request queried
  cases queried <;> rfl

private theorem contains_map_cons_false (l : List (List Bool)) (b : Bool) (ct' : List Bool) :
    (l.map (false :: ·)).contains (b :: ct') = (!b && l.contains ct') := by
  cases b <;> simp

private theorem simConstForge_joint_preserve (E : SymmetricCipher) (oneTime : Bool)
    (allow : List (List Bool) → Bool)
    (hallowE : ∀ s₁ (l : List (List Bool)),
      s₁ = (oneTime && !l.isEmpty) → (!oneTime || !s₁) = allow l)
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    (n : ℕ) (k : List Bool) (bit : Bool)
    (q : Bool × List Bool) (s : Bool × List (List Bool))
    (hs : s.1 = (oneTime && !s.2.isEmpty)) (a : List Bool) (s' : Bool × List (List Bool))
    (hsupp : (a, s') ∈ ((ProbOracleComp.runWith
        (fun q s => ProbComp.eval (ccaOracleWith E allow n k bit q s))
        ((simConstForgeHandler oneTime n (ctBound n) decBound q).run s.1) s.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c)).support) :
    s'.1 = (oneTime && !s'.2.isEmpty) := by
  have ha_eq : (!oneTime || !s.1) = allow s.2 := hallowE s.1 s.2 hs
  rcases q with ⟨isDec, word⟩
  cases isDec
  · simp only [simConstForgeHandler, StateT.run, Bool.false_eq_true, ↓reduceIte] at hsupp
    by_cases hcond : (allow s.2 && ((undelimit word).length == n) &&
        ((dropDelimited word).length == n)) = true
    · have hcond1 : ((!oneTime || !s.1) && ((undelimit word).length == n) &&
          ((dropDelimited word).length == n)) = true := by rw [ha_eq]; exact hcond
      simp only [hcond1, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ccaOracleWith, Bool.false_eq_true, hcond, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hsupp
      rcases hsupp with ⟨c, _, hEq⟩
      cases hEq
      simp [List.isEmpty]
    · have hcond1 : ((!oneTime || !s.1) && ((undelimit word).length == n) &&
          ((dropDelimited word).length == n)) = false := by
        rw [ha_eq]; exact Bool.eq_false_iff.mpr hcond
      simp only [hcond1, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨_, rfl, rfl⟩
      exact hs
  · simp only [simConstForgeHandler, StateT.run, ↓reduceIte] at hsupp
    by_cases h1 : (word == [true]) = true
    · simp only [h1, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨_, rfl, rfl⟩
      exact hs
    · by_cases h2 : (word.take 1 == [false]) = true
      · by_cases hc : s.2.contains (word.drop 1) = true
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, ccaOracleWith, hc, apply_ite ProbComp.eval,
            ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨_, rfl, rfl⟩
          exact hs
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, ccaOracleWith, hc, apply_ite ProbComp.eval,
            ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨_, rfl, rfl⟩
          exact hs
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
        rcases hsupp with ⟨_, rfl, rfl⟩
        exact hs

private theorem simConstForge_joint_step (E : SymmetricCipher) (oneTime : Bool)
    (allow : List (List Bool) → Bool)
    (hallow : ∀ s₁ (l : List (List Bool)),
      s₁ = (oneTime && !l.isEmpty) → (!oneTime || !s₁) = allow (l.map (false :: ·)))
    (hallowE : ∀ l : List (List Bool), allow (l.map (false :: ·)) = allow l)
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (n : ℕ) (k : List Bool)
    (hk : k ∈ (ProbComp.eval (E.keyGen n)).support) (bit : Bool)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct)
    (q : Bool × List Bool) (s : Bool × List (List Bool)) (hs : s.1 = (oneTime && !s.2.isEmpty)) :
    ((ProbOracleComp.runWith (fun q s => ProbComp.eval (ccaOracleWith E allow n k bit q s))
          ((simConstForgeHandler oneTime n (ctBound n) decBound q).run s.1) s.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c)).map (fun (a, s') => (a, s'.2.map (false :: ·))) =
      ProbComp.eval (ccaOracleWith (constForgeExtension E) allow n k bit q
        (s.2.map (false :: ·))) := by
  have ha_eq : (!oneTime || !s.1) = allow s.2 := (hallow s.1 s.2 hs).trans (hallowE s.2)
  have ha_ext : (!oneTime || !s.1) = allow (s.2.map (false :: ·)) := hallow s.1 s.2 hs
  rcases q with ⟨isDec, word⟩
  cases isDec
  · simp only [simConstForgeHandler, StateT.run, Bool.false_eq_true, ↓reduceIte, ccaOracleWith,
      constForgeExtension]
    by_cases hcond : (allow (s.2.map (false :: ·)) && ((undelimit word).length == n) &&
        ((dropDelimited word).length == n)) = true
    · have hcondE : (allow s.2 && ((undelimit word).length == n) &&
          ((dropDelimited word).length == n)) = true := by simpa [hallowE s.2] using hcond
      have hcond1 : ((!oneTime || !s.1) && ((undelimit word).length == n) &&
          ((dropDelimited word).length == n)) = true := by rw [ha_ext]; exact hcond
      have hlen : ((undelimit word).length == n && (dropDelimited word).length == n) = true := by
        simp only [Bool.and_eq_true] at hcond ⊢; exact ⟨hcond.1.2, hcond.2⟩
      simp only [hcond1, hcondE, hcond, ↓reduceIte, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, Bool.false_eq_true, ProbComp.eval_bind,
        ProbComp.eval_map, ProbComp.eval_pure, Function.comp_def, PMF.map_bind,
        PMF.bind_map, PMF.pure_map]
      simp only [Bool.and_eq_true, beq_iff_eq] at hlen
      have hmb : (if bit then dropDelimited word else undelimit word).length = n := by
        cases bit <;> simp [hlen.1, hlen.2]
      refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
      simp only [Prod.map_apply, id_eq, List.take_of_length_le (hctBound k hk _ hmb ct hct),
        List.map_cons]
    · have hcond1 : ((!oneTime || !s.1) && ((undelimit word).length == n) &&
          ((dropDelimited word).length == n)) = false := by
        rw [ha_ext]; exact Bool.eq_false_iff.mpr hcond
      have hcond2 : (allow (s.2.map (false :: ·)) && ((undelimit word).length == n) &&
          ((dropDelimited word).length == n)) = false := Bool.eq_false_iff.mpr hcond
      simp only [hcond1, hcond2, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map]
  · simp only [simConstForgeHandler, StateT.run, ↓reduceIte, ccaOracleWith]
    rcases word with _ | ⟨b, ct'⟩
    · simp [constForgeExtension, constForgeDecrypt, encSilentOption,
        ProbOracleComp.runWith_pure, ProbComp.eval_pure]
    · cases b
      · have hne : (false :: ct' == [true]) = false := rfl
        have htake : (false :: ct').take 1 = [false] := rfl
        by_cases hc : s.2.contains ct' = true
        · simp only [hne, Bool.false_eq_true, ↓reduceIte, htake, beq_self_eq_true,
            List.drop_succ_cons, List.drop_zero, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, contains_map_cons_false, Bool.not_false,
            Bool.true_and, hc, apply_ite ProbComp.eval, ProbComp.eval_pure,
            PMF.pure_map, Prod.map_apply, id_eq, List.take_nil]
        · simp only [hne, Bool.false_eq_true, ↓reduceIte, htake, beq_self_eq_true,
            List.drop_succ_cons, List.drop_zero, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, contains_map_cons_false, Bool.not_false,
            Bool.true_and, hc, constForgeExtension, constForgeDecrypt, apply_ite ProbComp.eval,
            ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq,
            List.take_of_length_le (hdecBound ct')]
      · cases ct'
        · simp [constForgeExtension, constForgeDecrypt, ProbOracleComp.runWith_pure,
            ProbComp.eval_pure]
        · simp [constForgeExtension, constForgeDecrypt, encSilentOption,
            ProbOracleComp.runWith_pure, ProbComp.eval_pure]

private theorem eval_ccaGame_constForgeExtension_with (E : SymmetricCipher) (oneTime : Bool)
    (allow : List (List Bool) → Bool)
    (hallow : ∀ s₁ (l : List (List Bool)),
      s₁ = (oneTime && !l.isEmpty) → (!oneTime || !s₁) = allow (l.map (false :: ·)))
    (hallowE : ∀ l : List (List Bool), allow (l.map (false :: ·)) = allow l)
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct) :
    (ProbComp.eval do
        let k ← E.keyGen n
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (ccaOracleWith (constForgeExtension E) allow n k bit)) (adversary n [])).run []
        return out.1) =
      (ProbComp.eval do
        let k ← E.keyGen n
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (ccaOracleWith E allow n k bit))
          (simConstForgeCCA oneTime ctBound decBound adversary n [])).run []
        return out.1) := by
  simp only [simConstForgeCCA, ProbComp.eval_bind,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret]
  simp only [ProbOracleComp.runWith_pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]
  set oJoint := fun q (state : Bool × List (List Bool)) =>
    (ProbOracleComp.runWith (fun q s => ProbComp.eval (ccaOracleWith E allow n k bit q s))
      ((simConstForgeHandler oneTime n (ctBound n) decBound q).run state.1) state.2).map
      fun ⟨⟨a, b⟩, c⟩ => (a, b, c)
  set oExt := fun q s => ProbComp.eval (ccaOracleWith (constForgeExtension E) allow n k bit q s)
  have h := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state_of_invariant
    oJoint oExt (fun p : Bool × List (List Bool) => p.2.map (false :: ·))
    (fun p : Bool × List (List Bool) => p.1 = (oneTime && !p.2.isEmpty))
    (fun q s hs _ s' hsupp => simConstForge_joint_preserve E oneTime allow
      (fun s₁ l hsl => (hallow s₁ l hsl).trans (hallowE l)) ctBound decBound n k bit
      q s hs _ s' hsupp)
    (fun q s hs => simConstForge_joint_step E oneTime allow hallow hallowE ctBound decBound n k hk
      bit hctBound (hdecBound k hk) q s hs)
    (adversary n []) (false, []) (by simp))
  simp only [List.map_nil, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def] at h
  exact h.symm

/-- Exact zero-loss `PMF` equality between `(constForgeExtension E).ccaGame` and `E.ccaGame`
simulated via `simConstForgeCCA false`. -/
theorem eval_ccaGame_constForgeExtension (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct) :
    ProbComp.eval ((constForgeExtension E).ccaGame adversary bit n) =
      ProbComp.eval (E.ccaGame (simConstForgeCCA false ctBound decBound adversary) bit n) := by
  have hkey : (constForgeExtension E).keyGen = E.keyGen := rfl
  simp only [ccaGame, hkey, ← ccaOracleWith_true_eq]
  exact eval_ccaGame_constForgeExtension_with E false (fun _ => true)
    (fun _ _ _ => rfl) (fun _ => rfl) ctBound decBound adversary bit n hctBound hdecBound

/-- Exact zero-loss `PMF` equality between `(constForgeExtension E).ccaOneTimeGame` and
`E.ccaOneTimeGame` simulated via `simConstForgeCCA true`. -/
theorem eval_ccaOneTimeGame_constForgeExtension (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) (adversary : CCAAdversary) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hdecBound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct) :
    ProbComp.eval ((constForgeExtension E).ccaOneTimeGame adversary bit n) =
      ProbComp.eval
        (E.ccaOneTimeGame (simConstForgeCCA true ctBound decBound adversary) bit n) := by
  have hkey : (constForgeExtension E).keyGen = E.keyGen := rfl
  simp only [ccaOneTimeGame, hkey, ← ccaOracleWith_isEmpty_eq]
  refine eval_ccaGame_constForgeExtension_with E true List.isEmpty (fun s₁ l hs => ?_)
    (fun l => by cases l <;> rfl) ctBound decBound adversary bit n hctBound hdecBound
  cases l <;> simp_all

private theorem isCostBounded_simConstForgeCCA_cost {oneTime : Bool} {n : ℕ} (ctBound : ℕ)
    (decBound : ℕ → List Bool → ℕ) (cost : Bool × List Bool → ℕ)
    (hsingle : ∀ req : Bool × List Bool, ∀ already : Bool,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
        ((simConstForgeHandler oneTime n ctBound decBound req).run already) (cost req))
    {Q : ℕ} {program : WordOracleComp Bool Bool}
    (hq : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) program Q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (do
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (simConstForgeHandler oneTime n ctBound decBound)) program).run false
      return out.1) Q := by
  simpa only [bind_pure_comp, OracleComp.isCostBounded_map_iff] using
    OracleComp.IsCostBounded.run_interpret (fun q s => by
      rcases q with m | req
      · simp [OracleComp.sumHandler, OracleComp.isCostBounded_map_iff,
          ProbOracleComp.isCostBounded_sample]
      · exact hsingle req s) hq false

private theorem isCostBounded_simConstForgeHandler_query (oneTime : Bool) (n ctBound : ℕ)
    (decBound : ℕ → List Bool → ℕ) (cost : Bool × List Bool → ℕ)
    (hdec : ∀ word, cost (true, word.drop 1) ≤ cost (true, word))
    (req : Bool × List Bool) (already : Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      ((simConstForgeHandler oneTime n ctBound decBound req).run already) (cost req) := by
  rcases req with ⟨isDec, word⟩
  cases isDec
  · simp only [simConstForgeHandler, StateT.run, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · simp only [Functor.map_map, OracleComp.isCostBounded_map_iff]
      exact OracleComp.IsCostBounded.query (Sum.inr (false, word))
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  · simp only [simConstForgeHandler, StateT.run, ↓reduceIte]
    split_ifs
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    · simp only [Functor.map_map, OracleComp.isCostBounded_map_iff]
      exact (OracleComp.IsCostBounded.query (Sum.inr (true, word.drop 1))).mono (hdec word)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

/-- `simConstForgeCCA` preserves `IsEncryptionQueryBounded` without increasing encryption
queries. -/
theorem isEncryptionQueryBounded_simConstForgeCCA {oneTime : Bool} {ctBound : ℕ → ℕ}
    {decBound : ℕ → List Bool → ℕ} {n Qe : ℕ} {adversary : CCAAdversary} {aux : List Bool}
    (h : IsEncryptionQueryBounded (adversary n aux) Qe) :
    IsEncryptionQueryBounded (simConstForgeCCA oneTime ctBound decBound adversary n aux) Qe :=
  isCostBounded_simConstForgeCCA_cost (ctBound n) decBound _
    (isCostBounded_simConstForgeHandler_query oneTime n (ctBound n) decBound _ (fun _ => le_rfl))
    h

/-- `simConstForgeCCA` preserves `IsDecryptionQueryBounded` without increasing decryption
queries. -/
theorem isDecryptionQueryBounded_simConstForgeCCA {oneTime : Bool} {ctBound : ℕ → ℕ}
    {decBound : ℕ → List Bool → ℕ} {n Qd : ℕ} {adversary : CCAAdversary} {aux : List Bool}
    (h : IsDecryptionQueryBounded (adversary n aux) Qd) :
    IsDecryptionQueryBounded (simConstForgeCCA oneTime ctBound decBound adversary n aux) Qd :=
  isCostBounded_simConstForgeCCA_cost (ctBound n) decBound _
    (isCostBounded_simConstForgeHandler_query oneTime n (ctBound n) decBound _ (fun _ => le_rfl))
    h

/-- `simConstForgeCCA` preserves `WithinEncDecQueries n q` without increasing either query count. -/
theorem withinEncDecQueries_simConstForgeCCA {oneTime : Bool} {ctBound : ℕ → ℕ}
    {decBound : ℕ → List Bool → ℕ} {n : ℕ} {q : ℕ × ℕ} {adversary : CCAAdversary}
    (h : WithinEncDecQueries n q adversary) :
    WithinEncDecQueries n q (simConstForgeCCA oneTime ctBound decBound adversary) :=
  ⟨isEncryptionQueryBounded_simConstForgeCCA h.1, isDecryptionQueryBounded_simConstForgeCCA h.2⟩

/-- `simConstForgeCCA` preserves `IsOraclePPT` when `ctBound` and `decBound` are polynomial-time. -/
theorem isOraclePPT_simConstForgeCCA (oneTime : Bool) {ctBound : ℕ → ℕ}
    {decBound : ℕ → List Bool → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    {adversary : CCAAdversary} (h : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (simConstForgeCCA oneTime ctBound decBound adversary) := by
  have hrun := h.run_interpret_preprocess_open_of_state_le
    (input := encProd encUnary encBits) (operationEncoding := encBool) (stateEncoding := encBool)
    (handler := fun (caller : ℕ × List Bool) =>
      simConstForgeHandler oneTime caller.1 (ctBound caller.1) decBound)
    (prepare := id) (initial := fun _ => false)
    ComputableInPolyTime.id' (by cases oneTime <;> ppt [simConstForgeHandler])
    (.const false) (.const 1) fun _ b => by cases b <;> rfl
  unfold simConstForgeCCA
  simpa only [bind_pure_comp] using (hrun.map (ComputableInPolyTime.fst _ _)).isOraclePPT

/-- Concrete zero-loss CCA preservation: any `WithinEncDecQueries` bound `ε` satisfied by `E`
holds identically for `constForgeExtension E` (even while `constForgeExtension E` fails CI with
probability `1`). -/
theorem indistinguishableWithin_ccaGame_constForgeExtension (E : SymmetricCipher)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.ccaGame A false n))
      (fun A n => ProbComp.eval (E.ccaGame A true n)) WithinEncDecQueries ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval ((constForgeExtension E).ccaGame A false n))
      (fun A n => ProbComp.eval ((constForgeExtension E).ccaGame A true n))
      WithinEncDecQueries ε := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, _, hdecBound⟩ := E.exists_decryption_length_bound
  intro n q A hA
  dsimp only
  rw [E.eval_ccaGame_constForgeExtension ctBound decBound A false n (hctBound n) (hdecBound n),
    E.eval_ccaGame_constForgeExtension ctBound decBound A true n (hctBound n) (hdecBound n)]
  exact hCCA n q (simConstForgeCCA false ctBound decBound A)
    (withinEncDecQueries_simConstForgeCCA hA)

/-- Concrete zero-loss 1CCA preservation: any `WithinEncDecQueries` bound `ε` satisfied by `E`
holds identically for `constForgeExtension E`. -/
theorem indistinguishableWithin_ccaOneTimeGame_constForgeExtension (E : SymmetricCipher)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.ccaOneTimeGame A false n))
      (fun A n => ProbComp.eval (E.ccaOneTimeGame A true n)) WithinEncDecQueries ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval ((constForgeExtension E).ccaOneTimeGame A false n))
      (fun A n => ProbComp.eval ((constForgeExtension E).ccaOneTimeGame A true n))
      WithinEncDecQueries ε := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, _, hdecBound⟩ := E.exists_decryption_length_bound
  intro n q A hA
  dsimp only
  rw [E.eval_ccaOneTimeGame_constForgeExtension ctBound decBound A false n (hctBound n)
      (hdecBound n),
    E.eval_ccaOneTimeGame_constForgeExtension ctBound decBound A true n (hctBound n)
      (hdecBound n)]
  exact hCCA n q (simConstForgeCCA true ctBound decBound A)
    (withinEncDecQueries_simConstForgeCCA hA)

/-- Asymptotic IND-CCA preservation: if `E` satisfies `INDCCA`, then so does
`constForgeExtension E` (yielding Boneh–Shoup §9.2.1 `INDCCA ∧ ¬ OneTimeCiphertextIntegrity`). -/
theorem INDCCA.constForgeExtension {E : SymmetricCipher} (h : E.INDCCA) :
    (constForgeExtension E).INDCCA := by
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, hdecBoundPoly, hdecBound⟩ := E.exists_decryption_length_bound
  intro adversary hadv
  have hsim := h (simConstForgeCCA false ctBound decBound adversary)
    (isOraclePPT_simConstForgeCCA false hctBoundPoly hdecBoundPoly hadv)
  refine hsim.congr fun n => ?_
  dsimp only
  rw [E.eval_ccaGame_constForgeExtension ctBound decBound adversary false n (hctBound n)
      (hdecBound n),
    E.eval_ccaGame_constForgeExtension ctBound decBound adversary true n (hctBound n)
      (hdecBound n)]

/-- Asymptotic one-time IND-CCA preservation: if `E` satisfies `OneTimeINDCCA`, then so does
`constForgeExtension E`. -/
theorem OneTimeINDCCA.constForgeExtension {E : SymmetricCipher} (h : E.OneTimeINDCCA) :
    (constForgeExtension E).OneTimeINDCCA := by
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, hdecBoundPoly, hdecBound⟩ := E.exists_decryption_length_bound
  intro adversary hadv
  have hsim := h (simConstForgeCCA true ctBound decBound adversary)
    (isOraclePPT_simConstForgeCCA true hctBoundPoly hdecBoundPoly hadv)
  refine hsim.congr fun n => ?_
  dsimp only
  rw [E.eval_ccaOneTimeGame_constForgeExtension ctBound decBound adversary false n (hctBound n)
      (hdecBound n),
    E.eval_ccaOneTimeGame_constForgeExtension ctBound decBound adversary true n (hctBound n)
      (hdecBound n)]

end Cslib.Crypto.SymmetricCipher
