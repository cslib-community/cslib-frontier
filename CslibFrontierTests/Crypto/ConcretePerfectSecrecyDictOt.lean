/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.DictionarySearch.Concrete
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedBound.Concrete
public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Concrete

/-!
# Concrete Game Clients and Finite Witnesses for Perfect Secrecy, Dictionary Search, and OT

End-to-end finite instantiations and regression checks across the three concrete-game modules:

1. `CslibFrontier.Crypto.Protocols.PerfectSecrecy.Concrete`: zero-advantage `BitVec` and `ZMod 3`
   one-time pads, equal-length variable-length OTP, plus length-leakage and `|K| = 2 < |M| = 3`
   Shannon key-shortage refutations (`< 1` and `< 2⁻¹`).
2. `CslibFrontier.Crypto.Computational.DictionarySearch.Concrete`: `|D|` query-budget tightness and
   `dictionaryBatchQueries_separation`, weak-secret dictionary inversion lower bound (`< 2⁻¹`), and
   `roDictInversionGame_succWithin` upper bound (`2 * 8⁻¹ + 2 / 16 = 3 / 8`).
3. `CslibFrontier.Crypto.Protocols.OT.CorrelatedBound.Concrete`: `k = 1` zero-error
   `deal211ROTProto` tightness over `deal211`, mutual-information impossibility at `k = 2`, and
   the explicit advantage-`1 / 2` attack (`not_deal211LeakTwoROT_indistinguishableWithin_lt`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcretePerfectSecrecyDictOt

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Cipher
open Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Crypto.Protocols.OT
open Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

/-! ### 1. Perfect Secrecy concrete instantiations -/

/-- Zero-error `otpCipher` instantiation for 2-bit messages under arbitrary `Within`. -/
theorem otpCipher_twoBit_zero_error {σ : ℕ → Type} {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ n, TwoStage Unit (MessagePair (BitVec 2)) (BitVec 2) Bool (σ n)) → Prop) :
    Game.IndistinguishableWithin
      (oneTimeCipherGame (fun _ => otpCipher 2)
        (fun _ => ProbComp.uniform (BitVec 2)) (fun _ _ _ => true) false)
      (oneTimeCipherGame (fun _ => otpCipher 2)
        (fun _ => ProbComp.uniform (BitVec 2)) (fun _ _ _ => true) true)
      Within (fun _ _ => 0) :=
  otpCipher_indistinguishableWithin (fun _ => 2) (fun _ _ _ => true) Within

/-- Zero-error additive OTP instantiation over `ZMod 3`. -/
theorem additiveOTP_zmod3_zero_error {σ : ℕ → Type} {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ n, TwoStage Unit (MessagePair (ZMod 3)) (ZMod 3) Bool (σ n)) → Prop) :
    Game.IndistinguishableWithin
      (oneTimeCipherGame (fun _ => additiveOTPCipher (ZMod 3))
        (fun _ => ProbComp.uniform (ZMod 3)) (fun _ _ _ => true) false)
      (oneTimeCipherGame (fun _ => additiveOTPCipher (ZMod 3))
        (fun _ => ProbComp.uniform (ZMod 3)) (fun _ _ _ => true) true)
      Within (fun _ _ => 0) :=
  additiveOTPCipher_indistinguishableWithin (G := fun _ => ZMod 3) (fun _ _ _ => true) Within

/-- Equal-length admissibility gives zero concrete error for `variableLengthOTPCipher 2`. -/
theorem variableLengthOTP_equalLen_two_zero_error {σ : ℕ → Type} {Resource : Type*}
    (Within : ℕ → Resource → (∀ n, TwoStage Unit
      (MessagePair {w : List Bool // w.length ≤ 2})
      {w : List Bool // w.length ≤ 2} Bool (σ n)) → Prop) :
    Game.IndistinguishableWithin
      (oneTimeCipherGame (fun _ => variableLengthOTPCipher 2)
        (fun _ => ProbComp.uniform (BitString 2))
        (fun _ m₀ m₁ => decide (m₀.val.length = m₁.val.length)) false)
      (oneTimeCipherGame (fun _ => variableLengthOTPCipher 2)
        (fun _ => ProbComp.uniform (BitString 2))
        (fun _ m₀ m₁ => decide (m₀.val.length = m₁.val.length)) true)
      Within (fun _ _ => 0) :=
  variableLengthOTPCipher_equalLen_indistinguishableWithin (fun _ => 2) Within

/-- Dropping equal-length admissibility in `variableLengthOTPCipher 2` refutes every `< 1 / 2`
concrete advantage bound. -/
theorem variableLengthOTP_unequalLen_two_breaks_half :
    ¬ Game.IndistinguishableWithin
      (oneTimeCipherGame (σ := fun _ => Unit) (fun _ => variableLengthOTPCipher 2)
        (fun _ => ProbComp.uniform (BitString 2)) (fun _ _ _ => true) false)
      (oneTimeCipherGame (σ := fun _ => Unit) (fun _ => variableLengthOTPCipher 2)
        (fun _ => ProbComp.uniform (BitString 2)) (fun _ _ _ => true) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 2) :=
  not_variableLengthOTPCipher_indistinguishableWithin_lt (fun _ => 2) (fun _ => by decide)
    (fun _ _ _ => true) (fun _ _ _ => True) (fun _ _ => 1 / 2) 0 () rfl trivial
    (by norm_num)

/-- Keyed shift encryption over `ZMod 3` using a 1-bit key (`Fin 2`). -/
@[expose] def shortKeyEnc (k : Fin 2) (m : ZMod 3) : ZMod 3 :=
  m + (k.val : ZMod 3)

/-- Corresponding decryption over `ZMod 3` using a 1-bit key (`Fin 2`). -/
@[expose] def shortKeyDec (k : Fin 2) (c : ZMod 3) : ZMod 3 :=
  c - (k.val : ZMod 3)

/-- Concrete Shannon key-space shortage (`|Fin 2| < |ZMod 3|`): no uniform adversary bound `< 1 / 2`
holds for the 2-key cipher over 3-element messages. -/
theorem keyShortage_fin2_zmod3_breaks_third :
    ¬ Game.IndistinguishableWithin
      (oneTimeCipherGame (σ := fun _ => Unit) (fun _ => Cipher.ofPure shortKeyEnc shortKeyDec)
        (fun _ => ProbComp.uniform (Fin 2)) (fun _ _ _ => true) false)
      (oneTimeCipherGame (σ := fun _ => Unit) (fun _ => Cipher.ofPure shortKeyEnc shortKeyDec)
        (fun _ => ProbComp.uniform (Fin 2)) (fun _ _ _ => true) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 3) :=
  not_keyShortage_indistinguishableWithin_lt
    (fun _ => shortKeyEnc) (fun _ => shortKeyDec)
    (fun _ k m => by simp [shortKeyEnc, shortKeyDec])
    (fun _ => ProbComp.uniform (Fin 2)) (fun _ _ _ => true)
    (fun _ _ _ => True) (fun _ _ => 1 / 3) 0 ()
    (by decide) (0 : ZMod 3) (fun _ => ⟨fun _ => pure (⟨0, 0⟩, ()), fun _ _ => pure false⟩)
    (fun _ _ => rfl) (fun _ _ => trivial)
    (by rw [Fintype.card_fin]; norm_num)

/-! ### 2. Dictionary search concrete instantiations -/

/-- Query-budget sharpness and batch separation on a 2-entry Boolean dictionary. -/
theorem dict_twoEntry_query_budget_and_batch :
    WithinDictQueries 0 2
      (dictionaryOracleInverter (Y := fun _ => Bool) (fun _ b => b) (fun _ => [false, true])) ∧
    ¬ WithinDictQueries 0 1
      (dictionaryOracleInverter (Y := fun _ => Bool) (fun _ b => b) (fun _ => [false, true])) ∧
    OracleComp.IsQueryBounded
      (dictionaryBatchSearch (fun b : Bool => b) [false, true] [false, true, false]) 2 ∧
    OracleComp.IsQueryBounded
      (([()] : List Unit).mapM fun _ => dictionaryPreimageSearch (fun b : Bool => b) true
        [false, true]) 2 := by
  refine ⟨withinDictQueries_dictionaryOracleInverter _ _ 0 2 le_rfl,
    not_withinDictQueries_dictionaryOracleInverter_of_lt _ _ (by decide),
    (dictionaryBatchQueries_separation (fun b : Bool => b) [false, true] (fun _ b => b)
      (fun _ => true) [false, true, false] [()]).1,
    (dictionaryBatchQueries_separation (fun b : Bool => b) [false, true] (fun _ b => b)
      (fun _ => true) [false, true, false] [()]).2.1⟩

/-- Weak-secret dictionary attack with a 1-entry table `[false]` over uniform `Bool` refutes any
`WithinDictQueries` inversion bound `< 1 / 2`. -/
theorem dict_bool_half_mass_breaks_quarter :
    ¬ Game.SuccWithin
      (dictionaryOracleInversionGame (fun _ => PMF.uniformOfFintype Bool) (fun _ b => b)
        (fun _ b => b))
      WithinDictQueries (fun _ _ => 1 / 4) := by
  have hlt : (1 / 4 : ℝ≥0) <
      ((PMF.uniformOfFintype Bool).toOuterMeasure {pw | pw ∈ ([false] : List Bool)}).toNNReal := by
    have hmass : (PMF.uniformOfFintype Bool).toOuterMeasure {pw | pw ∈ ([false] : List Bool)} =
        (2 : ℝ≥0∞)⁻¹ := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.univ_bool]
      simp [PMF.uniformOfFintype_apply]
    rw [hmass, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    norm_num
  exact not_dictionaryOracleInversionGame_withinDictQueries_lt
    (fun _ => PMF.uniformOfFintype Bool) (fun _ b => b) (fun _ b => b) (fun _ => [false])
    (fun _ _ => 1 / 4) 0 1 le_rfl hlt

/-- Random-oracle inversion upper bound on `Fin 8 → Fin 16` with `q = 1`: success probability is at
most `2 * 8⁻¹ + 2 / 16 = 1 / 4 + 1 / 8`. -/
theorem ro_dict_fin8_fin16_oneQuery_bound :
    Game.SuccWithin
      (roDictInversionGame (P := fun _ => Fin 8) (X := fun _ => Fin 8) (Y := fun _ => Fin 16)
        (fun _ => PMF.uniformOfFintype (Fin 8)) (fun _ x => x))
      WithinDictQueries
      (fun _ q => ((q + 1 : ℕ) : ℝ≥0) * (8⁻¹ : ℝ≥0) + ((q + 1 : ℕ) : ℝ≥0) / 16) := by
  refine roDictInversionGame_succWithin (P := fun _ => Fin 8) (X := fun _ => Fin 8)
    (Y := fun _ => Fin 16) (fun _ => PMF.uniformOfFintype (Fin 8)) (fun _ x => x)
    (fun _ => 8⁻¹) fun _ x => ?_
  have hmass : (PMF.uniformOfFintype (Fin 8)).toOuterMeasure {pw | pw = x} = (8 : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_single x (fun y hy => by simp [hy])]
    simp [PMF.uniformOfFintype_apply]
  rw [hmass]
  norm_num

/-! ### 3. Correlated-source OT concrete instantiations -/

/-- Explicit `k = 1` tightness instantiation: `deal211ROTProto` achieves zero concrete
`Game.IndistinguishableWithin` error over `deal211` against any proper coalition `I n`. -/
theorem deal211_oneROT_zero_error {Resource : Type*}
    (I : ℕ → Finset (Fin 2)) (hI : ∀ n, I n ≠ Finset.univ)
    (Within : ℕ → Resource → (∀ n, (((i : I n) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val) ×
      ((i : Fin 2) → Fin 1 → Bool × Bool)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => deal211ROTProto) (fun _ _ => dealSource deal211)
        I (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality 1) (fun _ => deal211ROTSim)
        I (fun _ _ => ()))
      Within (fun _ _ => 0) :=
  deal211ROTProto_indistinguishableWithin I hI Within

/-- Mutual-information threshold impossibility: no 0-coin `2`-ROT protocol and simulator over
`deal211` can satisfy zero concrete `Game.IndistinguishableWithin` error for all proper
coalitions. -/
theorem deal211_twoROT_zero_error_impossible
    (proto : Protocol 2 noOracleSpec [] (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      (fun _ => Unit) (fun _ => Fin 2 → Bool × Bool))
    (S : (I : Finset (Fin 2)) →
      SetupSimulator [] (fun _ => Unit) (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        (fun _ => Unit) (fun _ => Fin 2 → Bool × Bool) I) :
    ¬ ∀ I, I ≠ Finset.univ → Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => proto) (fun _ _ => dealSource deal211) (fun _ => I)
        (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality 2) (fun _ => S) (fun _ => I)
        (fun _ _ => ()))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  not_corrROT_zeroIndistinguishable_of_deal211_two_le le_rfl proto S
    (fun _ _ _ _ => True) (fun _ _ _ => ⟨(), trivial⟩)

/-- Concrete `1 / 2`-advantage attack check on `deal211LeakTwoROTProto`: no simulator `S` achieves
concrete advantage `< 1 / 4` when `Within` accepts `leakTwoROTDistinguisher`. -/
theorem deal211_leakTwoROT_breaks_quarter
    (S : ℕ → (I : Finset (Fin 2)) → SetupSimulator deal211LeakTwoROTSc (fun _ => Unit)
      (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211LeakTwoROTCoins
      (fun _ => Fin 2 → Bool × Bool) I) :
    ¬ Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => deal211LeakTwoROTProto) (fun _ _ => dealSource deal211)
        (fun _ => {1}) (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality 2) S
        (fun _ => {1}) (fun _ _ => ()))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 4) :=
  not_deal211LeakTwoROT_indistinguishableWithin_lt S (fun _ _ _ => True) (fun _ _ => 1 / 4) ()
    trivial (by norm_num)

end CslibFrontierTests.Crypto.ConcretePerfectSecrecyDictOt
