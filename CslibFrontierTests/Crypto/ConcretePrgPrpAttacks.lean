/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Primitives.PRG.LFSR.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.LinearCongruential.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.ModThreeBias.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.NextBit.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.ReadOnceBias.Concrete
public import CslibFrontier.Crypto.Primitives.PRP.Concrete
import Mathlib.Tactic.NormNum

/-!
# Checked concrete security tests for PRG attacks, space-bounded bias, and PRP/PRF switching

Exercises all 6 new `Concrete.lean` modules (`PRG/NextBit`, `PRG/ReadOnceBias`,
`PRG/ModThreeBias`, `PRG/LinearCongruential`, `PRG/LFSR`, and `PRP`), with zero `False` or
refutable premises:

1. **Yao Next-Bit (`PRG/NextBit/Concrete.lean`):** positive instantiation of
   `indistinguishableWithin_prg_of_nextBitUnpredictable` and
   `indistinguishableWithin_nextBitPredGame_of_prg` on the identity bit-string generator `id`
   (zero prediction advantage and zero distinguishing advantage), plus `Generator.unpredictable`
   equivalence.
2. **Space-bounded PRGs and Mod-3 (`PRG/ReadOnceBias/Concrete.lean`,
   `ModThreeBias/Concrete.lean`):** checked Goldreich Exercise 8.38 / 8.25(2) consequences
   (`k = 3, s = 2, ε = 1 / 4 ⊢ ℓ < 8`), the `ε = 1 / 2` `σ ↦ σσ` separation, and Exercise 8.39
   `n = 10` width-`4` read-once refutations against `modThreeGenerator 10` (both fixed-length and
   `n`-indexed family pairing `4 * (√3 / 2) ^ 10` small-bias).
3. **Linear Congruential Generator (`PRG/LinearCongruential/Concrete.lean`):**
   `P16 := ⟨16, 5, 3, 4⟩` distinguishing refutation (`ε < 3 / 4`), sharp `w = q`
   (`P16Deg := ⟨16, 5, 3, 16⟩`) zero-advantage boundary, and Java 8 `Math.random` seed-recovery
   probability `1` (`seedSearch_java8`).
4. **LFSR (`PRG/LFSR/Concrete.lean`):** Attack Game 3.1/3.2 prediction advantage for
   `taps3 = [true, false, true]` (`n = 3, ℓ = 5`), plus uniform word-level `Game.WithinTime encBool`
   polynomial-time concrete refutation (`not_indistinguishableWithin_wordGenerator`) for
   `tapsConst = fun _ => [true, false, true]` and `lenPlus1 = fun n => n + 1`.
5. **Finite PRP/PRF switching and birthday attack (`PRP/Concrete.lean`):** checked `Fin 16`
   block-cipher switching, `StrongAdversary.ofForward` transfer, `Q = 4` (`ε < 3 / 16`) and
   bijective `Q = 16` (`ε < 1 / 4`) birthday refutations, and degenerate `|D| = 1` (`Fin 1`)
   boundary.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePrgPrpAttacks

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.PRG Cslib.Probability
open Cslib.Probability.PMF Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Yao Next-Bit concrete transfers -/

/-- Identity generator on `BitString (n + 2)` (output equals uniform seed). -/
def idBitGen (n : ℕ) : Generator (BitString (n + 2)) (Fin (n + 2) → Bool) :=
  ⟨id⟩

theorem idBitGen_outputDist (n : ℕ) :
    (idBitGen n).outputDist = uniformOfFintype (Fin (n + 2) → Bool) := by
  simp [idBitGen, Generator.outputDist, PMF.map_id]

theorem idBitGen_advantage_zero (n : ℕ) (A : PRG.Adversary (Fin (n + 2) → Bool)) :
    (idBitGen n).advantage A = 0 := by
  rw [Generator.advantage, Generator.realExperiment, idBitGen_outputDist, Generator.idealExperiment,
    sub_self, abs_zero]

example (n : ℕ) :
    (idBitGen n).Unpredictable (fun _ _ => True) 0 := by
  rw [Generator.unpredictable_iff_indistinguishableWithin]
  intro i _ _ pred _
  have h0 : (idBitGen n).advantage (predictionTest i pred) = 0 := idBitGen_advantage_zero n _
  rw [Generator.advantage_predictionTest, ← Generator.guessingAdvantage_predictionExperiment_eq]
    at h0
  exact_mod_cast h0.le

example :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, PRG.Adversary (Fin (k + 2) → Bool)) n => (idBitGen n).realExperiment (A n))
      (fun (A : ∀ k, PRG.Adversary (Fin (k + 2) → Bool)) n => Generator.idealExperiment (A n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => ((n + 2 : ℕ) : ℝ≥0) * 0) := by
  refine indistinguishableWithin_prg_of_nextBitUnpredictable idBitGen
    (TestWithin := fun _ (_ : Unit) _ => True)
    (fun _ (_ : Unit) _ _ => True) (ε := fun _ _ => 0)
    (fun n i _ _ pred _ => ?_) (fun _ _ => ())
    (fun _ _ _ _ _ => trivial)
  have h0 : (idBitGen n).advantage (predictionTest i pred) = 0 := idBitGen_advantage_zero n _
  rw [Generator.advantage_predictionTest, ← Generator.guessingAdvantage_predictionExperiment_eq]
    at h0
  exact_mod_cast h0.le

example :
    Game.IndistinguishableWithin
      (nextBitPredGame idBitGen)
      (fun _ _ => uniformOfFintype Bool)
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) := by
  refine indistinguishableWithin_nextBitPredGame_of_prg idBitGen
    (TestWithin := fun _ (_ : Unit) (_ : ∀ n, PRG.Adversary (Fin (n + 2) → Bool)) => True)
    (PredWithin := fun _ (_ : Unit) _ => True) (ε := fun _ _ => 0)
    (fun n _ A _ => ?_) (fun _ _ => ()) (fun _ _ _ _ => trivial)
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game, idBitGen_advantage_zero]
  exact le_rfl

/-! ### 2. Space-bounded PRG and Mod-3 bias separations -/

example {ℓ : ℕ} {G : Generator (Fin 3 → Bool) (Fin ℓ → Bool)}
    (hG : Game.IndistinguishableWithin (fun A (_ : ℕ) => G.realExperiment A)
      (fun A (_ : ℕ) => Generator.idealExperiment A)
      (fun _ (_ : Unit) A => IsReadOnceTest (2 ^ 2) A) (fun _ _ => 1 / 4)) :
    IsSmallBias (1 / 2) G.outputDist ∧ ℓ < 8 := by
  have hbias := isSmallBias_of_indistinguishableWithin_readOnce (s := 2) (by decide) hG 0
  have hlt := lt_two_pow_of_indistinguishableWithin_readOnce (s := 2) (by decide) 0
    (by norm_num) hG
  norm_num at hbias hlt
  exact ⟨hbias, hlt⟩

example :
    ∃ G : Generator (Fin 1 → Bool) (Fin (2 ^ 1) → Bool),
      Game.IndistinguishableWithin (fun A (_ : ℕ) => G.realExperiment A)
        (fun A (_ : ℕ) => Generator.idealExperiment A)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 2) ∧
        ¬ IsSmallBias (1 / 2) G.outputDist := by
  obtain ⟨G, hsec, hnb⟩ := exists_secure_not_isSmallBias
  refine ⟨G, ?_, hnb⟩
  intro _ _ A _
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game]
  exact hsec A trivial

example :
    IsSmallBias (4 * (√3 / 2) ^ 10) (modThreeGenerator 10).outputDist ∧
      ¬ Game.IndistinguishableWithin
          (fun A (_ : ℕ) => (modThreeGenerator 10).realExperiment A)
          (fun A (_ : ℕ) => Generator.idealExperiment A)
          (fun _ (_ : Unit) A => IsReadOnceTest (2 ^ 2) A) (fun _ _ => 1 / 2) :=
  ⟨isSmallBias_modThreeGenerator 10,
    not_indistinguishableWithin_modThreeGenerator_of_lt 10 0 (by norm_num)⟩

example :
    IsSmallBias (4 * (√3 / 2) ^ 10) (modThreeGenerator 10).outputDist ∧
      ¬ Game.IndistinguishableWithin
          (fun (A : ∀ k, PRG.Adversary (BitString k)) k =>
            (modThreeGenerator k).realExperiment (A k))
          (fun (A : ∀ k, PRG.Adversary (BitString k)) k => Generator.idealExperiment (A k))
          (fun k (_ : Unit) (A : ∀ m, PRG.Adversary (BitString m)) => IsReadOnceTest (2 ^ 2) (A k))
          (fun _ _ => 666 / 1000) :=
  not_indistinguishableWithin_modThreeGenerator_family (n := 10) (by decide) le_rfl

/-! ### 3. Linear congruential generator attacks and sharp `w = q` boundary -/

/-- Toy LCG with `q = 16`, `a = 5` (coprime to `16`), `b = 3`, `w = 4` (`|R| = 4`). -/
def p16 : LinearCongruential := ⟨16, 5, 3, 4⟩

/-- Boundary LCG with `w = q = 16` (`|R| = 1`, uniform output). -/
def p16Deg : LinearCongruential := ⟨16, 5, 3, 16⟩

local instance : NeZero p16.q := ⟨by decide⟩
local instance : NeZero p16Deg.q := ⟨by decide⟩
local instance : NeZero LinearCongruential.java8.q := ⟨by decide⟩

example :
    ¬ Game.IndistinguishableWithin
        (fun A (_ : ℕ) => p16.generator.realExperiment A)
        (fun A (_ : ℕ) => Generator.idealExperiment A)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 2 / 3) :=
  p16.not_indistinguishableWithin_of_lt (by decide) (n := 0) (r := ()) trivial
    (ε := fun _ _ => 2 / 3) (by
    change ((2 / 3 : ℝ≥0) : ℝ) < 1 - 1 / (((16 - 1) / 4 + 1 : ℕ) : ℝ)
    norm_num)

example :
    p16Deg.generator.advantage (fun y => PMF.pure (p16Deg.test y.1 y.2)) = 0 := by
  rw [p16Deg.advantage_generator_test (by decide)]
  change 1 - 1 / (((16 - 1) / 16 + 1 : ℕ) : ℝ) = 0
  norm_num

example (n : ℕ) :
    Game.succProbability
      (LinearCongruential.seedRecoveryGame LinearCongruential.java8
        (fun (r₁, r₂, r₃) => LinearCongruential.java8.seedSearch r₁ r₂ r₃) n) = 1 := by
  have hconst :
      (fun s : Fin LinearCongruential.java8.q =>
          decide (LinearCongruential.java8.seedSearch (s.val / LinearCongruential.java8.w)
            (LinearCongruential.java8.next s.val / LinearCongruential.java8.w)
            (LinearCongruential.java8.next (LinearCongruential.java8.next s.val) /
              LinearCongruential.java8.w) = s.val)) =
        Function.const _ true := by
    funext s
    simp only [Function.const_apply, decide_eq_true_eq]
    exact LinearCongruential.seedSearch_java8 s.isLt
  rw [LinearCongruential.seedRecoveryGame, hconst, PMF.map_const]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

example :
    LinearCongruential.java8.seedSearch
        (42 / LinearCongruential.java8.w)
        (LinearCongruential.java8.next 42 / LinearCongruential.java8.w)
        (LinearCongruential.java8.next (LinearCongruential.java8.next 42) /
          LinearCongruential.java8.w) = 42 :=
  LinearCongruential.seedSearch_java8 (by decide)

/-! ### 4. LFSR finite-type and word-level `WithinTime` concrete refutations -/

/-- Simple 3-bit LFSR tap mask `[true, false, true]`. -/
def taps3 : List Bool := [true, false, true]

/-- Constant tap-mask family for word-level LFSR refutation tests. -/
def tapsConst (_ : ℕ) : List Bool := [true, false, true]

/-- Linearly stretching output length `n + 1 > n`. -/
def lenPlus1 (n : ℕ) : ℕ := n + 1

example :
    (LFSR.generator taps3 3 5).advantage
        (predictionTest 3 (LFSR.predictor taps3 3 3)) = 1 / 2 :=
  LFSR.advantage_predictionTest_predictor taps3 3 (by decide)

example :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (prgRealGame (LFSR.wordGenerator tapsConst lenPlus1) A m))
        (fun A m => ProbComp.eval (prgIdealGame lenPlus1 A m))
        (Game.WithinTime encBool) (fun _ _ => 1 / 4) := by
  have htaps : ComputableInPolyTime tapsConst encUnary encBits := by
    unfold tapsConst
    exact ComputableInPolyTime.const [true, false, true]
  have hlen : ComputableInPolyTime lenPlus1 encUnary encUnary := by
    unfold lenPlus1
    fun_prop
  exact LFSR.not_indistinguishableWithin_wordGenerator htaps hlen (n := 0) (by decide)
    (fun _ => by norm_num)

/-! ### 5. Finite-type PRP/PRF switching and birthday lower bounds -/

/-- Sample `Fin 16` block cipher keyed by `Bool` (identity vs swap `0` and `1`). -/
def fin16Cipher : Bool → Equiv.Perm (Fin 16)
  | false => Equiv.refl (Fin 16)
  | true => Equiv.swap 0 1

/-- Injectivity of the first `4` points of `Fin 16`. -/
def fin16Quad : Fin 4 → Fin 16 := Fin.castLE (by decide)

theorem injective_fin16Quad : Function.Injective fin16Quad :=
  Fin.castLE_injective (by decide)

example :
    Game.IndistinguishableWithin
      (fun (A : PRF.Adversary (Fin 16) (Fin 16)) (_ : ℕ) => ProbComp.eval (PRP.idealExperiment A))
      (fun (A : PRF.Adversary (Fin 16) (Fin 16)) (_ : ℕ) => ProbComp.eval (PRF.idealExperiment A))
      (fun _ q A => A.IsQueryBounded q)
      (fun _ q => (q.choose 2 : ℝ≥0) * (16 : ℝ≥0)⁻¹) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    PRP.indistinguishableWithin_idealExperiment_prfIdealExperiment (D := Fin 16)

example {Resource : Type} {Within : ℕ → Resource → PRF.Adversary (Fin 16) (Fin 16) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (Q : ℕ → Resource → ℕ)
    (hQ : ∀ n r A, Within n r A → A.IsQueryBounded (Q n r))
    (hprp : Game.IndistinguishableWithin
      (fun A (_ : ℕ) => ProbComp.eval (PRP.realExperiment fin16Cipher A))
      (fun A (_ : ℕ) => ProbComp.eval (PRP.idealExperiment A)) Within ε) :
    Game.IndistinguishableWithin
      (fun A (_ : ℕ) => ProbComp.eval (PRF.realExperiment (fun k => ⇑(fin16Cipher k)) A))
      (fun A (_ : ℕ) => ProbComp.eval (PRF.idealExperiment A)) Within
      (fun n r => ε n r + ((Q n r).choose 2 : ℝ≥0) * (16 : ℝ≥0)⁻¹) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    PRP.indistinguishableWithin_prfRealExperiment_of_prp fin16Cipher Q hQ hprp

example {Resource TargetResource : Type}
    {StrongWithin : ℕ → Resource → PRP.StrongAdversary (Fin 16) → Prop}
    {Within : ℕ → TargetResource → PRF.Adversary (Fin 16) (Fin 16) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hstrong : Game.IndistinguishableWithin
      (fun A (_ : ℕ) => ProbComp.eval (PRP.strongRealExperiment fin16Cipher A))
      (fun A (_ : ℕ) => ProbComp.eval (PRP.strongIdealExperiment A)) StrongWithin ε)
    (mapRes : ℕ → TargetResource → Resource)
    (hwithin : ∀ n r A, Within n r A →
      StrongWithin n (mapRes n r) (PRP.StrongAdversary.ofForward A)) :
    Game.IndistinguishableWithin
      (fun A (_ : ℕ) => ProbComp.eval (PRP.realExperiment fin16Cipher A))
      (fun A (_ : ℕ) => ProbComp.eval (PRP.idealExperiment A)) Within
      (fun n r => ε n (mapRes n r)) :=
  PRP.indistinguishableWithin_prp_of_strongPRP fin16Cipher hstrong mapRes hwithin

example :
    ¬ Game.IndistinguishableWithin
        (fun A (_ : ℕ) => ProbComp.eval (PRF.realExperiment (fun k => ⇑(fin16Cipher k)) A))
        (fun A (_ : ℕ) => ProbComp.eval (PRF.idealExperiment A))
        (fun _ q A => A.IsQueryBounded q) (fun _ _ => 1 / 8) := by
  refine PRP.not_indistinguishableWithin_prf_of_birthday fin16Cipher injective_fin16Quad 0 ?_
  rw [Fintype.card_fin]
  norm_num

example :
    ¬ Game.IndistinguishableWithin
        (fun A (_ : ℕ) => ProbComp.eval (PRF.realExperiment (fun k => ⇑(fin16Cipher k)) A))
        (fun A (_ : ℕ) => ProbComp.eval (PRF.idealExperiment A))
        (fun _ q A => A.IsQueryBounded q) (fun _ _ => 1 / 4) := by
  refine PRP.not_indistinguishableWithin_prf_of_birthday fin16Cipher
    (Function.bijective_id.injective) 0 ?_
  rw [Fintype.card_fin]
  norm_num

/-- Degenerate `|D| = 1` (`Fin 1`) boundary: every permutation of `Fin 1` is `id`, so `1`-query
birthday advantage is `0`. -/
example (E : Bool → Equiv.Perm (Fin 1)) :
    (PRF.advantage (fun k => ⇑(E k))
      (PRP.birthdayDistinguisher (id : Fin 1 → Fin 1)) : ℝ) = 0 := by
  rw [PRP.coe_advantage_birthdayDistinguisher E Function.injective_id, Fintype.card_fin]
  norm_num [Nat.descFactorial]

end CslibFrontierTests.Crypto.ConcretePrgPrpAttacks
