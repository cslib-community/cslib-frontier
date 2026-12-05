/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.RabinFactoring.Concrete
public import CslibFrontier.Crypto.Computational.RSATrapdoor.Concrete
public import CslibFrontier.Crypto.Computational.RSALeastSignificantBit.Concrete
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.Concrete
import CslibFrontier.Crypto.Computational.RSASignatureAttacks
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.NormNum

/-!
# Concrete security instantiations, checked finite clients, and separations

Tests across:
* `CslibFrontier/Crypto/Computational/Factoring/Concrete.lean`
* `CslibFrontier/Crypto/Computational/RabinFactoring/Concrete.lean`
* `CslibFrontier/Crypto/Computational/RSATrapdoor/Concrete.lean`
* `CslibFrontier/Crypto/Computational/RSALeastSignificantBit/Concrete.lean`
* `CslibFrontier/Crypto/Computational/SecondPreimageResistant/Concrete.lean`

Checks include:
1. Finite clients deriving real machine step bounds (`WithinFactoringTimeUpTo`, `WithinRSATimeUpTo`,
   `WithinTCRTimeUpTo`, `WithinOWFTimeUpTo`) on the actual game input distributions and length
   bounds (`blum21`, `rsa15`, `constTCRFinder`, `plantEasyBranchInverter 4`).
2. Direct `RSASignatureAttacks` concrete attack checks on `rsa15`.
3. Conditional reduction steps for 2048-bit Rabin/RSA/RSA-Hash/RSA-Half and 256-bit hash
   hierarchies (`CRHF → SPR → OWF`, `CRHF → OWF`, `CRHF → TCR ↔ ETCR`, `uowhfTreeHash`),
   together with same-adversary statistical bounds (`succWithin_rsaInversion_of_unit_size`,
   `succWithin_secondPreimageOn_plantEasyBranch_of_secondPreimageOn`).
4. Uniform strict-PPT asymptotic endpoints and fixed-key / easy-branch refutations.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteRsaRabinHash

open Cslib Cslib.Crypto Cslib.Crypto.FactoringConcrete Cslib.Crypto.RabinFactoring
open Cslib.Crypto.RSAConcrete Cslib.Crypto.RSABitConcrete Cslib.Crypto.HashHierarchy
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Checked finite clients deriving real resource bounds on actual game inputs -/

/-- Minimal Blum modulus `21 = 3 * 7` witnessing non-vacuity of factoring bounds. -/
def blum21 : BlumDesc where
  p := 3
  q := 7
  hp := by decide
  hq := by decide
  hpq := by decide
  hp3 := by decide
  hq3 := by decide

/-- Small RSA key `N = 15 = 3 * 5, φ(15) = 8, e = 3, d = 3` witnessing concrete attacks and
non-vacuity. -/
def rsa15 : RSADesc where
  p := 3
  q := 5
  e := 3
  d := 3
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Finite Blum factoring client: proves the actual `factoringGame` inputs `(n, N)` stay within
`factoringInputLenBound (fun _ => 5) n` on `PMF.pure blum21`, derives a real polynomial halting
step bound for `constFactorizer 3 7`, and checks exact success probability `1`. -/
example :
    ∃ T : ℕ → ℕ, Monotone T ∧ PolynomiallyBounded T ∧
      ∀ n,
        (∀ desc ∈ (PMF.pure blum21).support,
          (encFactoringInput (n, desc.modulus)).length ≤ factoringInputLenBound (fun _ => 5) n) ∧
        WithinFactoringTimeUpTo (factoringInputLenBound (fun _ => 5)) n
          (T (factoringInputLenBound (fun _ => 5) n)) (constFactorizer 3 7) ∧
        Game.succProbability
          (factoringGame (fun _ => PMF.pure blum21) (constFactorizer 3 7) n) = 1 := by
  obtain ⟨T, hmono, hpoly, hwithin⟩ := Game.withinTimeOnUpTo_of_isPPTOn
    (factoringInputLenBound (fun _ => 5)) (isPPTOn_constFactorizer 3 7)
  refine ⟨T, hmono, hpoly, fun n => ⟨fun desc hdesc => ?_, hwithin n, ?_⟩⟩
  · rw [PMF.mem_support_pure_iff] at hdesc
    subst hdesc
    exact length_encFactoringInput_le (fun _ => 5) (by decide)
  · simpa [blum21] using succProbability_factoringGame_constFactorizer blum21 n

/-- Finite RSA inversion & trapdoor client: proves every actual challenge `(n, pk, y)` of
`rsaInversionGame` / `rsaTrapdoor.owGame` on `PMF.pure rsa15` fits within
`rsaInputLenBound (fun _ => 4) (fun _ => 2) n`, derives a real step schedule for
`trapdoorRSAInverter rsa15`, and verifies exact success probability `1`. -/
example :
    ∃ T : ℕ → ℕ, Monotone T ∧ PolynomiallyBounded T ∧
      ∀ n,
        (∀ desc ∈ (PMF.pure rsa15).support, ∀ x : Fin desc.modulus,
          (encRSAInput ⟨n, desc.publicKey, desc.publicKey.eval x⟩).length ≤
            rsaInputLenBound (fun _ => 4) (fun _ => 2) n) ∧
        WithinRSATimeUpTo (rsaInputLenBound (fun _ => 4) (fun _ => 2)) n
          (T (rsaInputLenBound (fun _ => 4) (fun _ => 2) n)) (trapdoorRSAInverter rsa15) ∧
        Game.succProbability
          (rsaInversionGame (fun _ => PMF.pure rsa15) (trapdoorRSAInverter rsa15) n) = 1 ∧
        ¬ Game.SuccWithin (fun A m => (rsaTrapdoor (PMF.pure rsa15)).owGame (A m))
          (WithinRSATimeUpTo (rsaInputLenBound (fun _ => 4) (fun _ => 2)))
          (fun _ _ => (1 : ℝ≥0) / 2) := by
  obtain ⟨T, hmono, hpoly, hwithin⟩ := Game.withinTimeOnUpTo_of_isPPTOn
    (rsaInputLenBound (fun _ => 4) (fun _ => 2))
    (isPPT_trapdoorRSAInverter rsa15)
  have hN : rsa15.modulus.size ≤ 4 := by decide
  have he : rsa15.e.size ≤ 2 := by decide
  refine ⟨T, hmono, hpoly, fun n => ⟨fun desc hdesc x => ?_, hwithin n, ?_, ?_⟩⟩
  · rw [PMF.mem_support_pure_iff] at hdesc
    subst hdesc
    exact length_encRSAInput_le (fun _ => 4) (fun _ => 2) _ rfl hN he
  · exact succProbability_rsaInversionGame_trapdoorRSAInverter rsa15 n
  · intro hsec
    have hiff := succWithin_rsaTrapdoor_iff_rsaInversion (fun _ => PMF.pure rsa15)
      (WithinRSATimeUpTo (rsaInputLenBound (fun _ => 4) (fun _ => 2)))
      (fun _ _ => (1 : ℝ≥0) / 2)
    have hle := (hiff.mp hsec) n (T (rsaInputLenBound (fun _ => 4) (fun _ => 2) n))
      (trapdoorRSAInverter rsa15) (hwithin n)
    rw [succProbability_rsaInversionGame_trapdoorRSAInverter] at hle
    exact not_lt_of_ge hle (by norm_num)

/-- Constant two-stage TCR adversary choosing `(1^n_false, [])` and outputting `key`. -/
def constTCRFinder : TargetCollisionFinder where
  choose n := pure (List.replicate n false, [])
  find _ _ key := pure key

theorem isPPT_constTCRFinder : constTCRFinder.IsPPT := by
  have h1 : ComputableInPolyTime (fun n : ℕ => (List.replicate n false, ([] : List Bool)))
      encUnary encHashPair := by
    polytime
  have h2 : ComputableInPolyTime (fun input : ℕ × List Bool × List Bool => input.2.2)
      encTCRFindInput encBits := by
    polytime
  exact ⟨h1.isPPTOn, h2.isPPTOn⟩

/-- Finite two-stage TCR client: derives a stage-1 schedule `T₁`, proves via
`tcrFindInputLenBound_mem_support_le` that every actual stage-2 input `(n, choice.2, key)` sampled
in `targetCollisionGame` fits under `tcrFindInputLenBound (fun _ => T₁ n) keyLen n`, and derives a
real stage-2 schedule `T₂` giving `WithinTCRTimeUpTo` with explicit `TwoStageHashBudget`. -/
example (keyLen : ℕ → ℕ) :
    ∃ (T₁ T₂ : ℕ → ℕ), Monotone T₁ ∧ PolynomiallyBounded T₁ ∧
      Monotone T₂ ∧ PolynomiallyBounded T₂ ∧
      ∀ n,
        (∀ choice ∈ (ProbComp.eval (constTCRFinder.choose n)).support,
          ∀ key ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
          (encTCRFindInput (n, choice.2, key)).length ≤
            tcrFindInputLenBound (fun _ => T₁ n) keyLen n) ∧
        WithinTCRTimeUpTo (fun m => tcrFindInputLenBound (fun _ => T₁ m) keyLen m) n
          { chooseSteps := T₁ n
            findSteps := T₂ (tcrFindInputLenBound (fun _ => T₁ n) keyLen n) }
          constTCRFinder := by
  obtain ⟨T₁, hm₁, hp₁, hw₁⟩ :=
    Game.withinTimeOnUpTo_of_isPPTOn id isPPT_constTCRFinder.choose
  obtain ⟨T₂, hm₂, hp₂, hw₂⟩ := Game.withinTimeOnUpTo_of_isPPTOn
    (fun m => tcrFindInputLenBound (fun _ => T₁ m) keyLen m) isPPT_constTCRFinder.find
  refine ⟨T₁, T₂, hm₁, hp₁, hm₂, hp₂, fun n => ⟨fun choice hc key hk => ?_, ?_⟩⟩
  · exact tcrFindInputLenBound_mem_support_le constTCRFinder.choose keyLen (hw₁ n) hc hk
  · exact ⟨hw₁ n, hw₂ n⟩

/-- Finite `plantEasyBranch 4 H` client: derives a real `WithinOWFTimeUpTo (fun m => m + 1)`
halting budget for `plantEasyBranchInverter 4`, verifies every length-preserving `H` produces
digests of length `≤ n + 1` on `n`-bit inputs (at `n = 256`), and checks inversion success
probability `≥ 1 / 16`. -/
example (H : List Bool → List Bool)
    (hlen : ∀ w : List Bool, w.length = 256 → (H w).length = 256) :
    (∀ w : List Bool, w.length = 256 → (plantEasyBranch 4 H w).length ≤ 256 + 1) ∧
      (∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
        WithinOWFTimeUpTo (fun m => m + 1) 256 (B 256) (plantEasyBranchInverter 4)) ∧
      ((1 : ℝ≥0) / 16) ≤
        Game.succProbability
          (ProbComp.eval
            (inversionGameOn (plantEasyBranch 4 H) (fun _ _ => true)
              (plantEasyBranchInverter 4) 256)) := by
  obtain ⟨B, hBpoly, hBwithin⟩ := Game.withinTimeUpTo_of_isPPT (fun m => m + 1)
    (isPPT_plantEasyBranchInverter 4)
  refine ⟨fun w hw => ?_, ⟨B, hBpoly (PolynomiallyBounded.id.add (.const 1)), hBwithin 256⟩, ?_⟩
  · rw [length_plantEasyBranch]
    split_ifs
    · omega
    · have hlenw : (H w).length = 256 := hlen w hw
      omega
  · have h := le_succProbability_inversionOn_plantEasyBranch 4 H (valid := fun _ _ => true)
      (n := 256) (by decide) (fun _ _ => rfl)
    exact le_trans (by norm_num) h

/-! ### 2. Direct `RSASignatureAttacks` checks on `rsa15` -/

/-- Concrete unhashed RSA 0-query existential forgery achieves `1`. -/
example :
    Game.succProbability (ProbComp.eval ((unhashedRSASignature rsa15).eufCmaExperiment
      fun _ => unhashedRSAExistentialForger rsa15.publicKey (pure ⟨2, by decide⟩))) = 1 ∧
    (unhashedRSAExistentialForger rsa15.publicKey (pure ⟨2, by decide⟩)).IsQueryBounded 0 :=
  ⟨by rw [eval_eufCmaExperiment_unhashedRSAExistentialForger]; simp [Game.succProbability],
   isQueryBounded_unhashedRSAExistentialForger _ _⟩

/-- Concrete unhashed RSA 1-query universal blinding forgery (`r = N - 1`) achieves `1`. -/
example :
    Game.succProbability (ProbComp.eval ((unhashedRSASignature rsa15).eufCmaExperiment
      fun _ => unhashedRSAUniversalForger rsa15.publicKey ⟨2, by decide⟩
        (pure (rsa15.modulus - 1)))) = 1 ∧
    (unhashedRSAUniversalForger rsa15.publicKey ⟨2, by decide⟩
      (pure (rsa15.modulus - 1))).IsQueryBounded 1 :=
  ⟨by rw [eval_eufCmaExperiment_unhashedRSAUniversalForger_sub_one]; simp [Game.succProbability],
   isQueryBounded_unhashedRSAUniversalForger _ _ _⟩

/-- Concrete unhashed RSA 1-query uniform-unit blinding forgery on `m = 2` modulo `15` achieves
exact probability `1 - 1 / φ(15) = 7 / 8`. -/
example :
    Game.succProbability (ProbComp.eval ((unhashedRSASignature rsa15).eufCmaExperiment
      fun _ => unhashedRSAUniversalForger rsa15.publicKey ⟨2, by decide⟩
        ((fun u => (rsa15.unitResidue u : ℕ)) <$> ProbComp.uniform (ZMod rsa15.modulus)ˣ))) =
      (7 : ℝ≥0) / 8 := by
  set g : Game := ProbComp.eval ((unhashedRSASignature rsa15).eufCmaExperiment fun _ =>
    unhashedRSAUniversalForger rsa15.publicKey ⟨2, by decide⟩
      ((fun u => (rsa15.unitResidue u : ℕ)) <$> ProbComp.uniform (ZMod rsa15.modulus)ˣ))
  have hfalse : g false = ((8 : ℝ≥0)⁻¹ : ℝ≥0∞) := by
    rw [eval_eufCmaExperiment_unhashedRSAUniversalForger_uniform rsa15 (by decide)]
    have hφ : Nat.totient rsa15.modulus = 8 := by decide
    simp [hφ]
  have hfail : g.failProbability = (8 : ℝ≥0)⁻¹ := by
    rw [Game.failProbability, hfalse, ← ENNReal.coe_inv (by norm_num), ENNReal.toNNReal_coe]
  have hsum := Game.succProbability_add_failProbability g
  rw [hfail] at hsum
  refine (eq_tsub_of_add_eq hsum).trans ?_
  apply NNReal.eq
  have hle : ((8 : ℝ≥0)⁻¹ : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  rw [NNReal.coe_sub hle]
  norm_num

/-- Concrete 2-query multiplicative forgery on `rsaSignature rsa15 id` achieves `1`. -/
example :
    Game.succProbability (ProbComp.eval ((rsaSignature rsa15 id).eufCmaExperiment
      fun pk => rsaMultiplicativeForger pk 2 3 6)) = 1 ∧
    (rsaMultiplicativeForger rsa15.publicKey 2 3 6).IsQueryBounded 2 :=
  ⟨by
    rw [eval_eufCmaExperiment_rsaMultiplicativeForger rsa15 id (m₁ := 2) (m₂ := 3) (m₃ := 6)
      (by decide) (by decide) (by decide)]
    simp [Game.succProbability],
   isQueryBounded_rsaMultiplicativeForger _ _ _ _⟩

/-! ### 3. Conditional reduction steps, numerical lengths, and statistical bounds -/

example : factoringInputLenBound (fun _ => 2048) 128 = 2305 := by decide
example : rabinInputLenBound (fun _ => 2048) 128 = 6402 := by decide
example : rsaInputLenBound (fun _ => 2048) (fun _ => 17) 128 = 10534 := by decide
example : tcrFindInputLenBound (fun n => 2 * n) (fun n => n) 256 = 1794 := by decide

/-- Conditional 2048-bit Rabin step: given `WithinFac` on `rabinToFactor A`, Rabin inversion has
success probability at most `3 * 1 / 2 ^ 128 = 3 / 2 ^ 128`. -/
example (gen : BlumGen) (t t_fac : ℕ)
    (hfac : Game.SuccWithin (factoringGame gen)
      (WithinFactoringTimeUpTo (factoringInputLenBound (fun _ => 2048)))
      (fun _ _ => (1 : ℝ≥0) / 2 ^ 128))
    (A : ℕ → ℕ × ℕ → ProbComp ℕ)
    (hred : WithinFactoringTimeUpTo (factoringInputLenBound (fun _ => 2048)) 128 t_fac
      (rabinToFactor A)) :
    Game.succProbability (rabinInversionGame gen A 128) ≤ (3 : ℝ≥0) / 2 ^ 128 := by
  have h := succWithin_rabinInversion_of_reduction_le gen
    (WithinFactoringTimeUpTo (factoringInputLenBound (fun _ => 2048))) hfac
    (fun _ r => r.2)
    (fun n (r : ℕ × ℕ) adv =>
      n = 128 ∧ r = (t, t_fac) ∧
        WithinFactoringTimeUpTo (factoringInputLenBound (fun _ => 2048)) n r.2
          (rabinToFactor adv))
    (fun _ _ _ ⟨_, _, hw⟩ => hw)
    128 (t, t_fac) A ⟨rfl, rfl, hred⟩
  simpa only [mul_one_div] using h

/-- Concrete 2048-bit Unit-RSA → RSA statistical distance (`ℓ = 1024` gives `4 / 2^1024 =
1 / 2^1022`). -/
example (gen : RSAGen) (t : ℕ)
    (hunit : Game.SuccWithin (rsaUnitInversionGame gen)
      (WithinRSATimeUpTo (rsaInputLenBound (fun _ => 2048) (fun _ => 17)))
      (fun _ _ => (1 : ℝ≥0) / 2 ^ 128))
    (hsize : ∀ n, ∀ desc ∈ (gen n).support, 1024 ≤ desc.p.size ∧ 1024 ≤ desc.q.size)
    (A : RSAInverter)
    (hw : WithinRSATimeUpTo (rsaInputLenBound (fun _ => 2048) (fun _ => 17)) 128 t A) :
    Game.succProbability (rsaInversionGame gen A 128) ≤
      (1 : ℝ≥0) / 2 ^ 128 + 1 / 2 ^ 1022 := by
  have h := succWithin_rsaInversion_of_unit_size gen (fun _ => 1024) hunit hsize 128 t A hw
  refine h.trans_eq ?_
  have hpow : (4 : ℝ≥0) / (2 : ℝ≥0) ^ 1024 = 1 / (2 : ℝ≥0) ^ 1022 := by
    rw [show (1024 : ℕ) = 2 + 1022 by decide, pow_add, show (4 : ℝ≥0) = (2 : ℝ≥0) ^ 2 by norm_num,
      div_mul_eq_div_div, div_self (by norm_num)]
  simp only [hpow]

/-- Conditional 2048-bit RSA → RSA-Half step: given `WithinRSA` on `halfInverter H`, average-case
accuracy is bounded by `1 - (1 - 1 / 2 ^ 128) / 2048`. -/
example (gen : RSAGen) (t t_rsa : ℕ)
    (hrsa : Game.SuccWithin (rsaInversionGame gen)
      (WithinRSATimeUpTo (rsaInputLenBound (fun _ => 2048) (fun _ => 17)))
      (fun _ _ => (1 : ℝ≥0) / 2 ^ 128))
    (hodd : ∀ n, ∀ desc ∈ (gen n).support, Odd desc.modulus ∧ desc.modulus.size ≤ 2048)
    (H : RSAPredictor)
    (hred : WithinRSATimeUpTo (rsaInputLenBound (fun _ => 2048) (fun _ => 17)) 128 t_rsa
      (halfInverter H)) :
    Game.succProbability (rsaHalfGame gen H 128) ≤
      1 - (1 - (1 : ℝ≥0) / 2 ^ 128) / 2048 :=
  succWithin_rsaHalfGame_of_rsa_of_reduction_le gen (fun _ => 2048)
    (WithinRSATimeUpTo (rsaInputLenBound (fun _ => 2048) (fun _ => 17))) hrsa hodd
    (fun _ r => r.2)
    (fun n (r : ℕ × ℕ) pred =>
      n = 128 ∧ r = (t, t_rsa) ∧
        WithinRSATimeUpTo (rsaInputLenBound (fun _ => 2048) (fun _ => 17)) n r.2
          (halfInverter pred))
    (fun _ _ _ ⟨_, _, hw⟩ => hw)
    128 (t, t_rsa) H ⟨rfl, rfl, hred⟩

/-- Conditional 512→256-bit `SPR → OWF` step: `2 ^ 256 / 2 ^ 512 = 1 / 2 ^ 256`. -/
example (f : List Bool → List Bool) (valid : ℕ → List Bool → Bool) (t_spr : ℕ)
    (hlen : ∀ n (w : List Bool), w.length = n → (f w).length = n / 2)
    (hspr : Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn f valid A n))
      (WithinSPRTimeUpTo id) (fun _ _ => (1 : ℝ≥0) / 2 ^ 128))
    (A : Inverter)
    (hred : WithinSPRTimeUpTo id 512 t_spr (inverterToSecondPreimage f A)) :
    Game.succProbability (ProbComp.eval (inversionGameOn f valid A 512)) ≤
      (1 : ℝ≥0) / 2 ^ 128 + 1 / 2 ^ 256 := by
  have h := succWithin_inversionOn_of_secondPreimageOn_of_reduction_le
    (outLen := fun n => n / 2) hlen
    (WithinSPRTimeUpTo id) hspr (fun _ r => r)
    (fun n r adv => WithinSPRTimeUpTo id n r (inverterToSecondPreimage f adv))
    (fun _ _ _ hw => hw) 512 t_spr A hred
  refine h.trans_eq ?_
  have hpow : (2 : ℝ≥0) ^ (512 / 2) / (2 : ℝ≥0) ^ 512 = 1 / (2 : ℝ≥0) ^ 256 := by
    rw [show (512 / 2 : ℕ) = 256 by decide, show (512 : ℕ) = 256 + 256 by decide, pow_add,
      div_mul_eq_div_div, div_self (by positivity)]
  simp only [hpow]

/-- Conditioned TCR-to-CR identity and conditional `CRHF → TCR` step at `n = 256`. -/
example (H : List Bool → List Bool → List Bool) (valid : ℕ → List Bool → Bool) (t_cr : ℕ)
    (hcr : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H valid A n))
      (WithinCollisionTimeUpTo id) (fun _ _ => (1 : ℝ≥0) / 2 ^ 128))
    (A : TargetCollisionFinder)
    (hred : WithinCollisionTimeUpTo id 256 t_cr (tcrToCollisionFinder A)) :
    Game.succProbability
        (ProbComp.eval (targetCollisionGame id (fun _ k msg => H k msg) valid A 256)) ≤
      (1 : ℝ≥0) / 2 ^ 128 :=
  succWithin_targetCollision_of_collision_of_reduction_le H valid
    (WithinCollisionTimeUpTo id) hcr (fun _ r => r)
    (fun n r adv => WithinCollisionTimeUpTo id n r (tcrToCollisionFinder adv))
    (fun _ _ _ hw => hw) 256 t_cr A hred

/-- Concrete separation (`OWF ⇏ SPR`): `flipHeadBit` breaks `ignoreHeadBit f` with probability
`1`, and `plantEasyBranch 4 H` preserves `SecondPreimageResistantOn`. -/
example (f : List Bool → List Bool) :
    Game.succProbability
      (ProbComp.eval
        (secondPreimageGameOn (ignoreHeadBit f) (fun _ _ => true)
          (fun _ w => pure (flipHeadBit w)) 256)) = 1 :=
  succProbability_secondPreimageOn_ignoreHeadBit_flipHeadBit f (fun _ _ => rfl)

example {Res : Type*} (H : List Bool → List Bool) (valid : ℕ → List Bool → Bool)
    {Within : ℕ → Res → SecondPreimageFinder → Prop} {ε : ℕ → Res → ℝ≥0}
    (hspr : Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn H valid A n)) Within ε) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn (plantEasyBranch 4 H) valid A n))
      Within ε :=
  succWithin_secondPreimageOn_plantEasyBranch_of_secondPreimageOn 4 H valid hspr

/-! ### 4. Valid uniform strict-PPT asymptotic endpoints and fixed-key refutations -/

example : ¬ FactoringHard (fun _ => PMF.pure blum21) :=
  not_factoringHard_pure blum21

example : ¬ RSAOneWay (fun _ => PMF.pure rsa15) :=
  not_rsaOneWay_pure rsa15

example (gen : BlumGen) (h : FactoringHard gen) : RabinOneWay gen :=
  rabinOneWay_of_factoringHard h

example (gen : RSAGen) (h : RSAOneWay gen)
    (hodd : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, Odd desc.modulus)
    {P : RSAPredictor} (hP : P.IsPPT) :
    ¬ ∃ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, ∀ z : Fin desc.modulus,
      ProbComp.eval (P n desc.publicKey (desc.publicKey.eval z)) =
        PMF.pure ((z : ℕ).testBit 0) :=
  h.not_frequently_alwaysCorrect_lsbPredictor hodd hP

example (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      encHashPair encBits)
    (hlen : ∀ key message, (H key message).length = key.length)
    (hCR : CollisionResistant H) :
    SecondPreimageResistant (CollisionResistantToOneWay.keyDigest H) ∧
      OneWay (CollisionResistantToOneWay.keyDigest H) ∧
      TargetCollisionResistant id (fun _ k msg => H k msg) :=
  let hFam : HashFamily H := ⟨hH, hlen, hCR⟩
  ⟨hFam.secondPreimageResistant_keyDigest, hFam.oneWay_keyDigest,
    hCR.targetCollisionResistantOn⟩

end CslibFrontierTests.Crypto.ConcreteRsaRabinHash
