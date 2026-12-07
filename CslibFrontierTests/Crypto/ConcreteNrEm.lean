/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.EvenMansour.Concrete
import CslibFrontier.Crypto.Computational.NaorReingold.Concrete
import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture

set_option linter.privateModule false

/-!
# Concrete security tests for Naor–Reingold and Even–Mansour

Exercises `CslibFrontier/Crypto/Computational/NaorReingold/Concrete.lean` and
`CslibFrontier/Crypto/Computational/EvenMansour/Concrete.lean` as an ordinary `module` test
client with private declarations only:

1. **Naor–Reingold (`Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold`)**:
   128-bit concrete PRF parameter instantiations (`n = 128`, 256-bit prime order `qMin ≥ 2 ^ 255`,
   `q = 2 ^ 30` queries, `ε_DDH ≤ 1 / 2 ^ 110`) via both
   `indistinguishableWithin_probRealGame_qMin_transfer` (`≤ 1 / 2 ^ 86`) and
   `indistinguishableWithin_wordRealGame_of_ddh_transfer` (`≤ 1 / 2 ^ 86`); 128-bit Leftover
   Hash Lemma extraction hop (`≤ 1 / 2 ^ 35`) with pointwise `n = 128` guards; zero-width
   (`inLen n = 0`) and zero-query (`q = 0`) boundaries; and fixed-group `ZMod 7` non-vacuity checks
   on `expectedInvOrder_pure` and `Game.IndistinguishableWithin.not_of_lt` via
   `PrimeOrderGroupFixture.identityTest`.
2. **Even–Mansour (`Cslib.Crypto.EvenMansour`)**:
   128-bit (`(2 ^ 40, 2 ^ 60) ≤ 1 / 2 ^ 27`, balanced `(2 ^ 48, 2 ^ 48) ≤ 1 / 2 ^ 31`), AM–GM
   total-query (`q + p ≤ 2 ^ 48` giving `≤ 1 / 2 ^ 33`), `evenMansourBound_mono`, 256-bit
   (`(2 ^ 64, 2 ^ 128) ≤ 1 / 2 ^ 63`), and typed `ProbOracleComp` instantiations directly via
   `indistinguishableWithin_*` and `evenMansourBound_two_pow`; zero-cipher and zero-permutation
   boundaries; `(1, 1)`-query `n = 1` separation (`advantage = 1 / 2`) refuting `< 1 / 2` under
   both `WithinProbCallBudgets` and an arbitrary resource predicate; and
   `negligible_evenMansourBound`.
-/

namespace CslibFrontierTests.Crypto.ConcreteNrEm

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold
open Cslib.Crypto.EvenMansour
open CslibFrontierTests.Crypto.PrimeFieldGroups
open CslibFrontierTests.Crypto.PrimeOrderGroupFixture
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Naor–Reingold concrete security tests -/

section NaorReingoldTests

/-- Concrete 128-bit Naor–Reingold group-PRF instantiation via
`indistinguishableWithin_probRealGame_qMin_transfer`: with `inLen n = n + 1` (`129`-bit inputs at
`n = 128`), 256-bit prime-order groups (`2 ^ 255 ≤ F.order d`), `q = 2 ^ 30` oracle queries, and
concrete DDH error `εDDH ≤ 1 / 2 ^ 110`, the concrete PRF advantage is at most `1 / 2 ^ 86`. -/
private theorem nr_128bit_concrete_bound (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {DDHResource PRFResource : Type*}
    {WithinDDH : ℕ → DDHResource → F.DDHDistinguisher → Prop}
    {WithinPRF : ℕ → PRFResource → OracleDistinguisher → Prop}
    {εDDH : ℕ → DDHResource → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH εDDH)
    (mapRes : ℕ → PRFResource → DDHResource) (qOf : ℕ → PRFResource → ℕ)
    (r : PRFResource) (hqOf : qOf 128 r = 2 ^ 30)
    (hDDH128 : εDDH 128 (mapRes 128 r) ≤ 1 / (2 : ℝ≥0) ^ 110)
    (adv : OracleDistinguisher) (hadv : WithinPRF 128 r adv)
    (hwithin : ∀ n r' (a : OracleDistinguisher), WithinPRF n r' a →
      0 < n + 1 ∧ 0 < 2 ^ 255 ∧ (∀ d ∈ (setup n).support, 2 ^ 255 ≤ F.order d) ∧
        WithinPRFQueries F setup n (qOf n r') a ∧
        WithinDDH n (mapRes n r') (F.naorReingoldToDDHDistinguisher (fun k => k + 1) a)) :
    Game.advantage (F.naorReingoldProbRealGame setup (fun k => k + 1) adv 128)
      (F.naorReingoldWordIdealGame setup (fun k => k + 1) adv 128) ≤ 1 / (2 : ℝ≥0) ^ 86 := by
  have hmain := indistinguishableWithin_probRealGame_qMin_transfer F setup (fun k => k + 1)
    (fun _ => 2 ^ 255) hDDH mapRes qOf hwithin 128 r adv hadv
  refine hmain.trans ?_
  dsimp only
  rw [hqOf, ← NNReal.coe_le_coe]
  have h128 : (εDDH 128 (mapRes 128 r) : ℝ) ≤ 1 / (2 : ℝ) ^ 110 := by
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat] using
      NNReal.coe_le_coe.mpr hDDH128
  push_cast
  nlinarith

/-- Concrete 128-bit ideal-key Naor–Reingold instantiation via
`indistinguishableWithin_wordRealGame_of_ddh_transfer` and `expectedInvOrder_le_of_order_ge`. -/
private theorem nr_word_128bit_bound (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {DDHResource PRFResource : Type*}
    {WithinDDH : ℕ → DDHResource → F.DDHDistinguisher → Prop}
    {WithinPRF : ℕ → PRFResource → OracleDistinguisher → Prop}
    {εDDH : ℕ → DDHResource → ℝ≥0}
    (hq : ∀ d ∈ (setup 128).support, 2 ^ 255 ≤ F.order d)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH εDDH)
    (mapRes : ℕ → PRFResource → DDHResource) (qOf : ℕ → PRFResource → ℕ)
    (r : PRFResource) (hqOf : qOf 128 r = 2 ^ 30)
    (hDDH128 : εDDH 128 (mapRes 128 r) ≤ 1 / (2 : ℝ≥0) ^ 110)
    (adv : OracleDistinguisher) (hadv : WithinPRF 128 r adv)
    (hwithin : ∀ n r' (a : OracleDistinguisher), WithinPRF n r' a →
      WithinPRFQueries F setup n (qOf n r') a ∧
        WithinDDH n (mapRes n r') (F.naorReingoldToDDHDistinguisher (fun _ => 128) a)) :
    Game.advantage (F.naorReingoldWordRealGame setup (fun _ => 128) adv 128)
      (F.naorReingoldWordIdealGame setup (fun _ => 128) adv 128) ≤ 1 / (2 : ℝ≥0) ^ 86 := by
  have hmain := indistinguishableWithin_wordRealGame_of_ddh_transfer F setup (fun _ => 128)
    hDDH mapRes qOf hwithin 128 r adv hadv
  have hord : expectedInvOrder F setup 128 ≤ ((2 ^ 255 : ℕ) : ℝ≥0)⁻¹ :=
    expectedInvOrder_le_of_order_ge F setup 128 (2 ^ 255) (by positivity) hq
  refine hmain.trans ?_
  have hdy : dyadicSize 128 = 256 := by decide
  dsimp only
  rw [hdy, hqOf, ← NNReal.coe_le_coe]
  have h128 : (εDDH 128 (mapRes 128 r) : ℝ) ≤ 1 / (2 : ℝ) ^ 110 := by
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat] using
      NNReal.coe_le_coe.mpr hDDH128
  have hordR : (expectedInvOrder F setup 128 : ℝ) ≤ ((2 ^ 255 : ℕ) : ℝ)⁻¹ :=
    NNReal.coe_le_coe.mpr hord
  push_cast
  nlinarith

/-- Concrete 128-bit Leftover Hash Lemma hop: extracting `128`-bit PRF outputs from uniform
elements of a 256-bit prime-order group (`qMin = 2 ^ 256`) over `q = 2 ^ 30` queries incurs
statistical error at most `1 / 2 ^ 35` (requiring hypotheses only at `setup 128`). -/
private theorem nr_lhl_128bit_bound (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ) (bound : F.Desc → ℕ)
    (hbound : ∀ d ∈ (setup 128).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq : ∀ d ∈ (setup 128).support, 2 ^ 256 ≤ F.order d)
    (adv : OracleDistinguisher)
    (hQ : ∀ d ∈ (setup 128).support, ∀ seed : BitString (128 * (2 * bound d + 1)),
      (adv 128 (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded (2 ^ 30)) :
    Game.advantage
      (F.naorReingoldHashedGroupIdealGame setup inLen (fun _ => 128) bound adv 128)
      (F.naorReingoldHashedIdealGame setup inLen (fun _ => 128) bound adv 128) ≤
      1 / (2 : ℝ≥0) ^ 35 := by
  have h := indistinguishableWithin_hashedGroupIdeal_ideal F setup inLen (fun _ => 128)
    (fun _ => 2 ^ 256) bound 128 (2 ^ 30) adv ⟨by positivity, hbound, hq, hQ⟩
  refine h.trans ?_
  have hsqrt : NNReal.sqrt ((2 : ℝ≥0) ^ 128 / ((2 ^ 256 : ℕ) : ℝ≥0)) = 1 / (2 : ℝ≥0) ^ 64 := by
    rw [NNReal.sqrt_eq_iff_eq_sq]
    apply NNReal.eq
    push_cast
    norm_num
  dsimp only
  rw [hsqrt, ← NNReal.coe_le_coe]
  push_cast
  norm_num

/-- Zero-width (`inLen n = 0`) boundary check: exact `0` distinguishing advantage. -/
private theorem nr_zero_width_boundary (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage (F.naorReingoldWordRealGame setup (fun _ => 0) adversary n)
      (F.naorReingoldWordIdealGame setup (fun _ => 0) adversary n) = 0 :=
  advantage_wordRealGame_eq_zero_of_inLen_eq_zero F setup (fun _ => 0) adversary rfl

/-- Zero-query (`q = 0`) boundary check: a constant-output distinguisher has exact `0` advantage. -/
private theorem nr_zero_query_boundary (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (inLen : ℕ → ℕ) (n : ℕ) :
    Game.advantage (F.naorReingoldWordRealGame setup inLen (fun _ _ => pure true) n)
      (F.naorReingoldWordIdealGame setup inLen (fun _ _ => pure true) n) = 0 :=
  advantage_wordRealGame_eq_zero_of_zero_queries F setup inLen (fun _ _ => pure true) n
    fun _ _ => .pure true 0

private abbrev zmod7 : PrimeDesc := ⟨7, by decide⟩

/-- **Unconditional finite-group non-vacuity on `ZMod 7`**: `expectedInvOrder_pure` evaluates to
`1 / 7`, and any concrete `Game.IndistinguishableWithin` DDH claim on `PMF.pure zmod7` under
`(Within, r)` admitting `PrimeOrderGroupFixture.identityTest` with error `< 6 / 49` is refuted via
`Game.IndistinguishableWithin.not_of_lt`. -/
private theorem nr_zmod7_concrete_nonvacuity {Resource : Type*}
    {Within : ℕ → Resource → primeFields.DDHDistinguisher → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hz7 : Within n r (identityTest primeFields) ∧ ε n r < (6 : ℝ≥0) / 49) :
    expectedInvOrder primeFields (fun _ => PMF.pure zmod7) n = (7 : ℝ≥0)⁻¹ ∧
      ¬ Game.IndistinguishableWithin
          (primeFields.ddhRealGame (fun _ => PMF.pure zmod7))
          (primeFields.ddhRandomGame (fun _ => PMF.pure zmod7))
          Within ε := by
  obtain ⟨hw, hε⟩ := hz7
  refine ⟨by simp [zmod7], ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt n r (identityTest primeFields) hw ?_
  refine hε.trans_eq ?_
  apply NNReal.eq
  rw [Game.coe_advantage, succProbability_ddhRealGame_identityTest,
    succProbability_ddhRandomGame_identityTest]
  have hord : primeFields.order zmod7 = 7 := rfl
  rw [hord]
  push_cast
  norm_num

end NaorReingoldTests

/-! ### 2. Even–Mansour concrete security tests -/

section EvenMansourTests

/-- Concrete 128-bit single-key and two-key Even–Mansour instantiations directly via
`indistinguishableWithin_*_callBudgets` and `evenMansourBound_two_pow`: `(2 ^ 40, 2 ^ 60)` yields
`≤ 1 / 2 ^ 27`, and balanced `(2 ^ 48, 2 ^ 48)` yields `≤ 1 / 2 ^ 31`. -/
private theorem em_128bit_instantiations (adv₁ adv₂ : EvenMansourDistinguisher)
    (h1 : WithinCallBudgets 128 (2 ^ 40, 2 ^ 60) adv₁)
    (h2 : WithinCallBudgets 128 (2 ^ 48, 2 ^ 48) adv₂) :
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adv₁ 128))
      (ProbComp.eval (evenMansourWordIdealGame adv₁ 128)) ≤ 1 / (2 : ℝ≥0) ^ 27 ∧
    Game.advantage (ProbComp.eval (evenMansourWordRealGame adv₁ 128))
      (ProbComp.eval (evenMansourWordIdealGame adv₁ 128)) ≤ 1 / (2 : ℝ≥0) ^ 27 ∧
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adv₂ 128))
      (ProbComp.eval (evenMansourWordIdealGame adv₂ 128)) ≤ 1 / (2 : ℝ≥0) ^ 31 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [evenMansourBound_two_pow (n := 128) (a := 40) (b := 60) (by decide)] using
      indistinguishableWithin_singleKey_callBudgets 128 (2 ^ 40, 2 ^ 60) adv₁ h1
  · simpa only [evenMansourBound_two_pow (n := 128) (a := 40) (b := 60) (by decide)] using
      indistinguishableWithin_twoKey_callBudgets 128 (2 ^ 40, 2 ^ 60) adv₁ h1
  · simpa only [evenMansourBound_two_pow (n := 128) (a := 48) (b := 48) (by decide)] using
      indistinguishableWithin_singleKey_callBudgets 128 (2 ^ 48, 2 ^ 48) adv₂ h2

/-- Concrete 128-bit AM–GM total-query and monotonicity checks: any `(q, p)` with `q + p ≤ 2 ^ 48`
has `evenMansourBound 128 (q, p) ≤ 1 / 2 ^ 33`, and `evenMansourBound_mono` scales monotonically. -/
private theorem em_128bit_amgm_bound {q p : ℕ} (hsum : q + p ≤ 2 ^ 48) :
    evenMansourBound 128 (q, p) ≤ 1 / (2 : ℝ≥0) ^ 33 ∧
      evenMansourBound 256 (q, p) ≤ evenMansourBound 128 (q + 1, p + 1) := by
  refine ⟨?_, evenMansourBound_mono (by decide) (Nat.le_succ _) (Nat.le_succ _)⟩
  refine (evenMansourBound_le_of_add_le (n := 128) hsum).trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

/-- Concrete 256-bit single-key and two-key Even–Mansour instantiations (`WithinQueries` and
`WithinCallBudgets`): `(2 ^ 64, 2 ^ 128)` and balanced `(2 ^ 96, 2 ^ 96)` both yield `≤ 1 / 2 ^ 63`.
-/
private theorem em_256bit_instantiation (adv₁ adv₂ : EvenMansourDistinguisher)
    (h1 : WithinCallBudgets 256 (2 ^ 64, 2 ^ 128) adv₁)
    (h2 : Game.WithinQueries 256 (2 ^ 96) adv₂) :
    Game.advantage (ProbComp.eval (evenMansourWordRealGame adv₁ 256))
      (ProbComp.eval (evenMansourWordIdealGame adv₁ 256)) ≤ 1 / (2 : ℝ≥0) ^ 63 ∧
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adv₂ 256))
      (ProbComp.eval (evenMansourWordIdealGame adv₂ 256)) ≤ 1 / (2 : ℝ≥0) ^ 63 ∧
    Game.advantage (ProbComp.eval (evenMansourWordRealGame adv₂ 256))
      (ProbComp.eval (evenMansourWordIdealGame adv₂ 256)) ≤ 1 / (2 : ℝ≥0) ^ 63 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [evenMansourBound_two_pow (n := 256) (a := 64) (b := 128) (by decide)] using
      indistinguishableWithin_twoKey_callBudgets 256 (2 ^ 64, 2 ^ 128) adv₁ h1
  · simpa only [evenMansourBound_two_pow (n := 256) (a := 96) (b := 96) (by decide)] using
      indistinguishableWithin_singleKey_queries 256 (2 ^ 96) adv₂ h2
  · simpa only [evenMansourBound_two_pow (n := 256) (a := 96) (b := 96) (by decide)] using
      indistinguishableWithin_twoKey_queries 256 (2 ^ 96) adv₂ h2

/-- Concrete 128-bit typed randomized `ProbOracleComp` bounds via
`indistinguishableWithin_singleKeyProb_callBudgets` and
`indistinguishableWithin_twoKeyProb_callBudgets`. -/
private theorem em_typed_128bit_prob_bounds
    (prog : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool)
    (hp : WithinProbCallBudgets 128 (2 ^ 40, 2 ^ 60) prog) :
    Game.advantage (singleKeyEvenMansourProbRealGame (prog 128))
      (evenMansourProbIdealGame (prog 128)) ≤ 1 / (2 : ℝ≥0) ^ 27 ∧
    Game.advantage (evenMansourProbRealGame (prog 128))
      (evenMansourProbIdealGame (prog 128)) ≤ 1 / (2 : ℝ≥0) ^ 27 := by
  refine ⟨?_, ?_⟩
  · simpa only [evenMansourBound_two_pow (n := 128) (a := 40) (b := 60) (by decide)] using
      indistinguishableWithin_singleKeyProb_callBudgets 128 (2 ^ 40, 2 ^ 60) prog hp
  · simpa only [evenMansourBound_two_pow (n := 128) (a := 40) (b := 60) (by decide)] using
      indistinguishableWithin_twoKeyProb_callBudgets 128 (2 ^ 40, 2 ^ 60) prog hp

/-- Zero-query boundaries for Even–Mansour: `0` cipher queries or `0` primitive queries yield
exact `0` distinguishing advantage directly from `indistinguishableWithin_*_callBudgets`. -/
private theorem em_zero_query_boundaries (adv₁ adv₂ : EvenMansourDistinguisher) (n p q : ℕ)
    (hc : IsWordCallBounded (adv₁ n []) 0 p) (hp : IsWordCallBounded (adv₂ n []) q 0) :
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adv₁ n))
      (ProbComp.eval (evenMansourWordIdealGame adv₁ n)) = 0 ∧
    Game.advantage (ProbComp.eval (evenMansourWordRealGame adv₂ n))
      (ProbComp.eval (evenMansourWordIdealGame adv₂ n)) = 0 := by
  refine ⟨le_antisymm ?_ zero_le, le_antisymm ?_ zero_le⟩
  · simpa only [evenMansourBound_zero_left] using
      indistinguishableWithin_singleKey_callBudgets n (0, p) adv₁ hc
  · simpa only [evenMansourBound_zero_right] using
      indistinguishableWithin_twoKey_callBudgets n (q, 0) adv₂ hp

/-- **Non-vacuity (`n = 1`, `(1, 1)`-query exact `1 / 2` separation)**: checks
`advantage_singleKeyOneBitProbDistinguisher_one = 1 / 2`, refutes `< 1 / 2` under
`WithinProbCallBudgets`, and refutes `< 1 / 2` under a caller-supplied resource predicate via
`not_indistinguishableWithin_singleKeyProb_of_lt_half`. -/
private theorem em_nonvacuity_one_bit_separation :
    Game.advantage
      (singleKeyEvenMansourProbRealGame (singleKeyOneBitProbDistinguisher 1))
      (evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1)) = 1 / 2 ∧
    ¬ Game.IndistinguishableWithin
      (fun p n => singleKeyEvenMansourProbRealGame (p n))
      (fun p n => evenMansourProbIdealGame (p n))
      WithinProbCallBudgets (fun _ _ => 1 / 4) ∧
    ¬ Game.IndistinguishableWithin
      (fun (prog : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) n =>
        singleKeyEvenMansourProbRealGame (prog n))
      (fun (prog : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) n =>
        evenMansourProbIdealGame (prog n))
      (fun n (q : ℕ) (prog : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) =>
        IsProbCallBounded (prog n) q q)
      (fun _ (_ : ℕ) => (1 / 3 : ℝ≥0)) :=
  ⟨advantage_singleKeyOneBitProbDistinguisher_one,
    not_indistinguishableWithin_singleKeyProb_of_lt_half (1, 1)
      (isProbCallBounded_singleKeyOneBitProbDistinguisher 1) (by norm_num),
    not_indistinguishableWithin_singleKeyProb_of_lt_half
      (Within := fun n (q : ℕ)
        (prog : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) =>
          IsProbCallBounded (prog n) q q)
      (ε := fun _ (_ : ℕ) => (1 / 3 : ℝ≥0)) 1
      (isProbCallBounded_singleKeyOneBitProbDistinguisher 1) (by norm_num)⟩

/-- Asymptotic negligibility check for `negligible_evenMansourBound` on explicit polynomial
query schedules `Q_e n = n ^ 2 + 1`, `Q_π n = n ^ 3 + 1`. -/
private theorem em_negligible_bound_check :
    Negligible (fun n => evenMansourBound n (n ^ 2 + 1, n ^ 3 + 1)) :=
  negligible_evenMansourBound (Q_e := fun n => n ^ 2 + 1) (Q_π := fun n => n ^ 3 + 1)
    (by fun_prop) (by fun_prop)

end EvenMansourTests

end CslibFrontierTests.Crypto.ConcreteNrEm
