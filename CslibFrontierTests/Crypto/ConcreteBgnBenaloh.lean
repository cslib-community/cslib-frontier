/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.BGN.Concrete
import CslibFrontier.Crypto.Computational.Benaloh.Concrete
import CslibFrontierTests.Crypto.Benaloh

/-!
# Checked concrete and boundary tests for BGN and Benaloh encryption

Exercises `Game.advantage` reduction clients in the distinguisher-indexed source game pairs and
arbitrary-`(Within, ε)` refutations (`not_of_lt`) across:

* `BGN`: pointwise `bgnEncAdvantage_le_subgroupAdvantage` witness inequality on `testBgn15ZeroA`
  (both reduced distinguishers evaluated in the single subgroup-decision game pair), and
  arbitrary-`(Within, ε)` refutations for modular `satisfiedCount % q₂` (including length `≥ q₂`)
  and `h = 0`;
* `Benaloh`: `benalohEncAdvantage_le_rthResAdvantage` witness inequality reusing `params35` (both
  reduced distinguishers evaluated in the single `r`-th residuosity game pair), and
  arbitrary-`(Within, ε)` refutations for `m₀ % r ≠ m₁ % r` and re-randomization mismatch.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteBgnBenaloh

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.BGN Cslib.Crypto.Benaloh
open CslibFrontierTests.Crypto.Benaloh (params35)
open scoped NNReal

/-! ### 1. `BGN` witness inequality and modular DNF boundary -/

/-- Local transparent `n = 15 = 3 * 5` BGN parameters (`g = 1, a = 1`). -/
private def testBgn15 : Params 15 (ZMod 15) (ZMod 15) where
  q₁ := 3
  q₂ := 5
  mul_eq := rfl
  g := 1
  a := 1
  pair := LinearMap.mul (ZMod 15) (ZMod 15)

private def testFormula : List (Clause (Fin 4)) :=
  [⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨2, true⟩, ⟨3, false⟩⟩, ⟨⟨0, false⟩, ⟨3, true⟩⟩]

private def testTwoClauses : Fin 4 → Bool :=
  ![true, true, true, false]

/-- `6`-clause formula exercising `satisfiedCount % q₂` when length exceeds `q₂ = 5`. -/
private def sixClauseFormula : List (Clause (Fin 4)) :=
  List.replicate 6 ⟨⟨0, true⟩, ⟨1, true⟩⟩

/-- `5`-clause formula hitting the exact `q₂ = 5` modular wraparound (`5 % 5 = 0`). -/
private def fiveClauseFormula : List (Clause (Fin 4)) :=
  List.replicate 5 ⟨⟨0, true⟩, ⟨1, true⟩⟩

/-- `testBgn15` with `a := 0` (`h = 0`) witnessing deterministic blinding breakdown. -/
private def testBgn15ZeroA : Params 15 (ZMod 15) (ZMod 15) :=
  { testBgn15 with a := 0 }

private theorem testBgn15_gT_injective :
    Function.Injective fun z : ZMod 15 => z • testBgn15.gT := by
  decide

/-- BGN witness inequality on `testBgn15ZeroA` (`1 ≤ subgroup adv false + subgroup adv true`),
modular wraparound checks (`5 % 5 = 0`, `6 % 5 = 1 ≠ 2`), and arbitrary-`(Within, ε)` refutations
for `bgnEvalDNFGame` (`sixClauseFormula` vs. `testFormula`) and `bgnEncGame` (`a = 0`). -/
private theorem bgn_reduction_witness_and_boundaries_refute {Resource : Type*}
    (Within : ℕ → Resource → Unit → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hw : Within n r ()) (hε : ε n r < 1) :
    let dZeroA : Unit → ∀ _ : ℕ, ZMod 15 → Game :=
      fun _ _ c => PMF.pure (decide (c = (1 : ZMod 15) • testBgn15ZeroA.g))
    let dDnf : Unit → ∀ _ : ℕ, ZMod 15 → Game :=
      fun _ _ c => PMF.pure (decide ((testBgn15.decryptT c).map Fin.val =
        some (satisfiedCount sixClauseFormula testTwoClauses % testBgn15.q₂)))
    satisfiedCount fiveClauseFormula testTwoClauses % testBgn15.q₂ = 0 ∧
      (1 : ℝ≥0) ≤
        Game.advantage
          (bgnSubgroupRealGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
            (fun _ => testBgn15ZeroA) (bgnShiftDistinguisher (fun _ => 15) (fun _ => ZMod 15)
              (fun _ => ZMod 15) (fun _ => testBgn15ZeroA) (fun _ => 1) (dZeroA ())) n)
          (bgnSubgroupIdealGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
            (fun _ => testBgn15ZeroA) (bgnShiftDistinguisher (fun _ => 15) (fun _ => ZMod 15)
              (fun _ => ZMod 15) (fun _ => testBgn15ZeroA) (fun _ => 1) (dZeroA ())) n) +
        Game.advantage
          (bgnSubgroupRealGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
            (fun _ => testBgn15ZeroA) (bgnShiftDistinguisher (fun _ => 15) (fun _ => ZMod 15)
              (fun _ => ZMod 15) (fun _ => testBgn15ZeroA) (fun _ => 2) (dZeroA ())) n)
          (bgnSubgroupIdealGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
            (fun _ => testBgn15ZeroA) (bgnShiftDistinguisher (fun _ => 15) (fun _ => ZMod 15)
              (fun _ => ZMod 15) (fun _ => testBgn15ZeroA) (fun _ => 2) (dZeroA ())) n) ∧
      ¬ Game.IndistinguishableWithin
        (bgnEvalDNFGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15) (fun _ => testBgn15)
          (fun _ => sixClauseFormula) (fun _ => testTwoClauses) (fun _ _ => 0) dDnf)
        (bgnEvalDNFGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15) (fun _ => testBgn15)
          (fun _ => testFormula) (fun _ => testTwoClauses) (fun _ _ => 0) dDnf)
        Within ε ∧
      ¬ Game.IndistinguishableWithin
        (bgnEncGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
          (fun _ => testBgn15ZeroA) (fun _ => 1) dZeroA)
        (bgnEncGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
          (fun _ => testBgn15ZeroA) (fun _ => 2) dZeroA)
        Within ε := by
  intro dZeroA dDnf
  have htriv := advantage_bgnEncGame_trivial_blinding (fun _ => 15) (fun _ => ZMod 15)
    (fun _ => ZMod 15) (fun _ => testBgn15ZeroA) (fun _ => 1) (fun _ => 2) (n := n)
    (by decide : testBgn15ZeroA.h = 0)
    (by decide : (1 : ZMod 15) • testBgn15ZeroA.g ≠ (2 : ZMod 15) • testBgn15ZeroA.g)
  have hred := bgnEncAdvantage_le_subgroupAdvantage (fun _ => 15) (fun _ => ZMod 15)
    (fun _ => ZMod 15) (fun _ => testBgn15ZeroA) (fun _ => 1) (fun _ => 2) dZeroA () n
  have hdnf := advantage_bgnEvalDNFGame_ne_count (fun _ => 15) (fun _ => ZMod 15)
    (fun _ => ZMod 15) (fun _ => testBgn15) (fun _ => sixClauseFormula)
    (fun _ => testTwoClauses) (fun _ _ => 0) (fun _ => testFormula)
    (fun _ => testTwoClauses) (fun _ _ => 0) (n := n) testBgn15_gT_injective
    (by decide : satisfiedCount sixClauseFormula testTwoClauses % testBgn15.q₂ ≠
      satisfiedCount testFormula testTwoClauses % testBgn15.q₂)
  exact ⟨by decide, htriv ▸ hred,
    Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq hdnf.symm),
    Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq htriv.symm)⟩

/-! ### 2. `Benaloh` witness inequality and refutations -/

/-- Concrete `params35` `r`-th residuosity reduction witness (`1 ≤ sum`) and arbitrary-`(Within, ε)`
refutations for modular decryption (`1 % 3 ≠ 2 % 3`) and re-randomization mismatch. -/
private theorem benaloh_reduction_witness_and_boundaries_refute {Resource : Type*}
    (Within : ℕ → Resource → Unit → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hw : Within n r ()) (hε : ε n r < 1) :
    let dMod : Unit → ∀ _ : ℕ, (ZMod params35.modulus)ˣ → Game :=
      fun _ _ c => PMF.pure (decide (params35.decrypt c = some (1 % params35.r)))
    let dDec : Unit → ∀ _ : ℕ, (ZMod params35.modulus)ˣ → Game :=
      fun _ _ z => PMF.pure (decide (params35.decrypt z = some 0))
    let ctBad : (ZMod params35.modulus)ˣ := encrypt params35.y params35.r 1 1
    (1 : ℝ≥0) ≤
        Game.advantage
          (benalohRthResGame (fun _ => params35)
            (benalohShiftDistinguisher (fun _ => params35) (fun _ => 1) (dMod ())) n)
          (benalohUniformUnitGame (fun _ => params35)
            (benalohShiftDistinguisher (fun _ => params35) (fun _ => 1) (dMod ())) n) +
        Game.advantage
          (benalohRthResGame (fun _ => params35)
            (benalohShiftDistinguisher (fun _ => params35) (fun _ => 2) (dMod ())) n)
          (benalohUniformUnitGame (fun _ => params35)
            (benalohShiftDistinguisher (fun _ => params35) (fun _ => 2) (dMod ())) n) ∧
      ¬ Game.IndistinguishableWithin
        (benalohEncGame (fun _ => params35) (fun _ => 1) dMod)
        (benalohEncGame (fun _ => params35) (fun _ => 2) dMod)
        Within ε ∧
      ¬ Game.IndistinguishableWithin
        (fun (_ : Unit) _ => ((PMF.uniformOfFintype (ZMod params35.modulus)ˣ).map
          fun v => ctBad * v ^ params35.r).bind fun z => dDec () 0 z)
        (benalohEncGame (fun _ => params35) (fun _ => 0) dDec)
        Within ε := by
  intro dMod dDec ctBad
  have hmod := advantage_benalohEncGame_ne_mod (fun _ => params35) (fun _ => 1) (fun _ => 2)
    (n := n) (by decide : 1 % params35.r ≠ 2 % params35.r)
  have hred := benalohEncAdvantage_le_rthResAdvantage (fun _ => params35) (fun _ => 1)
    (fun _ => 2) dMod () n
  have hrerand := advantage_benalohRerandomize_ne_dec (fun _ => params35) (fun _ => ctBad)
    (fun _ => 0) (n := n) (by decide : 0 < params35.r)
    (by decide : params35.decrypt ctBad ≠ some 0)
  exact ⟨hmod ▸ hred,
    Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq hmod.symm),
    Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq hrerand.symm)⟩

end CslibFrontierTests.Crypto.ConcreteBgnBenaloh
