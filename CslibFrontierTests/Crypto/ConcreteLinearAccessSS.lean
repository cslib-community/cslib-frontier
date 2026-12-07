/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Blakley
public import CslibFrontier.Crypto.Protocols.SecretSharing.Massey
public import CslibFrontier.Crypto.Protocols.SecretSharing.BenalohLeichter
public import CslibFrontier.Crypto.Protocols.SecretSharing.Compartment
public import CslibFrontierTests.Crypto.Blakley
public import CslibFrontierTests.Crypto.Massey
public import CslibFrontierTests.Crypto.BenalohLeichter
public import CslibFrontierTests.Crypto.CompartmentSecretSharing
import Mathlib.Tactic.NormNum

/-!
# Concrete View Games for Blakley, Massey, Benaloh–Leichter, and Compartment Secret Sharing

End-to-end concrete `Game.IndistinguishableWithin` privacy bounds and exact reconstruction
refutations exercising `Cslib.Crypto.Protocols.SecretSharing.AccessStructure.Concrete` and
`Cslib.Crypto.Game.IndistinguishableWithin.not_of_lt` across concrete scheme fixtures from the
per-scheme test suites:

1. **Blakley (`params23` over `ZMod 7`):** zero advantage on unauthorized singleton `{0}`, and
   advantage `1` refuting `< 1 / 2` on the strictly oversized `(3 ≥ 2)` coalition `{0, 1, 2}` using
   `blakleyReconstruct`.
2. **Massey (`mds42` over `ZMod 5`):** zero advantage on unauthorized singleton `{1}` via
   `mds42_not_authorized_singleton`, and advantage `1` refuting `< 1 / 2` on `{0, 2}` using an
   explicit computable weight vector and `massey_weight_sum_eq`.
3. **Benaloh–Leichter (`maj3Formula` over `ZMod 7`):** zero advantage on unauthorized `{1}`, and
   advantage `1` refuting `< 1 / 2` on `{0, 2}` using `BenalohLeichter.reconstruct`.
4. **Compartment Shamir (`compParams7` over `ZMod 7`):**
   - Conjunctive (`conjUniformAccessScheme`): zero advantage on `coalitionLeakComp0`, and
     advantage `1` refuting `< 1 / 2` on `coalitionConjAuth`.
   - Disjunctive (`disjUniformAccessScheme`): zero advantage on `coalitionDisjUnauth`, and
     advantage `1` refuting `< 1 / 2` on `coalitionDisjAuth0`.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteLinearAccessSS

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Compartment
open Cslib.Probability
open scoped NNReal

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Blakley `(2, 3)` scheme over `ZMod 7` -/

/-- Unauthorized singleton `{0}` has zero concrete view advantage in `params23`. -/
theorem blakley23_singleton_zero_advantage {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → (({0} : Finset (Fin 3)) → ZMod 7) → Game) → Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme Blakley.params23)
        (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => 0) (fun _ => 1) false)
      (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme Blakley.params23)
        (fun _ => PMF.uniformOfFintype _) (fun _ => {0}) (fun _ => 0) (fun _ => 1) true)
      Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin
    (fun _ => blakleyUniformAccessScheme Blakley.params23)
    (fun _ => PMF.uniformOfFintype _) (fun _ => {0})
    (fun _ => Set.mem_singleton _)
    (fun _ => by
      simp only [blakleyUniformAccessScheme, blakleyAccessScheme, AccessScheme.monoSources_access,
        AccessStructure.threshold_authorized_iff]
      decide)
    (fun _ => 0) (fun _ => 1) Within

/-- Strictly oversized coalition `{0, 1, 2}` (`3 ≥ 2`) in `params23` achieves advantage `1` via
`blakleyReconstruct` and refutes any `< 1 / 2` bound. -/
theorem blakley23_all_breaks_half :
    ¬ Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme Blakley.params23)
        (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 1, 2}) (fun _ => 0) (fun _ => 1) false)
      (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme Blakley.params23)
        (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 1, 2}) (fun _ => 0) (fun _ => 1) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 2) := by
  let D : ∀ _ : ℕ, (({0, 1, 2} : Finset (Fin 3)) → ZMod 7) → Game := fun _ v =>
    ProbComp.eval (accessSchemeReconstructDistinguisher
      ((blakleyUniformAccessScheme Blakley.params23).reconstruct {0, 1, 2}) (1 : ZMod 7) v)
  refine Game.IndistinguishableWithin.not_of_lt 0 () D trivial ?_
  have hadv :
      Game.advantage
        (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme Blakley.params23)
          (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 1, 2}) (fun _ => 0) (fun _ => 1)
          false D 0)
        (accessSchemeViewGame (fun _ => blakleyUniformAccessScheme Blakley.params23)
          (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 1, 2}) (fun _ => 0) (fun _ => 1)
          true D 0) = 1 :=
    advantage_accessSchemeViewGame_authorized
      (fun _ => blakleyUniformAccessScheme Blakley.params23)
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 1, 2}) (fun _ => 0) (fun _ => 1) 0 D
      (fun _ => rfl) (by decide)
      (by
        simp only [blakleyUniformAccessScheme, blakleyAccessScheme, AccessScheme.monoSources_access,
          AccessStructure.threshold_authorized_iff]
        decide)
  rw [hadv]
  norm_num

/-! ### 2. Massey `[4, 2]` MDS code over `ZMod 5` -/

private def masseyWeights02 : ({0, 2} : Finset (Fin 3)) → ZMod 5 :=
  fun i => if i.val = 0 then 4 else 2

private theorem masseyWeights02_sum_eq :
    ∑ i : ({0, 2} : Finset (Fin 3)), masseyWeights02 i • masseyPartyCol Massey.mds42 i.val =
      masseyTargetCol Massey.mds42 := by
  ext r
  fin_cases r <;> decide

private def masseyReconstruct02
    (v : (i : ({0, 2} : Finset (Fin 3))) →
      LinearShare (masseyMSP Massey.mds42 Massey.mds42_target_ne_zero) i.val) : ZMod 5 :=
  ∑ i : ({0, 2} : Finset (Fin 3)), masseyWeights02 i * v i ⟨0, Nat.zero_lt_one⟩

/-- Unauthorized singleton `{1}` has zero concrete view advantage in Massey's `mds42` scheme. -/
theorem massey42_singleton_zero_advantage {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → ((i : ({1} : Finset (Fin 3))) →
        LinearShare (masseyMSP Massey.mds42 Massey.mds42_target_ne_zero) i.val) → Game) →
      Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame
        (fun _ => linearUniformAccessScheme (masseyMSP Massey.mds42 Massey.mds42_target_ne_zero))
        (fun _ => PMF.uniformOfFintype _) (fun _ => {1}) (fun _ => 0) (fun _ => 1) false)
      (accessSchemeViewGame
        (fun _ => linearUniformAccessScheme (masseyMSP Massey.mds42 Massey.mds42_target_ne_zero))
        (fun _ => PMF.uniformOfFintype _) (fun _ => {1}) (fun _ => 0) (fun _ => 1) true)
      Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin
    (fun _ => linearUniformAccessScheme (masseyMSP Massey.mds42 Massey.mds42_target_ne_zero))
    (fun _ => PMF.uniformOfFintype _) (fun _ => {1})
    (fun _ => Set.mem_singleton _)
    (fun _ => by
      rw [linearUniformAccessScheme_access, masseyMSP_accessStructure]
      exact Massey.mds42_not_authorized_singleton 1)
    (fun _ => 0) (fun _ => 1) Within

/-- Explicit computable weight combiner on `{0, 2}` gives advantage `1` via `massey_weight_sum_eq`
and refutes any `< 1 / 2` bound for `mds42`. -/
theorem massey42_pair02_breaks_half :
    ¬ Game.IndistinguishableWithin
      (accessSchemeViewGame
        (fun _ => linearUniformAccessScheme (masseyMSP Massey.mds42 Massey.mds42_target_ne_zero))
        (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 2}) (fun _ => 0) (fun _ => 1) false)
      (accessSchemeViewGame
        (fun _ => linearUniformAccessScheme (masseyMSP Massey.mds42 Massey.mds42_target_ne_zero))
        (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 2}) (fun _ => 0) (fun _ => 1) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 2) := by
  let D : ∀ _ : ℕ,
      ((i : ({0, 2} : Finset (Fin 3))) →
        LinearShare (masseyMSP Massey.mds42 Massey.mds42_target_ne_zero) i.val) → Game :=
    fun _ v => ProbComp.eval (accessSchemeReconstructDistinguisher masseyReconstruct02 1 v)
  refine Game.IndistinguishableWithin.not_of_lt 0 () D trivial ?_
  have hadv :
      Game.advantage
        (accessSchemeViewGame
          (fun _ => linearUniformAccessScheme (masseyMSP Massey.mds42 Massey.mds42_target_ne_zero))
          (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 2}) (fun _ => 0) (fun _ => 1)
          false D 0)
        (accessSchemeViewGame
          (fun _ => linearUniformAccessScheme (masseyMSP Massey.mds42 Massey.mds42_target_ne_zero))
          (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 2}) (fun _ => 0) (fun _ => 1)
          true D 0) = 1 :=
    advantage_accessSchemeViewGame_reconstruct
      (fun _ => linearUniformAccessScheme (masseyMSP Massey.mds42 Massey.mds42_target_ne_zero))
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 2}) (fun _ => 0) (fun _ => 1) 0
      masseyReconstruct02 D (fun _ => rfl) (by decide)
      (fun k _ => massey_weight_sum_eq Massey.mds42 Massey.mds42_target_ne_zero
        masseyWeights02 masseyWeights02_sum_eq k 0)
      (fun k _ => massey_weight_sum_eq Massey.mds42 Massey.mds42_target_ne_zero
        masseyWeights02 masseyWeights02_sum_eq k 1)
  rw [hadv]
  norm_num

/-! ### 3. Benaloh–Leichter `maj3Formula` over `ZMod 7` -/

/-- Unauthorized singleton `{1}` has zero concrete view advantage in `maj3Formula`. -/
theorem benalohLeichter_maj3_singleton_zero_advantage {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → ((p : ({1} : Finset (Fin 3))) →
        BenalohLeichter.Share (ZMod 7) p.val CslibFrontierTests.BenalohLeichter.maj3Formula) →
        Game) →
      Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame
        (fun _ => BenalohLeichter.uniformScheme CslibFrontierTests.BenalohLeichter.maj3Formula
          (ZMod 7))
        (fun _ => PMF.uniformOfFintype _) (fun _ => {1}) (fun _ => 0) (fun _ => 1) false)
      (accessSchemeViewGame
        (fun _ => BenalohLeichter.uniformScheme CslibFrontierTests.BenalohLeichter.maj3Formula
          (ZMod 7))
        (fun _ => PMF.uniformOfFintype _) (fun _ => {1}) (fun _ => 0) (fun _ => 1) true)
      Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin
    (fun _ => BenalohLeichter.uniformScheme CslibFrontierTests.BenalohLeichter.maj3Formula
      (ZMod 7))
    (fun _ => PMF.uniformOfFintype _) (fun _ => {1})
    (fun _ => Set.mem_singleton _)
    (fun _ => by
      rw [BenalohLeichter.uniformScheme_access,
        Cslib.Circuits.Boolean.PosFormula.authorized_accessStructure_iff]
      decide)
    (fun _ => 0) (fun _ => 1) Within

/-- Authorized pair `{0, 2}` in `maj3Formula` achieves advantage `1` via computable
`BenalohLeichter.reconstruct` and refutes any `< 1 / 2` bound. -/
theorem benalohLeichter_maj3_pair02_breaks_half :
    ¬ Game.IndistinguishableWithin
      (accessSchemeViewGame
        (fun _ => BenalohLeichter.uniformScheme CslibFrontierTests.BenalohLeichter.maj3Formula
          (ZMod 7))
        (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 2}) (fun _ => 0) (fun _ => 1) false)
      (accessSchemeViewGame
        (fun _ => BenalohLeichter.uniformScheme CslibFrontierTests.BenalohLeichter.maj3Formula
          (ZMod 7))
        (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 2}) (fun _ => 0) (fun _ => 1) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 2) := by
  let D : ∀ _ : ℕ,
      ((p : ({0, 2} : Finset (Fin 3))) →
        BenalohLeichter.Share (ZMod 7) p.val CslibFrontierTests.BenalohLeichter.maj3Formula) →
        Game :=
    fun _ v => ProbComp.eval (accessSchemeReconstructDistinguisher
      ((BenalohLeichter.uniformScheme CslibFrontierTests.BenalohLeichter.maj3Formula
        (ZMod 7)).reconstruct {0, 2}) (1 : ZMod 7) v)
  refine Game.IndistinguishableWithin.not_of_lt 0 () D trivial ?_
  have hadv :
      Game.advantage
        (accessSchemeViewGame
          (fun _ => BenalohLeichter.uniformScheme CslibFrontierTests.BenalohLeichter.maj3Formula
            (ZMod 7))
          (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 2}) (fun _ => 0) (fun _ => 1)
          false D 0)
        (accessSchemeViewGame
          (fun _ => BenalohLeichter.uniformScheme CslibFrontierTests.BenalohLeichter.maj3Formula
            (ZMod 7))
          (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 2}) (fun _ => 0) (fun _ => 1)
          true D 0) = 1 :=
    advantage_accessSchemeViewGame_authorized
      (fun _ => BenalohLeichter.uniformScheme CslibFrontierTests.BenalohLeichter.maj3Formula
        (ZMod 7))
      (fun _ => PMF.uniformOfFintype _) (fun _ => {0, 2}) (fun _ => 0) (fun _ => 1) 0 D
      (fun _ => rfl) (by decide)
      (by
        rw [BenalohLeichter.uniformScheme_access,
          Cslib.Circuits.Boolean.PosFormula.authorized_accessStructure_iff]
        decide)
  rw [hadv]
  norm_num

/-! ### 4. Conjunctive and disjunctive Shamir compartments (`compParams7` over `ZMod 7`) -/

/-- `coalitionLeakComp0` (holding all `3/3` shares of compartment `0` and `2/4` of compartment `1`)
has zero concrete view advantage under `conjUniformAccessScheme`. -/
theorem conjCompartment_leak0_zero_advantage {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → (↥CompartmentSecretSharing.coalitionLeakComp0 → ZMod 7) → Game) → Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => conjUniformAccessScheme CompartmentSecretSharing.compParams7)
        (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionLeakComp0)
        (fun _ => 0) (fun _ => 1) false)
      (accessSchemeViewGame (fun _ => conjUniformAccessScheme CompartmentSecretSharing.compParams7)
        (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionLeakComp0)
        (fun _ => 0) (fun _ => 1) true)
      Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin
    (fun _ => conjUniformAccessScheme CompartmentSecretSharing.compParams7)
    (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionLeakComp0)
    (fun _ => Set.mem_singleton _)
    (fun _ => by rw [conjUniformAccessScheme_access]; decide)
    (fun _ => 0) (fun _ => 1) Within

/-- `coalitionConjAuth` achieves advantage `1` and refutes `< 1 / 2` under
`conjUniformAccessScheme`. -/
theorem conjCompartment_auth_breaks_half :
    ¬ Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => conjUniformAccessScheme CompartmentSecretSharing.compParams7)
        (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionConjAuth)
        (fun _ => 0) (fun _ => 1) false)
      (accessSchemeViewGame (fun _ => conjUniformAccessScheme CompartmentSecretSharing.compParams7)
        (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionConjAuth)
        (fun _ => 0) (fun _ => 1) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 2) := by
  let D : ∀ _ : ℕ, (↥CompartmentSecretSharing.coalitionConjAuth → ZMod 7) → Game := fun _ v =>
    ProbComp.eval (accessSchemeReconstructDistinguisher
      ((conjUniformAccessScheme CompartmentSecretSharing.compParams7).reconstruct
        CompartmentSecretSharing.coalitionConjAuth) (1 : ZMod 7) v)
  refine Game.IndistinguishableWithin.not_of_lt 0 () D trivial ?_
  have hadv :
      Game.advantage
        (accessSchemeViewGame
          (fun _ => conjUniformAccessScheme CompartmentSecretSharing.compParams7)
          (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionConjAuth)
          (fun _ => 0) (fun _ => 1) false D 0)
        (accessSchemeViewGame
          (fun _ => conjUniformAccessScheme CompartmentSecretSharing.compParams7)
          (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionConjAuth)
          (fun _ => 0) (fun _ => 1) true D 0) = 1 :=
    advantage_accessSchemeViewGame_authorized
      (fun _ => conjUniformAccessScheme CompartmentSecretSharing.compParams7)
      (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionConjAuth)
      (fun _ => 0) (fun _ => 1) 0 D (fun _ => rfl) (by decide)
      (by rw [conjUniformAccessScheme_access]; decide)
  rw [hadv]
  norm_num

/-- `coalitionDisjUnauth` has zero concrete view advantage under `disjUniformAccessScheme`. -/
theorem disjCompartment_unauth_zero_advantage {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → (↥CompartmentSecretSharing.coalitionDisjUnauth → ZMod 7) → Game) → Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => disjUniformAccessScheme CompartmentSecretSharing.compParams7)
        (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionDisjUnauth)
        (fun _ => 0) (fun _ => 1) false)
      (accessSchemeViewGame (fun _ => disjUniformAccessScheme CompartmentSecretSharing.compParams7)
        (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionDisjUnauth)
        (fun _ => 0) (fun _ => 1) true)
      Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin
    (fun _ => disjUniformAccessScheme CompartmentSecretSharing.compParams7)
    (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionDisjUnauth)
    (fun _ => Set.mem_singleton _)
    (fun _ => by rw [disjUniformAccessScheme_access]; decide)
    (fun _ => 0) (fun _ => 1) Within

/-- `coalitionDisjAuth0` achieves advantage `1` and refutes `< 1 / 2` under
`disjUniformAccessScheme`. -/
theorem disjCompartment_auth0_breaks_half :
    ¬ Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => disjUniformAccessScheme CompartmentSecretSharing.compParams7)
        (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionDisjAuth0)
        (fun _ => 0) (fun _ => 1) false)
      (accessSchemeViewGame (fun _ => disjUniformAccessScheme CompartmentSecretSharing.compParams7)
        (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionDisjAuth0)
        (fun _ => 0) (fun _ => 1) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 2) := by
  let D : ∀ _ : ℕ, (↥CompartmentSecretSharing.coalitionDisjAuth0 → ZMod 7) → Game := fun _ v =>
    ProbComp.eval (accessSchemeReconstructDistinguisher
      ((disjUniformAccessScheme CompartmentSecretSharing.compParams7).reconstruct
        CompartmentSecretSharing.coalitionDisjAuth0) (1 : ZMod 7) v)
  refine Game.IndistinguishableWithin.not_of_lt 0 () D trivial ?_
  have hadv :
      Game.advantage
        (accessSchemeViewGame
          (fun _ => disjUniformAccessScheme CompartmentSecretSharing.compParams7)
          (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionDisjAuth0)
          (fun _ => 0) (fun _ => 1) false D 0)
        (accessSchemeViewGame
          (fun _ => disjUniformAccessScheme CompartmentSecretSharing.compParams7)
          (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionDisjAuth0)
          (fun _ => 0) (fun _ => 1) true D 0) = 1 :=
    advantage_accessSchemeViewGame_authorized
      (fun _ => disjUniformAccessScheme CompartmentSecretSharing.compParams7)
      (fun _ => PMF.uniformOfFintype _) (fun _ => CompartmentSecretSharing.coalitionDisjAuth0)
      (fun _ => 0) (fun _ => 1) 0 D (fun _ => rfl) (by decide)
      (by rw [disjUniformAccessScheme_access]; decide)
  rw [hadv]
  norm_num

end CslibFrontierTests.Crypto.ConcreteLinearAccessSS
