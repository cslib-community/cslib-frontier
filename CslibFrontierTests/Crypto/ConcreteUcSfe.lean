/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.SFEConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Tests for `fsfe` Privacy and Output Distinguishing

Checked finite instantiations exercising
`CslibFrontier/Crypto/Protocols/UC/SFEConcrete.lean`:
- `0`-error concrete SFE honest-input privacy on 2-party AND with genuinely corrupted party `0`
  (`C = {0}`), distinct honest inputs, and agreeing corrupted outputs
  (`fsfe_corrupt_inputs_indistinguishableWithin`) vs. the `2`-query output-distinguishing break
  (`not_fsfe_corrupt_inputs_withinQueries` at budget `q = 3 ≥ 2`) when corrupted outputs differ;
- Pre-delivery SFE privacy on 2-party XOR with `C = {0}` and differing outputs, provided
  `.deliver 0` is forbidden (`WithinPreDeliver`), together with a non-vacuity check on
  `WithinPreDeliver`.
All declarations are `private` with zero exported test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcSfe

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Concrete `0`-error SFE privacy on 2-party AND (`fun x _ => and (x 0) (x 1)`) when party `0`
is corrupted (`C = {0}`) and corrupted outputs agree (`false = false`), vs. `2`-query
distinguishing break at budget `q = 3` when corrupted outputs differ (`false ≠ true`), plus
empty-auxiliary agreement with `Game.WithinQueries`. -/
private theorem fsfe_and_privacy_and_break_test (z : ℕ → List Bool) (κ : ℕ) :
    let andFn : (Fin 2 → Bool) → Fin 2 → Bool := fun x _ => and (x 0) (x 1)
    let qWithin := fun κ' q' (P : ℕ → List Bool → _) => (P κ' (z κ')).IsQueryBounded q'
    Game.IndistinguishableWithin
        (sfeNetworkGame {0} andFn
          { inputs := fun i => some (![false, false] i), delivered := fun _ => false,
            aborted := false } z)
        (sfeNetworkGame {0} andFn
          { inputs := fun i => some (![false, true] i), delivered := fun _ => false,
            aborted := false } z)
        qWithin (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin
        (sfeNetworkGame {0} andFn
          { inputs := fun i => some (![true, false] i), delivered := fun _ => false,
            aborted := false } z)
        (sfeNetworkGame {0} andFn
          { inputs := fun i => some (![true, true] i), delivered := fun _ => false,
            aborted := false } z)
        qWithin (fun _ _ => (2⁻¹ : ℝ≥0)) := by
  intro andFn qWithin
  refine ⟨fsfe_corrupt_inputs_indistinguishableWithin {0} andFn
    (fun i hi => by
      have hi0 : i = 0 := by simpa using hi
      subst hi0; rfl)
    (fun i hi => by
      have hi0 : i = 0 := by simpa using hi
      subst hi0; rfl)
    (fun _ => false) false z qWithin, ?_⟩
  exact not_fsfe_corrupt_inputs_withinQueries (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))
    (by decide : andFn ![true, false] 0 ≠ andFn ![true, true] 0) (fun _ => false) z κ
    (q := 3) (by decide) (by norm_num)

/-- When `z = fun _ => []`, the executed-call query predicate coincides with `Game.WithinQueries`
definitionally. -/
private example :
    (fun κ' q' (P : ℕ → List Bool → ProbOracleComp
      (netSpec (RoutedNetQ 2 (SFEInput Bool) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput Bool) (SFEBackdoorReply 2))) Bool) =>
      (P κ' ((fun _ => ([] : List Bool)) κ')).IsQueryBounded q') =
      Game.WithinQueries :=
  rfl

/-- Pre-delivery SFE privacy on 2-party XOR even with `C = {0}` and differing outputs
`true ≠ false`, provided `.deliver 0` is forbidden (`WithinPreDeliver`), plus non-vacuity of
`WithinPreDeliver`. -/
private theorem fsfe_xor_predeliver_privacy_test (z : ℕ → List Bool) (κ : ℕ) :
    let xorFn : (Fin 2 → Bool) → Fin 2 → Bool := fun x _ => xor (x 0) (x 1)
    let qWithin := fun κ' q' (P : ℕ → List Bool → _) => (P κ' (z κ')).IsQueryBounded q'
    let preWithin := WithinPreDeliver {0} z qWithin
    let pollProg : ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ 2 (SFEInput Bool) (SFEBackdoor 2))
          (RoutedNetR (SFEOutput Bool) (SFEBackdoorReply 2))) Bool :=
      fun _ _ => do
        let _ ← ProbOracleComp.query
          (spec := netSpec (RoutedNetQ 2 (SFEInput Bool) (SFEBackdoor 2))
            (RoutedNetR (SFEOutput Bool) (SFEBackdoorReply 2)))
          (Sum.inr .query)
        return false
    preWithin κ 1 pollProg ∧
      ¬ preWithin κ 2 (sfeOutputDistNetProg 0 true) ∧
      Game.IndistinguishableWithin
        (sfeNetworkGame {0} xorFn
          { inputs := fun i => some (![true, false] i), delivered := fun _ => false,
            aborted := false } z)
        (sfeNetworkGame {0} xorFn
          { inputs := fun i => some (![true, true] i), delivered := fun _ => false,
            aborted := false } z)
        preWithin (fun _ _ => 0) := by
  intro xorFn qWithin preWithin pollProg
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [qWithin, pollProg]
    exact (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · dsimp only [pollProg]
    exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial)
      fun _ => OracleComp.QueriesSatisfy.pure _
  · rintro ⟨_, hq⟩
    dsimp only [sfeOutputDistNetProg, ProbOracleComp.QueriesSatisfy, ProbOracleComp.query,
      OracleComp.query] at hq
    change OracleComp.QueriesSatisfy _
      (PFunctor.FreeM.liftBind (Sum.inr (Sum.inr (SFEBackdoor.deliver (0 : Fin 2)))) _) at hq
    have h0 := (OracleComp.QueriesSatisfy.liftBind_iff.mp hq).1
    exact h0 (by decide)
  · let s₁ : SFEState 2 Bool :=
      { inputs := fun i => some (![true, false] i), delivered := fun _ => false, aborted := false }
    let s₂ : SFEState 2 Bool :=
      { inputs := fun i => some (![true, true] i), delivered := fun _ => false, aborted := false }
    exact fsfe_preDeliver_indistinguishableWithin {0} xorFn (s₁ := s₁) (s₂ := s₂)
      ⟨fun i hi => by
        fin_cases i
        · rfl
        · simp at hi,
       fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩ z qWithin

end CslibFrontierTests.Crypto.ConcreteUcSfe
