/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CZK
import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Probability.BitString

/-! # Checked clients of auxiliary-input computational zero knowledge

Ordinary-import `module` client exercising `selectLaw`, `HasSimulation`, `hasSimulation_const`,
`PromiseCZK`, `CZK`, `PromiseBPP_subset_PromiseCZK`, `BPP_subset_CZK`, and `CZK_subset_IP`,
including a non-triviality check that `selectLaw` separates distinguishable ensembles, an
interacting deviating verifier witness, and a membership witness for a partial promise problem
with unused instance lengths.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CZK

open Cslib Cslib.Complexity Cslib.Complexity.ComputationalZeroKnowledge
open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- `selectLaw` falls back to the point mass on `[]` at unused lengths and applies `law` at
selected pairs. -/
example (law : Bool × List Bool → PMF (List Bool)) (z : List Bool) :
    selectLaw (fun _ => (none : Option (Bool × List Bool))) law 0 = PMF.pure [] ∧
    selectLaw (fun _ => some (true, z)) law 1 = law (true, z) :=
  ⟨rfl, rfl⟩

/-- `selectLaw` does not collapse distinguishable laws: selecting a word of each length keeps
the point mass on `[]` distinguishable from uniform words of positive length. -/
example :
    ¬ NonuniformlyIndistinguishable
      (selectLaw (fun n => some (List.replicate n false, [])) fun _ => PMF.pure [])
      (selectLaw (fun n => some (List.replicate n false, [])) fun x =>
        BitString.uniformList (x.1.length + 1)) := by
  have h :
      (selectLaw (fun n => some (List.replicate n false, [])) fun x =>
        BitString.uniformList (x.1.length + 1)) =
      fun n => BitString.uniformList (n + 1) := by
    funext n
    simp only [selectLaw, Option.elim, List.length_replicate]
  rw [h]
  exact not_nonuniformlyIndistinguishable_pure_uniformList (fun _ => [])
    (Filter.Eventually.of_forall fun n => Nat.succ_pos n)

/-- Unfolding `HasSimulation` through an ordinary import on a concrete interacting verifier
(sending the auxiliary word and taking one bit of the prover's reply) yields a PPT simulator
whose `selectLaw` ensemble is nonuniformly indistinguishable from the real view. -/
example (p : Polynomial ℕ) :
    let V : Bool × List Bool → WordOracleComp Unit (List Bool) :=
      fun x => List.take 1 <$> ProbOracleComp.query ((), x.2)
    ∃ S : Bool × List Bool → ProbComp (List Bool),
      IsPPTOn (encProd encBool encBits) encBits S ∧
      ∀ select : ℕ → Option (Bool × List Bool),
        (∀ n a z, select n = some (a, z) →
          a ∈ (Set.univ : Set Bool) ∧ (encBool a).length = n ∧ z.length = p.eval n) →
        NonuniformlyIndistinguishable
          (selectLaw select fun x => zkRealView (Prover.const [true]) (V x))
          (selectLaw select fun x => ProbComp.eval (S x)) :=
  hasSimulation_const encBool Set.univ [true]
    (fun x => List.take 1 <$> ProbOracleComp.query ((), x.2))
    (IsOraclePPTOn.query_take () (.snd encBool encBits) (.const 1)) p

/-- A partial promise problem with gaps in its instance lengths (`yes = {[]}`, `no = {[true]}`)
belongs to `PromiseCZK encBits`. -/
example :
    ({ yes := {[]}, no := {[true]}, disjoint := by simp } : PromiseProblem (List Bool)) ∈
      PromiseCZK encBits := by
  apply PromiseBPP_subset_PromiseCZK encBits
  apply PromiseP_subset_PromiseBPP
  refine mem_PromiseP_iff.mpr ⟨fun w => decide (w = []), by fun_prop, ?_, ?_⟩
  · intro a ha
    simp only [Set.mem_singleton_iff] at ha
    simp [ha]
  · intro a ha
    simp only [Set.mem_singleton_iff] at ha
    simp [ha]

/-- A concrete language in `P` lies in `CZK` and hence in `IP`. -/
example : {b : Bool | b = true} ∈ CZK encBool :=
  BPP_subset_CZK encBool (P_subset_BPP (mem_P.mpr ⟨id, .id', fun _ => Iff.rfl⟩))

example : {b : Bool | b = true} ∈ IP encBool :=
  CZK_subset_IP encBool
    (BPP_subset_CZK encBool (P_subset_BPP (mem_P.mpr ⟨id, .id', fun _ => Iff.rfl⟩)))

end CslibFrontierTests.CZK
