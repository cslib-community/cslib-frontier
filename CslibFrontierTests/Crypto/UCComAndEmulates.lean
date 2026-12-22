/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Realize
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# External `module` Tests for Computational UC Emulation of `comAndProtocol`

Strict private `module`-mode usability and non-vacuity client exercising
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTHomomorphicCommitment/ComAnd/Realize.lean` and
`isPPT_compSim_comAndSimWord` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTHomomorphicCommitment/ComAnd/WordState.lean` on
concrete parameters:

* concrete non-trivial `ε < 1` numerical evaluation of the statistical error
  `(cap κ : ℝ≥0) * 2⁻¹ ^ κ` at `cap κ := κ` (`κ = 4` gives `1 / 4 < 1`, `κ = 10` gives
  `< 1 / 100`);
* concrete instantiation of `comAnd_emulatesOn_admissible`,
  `comAnd_emulatesOn_fHComAndWord_admissible`, `comAndWitness`, `comAndDummyWitness`,
  `comAnd_concreteEmulates`, `comAnd_concreteWitness`, `comAndSource_eligible_dummy`,
  `advantage_comAndWord_compSim_le`, `isPPT_compSim_comAndSimWord`, and `fHComAndWord_isPPT` on
  `cap := fun κ => κ`, arbitrary control port `control`, all four static corruption sets
  `C : Finset (Fin 2)` (`∅`, `{0}`, `{1}`, `{0, 1}`), and a concrete input-reading strict-PPT
  environment `Z` and deterministic strict-PPT sampler `draw`.
-/

namespace CslibFrontierTests.Crypto.UCComAndEmulates

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Non-vacuity of the concrete statistical error bound `(cap κ : ℝ≥0) * 2⁻¹ ^ κ` at `cap κ = κ`:
`4 / 16 < 1` at `κ = 4` and `10 / 1024 < 1 / 100` at `κ = 10`. -/
private example :
    ((4 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 4 < 1) ∧
      ((10 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 10 < (100 : ℝ≥0)⁻¹) := by
  norm_num

/-- External-`module` instantiation of `ComAnd.Realize` on `cap := fun κ => κ`, all four static
corruption sets `C ∈ {∅, {0}, {1}, {0, 1}}`, an explicit strict-PPT environment reading the head
bit of its auxiliary word `z`, and the deterministic `pure [true]` sampler. -/
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ
    let Z : Environment 2 HComAndInput HComAndOutput
        (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR) :=
      fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun _ => pure [true]
    let D := dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR)
    Computational.EmulatesOn hcomAndPartyPort control (comAndSource control) (comAndTarget Q R)
        (comAndProtocol cap) (fHComAnd cap).toProtocol ∧
      Computational.EmulatesOn hcomAndPartyPort control (comAndSource control) (comAndTarget Q R)
        (comAndProtocol cap) (fHComAndWord cap).toProtocol ∧
      Computational.ConcreteEmulates (comAndRuntimeSource control) (comAndRuntimeTarget control)
        (comAndProtocol cap) (fHComAnd cap).toProtocol
        (fun _ b => b) (fun κ _ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
      (fHComAndWord cap).IsPPT hcomAndPartyPort hcomAndBackPort ∧
      (compSim (comAndSimWord cap) D).IsPPT comAndIdealNetPort comAndRealNetPort ∧
      Game.Indistinguishable
        (Computational.sampled (exec (comAndProtocol cap) D C Z))
        (Computational.sampled (exec (fHComAnd cap).toProtocol (comAndSimWord cap) C Z))
        (IsPPTOn encUnary encBits) ∧
      Game.advantage
        (Computational.sampled (exec (comAndProtocol cap) D C Z) draw 4)
        (Computational.sampled (exec (fHComAnd cap).toProtocol
          (compSim (comAndSimWord cap) D) C Z) draw 4) ≤ (4 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 4 := by
  intro cap Z draw D
  have hcap : ComputableInPolyTime cap encUnary encNat := ComputableInPolyTime.unary_to_binary
  have hcapPoly : PolynomiallyBounded cap := PolynomiallyBounded.id
  have hZ : Z.IsPPT hcomAndPartyPort comAndRealNetPort := by
    have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam encBool := by
      realize_ppt
    exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hTests : (comAndSource comAndRealNetPort).Tests hcomAndPartyPort comAndRealNetPort D C Z :=
    ⟨hZ, trivial⟩
  have hdraw : IsPPTOn encUnary encBits draw := (ComputableInPolyTime.const [true]).isPPTOn
  obtain ⟨budget, _, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have wD := comAndDummyWitness hcap hcapPoly
  have wC := comAnd_concreteWitness hcap comAndRealNetPort comAndSource_eligible_dummy
  exact ⟨comAnd_emulatesOn_admissible hcap hcapPoly control,
    comAnd_emulatesOn_fHComAndWord_admissible hcap hcapPoly control,
    comAnd_concreteEmulates hcap control,
    fHComAndWord_isPPT hcap,
    isPPT_compSim_comAndSimWord hcap (steadyAdversaryAdmissible_dummy 2 comAndRealNetPort),
    wD.close C Z hTests,
    wC.bound 4 (budget 4) C Z draw ⟨trivial, Nat.zero_le _, hrun 4⟩⟩

/-- Boundary check: `cap κ = 2 ^ κ` satisfies `ComputableInPolyTime cap encUnary encNat` (so the
concrete `RuntimeBudget` witness still applies), whereas it is not `PolynomiallyBounded` and its
error bound `2 ^ κ * 2⁻¹ ^ κ` equals `1` for every `κ`. -/
private example (κ : ℕ) :
    ((2 ^ κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ = 1 := by
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

/-- Explicit check instantiating `comAndWitness` (with `comAndSource_eligible_dummy`) and
`advantage_comAndWord_compSim_le` on all four corruption sets `∅`, `{0}`, `{1}`, and `{0, 1}` with
`cap := fun κ => κ + 1`. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 1
    let D := dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR)
    let Z : Environment 2 HComAndInput HComAndOutput
        (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR) :=
      fun _ z => pure (z.headD false)
    ∀ C ∈ ([∅, {0}, {1}, {0, 1}] : List (Finset (Fin 2))),
      advantage (comAndProtocol cap) (fHComAnd cap).toProtocol D
        (compSim (comAndSimWord cap) D) C Z 5 [true, false] ≤ (6 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 5 ∧
      Computational.Close
        (exec (comAndProtocol cap) D C Z)
        (exec (fHComAnd cap).toProtocol (compSim (comAndSimWord cap) D) C Z) := by
  intro cap D Z C _
  have hcap : ComputableInPolyTime cap encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hcapPoly : PolynomiallyBounded cap := PolynomiallyBounded.id.add (.const 1)
  have hZ : Z.IsPPT hcomAndPartyPort comAndRealNetPort := by
    have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam encBool := by
      realize_ppt
    exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl
  have w := comAndWitness hcap hcapPoly comAndRealNetPort comAndSource_eligible_dummy
  exact ⟨by simpa [cap] using advantage_comAndWord_compSim_le cap D C Z 5 [true, false],
    w.close C Z ⟨hZ, trivial⟩⟩

end CslibFrontierTests.Crypto.UCComAndEmulates
