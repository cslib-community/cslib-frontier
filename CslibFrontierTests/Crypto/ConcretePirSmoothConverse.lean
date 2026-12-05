/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Protocols.PIR.Cube
import CslibFrontier.Crypto.Protocols.PIR.SmoothConverse.Concrete

/-!
# Concrete tests for PIR smooth-code converse bounds and threshold refutations
-/

namespace Cslib.Crypto.Protocols.ConcretePirSmoothConverseTests

open Cslib.Crypto
open Cslib.Crypto.Protocols.PIR
open scoped NNReal

theorem pir_twoServer_smooth_concrete_fin4 (x : Fin 4 → Bool) (i₀ i : Fin 4) :
    Game.IndistinguishableWithin (pirServerQueryGame (twoServer (Fin 4)) false i₀)
      (pirServerQueryGame (twoServer (Fin 4)) false i)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (smoothDecodeDistGame (twoServer (Fin 4)) i₀ x i)
      (pirIdealBitGame x i)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨indistinguishableWithin_pirServerQuery_of_isPrivate (twoServer (Fin 4))
    isPrivate_twoServer false i₀ i (fun _ _ _ => True),
   indistinguishableWithin_smoothDecoder_vs_ideal_of_isCorrect (twoServer (Fin 4))
    isCorrect_twoServer isPrivate_twoServer i₀ x i (fun _ _ _ => True)⟩

theorem pir_echoQuery_and_converse_threshold_broken :
    (echoQueryPIR (Fin 5)).IsCorrect ∧
    ¬ Game.IndistinguishableWithin
        (pirServerQueryGame (echoQueryPIR (Fin 5)) () 0)
        (pirServerQueryGame (echoQueryPIR (Fin 5)) () 1)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ (∀ s i₀ i₁, Game.IndistinguishableWithin
        (pirServerQueryGame (echoQueryPIR (Fin 5)) s i₀)
        (pirServerQueryGame (echoQueryPIR (Fin 5)) s i₁)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (0 : ℝ≥0))) := by
  refine ⟨isCorrect_echoQueryPIR (Fin 5),
    not_echoQueryPIR_indistinguishableWithin_lt (by decide) (fun _ _ _ => True) 0 () trivial
      (by norm_num),
    ?_⟩
  simpa using not_pirServerQuery_indistinguishableWithin_of_card_lt (echoQueryPIR (Fin 5))
    (δ := 0) (ε := 1 / 2) le_rfl (by norm_num) (isCorrect_echoQueryPIR (Fin 5)).recovers
    (by norm_num) (fun _ _ _ => True) 0 () (fun _ => trivial)

end Cslib.Crypto.Protocols.ConcretePirSmoothConverseTests
