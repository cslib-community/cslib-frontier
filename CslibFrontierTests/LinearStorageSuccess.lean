/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Linear.RangeQueries
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Quantitative adaptive linear-storage boundaries

Three blocks of four binary field elements have 4096 possible inputs. With one arbitrary
input-dependent advice bit, fewer than four probes permit success on at most 1024 inputs.
At four probes the bound becomes 2048: the first complete block changes the hidden-dimension
exponent. The programs and advice functions remain arbitrary in both regression examples.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LinearStorageSuccess

open Cslib OracleComp DataStructure.Linear

-- Three probes cannot complete a four-entry block, even when chosen adaptively.
example
    (program : Bool → OracleComp (fun _ : Fin 3 × Fin 4 => ZMod 2) (Fin 3 → ZMod 2))
    (advice : ((Fin 3 × Fin 4) → ZMod 2) → Bool)
    (hquery : ∀ h (x : (Fin 3 × Fin 4) → ZMod 2),
      (queriesWith (fun c => x c) (program h)).length ≤ 3) :
    Nat.card {x : (Fin 3 × Fin 4) → ZMod 2 //
      interpret (m := Id) (fun c => x c) (program (advice x)) = blockSums x} ≤ 1024 := by
  classical
  have h := card_blockSums_success_advice_mul_le program advice hquery
  norm_num [Nat.card_eq_fintype_card] at h ⊢
  omega

-- Reaching a complete block doubles the permitted success count.
example
    (program : Bool → OracleComp (fun _ : Fin 3 × Fin 4 => ZMod 2) (Fin 3 → ZMod 2))
    (advice : ((Fin 3 × Fin 4) → ZMod 2) → Bool)
    (hquery : ∀ h (x : (Fin 3 × Fin 4) → ZMod 2),
      (queriesWith (fun c => x c) (program h)).length ≤ 4) :
    Nat.card {x : (Fin 3 × Fin 4) → ZMod 2 //
      interpret (m := Id) (fun c => x c) (program (advice x)) = blockSums x} ≤ 2048 := by
  classical
  have h := card_blockSums_success_advice_mul_le program advice hquery
  norm_num [Nat.card_eq_fintype_card] at h ⊢
  omega

end CslibFrontierTests.LinearStorageSuccess
