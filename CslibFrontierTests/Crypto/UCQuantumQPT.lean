/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Predicates
import CslibFrontier.Tactic.PolyTime

/-!
# The input and initialization conditions for uniform quantum UC environments

The same program reads its first input bit with either initial state.
Only the zero-initialized version meets the uniform certificate.
-/

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

example (b : Bool) :
    let reader : QEnvironmentOn (fun _ (_ : Empty) => Empty) OracleSpec.empty :=
      { Reg := fun _ => Fin 1
        init := fun _ _ => basis fun _ => b
        prog := fun _ z => pure (z.headD false) }
    reader.IsQPT WordInterface.empty (cardS := fun _ _ => 0) (fun _ q => q.elim) ↔ b = false := by
  intro reader
  constructor
  · rintro ⟨_, _, _, h⟩
    cases b with
    | false => rfl
    | true =>
      have he : basis (fun _ : Fin 1 => true) = basis (fun _ => false) := h 0 []
      let z : (Fin 1 → Bool) × Unit := (fun _ => false, ())
      have hz := congrArg (fun s => s.density z z) he
      simp [basis, pureState_apply, ket_apply, z, funext_iff] at hz
  · rintro rfl
    refine ⟨fun _ => Fin.valEmbedding, ?_, fun _ _ => OracleComp.QueriesSatisfy.pure _,
      fun _ _ => rfl⟩
    have h : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
      polytime
    exact h.isOraclePPTOn

end Cslib.Crypto.Protocols.UC.Quantum
