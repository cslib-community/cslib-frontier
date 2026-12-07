/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.AuxPDA.SurfaceRadix

/-! Concrete checks for `CslibFrontier.Computability.Machines.AuxPDA.SurfaceRadix`. -/

public section

namespace CslibFrontierTests.Computability.Machines.AuxPDA.SurfaceRadix

open Cslib Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.AuxPDA Turing.AuxPDA.SurfaceRadix

/-- One-step accepting `AuxPDA` with no work tapes and empty stack alphabet. -/
@[expose] def trivialAcceptAuxPDA : AuxPDA 0 Bool Empty Unit where
  q₀ := ()
  Tr _ _ _ _ act := act = ⟨⟨.zero, Fin.elim0, some true, none⟩, .stay⟩

example : 1 ≤ surfBound 1 2 2 5 3 :=
  surfBound_pos 1 2 2 5 3

example : 7 ≤ surfBound 1 2 2 5 3 :=
  input_add_two_le_surfBound 1 2 2 5 3

example : startSurfID trivialAcceptAuxPDA 3 1 < surfBound 0 1 0 3 1 := by
  simpa using startSurfID_lt trivialAcceptAuxPDA 3 1

example :
    ∃ K : ℕ, ∀ n,
      Nat.size (surfBound 1 2 2 n (1 * (Nat.log2 n + 1))) ≤ K * (Nat.log 2 n + 1) :=
  size_poly_le_mul_log (polynomiallyBounded_surfBound 1 2 2 1)

example : ∃ K : ℕ, ∀ n, roundsForSize (4 * (2 * (n + 1) ^ 3) + 3) ≤ K * (Nat.log 2 n + 1) :=
  rounds_le_mul_log 2 3

private theorem trivialAccept_runsInSpace (w : List Bool) :
    trivialAcceptAuxPDA.RunsInSpace w 0 := fun p => by
  simp [AuxPDA.ComputationPath.space, AuxPDA.RunPath.space]

private theorem trivialAccept_accepts (w : List Bool) :
    trivialAcceptAuxPDA.Accepts w := by
  let act : AuxPDA.Action 0 Bool Empty Unit := ⟨⟨.zero, Fin.elim0, some true, none⟩, .stay⟩
  let c₀ := trivialAcceptAuxPDA.initCfg w
  let c₁ : AuxPDA.Cfg 0 Bool Empty Unit w := ⟨act.tape.apply c₀.tapes, []⟩
  have hstep : (c₀, c₁) ∈ trivialAcceptAuxPDA.stepRel w :=
    ⟨act, rfl, rfl⟩
  let p : trivialAcceptAuxPDA.RunPath w :=
    { length := 1
      toFun := ![c₀, c₁]
      step := fun i => by fin_cases i; exact hstep }
  exact ⟨⟨p, rfl⟩, rfl, rfl⟩

example (w : List Bool) :
    let M' := trivialAcceptAuxPDA.withEmptyStackHalt
    let S := surfBound 0 (Fintype.card (Option Unit)) (Fintype.card Empty) w.length 0
    ∃ v : Fin S,
      acceptSurfBool (k := 0) (StackSym := Empty) (State' := Option Unit) w.length 0 v.val =
          true ∧
        Nonempty (RealTree
          (fun a b => staySurfBool M' w.length 0 a.val b.val
            (w.getD (surfQueryIdx (k := 0) (StackSym := Empty) (State' := Option Unit)
              w.length 0 a.val) false) = true)
          (fun a a' b' b => pushPopSurfBool M' w.length 0 a.val a'.val b'.val b.val
            (w.getD (surfQueryIdx (k := 0) (StackSym := Empty) (State' := Option Unit)
              w.length 0 a.val) false)
            (w.getD (surfQueryIdx (k := 0) (StackSym := Empty) (State' := Option Unit)
              w.length 0 b'.val) false) = true)
          ⟨startSurfID M' w.length 0, startSurfID_lt M' w.length 0⟩ v) :=
  (auxPDA_accepts_iff_exists_packedRealTree trivialAcceptAuxPDA w
    (trivialAccept_runsInSpace w)).mp (trivialAccept_accepts w)

end CslibFrontierTests.Computability.Machines.AuxPDA.SurfaceRadix
