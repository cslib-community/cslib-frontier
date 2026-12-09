/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Crypto.Protocols.UC.Norm

/-! # Tests for `uc_norm` -/

namespace CslibFrontierTests.UCNorm

open Cslib Cslib.Crypto.Protocols.UC

-- 1. `simp only [uc_norm, pmf_norm]` on abstract machines: `do`-block stepping leaves
--    `(M.handle q).run` intact.
example {ιE : Type} {E : ιE → Type} (M : Machine OracleSpec.empty E) (q : ιE)
    (p : ProbComp Bool) (f : Bool → E q → ℕ) (s : M.State) :
    Machine.closeEval (M.runFrom (do
      let b ← ProbOracleComp.sample p
      let r ← ProbOracleComp.query q
      return f b r) s) =
      p.eval.bind fun b =>
        (Machine.closeEval ((M.handle q).run s)).bind fun x =>
          PMF.pure (f b x.1, x.2) := by
  simp only [uc_norm, pmf_norm]

-- 2. `uc_norm` tactic across concrete `def`-defined state projections (`corruptRouter`,
--    `IdealFunctionality.toProtocol`) where plain `simp` fails under reducible transparency.
section ConcreteRouter

variable {n : ℕ} {In Out BackQ BackR α β γ : Type}
  (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n)) (s : F.State)

example (a : α) :
    Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (liftParty (pure a)) s) =
      PMF.pure (a, s) := by uc_norm

example (f : α → β) (p : ProbOracleComp (partySpec n In Out) α) :
    Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (liftParty (f <$> p)) s) =
      (Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (liftParty p) s)).map
        (Prod.map f _root_.id) := by uc_norm

example (sp : ProbComp α) :
    Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
      (liftParty (ProbOracleComp.sample sp)) s) = sp.eval.map (·, s) := by uc_norm

example (p : ProbOracleComp (partySpec n In Out) α)
    (k : α → ProbOracleComp (partySpec n In Out) β) :
    Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (liftParty (p >>= k)) s) =
      (Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (liftParty p) s)).bind
        fun x => Machine.closeEval
          ((corruptRouter C (F.toProtocol κ C)).runFrom (liftParty (k x.1)) x.2) := by uc_norm

-- 3. Nested `Functor.map_map` fusion across `corruptRouter` and `liftParty`.
example (f : α → β) (g : β → γ) (p : ProbOracleComp (partySpec n In Out) α) :
    (Prod.map g id <$> (Prod.map f id <$>
      (corruptRouter C (F.toProtocol κ C)).runFrom (liftParty p) s)) =
    ((fun x => (g (f x.1), x.2)) <$>
      (corruptRouter C (F.toProtocol κ C)).runFrom (liftParty p) s) := by uc_norm

-- 4. `uc_norm at h` simplifies a hypothesis with concrete `corruptRouter` state.
example (a : α) (x : α × F.State)
    (h : x ∈ (Machine.closeEval
      ((corruptRouter C (F.toProtocol κ C)).runFrom (liftParty (pure a)) s)).support) :
    x = (a, s) := by
  uc_norm at h
  exact (PMF.mem_support_pure_iff _ _).mp h

end ConcreteRouter

-- 5. `Machine.run` pulls leading embedded samples past `M.init`, and `Machine.closeProgram`
--    steps concrete `do`-blocks.
example {ιE : Type} {E : ιE → Type} (M : Machine OracleSpec.empty E) (p : ProbComp Bool)
    (k : Bool → ProbOracleComp E ℕ) :
    (M.run (ProbOracleComp.sample p >>= k)).eval =
      p.eval.bind fun b => (M.run (k b)).eval := by
  uc_norm

example (p : ProbComp Bool) (f : Bool → ℕ) :
    Machine.closeProgram (do
      let b ← ProbOracleComp.sample p
      return f b) = (p >>= fun b => pure (f b)) := by
  uc_norm

end CslibFrontierTests.UCNorm
