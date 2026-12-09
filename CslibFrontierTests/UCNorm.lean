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

set_option linter.privateModule false
namespace CslibFrontierTests.UCNorm
open Cslib Cslib.Crypto.Protocols.UC

-- 1. Non-vacuous `uc_norm` and `uc_norm at h` across `corruptRouter` / `toProtocol` projections.
section
variable {n : ℕ} {In Out BackQ BackR α β γ : Type}
  (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n)) (s : F.State)

example (f : α → β) (g : β → γ) (sp : ProbComp α)
    (p : ProbOracleComp (partySpec n In Out) α)
    (k : α → ProbOracleComp (partySpec n In Out) β) :
    Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (liftParty (f <$> p)) s) =
      (Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (liftParty p) s)).map
        (Prod.map f _root_.id) ∧
    Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
      (liftParty (ProbOracleComp.sample sp)) s) = sp.eval.map (·, s) ∧
    Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (liftParty (p >>= k)) s) =
      (Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (liftParty p) s)).bind
        (fun y => Machine.closeEval
          ((corruptRouter C (F.toProtocol κ C)).runFrom (liftParty (k y.1)) y.2)) ∧
    (Prod.map g id <$> (Prod.map f id <$>
      (corruptRouter C (F.toProtocol κ C)).runFrom (liftParty p) s)) =
      ((fun y => (g (f y.1), y.2)) <$>
        (corruptRouter C (F.toProtocol κ C)).runFrom (liftParty p) s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals fail_if_success rfl
  all_goals uc_norm

example (sp : ProbComp α) (x : α × F.State)
    (h : x ∈ (Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
      (liftParty (ProbOracleComp.sample sp)) s)).support) :
    x ∈ (sp.eval.map (·, s)).support := by
  fail_if_success exact h
  uc_norm at h
  exact h
end

-- 2. Abstract machines, `simp only [uc_norm, pmf_norm]`, `dite` fvars, polymorphic `[...]`, and
--    adversarial checks (huge pow/shift/`let`-exp, outer `?mvar`, non-unfolding, unused hint).
@[deprecated "test" (since := "2026-01-01")]
private theorem oldAddZero (x : ℕ) : x + 0 = x := Nat.add_zero x
private def zeroArgConst : ProbOracleComp OracleSpec.empty ℕ := pure 0

example (M0 : Machine OracleSpec.empty OracleSpec.empty) (s : M0.State) (q)
    (h : M0.runFrom zeroArgConst s = q) :
    let p : ProbOracleComp OracleSpec.empty ℕ := pure 0
    M0.runFrom p s = q → M0.runFrom zeroArgConst s = q := by
  intro p hp
  fail_if_success uc_norm at h
  fail_if_success uc_norm at hp
  fail_if_success (have : ((2 ^ 10000) ^ 10000) ^ 10000 = 0 := by uc_norm)
  exact h

variable {ιE : Type} {E : ιE → Type} (M : Machine OracleSpec.empty E) (s : M.State)

example (q : ιE) (p : ProbComp Bool) (f : Bool → E q → ℕ) (k : Bool → ProbOracleComp E ℕ)
    (P : Prop) [Decidable P] (g : P → ℕ) (hl : ∀ x : ℕ, x + 0 = x) :
    Machine.closeEval (M.runFrom (do
      let b ← ProbOracleComp.sample p; let r ← ProbOracleComp.query q; return f b r) s) =
      (p.eval.bind fun b =>
        (Machine.closeEval ((M.handle q).run s)).bind fun x => PMF.pure (f b x.1, x.2)) ∧
    (M.run (ProbOracleComp.sample p >>= k)).eval = (p.eval.bind fun b => (M.run (k b)).eval) ∧
    (if h : P then Machine.closeProgram (ProbOracleComp.sample (pure (g h + 0))) else pure 0) =
      (if h : P then pure (g h) else pure 0) := by
  refine ⟨by simp only [uc_norm, pmf_norm], ?_, ?_⟩
  · fail_if_success rfl
    uc_norm
  · split_ifs with h <;> uc_norm [hl]

example (a : ℕ) :
    let k := 1000000
    (Machine.closeEval (M.runFrom (pure a) s) = PMF.pure (a, s)) ∧
    (∃ x : ℕ, (x = 0 ∨ x = 7) ∧ x = 7) ∧
    (∃ x : ℕ, (Machine.closeEval (M.runFrom (pure 1) s) = PMF.pure (x, s) ∨ x = 7) ∧ x = 7) ∧
    (PMF.pure ((((2 ^ 10000) ^ 10000) ^ 10000), s) = PMF.pure (0, s) →
      Machine.closeEval (M.runFrom (pure (((2 ^ 10000) ^ 10000) ^ 10000)) s) = PMF.pure (0, s)) ∧
    (PMF.pure (1 <<< 1000000, s) = PMF.pure (0, s) →
      Machine.closeEval (M.runFrom (pure (1 <<< 1000000)) s) = PMF.pure (0, s)) ∧
    (PMF.pure (2 ^ k, s) = PMF.pure (0, s) →
      Machine.closeEval (M.runFrom (pure (2 ^ k)) s) = PMF.pure (0, s)) := by
  intro k
  refine ⟨by uc_norm [oldAddZero], ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine ⟨?x₁, ?a₁, ?b₁⟩
    case a₁ =>
      fail_if_success (left; uc_norm)
      right
      rfl
    case b₁ => rfl
  · refine ⟨?x₂, ?a₂, ?b₂⟩
    case a₂ =>
      fail_if_success (left; uc_norm; done)
      right
      rfl
    case b₂ => rfl
  all_goals uc_norm
  all_goals exact h

end CslibFrontierTests.UCNorm
