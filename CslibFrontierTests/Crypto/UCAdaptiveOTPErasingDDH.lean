/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingDDH
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingFlags
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingMid
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingPre

/-!
# Concrete tests for `UCAdaptiveOTPChannel` DDH hybrid hop (`p = 23, q = 11`)

Behavioral boundary tests and satisfiability witnesses for `ErasingMid`, `ErasingFlags`,
`ErasingPre`, and `ErasingDDH` on the concrete prime-order Schnorr group `(p = 23, q = 11, g = 2)`
via `schnorrDecodableGroups`: ghost-flag initialization and corruption transitions (`bhMidInit`,
`bhMidHandle`), exact `Fin.val <$> ProbComp.unifFin (q - 1)` law (`eval_map_unifFinVal`),
real-to-mid equivalence (`eval_bhReal_eq_bhMid_false`), nonempty-initial-corruption equality
(`bhMid_nonempty_eq`), early-corruption event equality (`bhMid_early_true_eq`), and both concrete
zero-slack DDH bounds (`advantage_bhMid_false_true_le_ddh`, `advantage_bhReal_bhMid_true_le_ddh`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCAdaptiveOTPErasingDDH

open Cslib.Crypto Cslib.Crypto.Protocols.UC

private def d23 : SchnorrGroup.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩⟩

private abbrev constD23 : ℕ → schnorrDecodableGroups.Desc := fun _ => d23

-- Ghost-flag initialization boundary: `earlyCorrupt = false` iff `C₀ = ∅`.
example : (bhMidInit ∅).earlyCorrupt = false ∧ (bhMidInit ∅).bothHonestAtSend = false :=
  ⟨rfl, rfl⟩

example : (bhMidInit {0}).earlyCorrupt = true ∧ (bhMidInit {0}).inner.corrupted = {0} :=
  ⟨rfl, rfl⟩

-- Behavioral boundary: corrupting party `0` before `bothHonestAtSend` sets `earlyCorrupt := true`,
-- whereas corrupting after `bothHonestAtSend = true` keeps `earlyCorrupt = false`.
example :
    bhMidHandle schnorrDecodableGroups d23 false (.inr (.corrupt 0)) (bhMidInit ∅) =
      pure (.corrupt (some { current := bhViewOf 0 { corrupted := {0} }, history := none }),
        { inner := { corrupted := {0} }, earlyCorrupt := true, bothHonestAtSend := false }) := by
  simp only [bhMidHandle, bhMidInit, Finset.notMem_empty, ↓reduceIte, Finset.insert_empty,
    Bool.not_false, Bool.false_or]

example :
    let st : BHMidState := { bothHonestAtSend := true }
    bhMidHandle schnorrDecodableGroups d23 true (.inr (.corrupt 0)) st =
      pure (.corrupt (some { current := bhViewOf 0 { corrupted := {0} }, history := none }),
        { inner := { corrupted := {0} }, earlyCorrupt := false, bothHonestAtSend := true }) := by
  simp only [bhMidHandle, Finset.notMem_empty, ↓reduceIte, Finset.insert_empty,
    Bool.not_true, Bool.false_or]

-- Behavioral boundary: `bhPreHandle` delegates directly to `bhMidHandle` once `earlyCorrupt` holds.
example (a b z : ZMod (schnorrDecodableGroups.order d23)) :
    let ps : BHPreState (schnorrDecodableGroups.order d23) := ⟨a, b, z, bhMidInit {0}⟩
    bhPreHandle schnorrDecodableGroups d23 false (.inl .status) ps = pure ({0}, ps) := by
  simp only [bhPreHandle, bhMidHandle, bhMidInit, ne_eq, Finset.singleton_ne_empty,
    not_false_eq_true, decide_true, ↓reduceIte, pure_bind]

-- Concrete exponent-sampler law on `schnorrDecodableGroups.order d23` (`q = 11`).
example :
    ((Fin.val <$> ProbComp.unifFin (schnorrDecodableGroups.order d23 - 1)) : ProbComp ℕ).eval =
      (PMF.uniformOfFintype (ZMod (schnorrDecodableGroups.order d23))).map ZMod.val :=
  eval_map_unifFinVal (schnorrDecodableGroups.order d23)

-- Non-vacuity witness for `eval_bhReal_eq_bhMid_false` on `d23`.
example (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
      (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z κ z).eval =
      ((bhMidMachine schnorrDecodableGroups (constD23 κ) (C₀ κ) false).run (Z κ z)).eval :=
  eval_bhReal_eq_bhMid_false schnorrDecodableGroups constD23 C₀ Z κ z

-- Non-vacuity witness for `bhMid_nonempty_eq` at `C₀ = {0}` on `d23`.
example (prog : ProbOracleComp BHDummySpec Bool) :
    ((bhMidMachine schnorrDecodableGroups d23 {0} false).run prog).eval =
      ((bhMidMachine schnorrDecodableGroups d23 {0} true).run prog).eval :=
  bhMid_nonempty_eq schnorrDecodableGroups d23 {0} (Finset.singleton_ne_empty 0) prog

-- Non-vacuity witness for `bhMid_early_true_eq` on `d23`.
example (prog : ProbOracleComp BHDummySpec Bool) :
    ((Machine.closeEval ((bhMidMachine schnorrDecodableGroups d23 ∅ false).runFrom prog
      (bhMidInit ∅))).map fun x => (x.1, x.2.earlyCorrupt)) (true, true) =
    ((Machine.closeEval ((bhMidMachine schnorrDecodableGroups d23 ∅ true).runFrom prog
      (bhMidInit ∅))).map fun x => (x.1, x.2.earlyCorrupt)) (true, true) :=
  bhMid_early_true_eq schnorrDecodableGroups d23 prog

-- Concrete zero-slack DDH hybrid bound directly from real `bhOTPChannel` to `bhMidMachine true`.
example (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (κ : ℕ) (z : List Bool) :
    Game.advantage
        (adaptiveExec .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
          (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z κ z).eval
        ((bhMidMachine schnorrDecodableGroups (constD23 κ) (C₀ κ) true).run (Z κ z)).eval ≤
      Game.advantage
        (schnorrDecodableGroups.ddhRealGame (fun n => PMF.pure (constD23 n))
          (bhDDHDistinguisher schnorrDecodableGroups C₀ Z z) κ)
        (schnorrDecodableGroups.ddhRandomGame (fun n => PMF.pure (constD23 n))
          (bhDDHDistinguisher schnorrDecodableGroups C₀ Z z) κ) :=
  advantage_bhReal_bhMid_true_le_ddh schnorrDecodableGroups constD23 C₀ Z κ z

end CslibFrontierTests.Crypto.UCAdaptiveOTPErasingDDH
