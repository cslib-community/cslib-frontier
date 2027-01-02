/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GenericGroup.Basic
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Adaptive One-More Gap-DH oracle and game definitions in the Generic Group Model

This module defines the adaptive One-More Gap Diffie-Hellman (`OMGapDH`) Generic Group Model
oracle, per-channel query-budget predicates, and security game (`OmGapDhQuery`,
`OmGapDhOracleSpec`, `omGapDhAnswer`, `runOmGapDhLabeled`, `omGapDhGroupCost`, `omGapDhDdhCost`,
`omGapDhEvalCost`, `IsOmGapDhBounded`, `ggmOmGapDhGame`).

## Main definitions

* `Cslib.Crypto.Models.GGMOneMore.OmGapDhQuery`, `Cslib.Crypto.Models.GGMOneMore.OmGapDhOracleSpec`,
  `Cslib.Crypto.Models.GGMOneMore.omGapDhAnswer`,
  `Cslib.Crypto.Models.GGMOneMore.runOmGapDhLabeled`: generic-group oracle extended with full
  3-element DDH and adaptive DH-evaluation helper channels.
* `Cslib.Crypto.Models.GGMOneMore.omGapDhGroupCost`,
  `Cslib.Crypto.Models.GGMOneMore.omGapDhDdhCost`,
  `Cslib.Crypto.Models.GGMOneMore.omGapDhEvalCost`,
  `Cslib.Crypto.Models.GGMOneMore.IsOmGapDhBounded`: separate per-channel query budgets.
* `Cslib.Crypto.Models.GGMOneMore.ggmOmGapDhGame`: the adaptive One-More Gap-DH game in the GGM.
-/

public section

namespace Cslib.Crypto.Models.GGMOneMore

open Cslib Cslib.Crypto Cslib.Crypto.GenericGroup Cslib.Probability OracleComp

/-! ### Adaptive One-More Gap-DH oracle and game definitions -/

section GapDhGameDef

variable (q : ℕ) (S : Type)

/-- Queries in the adaptive One-More Gap Diffie-Hellman (OMGapDH) Generic Group Model: standard
generic-group queries (`.group`), full 3-element DDH queries (`.ddh`), and adaptive DH-evaluation
helper queries (`.dhEval`). -/
inductive OmGapDhQuery where
  /-- Standard generic-group labeling or linear-combination query. -/
  | group (query : GroupQuery q S)
  /-- Full 3-element DDH query testing `beta3 = beta1 * beta2`. -/
  | ddh (ℓ₁ ℓ₂ ℓ₃ : S)
  /-- Adaptive DH-evaluation helper query mapping `L beta` to `some (L (sk * beta))`. -/
  | dhEval (ℓ : S)

/-- Reply types of the adaptive One-More Gap-DH oracle. -/
abbrev OmGapDhOracleSpec : OracleSpec (OmGapDhQuery q S)
  | .group query => GroupOracleSpec q S query
  | .ddh _ _ _ => Bool
  | .dhEval _ => Option S

variable {q S}

/-- The adaptive One-More Gap-DH oracle determined by labeling `L : ZMod q -> S` and secret key
`sk : ZMod q`. -/
@[expose] noncomputable def omGapDhAnswer (L : ZMod q → S) (sk : ZMod q) :
    (query : OmGapDhQuery q S) → OmGapDhOracleSpec q S query
  | .group query => GenericGroup.answer L query
  | .ddh ℓ₁ ℓ₂ ℓ₃ =>
      match Function.partialInv L ℓ₁, Function.partialInv L ℓ₂, Function.partialInv L ℓ₃ with
      | some β₁, some β₂, some β₃ => decide (β₃ = β₁ * β₂)
      | _, _, _ => false
  | .dhEval ℓ => (Function.partialInv L ℓ).map fun β => L (sk * β)

/-- Run a randomized One-More Gap-DH adversary against `omGapDhAnswer L sk`. -/
@[expose] noncomputable def runOmGapDhLabeled {α : Type} (L : ZMod q → S) (sk : ZMod q)
    (prog : ProbOracleComp (OmGapDhOracleSpec q S) α) : PMF α :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun query => PMF.pure (omGapDhAnswer L sk query))
    prog

/-- Query cost counting `1` per `.group` query. -/
@[expose] def omGapDhGroupCost : OmGapDhQuery q S → ℕ
  | .group _ => 1
  | _ => 0

/-- Query cost counting `1` per `.ddh` query. -/
@[expose] def omGapDhDdhCost : OmGapDhQuery q S → ℕ
  | .ddh _ _ _ => 1
  | _ => 0

/-- Query cost counting `1` per `.dhEval` query. -/
@[expose] def omGapDhEvalCost : OmGapDhQuery q S → ℕ
  | .dhEval _ => 1
  | _ => 0

/-- Separate per-channel query budget: at most `qG` generic-group queries, `qDDH` DDH queries, and
`qD` adaptive DH-evaluation helper queries on every execution path. -/
@[expose] def IsOmGapDhBounded {α : Type} (qG qDDH qD : ℕ)
    (prog : ProbOracleComp (OmGapDhOracleSpec q S) α) : Prop :=
  OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (omGapDhGroupCost (q := q) (S := S))) prog qG ∧
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (omGapDhDdhCost (q := q) (S := S))) prog qDDH ∧
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (omGapDhEvalCost (q := q) (S := S))) prog qD

/-- The adaptive One-More Gap Diffie-Hellman (`OMGapDH`) game in the Generic Group Model: draws a
uniform injective labeling `L : ZMod q -> S`, uniform `sk : ZMod q`, and `k` uniform challenges
`x : Fin k -> ZMod q`, gives `A` `(L 1, L sk, fun i => L (x i))` with adaptive `.group`, `.ddh`,
and `.dhEval` access, and accepts iff `A` outputs strictly more than `qD` claims with pairwise
distinct challenge indices and valid DH values `w = L (sk * x j)`. -/
@[expose] noncomputable def ggmOmGapDhGame [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] (k qD : ℕ)
    (A : S → S → (Fin k → S) → ProbOracleComp (OmGapDhOracleSpec q S) (List (Fin k × S))) :
    Game := do
  let L ← PMF.uniformOfFintype (ZMod q ↪ S)
  let sk ← PMF.uniformOfFintype (ZMod q)
  let x ← PMF.uniformOfFintype (Fin k → ZMod q)
  let claims ← runOmGapDhLabeled L sk (A (L 1) (L sk) fun i => L (x i))
  return decide (qD < claims.length ∧ (claims.map Prod.fst).Nodup ∧
    ∀ p ∈ claims, p.2 = L (sk * x p.1))

end GapDhGameDef

end Cslib.Crypto.Models.GGMOneMore

end
