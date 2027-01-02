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
# Adaptive OMDL oracle and game definitions in the Generic Group Model

This module defines the adaptive One-More Discrete Logarithm (`OMDL`) Generic Group Model oracle,
per-channel query-budget predicate, and security game (`OmdlQuery`, `OmdlOracleSpec`, `omdlAnswer`,
`runOmdlLabeled`, `omdlGroupCost`, `omdlDlogCost`, `IsOmdlBounded`, `ggmOmdlGame`).

## Main definitions

* `Cslib.Crypto.Models.GGMOneMore.OmdlQuery`, `Cslib.Crypto.Models.GGMOneMore.OmdlOracleSpec`,
  `Cslib.Crypto.Models.GGMOneMore.omdlAnswer`, `Cslib.Crypto.Models.GGMOneMore.runOmdlLabeled`:
  generic-group oracle extended with an adaptive discrete-logarithm helper channel.
* `Cslib.Crypto.Models.GGMOneMore.omdlGroupCost`, `Cslib.Crypto.Models.GGMOneMore.omdlDlogCost`,
  `Cslib.Crypto.Models.GGMOneMore.IsOmdlBounded`: separate query-budget predicates for `.group`
  and `.dlog` channels.
* `Cslib.Crypto.Models.GGMOneMore.ggmOmdlGame`: the adaptive OMDL game in the GGM.
-/

public section

namespace Cslib.Crypto.Models.GGMOneMore

open Cslib Cslib.Crypto Cslib.Crypto.GenericGroup Cslib.Probability OracleComp

/-! ### Adaptive OMDL oracle and game definitions -/

section OmdlGameDef

variable (q : ℕ) (S : Type)

/-- Queries in the adaptive One-More Discrete Logarithm (OMDL) Generic Group Model: standard
generic-group queries (`.group`) plus adaptive discrete-logarithm helper queries (`.dlog`). -/
inductive OmdlQuery where
  /-- Standard generic-group labeling or linear-combination query. -/
  | group (query : GroupQuery q S)
  /-- Adaptive discrete-logarithm helper query returning `beta` for handle `L beta`. -/
  | dlog (ℓ : S)

/-- Reply types of the adaptive OMDL oracle. -/
abbrev OmdlOracleSpec : OracleSpec (OmdlQuery q S)
  | .group query => GroupOracleSpec q S query
  | .dlog _ => Option (ZMod q)

variable {q S}

/-- The adaptive OMDL oracle determined by a labeling `L : ZMod q -> S`. -/
@[expose] noncomputable def omdlAnswer (L : ZMod q → S) :
    (query : OmdlQuery q S) → OmdlOracleSpec q S query
  | .group query => GenericGroup.answer L query
  | .dlog ℓ => Function.partialInv L ℓ

/-- Run a randomized OMDL adversary against `omdlAnswer L`. -/
@[expose] noncomputable def runOmdlLabeled {α : Type} (L : ZMod q → S)
    (prog : ProbOracleComp (OmdlOracleSpec q S) α) : PMF α :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun query => PMF.pure (omdlAnswer L query)) prog

/-- Query cost counting `1` per `.group` query and `0` per `.dlog` query. -/
@[expose] def omdlGroupCost : OmdlQuery q S → ℕ
  | .group _ => 1
  | .dlog _ => 0

/-- Query cost counting `1` per `.dlog` query and `0` per `.group` query. -/
@[expose] def omdlDlogCost : OmdlQuery q S → ℕ
  | .group _ => 0
  | .dlog _ => 1

/-- Separate per-channel query budget: at most `qG` generic-group queries and at most `qD`
adaptive discrete-logarithm helper queries on every execution path. -/
@[expose] def IsOmdlBounded {α : Type} (qG qD : ℕ)
    (prog : ProbOracleComp (OmdlOracleSpec q S) α) : Prop :=
  OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (omdlGroupCost (q := q) (S := S))) prog qG ∧
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (omdlDlogCost (q := q) (S := S))) prog qD

/-- The adaptive One-More Discrete Logarithm (OMDL) game in the Generic Group Model: draws a
uniform injective labeling `L : ZMod q -> S` and `k` uniform exponents `x : Fin k -> ZMod q`, hands
`L 1` and `fun i => L (x i)` to `A` with adaptive `.group` and `.dlog` oracle access, and returns
`true` iff `A` recovers all `k` discrete logarithms `x`. -/
@[expose] noncomputable def ggmOmdlGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)] (k : ℕ)
    (A : S → (Fin k → S) → ProbOracleComp (OmdlOracleSpec q S) (Fin k → ZMod q)) : Game := do
  let L ← PMF.uniformOfFintype (ZMod q ↪ S)
  let x ← PMF.uniformOfFintype (Fin k → ZMod q)
  let guess ← runOmdlLabeled L (A (L 1) fun i => L (x i))
  return decide (guess = x)

end OmdlGameDef

end Cslib.Crypto.Models.GGMOneMore

end
