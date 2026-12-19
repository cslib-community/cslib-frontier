/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

meta import CslibFrontierResults.ResultAttr

/-!
# Prototype tests for inline `@[result ...]` and `statementHash` (RFC #18324)

Demonstrates `@[result ...]` inside a `module` file using only `meta import`, verifying proof-body
and α-renaming invariance, statement and referenced-definition sensitivity, and JSON export.
-/

namespace CslibFrontierTests.Results.ResultAttrPrototype

/-- Non-reserved attribute syntax must not shadow ordinary identifiers (`id`, `topic`, `result`). -/
public def keywordHygieneCheck (result topic sources : Nat) : Nat :=
  id (result + topic + sources)

/-- Toy non-exposed public definition referenced by the prototype theorems below. -/
public def toyDouble (n : Nat) : Nat := n + n

/-- First proof of `toyDouble x = x + x`. -/
@[result id := "proto-double-proof-a", topic := "Prototype/Tests",
  sources := [("AroraBarak09", some "§1.1", some "Toy Lemma A")]]
public theorem double_eq_add_a (x : Nat) : toyDouble x = x + x := by
  unfold toyDouble
  rfl

/-- Syntactically different proof of the α-equivalent statement (`x` renamed to `y`). -/
@[result id := "proto-double-proof-b", topic := "Prototype/Tests",
  sources := [("AroraBarak09", some "§1.1", none)]]
public theorem double_eq_add_b (y : Nat) : toyDouble y = y + y := by
  unfold toyDouble
  have h : y + y = y + y + 0 := (Nat.add_zero (y + y)).symm
  rw [h, Nat.add_zero]

/-- Distinct theorem statement referencing the same `toyDouble` definition. -/
@[result id := "proto-double-mul", topic := "Prototype/Tests", sources := []]
public theorem double_eq_mul (x : Nat) : toyDouble x = 2 * x := by
  unfold toyDouble
  omega

open Lean Meta Elab Command CslibFrontierResults in
run_cmd do
  let env ← getEnv
  let entries := inlineResultExt.getState env
  let find (s : String) : CommandElabM InlineResultEntry :=
    entries.find? (·.id == s) |>.getDM (throwError "missing `{s}`")
  let eA ← find "proto-double-proof-a"
  let eB ← find "proto-double-proof-b"
  let eMul ← find "proto-double-mul"
  unless eA.statementHash.length == 32 && eA.statementHash == eB.statementHash do
    throwError "proof/binder refactor changed hash: {eA.statementHash} vs {eB.statementHash}"
  unless eA.statementHash != eMul.statementHash do
    throwError "distinct theorem statements produced identical statementHash"
  let (hAlpha, hChanged) ← liftTermElabM <| withoutExporting do
    let some (.defnInfo d) := (← getEnv).find? ``toyDouble | throwError "missing `toyDouble`"
    let natTy := mkConst ``Nat
    let addOp := mkApp4 (mkConst ``HAdd.hAdd [0, 0, 0]) natTy natTy natTy
      (mkApp2 (mkConst ``instHAdd [0]) natTy (mkConst ``instAddNat))
    let mulOp := mkApp4 (mkConst ``HMul.hMul [0, 0, 0]) natTy natTy natTy
      (mkApp2 (mkConst ``instHMul [0]) natTy (mkConst ``instMulNat))
    let withBody (b : Expr) :=
      (({} : NameMap ConstantInfo).insert ``toyDouble (.defnInfo { d with value := b }))
    return (← computeStatementHash ``double_eq_add_a <|
        withBody (Expr.lam `k natTy (mkApp2 addOp (.bvar 0) (.bvar 0)) .default),
      ← computeStatementHash ``double_eq_add_a <|
        withBody (Expr.lam `k natTy (mkApp2 mulOp (mkRawNatLit 2) (.bvar 0)) .default))
  unless hAlpha == eA.statementHash do throwError "α-equivalent def body changed statementHash"
  unless hChanged != eA.statementHash do throwError "edited def body did not change statementHash"
  let .ok (.arr items) := Json.parse (exportResultExprHashes env)
    | throwError "exportResultExprHashes did not produce a JSON array"
  unless items.size >= 3 do throwError "expected ≥3 exported entries, got {items.size}"

end CslibFrontierTests.Results.ResultAttrPrototype
