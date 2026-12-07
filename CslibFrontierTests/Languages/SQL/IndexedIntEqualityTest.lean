/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Languages.SQL.IndexedIntEquality
meta import CslibFrontier.Languages.SQL.IndexedIntEquality
meta import Mathlib.Data.Int.Order.Basic
meta import CslibFrontier.DataStructure.BPlusTree.Lookup
meta import CslibFrontier.Languages.SQL.Value

-- This file provides importer and execution checks rather than a public test API.
set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.SQL.IndexedIntEquality

open Cslib.SQL Cslib.DataStructure

private abbrev schema : DbSchema where
  Table := Unit
  arity _ := 2
  columns _ := ![⟨none, "key", .int⟩, ⟨none, "payload", .text⟩]

private abbrev sample : Unit → List (Row 2) :=
  fun _ => [![some (.int 7), some (.text "first")], ![none, some (.text "null key")],
    ![some (.int 7), some (.text "second")], ![some (.int (-2)), some (.text "other key")],
    ![some (.int 7), some (.text "first")], ![some (.int 8), none], ![some (.int 1), none]]

private def index := buildIntEqIndex 2 0 (sample ())

private abbrev query (key : ℤ) : Query schema 2 :=
  Query.select (Expr.binary (.cmp .eq) (Expr.col 0) (Expr.lit (.int key))) (Query.table ())

private theorem sample_typed : ∀ row ∈ sample (), (row 0).HasType .int := by decide

private theorem indexedRows_eq (key : ℤ) :
    (index.lookup key).getD [] = ((query key).eval sample).toOption.getD [] := by
  rw [Query.eval_select_int_eq 2 (by decide) (S := schema) sample () 0 key sample_typed]
  rfl

-- The matching payload order is preserved, including the repeated "first" row.
example : ((index.lookup 7).getD []).map (· (1 : Fin 2)) =
    [some (.text "first"), some (.text "second"), some (.text "first")] := by
  rw [indexedRows_eq]
  decide

-- In particular, a NULL key must not be treated as integer zero.
example : (index.lookup 0).getD [] = [] := by
  rw [indexedRows_eq]
  decide

example : ((index.lookup (-2)).getD []).map (· (1 : Fin 2)) = [some (.text "other key")] := by
  rw [indexedRows_eq]
  decide

-- Four distinct keys force the degree-two index beyond a single leaf. This evaluates the
-- implementation directly, independently of the refinement theorem used above.
#guard ((index.lookup 7).getD []).map (· (1 : Fin 2)) ==
  [some (.text "first"), some (.text "second"), some (.text "first")]
#guard ((index.lookup 0).getD []).isEmpty
#guard ((index.lookup (-2)).getD []).map (· (1 : Fin 2)) == [some (.text "other key")]

-- The typing hypothesis matters: the index skips a text key but SQL reports a type error.
private abbrev wrongType : Unit → List (Row 2) := fun _ => [![some (.text "7"), none]]

example : (query 7).eval wrongType = .error .typeMismatch := rfl

#guard ((buildIntEqIndex 2 0 (wrongType ())).lookup 7).isNone

example : (query 7).eval (fun _ => []) = .ok [] := rfl

end CslibFrontierTests.SQL.IndexedIntEquality
