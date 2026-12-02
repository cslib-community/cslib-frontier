/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time association-list lookup

Provides `Turing.MultiTapeTM.ComputableInPolyTime.listLookup`, certifying `List.lookup` on a
computed key and framed association list for any lawful `BEq` key type with a readable encoding.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Looking up a key in an association list of framed key-value pairs is polynomial-time
computable whenever equality of keys is decided via an injective encoding `encK` and a
`LawfulBEq K` instance. -/
theorem listLookup {K V : Type} [BEq K] [LawfulBEq K]
    (encK : K ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : K × List (K × V) => p.2.lookup p.1)
      (encPair encK (encList (encPair encK encV))) (encOption encV) := by
  simp only [List.lookup_eq_map_find?]
  have hfind := findWith
    (beq (fst encK (encPair encK encV)) (snd encK (encPair encK encV)).fst')
    (fst encK (encList (encPair encK encV))) (snd encK (encList (encPair encK encV)))
  fun_prop

end Turing.MultiTapeTM.ComputableInPolyTime
