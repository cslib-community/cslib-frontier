/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time association-list lookup

Provides `Turing.MultiTapeTM.ComputableInPolyTime.listLookup` and its `@[program_certificate]`
composition rule `Turing.MultiTapeTM.ComputableInPolyTime.listLookup_with`, certifying
`List.lookup` on a computed key and framed association list for any lawful `BEq` key type with a
readable encoding.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Looking up a key in an association list of framed key-value pairs is polynomial-time
computable whenever equality of keys is decided via an injective encoding `encK` and a
`LawfulBEq K` instance. -/
theorem listLookup {K V : Type} [BEq K] [LawfulBEq K]
    (encK : K ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : K × List (K × V) => p.2.lookup p.1)
      (encProd encK (encList (encProd encK encV))) (encOption encV) := by
  have heq : (fun p : K × List (K × V) => p.2.lookup p.1) =
      fun p : K × List (K × V) => (p.2.find? fun e => e.1 == p.1).map Prod.snd := by
    funext ⟨k, l⟩
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      by_cases heq' : kv.1 = k
      · subst heq'
        simp [List.lookup, List.find?]
      · have hb1 : (kv.1 == k) = false := beq_false_of_ne heq'
        have hb2 : (k == kv.1) = false := beq_false_of_ne (Ne.symm heq')
        simp [List.lookup, List.find?, hb1, hb2, ih]
  rw [heq]
  have hbeq : ComputableInPolyTime (fun p : (K × List (K × V)) × (K × V) => p.2.1 == p.1.1)
      (encProd (encProd encK (encList (encProd encK encV))) (encProd encK encV)) encBool := by
    have hfun : (fun p : (K × List (K × V)) × (K × V) => p.2.1 == p.1.1) =
        fun p => decide (encK p.2.1 = encK p.1.1) := by
      funext p
      exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, encK.injective.eq_iff])
    rw [hfun]
    exact decide_eq' (encoding_comp ((fst _ _).comp (snd _ _)))
      (encoding_comp ((fst _ _).comp (fst _ _)))
  have hfind := findWithInput (test := fun x e => e.1 == x.1)
    (snd encK (encList (encProd encK encV))) hbeq
  fun_prop

/-- Polynomial-time association-list lookup for computed keys and framed lists, registered as a
`@[program_certificate]` so `polytime` and `ppt` certify lazy-cache handlers directly. -/
@[program_certificate hlist]
theorem listLookup_with {γ K V : Type} [BEq K] [LawfulBEq K]
    {encIn : γ ↪ List Bool} {encK : K ↪ List Bool} {encV : V ↪ List Bool}
    {key : γ → K} {list : γ → List (K × V)}
    (hlist : ComputableInPolyTime list encIn (encList (encProd encK encV)))
    (hkey : ComputableInPolyTime key encIn encK) :
    ComputableInPolyTime (fun x => (list x).lookup (key x)) encIn (encOption encV) :=
  (listLookup encK encV).comp (hkey.prod hlist)

end Turing.MultiTapeTM.ComputableInPolyTime
