/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearCodecPrimitives
meta import Lean.Elab.Command

/-!
# The silent encoding of options

`encSilentOption enc` encodes `none` as the empty word and `some a` as `true` followed by `enc a`.
It has the capabilities of `Turing.MultiTapeTM.OptionEncoding`.

cslib's `Cslib.Encoding.encOption` encodes `none` as `[false]` instead. #7738 makes that the
canonical encoding of options and keeps this one, under this name, where an absent value has to
write nothing, as for halting signals and silent protocol replies. Until the clients are renamed,
`encOption` is a second name of `encSilentOption`.

## Main definitions

* `Turing.MultiTapeTM.encSilentOption`: options with `none` encoded by the empty word.

## Main results

* `Turing.MultiTapeTM.list_take_succ_encSilentOption`: taking `cap + 1` bits leaves
  `encSilentOption enc opt` unchanged when every `some` payload fits within `cap` bits.
-/

namespace Turing.MultiTapeTM

universe u

variable {α : Type u}

/-- Options encoded silently: `none` as the empty word and `some a` as `true` followed by
`enc a`. -/
@[expose] public def encSilentOption (enc : α ↪ List Bool) : Option α ↪ List Bool :=
  ⟨fun o => o.elim [] (true :: enc ·), by rintro (_ | a) (_ | b) h <;> simp_all⟩

variable {enc : α ↪ List Bool}

@[simp]
public lemma encSilentOption_none : encSilentOption enc none = [] := rfl

@[simp]
public lemma encSilentOption_some (a : α) : encSilentOption enc (some a) = true :: enc a := rfl

/-- Prefix truncation of `encSilentOption enc opt` at `cap + 1` leaves the encoding unchanged
whenever every `some x` payload has encoded length at most `cap`. -/
public lemma list_take_succ_encSilentOption {cap : ℕ} {opt : Option α}
    (hopt : ∀ x, opt = some x → (enc x).length ≤ cap) :
    List.take (cap + 1) (encSilentOption enc opt) = encSilentOption enc opt := by
  refine List.take_of_length_le ?_
  cases opt with
  | none => simp [encSilentOption_none]
  | some x =>
      have hlen := hopt x rfl
      rw [encSilentOption_some, List.length_cons]
      omega

public instance : OptionEncoding enc (encSilentOption enc) where
  none_eq := rfl
  some := .of_cons_true fun _ => rfl
  getD d := .of_isEmpty_ite d (fun o ho => by cases o <;> simp_all)
    (.of_tail fun ⟨o, ho⟩ => by cases o <;> simp at ho ⊢)

/-! ### Former names

`encOption`, `encOption_none` and `encOption_some` are the former names of `encSilentOption` and
its lemmas. As with `export`, they are second names of the same constants and not declarations:
statements in the two names are identical, also to tactics such as `omega` that compare terms
syntactically. -/

run_cmd Lean.modifyEnv (Lean.addAlias · `Turing.MultiTapeTM.encOption
  `Turing.MultiTapeTM.encSilentOption)
run_cmd Lean.modifyEnv (Lean.addAlias · `Turing.MultiTapeTM.encOption_none
  `Turing.MultiTapeTM.encSilentOption_none)
run_cmd Lean.modifyEnv (Lean.addAlias · `Turing.MultiTapeTM.encOption_some
  `Turing.MultiTapeTM.encSilentOption_some)

end Turing.MultiTapeTM
