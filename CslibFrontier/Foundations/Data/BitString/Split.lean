/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Block

/-!
# Splitting and word-unpacking equivalences on `BitString`

Provides `BitString.unpackWordsEquiv` (`BitString (k * d) ≃ (Fin k → Fin (2 ^ d))`),
`BitString.splitTwoEquiv` (`BitString (a + b) ≃ BitString a × BitString b`), and
`BitString.splitThreeEquiv` (`BitString (a + b + c) ≃ BitString a × BitString b × BitString c`)
built from `BitString.blocksEquiv`, `BitString.equivFin`, and Mathlib's `Fin.appendEquiv`.
-/

public section

namespace Cslib.BitString

/-- Unpack a flat `BitString (k * d)` into `k` words of `d` bits. -/
abbrev unpackWordsEquiv (k d : ℕ) : BitString (k * d) ≃ (Fin k → Fin (2 ^ d)) :=
  blocksEquiv.trans (Equiv.piCongrRight fun _ => equivFin d)

/-- Split `BitString (a + b)` into `BitString a × BitString b`. -/
abbrev splitTwoEquiv (a b : ℕ) : BitString (a + b) ≃ BitString a × BitString b :=
  (Fin.appendEquiv a b).symm

@[simp] theorem splitTwoEquiv_apply_fst (a b : ℕ) (s : BitString (a + b)) (i : Fin a) :
    (splitTwoEquiv a b s).1 i = s ⟨i.val, by omega⟩ := rfl

@[simp] theorem splitTwoEquiv_apply_snd (a b : ℕ) (s : BitString (a + b)) (i : Fin b) :
    (splitTwoEquiv a b s).2 i = s ⟨a + i.val, by omega⟩ := rfl

/-- Split `BitString (a + b + c)` into three bit strings. -/
abbrev splitThreeEquiv (a b c : ℕ) :
    BitString (a + b + c) ≃ BitString a × BitString b × BitString c :=
  ((splitTwoEquiv (a + b) c).trans
    (Equiv.prodCongr (splitTwoEquiv a b) (Equiv.refl _))).trans
    (Equiv.prodAssoc _ _ _)

theorem splitThreeEquiv_apply (a b c : ℕ) (s : BitString (a + b + c)) :
    splitThreeEquiv a b c s =
      (fun i => s ⟨i.val, by omega⟩, fun i => s ⟨a + i.val, by omega⟩,
        fun i => s ⟨a + b + i.val, by omega⟩) :=
  rfl

end Cslib.BitString
