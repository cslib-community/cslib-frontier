/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.GenericRAM.SparseMemory.Basic

/-! # Sparse memory from indexed lists

`tabulateFrom` assigns consecutive addresses to the entries of a list.
`read_tabulateFrom` specifies the readback, including addresses outside the list.
-/

@[expose] public section

namespace Cslib.GenericRAM.SparseMemory

/-- The sparse table of a list, keyed by position from an offset. -/
def tabulateFrom {V : Type} (i : ℕ) : List V → SparseMemory ℕ V
  | [] => ∅
  | v :: l => (tabulateFrom (i + 1) l).insert i v

theorem read_tabulateFrom {V : Type} (default : V) (l : List V) (i a : ℕ) :
    read default a (tabulateFrom i l) =
      if a < i then default else l.getD (a - i) default := by
  induction l generalizing i with
  | nil => simp [tabulateFrom]
  | cons v l ih =>
    have upd := congrFun (read_insert default i v (tabulateFrom (i + 1) l)) a
    change read default a ((tabulateFrom (i + 1) l).insert i v) = _
    rw [upd, Function.update_apply, ih]
    by_cases h : a = i
    · subst h
      simp
    · rw [ite_eq_right h]
      by_cases lt : a < i
      · rw [ite_eq_left lt, ite_eq_left (Nat.lt_succ_of_lt lt)]
      · obtain ⟨k, hk⟩ : ∃ k, a - i = k + 1 := ⟨a - i - 1, by omega⟩
        have next : a - (i + 1) = k := by omega
        rw [ite_eq_right lt, ite_eq_right (by omega), next, hk, List.getD_cons_succ]

end Cslib.GenericRAM.SparseMemory
