/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.List

/-!
# Words of bounded length

Over a finite alphabet there are finitely many words of length at most `T`
(`List.finite_length_le`). `List.wordsLe Γ T` is the finite set of these words, the range of a
finite sum over words of bounded length, and `Cslib.ForMathlib.List.instFintypeLengthLe` equips the
subtype `{xs : List α // xs.length ≤ L}` with a shared `Fintype` instance.

## Main definitions

* `List.wordsLe`: the finite set of the words of length at most `T` over a finite alphabet.
* `Cslib.ForMathlib.List.instFintypeLengthLe`: `Fintype` instance for
  `{xs : List α // xs.length ≤ L}`.
-/

public section

namespace List

/-- The finite set of the words of length at most `T` over a finite alphabet `Γ`. -/
noncomputable def wordsLe (Γ : Type*) [Finite Γ] (T : ℕ) : Finset (List Γ) :=
  (List.finite_length_le Γ T).toFinset

@[simp] theorem mem_wordsLe {Γ : Type*} [Finite Γ] {T : ℕ} {w : List Γ} :
    w ∈ wordsLe Γ T ↔ w.length ≤ T := by
  simp [wordsLe]

end List

namespace Cslib.ForMathlib.List

/-- `Fintype` instance on bounded-length lists `{xs : List α // xs.length ≤ L}`. -/
instance instFintypeLengthLe (α : Type*) [Fintype α] (L : ℕ) :
    Fintype {xs : List α // xs.length ≤ L} :=
  let e : {xs : List α // xs.length ≤ L} ≃ Σ ℓ : Fin (L + 1), Fin ℓ.val → α :=
    { toFun := fun m => ⟨⟨m.val.length, Nat.lt_succ_of_le m.property⟩, fun i => m.val.get i⟩
      invFun := fun p => ⟨List.ofFn p.2, by simp [Nat.le_of_lt_succ p.1.isLt]⟩
      left_inv := fun m => Subtype.ext (List.ofFn_get m.val)
      right_inv := fun ⟨⟨_, _⟩, f⟩ => by
        refine Sigma.ext (Fin.ext (by simp)) (Function.hfunext (by simp) fun i j hij => ?_)
        have hv : i.val = j.val := (Fin.heq_ext_iff (by simp)).mp hij
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        exact heq_of_eq (congrArg f (Fin.ext hv)) }
  Fintype.ofEquiv _ e.symm

end Cslib.ForMathlib.List
