/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

import CslibFrontier.Computability.PCP.WrappedDeBruijn

namespace CslibFrontierTests.PCPWrappedDeBruijn

open Cslib.PCP Polynomial

local notation "P" => (X - C (1 : ZMod 2))
local notation "Q" => ((X : (ZMod 2)[X]) ^ 2)

local instance : Fact (Irreducible P) := ⟨irreducible_X_sub_C _⟩

-- The smallest payload and layer field still have two neighbors and two layers.
example : orderOf (1 : (AdjoinRoot P)ˣ) + 1 = 2 ∧
    ∃ e : ((Fin 1 → ZMod 2) × Fin (orderOf (1 : (AdjoinRoot P)ˣ) + 1)) ↪ AdjoinRoot Q,
      ∃ shift : (Fin 4 → ZMod 2) → AdjoinRoot Q,
        ∀ w i b, ∃ c : Fin 4 → ZMod 2,
          e (wrappedDeBruijnWordStep b w, i + 1) = AdjoinRoot.root Q * e (w, i) + shift c := by
  have hroot : AdjoinRoot.root P = 1 := by
    have h : AdjoinRoot.mk P ((X : (ZMod 2)[X]) - 1) = 0 := by
      rw [← C_1]
      exact AdjoinRoot.mk_self
    exact sub_eq_zero.mp (by
      simpa only [(AdjoinRoot.mk P).map_sub, AdjoinRoot.mk_X, (AdjoinRoot.mk P).map_one] using h)
  refine ⟨by rw [orderOf_one], ?_⟩
  exact exists_affine_wrappedDeBruijn_embedding
    (monic_X_sub_C (1 : ZMod 2)) (monic_X.pow 2) 0
    (by
      simp only [natDegree_X_sub_C, natDegree_pow, natDegree_X, Nat.add_zero]
      decide) (1 : (AdjoinRoot P)ˣ)
    hroot.symm

end CslibFrontierTests.PCPWrappedDeBruijn
