/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import Mathlib.Data.Fintype.CardEmbedding
import CslibFrontier.Languages.Probabilistic.RandomPermutation.ExtPermsCard
import CslibFrontier.Tactic.ENNRealToReal
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect

/-!
# Images of embeddings under a uniform permutation

Every injective target tuple has the same number of extensions to a permutation.
-/

public section

namespace Cslib.RandomPermutation

open Finset Cslib.Probability
open scoped ENNReal Cslib.Probability.PMF

open Classical in
/-- Over a finite type `α`, applying a uniformly random permutation to a fixed `k`-tuple of
distinct elements yields a uniformly random `k`-tuple of distinct elements. -/
theorem uniformPerm_map_embedding_eq_uniform {α : Type} [Fintype α]
    {k : ℕ} (x : Fin k ↪ α) :
    let _ : Nonempty (Fin k ↪ α) := ⟨x⟩
    (PMF.uniformOfFintype (Equiv.Perm α)).map (fun π => x.trans π.toEmbedding) =
      PMF.uniformOfFintype (Fin k ↪ α) := by
  let _ : Nonempty (Fin k ↪ α) := ⟨x⟩
  intro _
  ext e
  have hfib : (Finset.univ.filter fun π : Equiv.Perm α => x.trans π.toEmbedding = e).card =
      (extPerms (List.ofFn fun i => (x i, e i))).card := by
    rw [extPerms_ofFn_eq]
    congr 1
    ext π
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h i
      rw [← h]
      simp
    · intro h
      ext i
      simp [h i]
  have hsum := sum_card_extPerms_ofFn x
  have hconst : ∀ e' : Fin k ↪ α, (extPerms (List.ofFn fun i => (x i, e' i))).card =
      (extPerms (List.ofFn fun i => (x i, e i))).card := fun e' => card_extPerms_ofFn_eq x e' e
  simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hcard : Fintype.card (Equiv.Perm α) =
      Fintype.card (Fin k ↪ α) * #{π : Equiv.Perm α | x.trans π.toEmbedding = e} := by
    rw [hfib, Fintype.card_perm]
    exact hsum.symm
  have hn := Fintype.card_pos (α := Equiv.Perm α)
  rw [hcard] at hn
  have := Nat.pos_of_mul_pos_left hn
  ennreal_to_real
  rw [Probability.PMF.toReal_uniformOfFintype_map_apply, Finset.dens, PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
  push_cast
  field_simp

end Cslib.RandomPermutation
