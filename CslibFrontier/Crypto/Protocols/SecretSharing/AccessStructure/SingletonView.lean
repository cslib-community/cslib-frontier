/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic

/-! # Privacy for coalitions of at most one party -/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.AccessStructure

/-- For a coalition of at most one party, agreement at the parties in the coalition
implies agreement of the joint view. -/
theorem viewDistOf_eq_of_card_le_one {Key Secret Party : Type*} {Share : Party → Type*}
    (P : PMF Key) (share : Key → Secret → (j : Party) → Share j)
    (J : Finset Party) (hJ : J.card ≤ 1) (m m' : Secret)
    (h : ∀ j ∈ J, P.map (fun k => share k m j) = P.map (fun k => share k m' j)) :
    viewDistOf P share J m = viewDistOf P share J m' := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · unfold viewDistOf
    congr 1
    funext k i
    exact (Finset.notMem_empty _ i.property).elim
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp
      (le_antisymm hJ (Finset.card_pos.mpr hne))
    let lift (x : Share j) (i : ({j} : Finset Party)) : Share i.val :=
      (Finset.mem_singleton.mp i.property).symm ▸ x
    have he (s : Secret) :
        viewDistOf P share {j} s = (P.map (fun k => share k s j)).map lift := by
      rw [viewDistOf, PMF.map_comp]
      congr 1
      funext k i
      obtain ⟨i, hi⟩ := i
      obtain rfl : i = j := Finset.mem_singleton.mp hi
      rfl
    rw [he, he, h j (Finset.mem_singleton_self j)]

end Cslib.Crypto.Protocols.SecretSharing.AccessStructure
