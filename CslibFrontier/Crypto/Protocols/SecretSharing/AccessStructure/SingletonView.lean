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

/-- Singleton privacy gives joint privacy for any coalition of at most one party, including
the empty coalition, when all parties have the same share type. -/
theorem viewDistOf_eq_of_card_le_one {Key Secret Party S : Type*}
    (P : PMF Key) (share : Key → Secret → Party → S)
    (J : Finset Party) (hJ : J.card ≤ 1) (m m' : Secret)
    (h : ∀ j, P.map (fun k => share k m j) = P.map (fun k => share k m' j)) :
    viewDistOf P share J m = viewDistOf P share J m' := by
  classical
  by_cases hP : Nonempty Party
  · obtain ⟨j, hj⟩ := Finset.card_le_one_iff_subset_singleton.mp hJ
    have he (s : Secret) :
        viewDistOf P share J s = (P.map (fun k => share k s j)).map (fun x (_ : J) => x) := by
      rw [viewDistOf, PMF.map_comp]
      congr 1
      funext k i
      simp only [Function.comp_apply, Finset.mem_singleton.mp (hj i.property)]
    rw [he, he, h j]
  · have he : (fun k (i : J) => share k m i) = fun k (i : J) => share k m' i := by
      funext k i
      exact (hP ⟨i.val⟩).elim
    simpa only [viewDistOf] using congrArg (fun f => P.map f) he

end Cslib.Crypto.Protocols.SecretSharing.AccessStructure
