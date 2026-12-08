/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PermutationSeparation

/-!
# Tests for `PermutationSeparation`

Concrete strict-`module` checks for preimage-structured distributional permutation oracles
(`IsPreimageDistOracle`, `permPreimageLanguage`), membership in `ForwardQMAWithDistPermOracle`,
and the unconditional forward-only separation `ForwardQCMA^D ⊂ ForwardQMA^D`.
-/

namespace CslibFrontierTests.OracleQMAPermutationSeparation

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-- Concrete singleton distributional permutation oracle consisting of identity permutations. -/
public def reflDistOracle : DistPermOracle :=
  DistPermOracle.singleton fun _ => Equiv.refl _

private def flipDistOracle : DistPermOracle :=
  DistPermOracle.singleton bitFlip0

private theorem isPreimage_reflDistOracle : IsPreimageDistOracle reflDistOracle := by
  intro n hn
  left
  refine ⟨targetPrefix n, ?_, card_targetPrefix n, fun σ hσ => ?_⟩
  · have h := isYesPreimagePerm_refl (n := n) (by omega)
    simpa [IsYesPreimagePerm, preimageSet] using h
  · obtain rfl := Finset.mem_singleton.mp hσ
    ext x
    simp [mem_preimageSet]

private theorem isPreimage_flipDistOracle : IsPreimageDistOracle flipDistOracle := by
  intro n hn
  right
  intro σ hσ
  obtain rfl := Finset.mem_singleton.mp hσ
  exact isNoPreimagePerm_bitFlip0 (by omega)

/-- Concrete positive and negative membership witnesses for `permPreimageLanguage` on both YES and
NO distributional permutation oracles, including length-`< 6` and non-all-`true` boundary inputs. -/
example :
    List.replicate 6 true ∈ permPreimageLanguage reflDistOracle ∧
    List.replicate 5 true ∉ permPreimageLanguage reflDistOracle ∧
    [true, false, true, true, true, true] ∉ permPreimageLanguage reflDistOracle ∧
    List.replicate 6 true ∉ permPreimageLanguage flipDistOracle := by
  refine ⟨⟨6, le_rfl, rfl, (isPreimage_reflDistOracle 6 le_rfl).resolve_right (fun hno =>
    not_isYes_and_isNo (isYesPreimagePerm_refl (by decide))
      (hno _ (Finset.mem_singleton_self _)))⟩, ?_, ?_, ?_⟩
  · rintro ⟨n, hn, heq, _⟩
    have hlen := congrArg List.length heq
    simp only [List.length_replicate] at hlen
    omega
  · rintro ⟨n, hn, heq, _⟩
    have h1 := congrArg (fun l => l[1]?) heq
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ m => simp at h1
  · rintro ⟨n, hn, heq, hyes⟩
    have hlen := congrArg List.length heq
    simp only [List.length_replicate] at hlen
    subst hlen
    exact not_isYesDistPermAt_and_isNoDistPermAt hyes
      (fun σ hσ => (Finset.mem_singleton.mp hσ) ▸ isNoPreimagePerm_bitFlip0 (by omega))

/-- Concrete instantiation of the `ForwardQMA^D` upper bound and unconditional separation. -/
example :
    permPreimageLanguage reflDistOracle ∈
        ForwardQMAWithDistPermOracle reflDistOracle encBits ∧
      ∃ D : DistPermOracle, ∃ L : Set (List Bool),
        L ∈ ForwardQMAWithDistPermOracle D encBits ∧
        L ∉ ForwardQCMAWithDistPermOracle D encBits := by
  refine ⟨permPreimageLanguage_mem_ForwardQMAWithDistPermOracle isPreimage_reflDistOracle, ?_⟩
  obtain ⟨D, hsub, hns⟩ := exists_distPermOracle_forwardQCMA_ssubset_forwardQMA
  rw [Set.not_subset] at hns
  obtain ⟨L, hLq, hLnc⟩ := hns
  exact ⟨D, L, hLq, hLnc⟩

end CslibFrontierTests.OracleQMAPermutationSeparation
