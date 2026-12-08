/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Logics.FirstOrder.Spectrum

/-!
# Spectra: checked instances and boundaries

Concrete witnesses exercising the public spectrum API:
* positive naturals, finite sets, and cofinite subsets of `ℕ+` lie in `Spec_0(FO)`;
* `0` never belongs to any first-order spectrum (`pos_of_mem_isFOSpectrum`);
* `evenPos` lies in `IsBoundedSpectrum 2 3` (hence `Spec_2(FO)` and `Σ_1^1` spectra) but not in
  `IsBoundedAritySpectrum 1`, witnessing `Spec_0(FO) = Spec_1(FO) ⊊ Spec_2(FO)`;
* union and intersection closure (`IsFOSpectrum.union`, `IsFOSpectrum.inter`).
-/

public section

open FirstOrder Language Structure Cslib.Logic.FO

namespace CslibFrontierTests.Logics.FirstOrder.Spectrum

example : 2 ∈ evenPos ∧ 0 ∉ evenPos ∧ 3 ∉ evenPos := by
  refine ⟨⟨by decide, 1, by decide⟩, ?_, ?_⟩
  · intro h; exact Nat.lt_irrefl 0 h.1
  · rintro ⟨_, k, hk⟩; omega

example : IsBoundedAritySpectrum 0 ({1, 3} : Set ℕ) :=
  isBoundedAritySpectrum_zero_of_finite (Set.toFinite _) (by rintro n (rfl | rfl) <;> decide)

example : IsBoundedAritySpectrum 0 ({n : ℕ | 0 < n} \ {2}) :=
  compl_singleton_isBoundedAritySpectrum_zero 2

example : IsFOSpectrum (evenPos ∪ {1, 3}) ∧ IsFOSpectrum (evenPos ∩ ({n : ℕ | 0 < n} \ {2})) := by
  have heven : IsFOSpectrum evenPos := evenPos_isBoundedSpectrum.isFOSpectrum
  have hfin : IsFOSpectrum ({1, 3} : Set ℕ) :=
    (isBoundedAritySpectrum_zero_of_finite (Set.toFinite _)
      (by rintro n (rfl | rfl) <;> decide)).isFOSpectrum
  have hcofin : IsFOSpectrum ({n : ℕ | 0 < n} \ {2}) :=
    (compl_singleton_isBoundedAritySpectrum_zero 2).isFOSpectrum
  exact ⟨heven.union hfin, heven.inter hcofin⟩

example : ¬ IsFOSpectrum ({0, 2} : Set ℕ) := fun h =>
  Nat.lt_irrefl 0 (pos_of_mem_isFOSpectrum h (Set.mem_insert 0 _))

example :
    evenPos ∈ {S | IsBoundedAritySpectrum 2 S} ∧
    evenPos ∉ {S | IsBoundedAritySpectrum 1 S} ∧
    IsSigmaOneSpectrum 1 evenPos := by
  refine ⟨evenPos_isBoundedSpectrum.isBoundedAritySpectrum,
    evenPos_not_isBoundedAritySpectrum_one,
    isFOSpectrum_iff_isSigmaOneSpectrum_one.1 evenPos_isBoundedSpectrum.isFOSpectrum⟩

end CslibFrontierTests.Logics.FirstOrder.Spectrum
