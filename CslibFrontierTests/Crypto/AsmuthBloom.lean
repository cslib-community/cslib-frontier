/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.AsmuthBloom

/-!
# Mignotte and Asmuth–Bloom CRT Secret Sharing: Concrete Instances and Witnesses

Concrete checked instances for `CslibFrontier.Crypto.Protocols.SecretSharing.AsmuthBloom`:

* `(2, 3)` Mignotte threshold sharing (`m = [5, 7, 11]`, `11 < s < 35`): exact CRT recovery from
  every pair of parties.
* `(2, 3)` Asmuth–Bloom threshold sharing (`p = 3`, `m = [5, 7, 11]`, `A = 11`): exact recovery,
  additive homomorphism below `35`, exact zero-distance privacy on `{2}` (`11 ∣ 11`), `1 / 11`
  distance bound on `{0}` (`11 % 5 = 1`), and `3 / 11` distance bound on `{1}`.
* `(3, 4)` Asmuth–Bloom threshold sharing (`p = 3`, `m = [11, 13, 17, 19]`, `A = 810`): exact
  recovery from `3`-party coalitions and statistical privacy bounds (`≤ 159 / 810` on `{2, 3}`).
* Negative witnesses showing:
  1. Mignotte sharing leaks `s % m_0` from a single share (`s = 12` vs `s = 13`).
  2. Under-threshold `t - 1` coalitions cannot uniquely recover secrets in either Mignotte
     (`s = 12` vs `s = 17` collide at party `0`) or Asmuth–Bloom (`s = 0, α = 0` vs `s = 2, α = 1`
     collide at party `0`).
-/

public section

namespace CslibFrontierTests.Crypto.AsmuthBloom

open Finset
open Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open scoped Cslib.Probability.PMF

/-! ### `(2, 3)` Mignotte (`m = [5, 7, 11]`) -/

/-- `(2, 3)` Mignotte parameters with moduli `5 < 7 < 11` (`topProd = 11 < 35 = botProd`). -/
@[expose] def mignotte23 : MignotteParams 3 where
  threshold := 2
  one_le_threshold := by decide
  threshold_le := by decide
  modulus := ![5, 7, 11]
  modulus_pos := by decide
  modulus_strictMono := by decide
  modulus_coprime := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  mignotte_gap := by decide

theorem mignotte23_bounds : mignotte23.topProd = 11 ∧ mignotte23.botProd = 35 := by decide

theorem mignotte23_reconstruct_01 :
    mignotteReconstruct mignotte23 {0, 1} (fun i => mignotteShare mignotte23 23 i.val) = 23 :=
  mignotteReconstruct_mignotteShare mignotte23 {0, 1} (by decide) 23 (by decide)

theorem mignotte23_reconstruct_12 :
    mignotteReconstruct mignotte23 {1, 2} (fun i => mignotteShare mignotte23 34 i.val) = 34 :=
  mignotteReconstruct_mignotteShare mignotte23 {1, 2} (by decide) 34 (by decide)

/-! ### `(2, 3)` Asmuth–Bloom (`p = 3`, `m = [5, 7, 11]`) -/

/-- `(2, 3)` Asmuth–Bloom parameters with `p = 3` and moduli `5 < 7 < 11` (`A = 11`). -/
@[expose] def ab23 : AsmuthBloomParams 3 where
  threshold := 2
  one_le_threshold := by decide
  threshold_le := by decide
  secretMod := 3
  secretMod_pos := by decide
  modulus := ![5, 7, 11]
  modulus_pos := by decide
  modulus_strictMono := by decide
  modulus_coprime := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  secretMod_coprime := by decide
  asmuth_bloom_cond := by decide

theorem ab23_params : ab23.topProd = 11 ∧ ab23.botProd = 35 ∧ ab23.liftBound = 11 := by
  decide

theorem ab23_reconstruct_02 (s : ZMod ab23.secretMod) (α : Fin ab23.liftBound) :
    asmuthBloomReconstruct ab23 {0, 2} (fun i => asmuthBloomShare ab23 s α i.val) = s :=
  asmuthBloomReconstruct_asmuthBloomShare ab23 {0, 2} (by decide) s α

theorem ab23_additive_hom :
    let α₁ : Fin ab23.liftBound := ⟨3, by decide⟩
    let α₂ : Fin ab23.liftBound := ⟨4, by decide⟩
    asmuthBloomReconstruct ab23 {0, 1}
        (fun i => asmuthBloomShare ab23 1 α₁ i.val + asmuthBloomShare ab23 2 α₂ i.val) =
      (0 : ZMod ab23.secretMod) := by
  have hsum :
      asmuthBloomLift ab23 1 ⟨3, by decide⟩ + asmuthBloomLift ab23 2 ⟨4, by decide⟩ <
        ab23.botProd := by
    decide
  have h := asmuthBloomReconstruct_add ab23 {0, 1} (by decide) 1 2 ⟨3, by decide⟩ ⟨4, by decide⟩
    hsum
  exact h.trans (by decide)

theorem ab23_privacy_party2_exact (s₁ s₂ : ZMod ab23.secretMod) :
    asmuthBloomShareDist ab23 {2} s₁ = asmuthBloomShareDist ab23 {2} s₂ :=
  asmuthBloomShareDist_eq_of_dvd ab23 {2} (by decide) s₁ s₂

theorem ab23_privacy_party0_le_inv (s₁ s₂ : ZMod ab23.secretMod) :
    dist (asmuthBloomShareDist ab23 {0} s₁) (asmuthBloomShareDist ab23 {0} s₂) ≤
      1 / (11 : ℝ) := by
  have h := asmuthBloom_dist_le_inv_of_mod_le_one ab23 {0} (by decide) s₁ s₂
  have hA : (ab23.liftBound : ℝ) = 11 := by
    exact_mod_cast (by decide : ab23.liftBound = 11)
  rwa [← hA]

theorem ab23_privacy_party1_le (s₁ s₂ : ZMod ab23.secretMod) :
    dist (asmuthBloomShareDist ab23 {1} s₁) (asmuthBloomShareDist ab23 {1} s₂) ≤
      3 / (11 : ℝ) := by
  have h := asmuthBloom_dist_le_min ab23 {1} s₁ s₂
  dsimp only at h
  have hmin :
      min (ab23.liftBound % ∏ i ∈ ({1} : Finset (Fin 3)), ab23.modulus i)
        ((∏ i ∈ ({1} : Finset (Fin 3)), ab23.modulus i) -
          ab23.liftBound % ∏ i ∈ ({1} : Finset (Fin 3)), ab23.modulus i) = 3 := by
    decide
  have hA : ab23.liftBound = 11 := by decide
  rw [hmin, hA] at h
  exact_mod_cast h

/-! ### `(3, 4)` Asmuth–Bloom (`p = 3`, `m = [11, 13, 17, 19]`) -/

/-- `(3, 4)` Asmuth–Bloom parameters with `p = 3` and moduli `11 < 13 < 17 < 19` (`A = 810`). -/
@[expose] def ab34 : AsmuthBloomParams 4 where
  threshold := 3
  one_le_threshold := by decide
  threshold_le := by decide
  secretMod := 3
  secretMod_pos := by decide
  modulus := ![11, 13, 17, 19]
  modulus_pos := by decide
  modulus_strictMono := by decide
  modulus_coprime := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  secretMod_coprime := by decide
  asmuth_bloom_cond := by decide

theorem ab34_params : ab34.topProd = 323 ∧ ab34.botProd = 2431 ∧ ab34.liftBound = 810 := by
  decide

theorem ab34_reconstruct_123 (s : ZMod ab34.secretMod) (α : Fin ab34.liftBound) :
    asmuthBloomReconstruct ab34 {1, 2, 3} (fun i => asmuthBloomShare ab34 s α i.val) = s :=
  asmuthBloomReconstruct_asmuthBloomShare ab34 {1, 2, 3} (by decide) s α

theorem ab34_privacy_pair23_le (s₁ s₂ : ZMod ab34.secretMod) :
    dist (asmuthBloomShareDist ab34 {2, 3} s₁) (asmuthBloomShareDist ab34 {2, 3} s₂) ≤
      159 / (810 : ℝ) ∧
      dist (asmuthBloomShareDist ab34 {2, 3} s₁) (asmuthBloomShareDist ab34 {2, 3} s₂) ≤
        1 / 2 := by
  have h1 := asmuthBloom_dist_le_min ab34 {2, 3} s₁ s₂
  dsimp only at h1
  have hmin :
      min (ab34.liftBound % ∏ i ∈ ({2, 3} : Finset (Fin 4)), ab34.modulus i)
        ((∏ i ∈ ({2, 3} : Finset (Fin 4)), ab34.modulus i) -
          ab34.liftBound % ∏ i ∈ ({2, 3} : Finset (Fin 4)), ab34.modulus i) = 159 := by
    decide
  have hA : ab34.liftBound = 810 := by decide
  rw [hmin, hA] at h1
  exact ⟨by exact_mod_cast h1,
    (asmuthBloom_dist_le_half_of_lt ab34 {2, 3} (by decide) s₁ s₂).right⟩

/-! ### Negative witnesses -/

/-- Mignotte sharing deterministically leaks `s % m_0` from party `0`'s single share
(`12 % 5 ≠ 13 % 5`). -/
theorem mignotte23_single_share_leaks :
    mignotteShare mignotte23 12 0 ≠ mignotteShare mignotte23 13 0 := by
  decide

/-- Under-threshold `t - 1 = 1` shares in `mignotte23` cannot distinguish valid secrets `12` and
`17`. -/
theorem mignotte23_under_threshold_ambiguous :
    (11 < 12 ∧ 12 < mignotte23.botProd) ∧
      (11 < 17 ∧ 17 < mignotte23.botProd) ∧
      (fun i : ({0} : Finset (Fin 3)) => mignotteShare mignotte23 12 i.val) =
        fun i : ({0} : Finset (Fin 3)) => mignotteShare mignotte23 17 i.val := by
  refine ⟨by decide, by decide, ?_⟩
  ext ⟨i, hi⟩
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  change mignotteShare mignotte23 12 0 = mignotteShare mignotte23 17 0
  decide

/-- Under-threshold `t - 1 = 1` shares in `ab23` cannot distinguish `s = 0` (`α = 0`) from `s = 2`
(`α = 1`). -/
theorem ab23_under_threshold_ambiguous :
    (fun i : ({0} : Finset (Fin 3)) =>
        asmuthBloomShare ab23 0 ⟨0, by decide⟩ i.val) =
      fun i : ({0} : Finset (Fin 3)) =>
        asmuthBloomShare ab23 2 ⟨1, by decide⟩ i.val := by
  ext ⟨i, hi⟩
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  change asmuthBloomShare ab23 0 ⟨0, by decide⟩ 0 = asmuthBloomShare ab23 2 ⟨1, by decide⟩ 0
  decide

end CslibFrontierTests.Crypto.AsmuthBloom
