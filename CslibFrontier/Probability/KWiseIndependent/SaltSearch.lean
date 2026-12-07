/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.KWiseIndependent.FallingMoment
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.KWiseIndependent.VarianceTail
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Collision-Free Hashing Bounds for `k`-Wise Independence

General bounds for salted intra-bucket collision-free hashing: given a salted hash function
`h : ℕ × Q → Y` and a finite bucket `S : Finset Q`, `minValidSalt h S sMax` returns the
smallest salt `s < sMax` with no distinct-key collision inside `S` (`sMax` if none exists).

## Main definitions

* `Cslib.Probability.SaltCollisionFree`: `s` avoids distinct-key collisions on `S`.
* `Cslib.Probability.minValidSalt`: smallest collision-free salt `< sMax`
  (or `sMax`).
* `Cslib.Probability.maskSaltHash`, `supMinValidSaltMasked`: bit-masked salted hash
  and subset-supremum `minValidSalt` over `Q' ⊆ B` (`2 ≤ #Q'`).

## Main results

* `Cslib.Probability.minValidSalt_le`, `saltCollisionFree_minValidSalt`,
  `minValidSalt_eq_of_first`, `minValidSalt_mono`, `minValidSalt_eq_of_scf_iff`,
  `minValidSalt_congr`.
* `Cslib.Probability.supMinValidSaltMasked_le`, `supMinValidSaltMasked_eq_of_bij`,
  `supMinValidSaltMasked_congr`.
* `Cslib.Probability.dens_minValidSalt_eq_sMax_le`: failure probability
  `(1 / 4) ^ sMax` via `VarianceTail.dens_forall_salt_exists_collision_le`.
* `Cslib.Probability.avg_minValidSalt_succ_le_two`,
  `avg_sup_minValidSalt_succ_le_add_two`: expected salt-trial bounds (`≤ 2` for a single bucket;
  `≤ #B + 2` for subset-supremum).
* `Cslib.Probability.dens_sum_log_minValidSalt_gt_le`,
  `dens_sum_log_supMinValidSalt_gt_le`: `2m`-th moment tails for sums of Elias-gamma salt
  bit-lengths across pairwise disjoint buckets.
-/

public section

namespace Cslib.Probability

open Finset Fintype
open scoped BigOperators

section Pure

variable {Q Y : Type*}

/-- Salt `s` is collision-free on finite bucket `S` under salted hash `h : ℕ × Q → Y`. -/
@[expose] def SaltCollisionFree (h : ℕ × Q → Y) (S : Finset Q) (s : ℕ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → h (s, u) ≠ h (s, v)

/-- Smallest salt `s < sMax` that is collision-free on `S`, or `sMax` if none exists. -/
@[expose] noncomputable def minValidSalt (h : ℕ × Q → Y) (S : Finset Q) (sMax : ℕ) : ℕ :=
  open Classical in
  if hex : ∃ s < sMax, SaltCollisionFree h S s then Nat.find hex else sMax

theorem minValidSalt_le (h : ℕ × Q → Y) (S : Finset Q) (sMax : ℕ) :
    minValidSalt h S sMax ≤ sMax := by
  classical
  unfold minValidSalt
  split_ifs with hex
  · exact (Nat.find_spec hex).1.le
  · exact le_rfl

theorem saltCollisionFree_minValidSalt (h : ℕ × Q → Y) (S : Finset Q) {sMax : ℕ}
    (hlt : minValidSalt h S sMax < sMax) :
    SaltCollisionFree h S (minValidSalt h S sMax) := by
  classical
  unfold minValidSalt at hlt ⊢
  split_ifs at hlt ⊢ with hex
  · exact (Nat.find_spec hex).2
  · exact absurd hlt (lt_irrefl _)

theorem minValidSalt_eq_of_first (h : ℕ × Q → Y) (S : Finset Q) {sMax s : ℕ}
    (hs : s < sMax) (hcf : SaltCollisionFree h S s)
    (hmin : ∀ t < s, ¬ SaltCollisionFree h S t) :
    minValidSalt h S sMax = s := by
  classical
  have hex : ∃ t < sMax, SaltCollisionFree h S t := ⟨s, hs, hcf⟩
  unfold minValidSalt
  simp only [hex, ↓reduceDIte]
  refine le_antisymm (Nat.find_le ⟨hs, hcf⟩) ?_
  by_contra hlt
  exact hmin _ (not_le.mp hlt) (Nat.find_spec hex).2

theorem minValidSalt_mono (h : ℕ × Q → Y) {S₁ S₂ : Finset Q}
    (hsub : S₁ ⊆ S₂) (sMax : ℕ) :
    minValidSalt h S₁ sMax ≤ minValidSalt h S₂ sMax := by
  classical
  unfold minValidSalt
  split_ifs with h1 h2 h2
  · refine Nat.find_le ⟨(Nat.find_spec h2).1, ?_⟩
    exact fun u hu v hv hne => (Nat.find_spec h2).2 u (hsub hu) v (hsub hv) hne
  · exact (Nat.find_spec h1).1.le
  · exfalso
    obtain ⟨s, hs, hcf⟩ := h2
    exact h1 ⟨s, hs, fun u hu v hv hne => hcf u (hsub hu) v (hsub hv) hne⟩
  · exact le_rfl

private theorem le_minValidSalt_iff (h : ℕ × Q → Y) (S : Finset Q) (sMax r : ℕ) :
    r ≤ minValidSalt h S sMax ↔
      r ≤ sMax ∧ ∀ s < r, ¬ SaltCollisionFree h S s := by
  classical
  unfold minValidSalt
  constructor
  · intro hr
    refine ⟨hr.trans ?_, ?_⟩
    · split_ifs with hex
      · exact (Nat.find_spec hex).1.le
      · exact le_rfl
    · intro s hs hcf
      split_ifs at hr with hex
      · have hle : Nat.find hex ≤ s :=
          Nat.find_le ⟨hs.trans_le (hr.trans (Nat.find_spec hex).1.le), hcf⟩
        exact absurd (hle.trans_lt (hs.trans_le hr)) (lt_irrefl _)
      · exact hex ⟨s, hs.trans_le hr, hcf⟩
  · rintro ⟨hr, hfail⟩
    split_ifs with hex
    · by_contra hlt
      exact hfail _ (not_le.mp hlt) (Nat.find_spec hex).2
    · exact hr

/-- Congruence for `minValidSalt` across different key and hash types whenever
`SaltCollisionFree` holds at the same salts `< sMax`. -/
theorem minValidSalt_eq_of_scf_iff {Q₁ Q₂ Y₁ Y₂ : Type*}
    {h₁ : ℕ × Q₁ → Y₁} {h₂ : ℕ × Q₂ → Y₂} {B₁ : Finset Q₁} {B₂ : Finset Q₂} {sMax : ℕ}
    (hcf : ∀ s < sMax, SaltCollisionFree h₁ B₁ s ↔ SaltCollisionFree h₂ B₂ s) :
    minValidSalt h₁ B₁ sMax = minValidSalt h₂ B₂ sMax := by
  classical
  unfold minValidSalt
  split_ifs with h1 h2 h2
  · exact le_antisymm
      (Nat.find_le ⟨(Nat.find_spec h2).1, (hcf _ (Nat.find_spec h2).1).mpr (Nat.find_spec h2).2⟩)
      (Nat.find_le ⟨(Nat.find_spec h1).1, (hcf _ (Nat.find_spec h1).1).mp (Nat.find_spec h1).2⟩)
  · exact absurd ⟨_, (Nat.find_spec h1).1, (hcf _ (Nat.find_spec h1).1).mp (Nat.find_spec h1).2⟩ h2
  · exact absurd ⟨_, (Nat.find_spec h2).1, (hcf _ (Nat.find_spec h2).1).mpr (Nat.find_spec h2).2⟩ h1
  · rfl

/-- Pointwise congruence for `minValidSalt` on the same set `S` up to `sMax`. -/
theorem minValidSalt_congr {h₁ h₂ : ℕ × Q → Y} {S : Finset Q} {sMax : ℕ}
    (heq : ∀ s < sMax, ∀ u ∈ S, h₁ (s, u) = h₂ (s, u)) :
    minValidSalt h₁ S sMax = minValidSalt h₂ S sMax :=
  minValidSalt_eq_of_scf_iff fun s hs =>
    forall₂_congr fun u hu => forall₂_congr fun v hv => forall_congr' fun _ => by
      rw [heq s hs u hu, heq s hs v hv]

/-- Bit-masked hash `h` restricted to `e` low bits in `Fin (2 ^ e)`. -/
@[expose] def maskSaltHash {Q : Type*} {b : ℕ} (e : ℕ) (h : ℕ × Q → Fin (2 ^ b)) :
    ℕ × Q → Fin (2 ^ e) :=
  fun p => maskLowBits e (h p)

/-- Supremum of `minValidSalt` over all multi-item subsets `Q' ⊆ B` (`2 ≤ #Q'`) under
cardinality-dependent bit-masking `maskSaltHash (maskExp (#Q')) h`. -/
@[expose] noncomputable def supMinValidSaltMasked {Q : Type*} {b : ℕ}
    (maskExp : ℕ → ℕ) (h : ℕ × Q → Fin (2 ^ b)) (B : Finset Q) (sMax : ℕ) : ℕ :=
  (B.powerset.filter fun Q' => 2 ≤ #Q').sup fun Q' =>
    minValidSalt (maskSaltHash (maskExp (#Q')) h) Q' sMax

theorem supMinValidSaltMasked_le {Q : Type*} {b : ℕ}
    (maskExp : ℕ → ℕ) (h : ℕ × Q → Fin (2 ^ b)) (B : Finset Q) (sMax : ℕ) :
    supMinValidSaltMasked maskExp h B sMax ≤ sMax := by
  unfold supMinValidSaltMasked
  exact Finset.sup_le fun Q' _ => minValidSalt_le _ Q' sMax

/-- Transfer `supMinValidSaltMasked` along a bijection `i : Q₁ → Q₂` between `S₁` and `S₂`
preserving `h` up to `sMax`. -/
theorem supMinValidSaltMasked_eq_of_bij {Q₁ Q₂ : Type*}
    {bExp : ℕ} (fExp : ℕ → ℕ) (h₁ : ℕ × Q₁ → Fin (2 ^ bExp)) (h₂ : ℕ × Q₂ → Fin (2 ^ bExp))
    (S₁ : Finset Q₁) (S₂ : Finset Q₂) (sMax : ℕ) (i : Q₁ → Q₂)
    (hi_mem : ∀ u ∈ S₁, i u ∈ S₂) (hi_inj : Function.Injective i)
    (hi_surj : ∀ v ∈ S₂, ∃ u ∈ S₁, i u = v)
    (hi_eq : ∀ s < sMax, ∀ u ∈ S₁, h₁ (s, u) = h₂ (s, i u)) :
    supMinValidSaltMasked fExp h₁ S₁ sMax = supMinValidSaltMasked fExp h₂ S₂ sMax := by
  classical
  have hmv (Q' : Finset Q₁) (hQ' : Q' ⊆ S₁) :
      minValidSalt (maskSaltHash (fExp (#Q')) h₁) Q' sMax =
        minValidSalt (maskSaltHash (fExp (#(Q'.image i))) h₂) (Q'.image i) sMax := by
    have hcard : #(Q'.image i) = #Q' := Finset.card_image_of_injective Q' hi_inj
    have hmask : ∀ a b : Fin (2 ^ bExp),
        (maskLowBits (fExp #Q') a = maskLowBits (fExp #Q') b) ↔
          (maskLowBits (fExp #(Q'.image i)) a = maskLowBits (fExp #(Q'.image i)) b) :=
      fun a b => by rw [hcard]
    refine minValidSalt_eq_of_scf_iff fun s hs => ⟨fun hcf x hx y hy hxy heq => ?_,
      fun hcf u hu v hv huv heq => hcf (i u) (Finset.mem_image_of_mem i hu) (i v)
        (Finset.mem_image_of_mem i hv) (fun h => huv (hi_inj h)) ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      refine hcf u hu v hv (fun h => hxy (congrArg i h)) ?_
      simp only [maskSaltHash, hi_eq s hs u (hQ' hu), hi_eq s hs v (hQ' hv)] at heq ⊢
      exact (hmask _ _).mpr heq
    · simp only [maskSaltHash, hi_eq s hs u (hQ' hu), hi_eq s hs v (hQ' hv)] at heq ⊢
      exact (hmask _ _).mp heq
  unfold supMinValidSaltMasked
  refine le_antisymm (Finset.sup_le fun Q' hQ' => ?_) (Finset.sup_le fun R hR => ?_)
  · obtain ⟨hsub, h2⟩ := Finset.mem_filter.mp hQ'
    have hsub' := Finset.mem_powerset.mp hsub
    have hmem : Q'.image i ∈ S₂.powerset.filter fun R => 2 ≤ #R := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.image_subset_iff.mpr fun u hu => hi_mem u (hsub' hu)),
        (Finset.card_image_of_injective Q' hi_inj).symm ▸ h2⟩
    exact (hmv Q' hsub').le.trans
      (Finset.le_sup (f := fun T => minValidSalt (maskSaltHash (fExp #T) h₂) T sMax) hmem)
  · obtain ⟨hsub, h2⟩ := Finset.mem_filter.mp hR
    let Q' := S₁.filter fun u => i u ∈ R
    have himg : Q'.image i = R := Finset.ext fun v =>
      ⟨fun hv => (Finset.mem_image.mp hv).elim fun _ ⟨hu, heq⟩ => heq ▸ (Finset.mem_filter.mp hu).2,
       fun hv => let ⟨u, huS, heq⟩ := hi_surj v (Finset.mem_powerset.mp hsub hv)
         Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, heq.symm ▸ hv⟩, heq⟩⟩
    have hmem : Q' ∈ S₁.powerset.filter fun T => 2 ≤ #T := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), by
        rw [← Finset.card_image_of_injective Q' hi_inj, himg]; exact h2⟩
    have heq := hmv Q' (Finset.filter_subset _ _)
    rw [himg] at heq
    exact heq.symm.le.trans
      (Finset.le_sup (f := fun T => minValidSalt (maskSaltHash (fExp #T) h₁) T sMax) hmem)

/-- Pointwise congruence for `supMinValidSaltMasked` on `B` up to `sMax`. -/
theorem supMinValidSaltMasked_congr {Q : Type*} {b : ℕ} (maskExp : ℕ → ℕ)
    {h₁ h₂ : ℕ × Q → Fin (2 ^ b)} {B : Finset Q} {sMax : ℕ}
    (heq : ∀ s < sMax, ∀ u ∈ B, h₁ (s, u) = h₂ (s, u)) :
    supMinValidSaltMasked maskExp h₁ B sMax = supMinValidSaltMasked maskExp h₂ B sMax :=
  supMinValidSaltMasked_eq_of_bij maskExp h₁ h₂ B B sMax id
    (fun _ h => h) Function.injective_id (fun v hv => ⟨v, hv, rfl⟩) heq

end Pure

section SingleBucket

/-- For any `r ≤ sMax`, the fraction of seeds in a `2 * sMax`-wise independent family for which
`r ≤ minValidSalt (H i) S sMax` is at most `((#S : ℝ) ^ 2 / |Y|) ^ r`. -/
private theorem dens_le_minValidSalt_le_ratio {ι Q Y : Type*} [Fintype ι]
    [Fintype Y] [DecidableEq Y] {sMax : ℕ} {H : ι → ℕ × Q → Y}
    (hh : IsKWiseIndependentHash (2 * sMax) (fun i (p : Fin sMax × Q) => H i (p.1.val, p.2)))
    (S : Finset Q) {r : ℕ} (hr : r ≤ sMax) :
    (dens ({i : ι | r ≤ minValidSalt (H i) S sMax} : Finset ι) : ℝ) ≤
      ((#S : ℝ) ^ 2 / Fintype.card Y) ^ r := by
  classical
  have hh_r : IsKWiseIndependentHash (2 * r)
      (fun i (p : Fin r × Q) => H i (p.1.val, p.2)) :=
    (hh.mono (Nat.mul_le_mul_left 2 hr)).comp
      (e := fun p : Fin r × Q => (⟨p.1.val, p.1.isLt.trans_le hr⟩, p.2))
      (fun _ _ h => Prod.ext (Fin.ext (by simpa using congrArg (fun q => q.1.val) h))
        (by simpa using congrArg Prod.snd h))
  have hcoll := hh_r.dens_forall_salt_exists_collision_le S
  have hsub : ({i : ι | r ≤ minValidSalt (H i) S sMax} : Finset ι) ⊆
      ({i : ι | ∀ s : Fin r, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧
        H i (s.val, u) = H i (s.val, v)} : Finset ι) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, fun s => ?_⟩
    have hfail := ((le_minValidSalt_iff (H i) S sMax r).mp hi.2).2 s.val s.isLt
    unfold SaltCollisionFree at hfail
    push Not at hfail
    exact hfail
  exact ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hsub)).trans hcoll

/-- Under `2 * sMax`-wise independence and `4 * (#S) ^ 2 ≤ |Y|`, `r ≤ minValidSalt (H i) S sMax`
holds with density at most `(1 / 4) ^ r`. -/
private theorem dens_le_minValidSalt_le {ι Q Y : Type*} [Fintype ι]
    [Fintype Y] [DecidableEq Y] {sMax : ℕ} {H : ι → ℕ × Q → Y}
    (hh : IsKWiseIndependentHash (2 * sMax) (fun i (p : Fin sMax × Q) => H i (p.1.val, p.2)))
    (S : Finset Q) (hY : 4 * (#S) ^ 2 ≤ Fintype.card Y) (hYpos : 0 < Fintype.card Y)
    {r : ℕ} (hr : r ≤ sMax) :
    (dens ({i : ι | r ≤ minValidSalt (H i) S sMax} : Finset ι) : ℝ) ≤
      ((1 : ℝ) / 4) ^ r := by
  have hrat : (#S : ℝ) ^ 2 / Fintype.card Y ≤ 1 / 4 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hYpos)]
    have hcast : (4 : ℝ) * (#S : ℝ) ^ 2 ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hY
    linarith
  exact (dens_le_minValidSalt_le_ratio hh S hr).trans
    (pow_le_pow_left₀ (by positivity) hrat r)

/-- Collision-failure density over `sMax` salts under a `2 * sMax`-wise independent family. -/
theorem dens_minValidSalt_eq_sMax_le {ι Q Y : Type*} [Fintype ι]
    [Fintype Y] [DecidableEq Y] {sMax : ℕ} {H : ι → ℕ × Q → Y}
    (hh : IsKWiseIndependentHash (2 * sMax) (fun i (p : Fin sMax × Q) => H i (p.1.val, p.2)))
    (S : Finset Q) (hY : 4 * (#S) ^ 2 ≤ Fintype.card Y) (hYpos : 0 < Fintype.card Y) :
    (dens ({i : ι | minValidSalt (H i) S sMax = sMax} : Finset ι) : ℝ) ≤
      ((1 : ℝ) / 4) ^ sMax := by
  have hsub : ({i : ι | minValidSalt (H i) S sMax = sMax} : Finset ι) ⊆
      ({i : ι | sMax ≤ minValidSalt (H i) S sMax} : Finset ι) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2.ge⟩
  exact ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hsub)).trans
    (dens_le_minValidSalt_le hh S hY hYpos le_rfl)

private theorem succ_eq_one_add_sum_ite {v sMax : ℕ} (hv : v ≤ sMax) :
    ((v + 1 : ℕ) : ℝ) = 1 + ∑ r ∈ Finset.range sMax, if r + 1 ≤ v then (1 : ℝ) else 0 := by
  have hfilt : (Finset.range sMax).filter (fun r => r + 1 ≤ v) = Finset.range v := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.sum_boole, hfilt, Finset.card_range]
  push_cast
  ring

private theorem sum_tail_offset_le {sMax M : ℕ} (f : ℕ → ℝ)
    (hf : ∀ r ∈ Finset.range sMax, f r ≤ if r < M then 1 else ((1 : ℝ) / 4) ^ (r - M + 1)) :
    ∑ r ∈ Finset.range sMax, f r ≤ (M : ℝ) + 1 := by
  refine (Finset.sum_le_sum hf).trans ?_
  by_cases hle : M ≤ sMax
  · rw [show sMax = M + (sMax - M) by omega, Finset.sum_range_add]
    have hs1 : (∑ r ∈ Finset.range M,
        if r < M then (1 : ℝ) else ((1 : ℝ) / 4) ^ (r - M + 1)) = (M : ℝ) := by
      have hcongr : (∑ r ∈ Finset.range M,
          if r < M then (1 : ℝ) else ((1 : ℝ) / 4) ^ (r - M + 1)) =
          ∑ _ ∈ Finset.range M, (1 : ℝ) :=
        Finset.sum_congr rfl fun r hr => by simp only [Finset.mem_range.mp hr, ↓reduceIte]
      rw [hcongr]
      simp [Finset.sum_const]
    have hs2 : (∑ j ∈ Finset.range (sMax - M),
        if M + j < M then (1 : ℝ) else ((1 : ℝ) / 4) ^ (M + j - M + 1)) ≤ 1 := by
      have hcongr : (∑ j ∈ Finset.range (sMax - M),
          if M + j < M then (1 : ℝ) else ((1 : ℝ) / 4) ^ (M + j - M + 1)) =
          ∑ j ∈ Finset.range (sMax - M), ((1 : ℝ) / 4) ^ (j + 1) :=
        Finset.sum_congr rfl fun j _ => by
          have hnot : ¬ M + j < M := by omega
          simp only [hnot, ↓reduceIte, show M + j - M + 1 = j + 1 by omega]
      rw [hcongr]
      calc ∑ j ∈ Finset.range (sMax - M), ((1 : ℝ) / 4) ^ (j + 1)
          = (1 / 4 : ℝ) * ∑ j ∈ Finset.range (sMax - M), ((1 : ℝ) / 4) ^ j := by
            simp_rw [pow_succ', ← Finset.mul_sum]
        _ = (1 / 4 : ℝ) * ((((1 : ℝ) / 4) ^ (sMax - M) - 1) / ((1 : ℝ) / 4 - 1)) := by
            rw [geom_sum_eq (by norm_num : ((1 : ℝ) / 4) ≠ 1)]
        _ = (1 / 3 : ℝ) * (1 - ((1 : ℝ) / 4) ^ (sMax - M)) := by ring
        _ ≤ 1 := by
            have : (0 : ℝ) ≤ ((1 : ℝ) / 4) ^ (sMax - M) := by positivity
            linarith
    linarith
  · have hcongr : (∑ r ∈ Finset.range sMax,
        if r < M then (1 : ℝ) else ((1 : ℝ) / 4) ^ (r - M + 1)) =
        ∑ _r ∈ Finset.range sMax, (1 : ℝ) :=
      Finset.sum_congr rfl fun r hr => by
        simp only [(Finset.mem_range.mp hr).trans (not_le.mp hle), ↓reduceIte]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hMs : (sMax : ℝ) ≤ (M : ℝ) := by exact_mod_cast (not_le.mp hle).le
    linarith

private theorem expect_salt_of_tail_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℕ) {sMax M : ℕ} (hv : ∀ i, v i ≤ sMax)
    (htail : ∀ r ∈ Finset.range sMax,
      𝔼 i : ι, (if r + 1 ≤ v i then (1 : ℝ) else 0) ≤
        if r < M then (1 : ℝ) else ((1 : ℝ) / 4) ^ (r - M + 1)) :
    (∑ i : ι, ((v i + 1 : ℕ) : ℝ)) / Fintype.card ι ≤ (M : ℝ) + 2 := by
  rw [← Fintype.expect_eq_sum_div_card]
  have hpt : ∀ i : ι, ((v i + 1 : ℕ) : ℝ) =
      1 + ∑ r ∈ Finset.range sMax, if r + 1 ≤ v i then (1 : ℝ) else 0 :=
    fun i => succ_eq_one_add_sum_ite (hv i)
  simp_rw [hpt]
  rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.expect_sum_comm]
  linarith [sum_tail_offset_le (fun r => 𝔼 i : ι, if r + 1 ≤ v i then (1 : ℝ) else 0) htail]

/-- Tight average `≤ 2` of `minValidSalt (H i) S sMax + 1` under `2 * sMax`-wise independence
when `4 * (#S) ^ 2 ≤ |Y|`. -/
theorem avg_minValidSalt_succ_le_two {ι Q Y : Type*} [Fintype ι]
    [Fintype Y] [DecidableEq Y] {sMax : ℕ} {H : ι → ℕ × Q → Y}
    (hh : IsKWiseIndependentHash (2 * sMax) (fun i (p : Fin sMax × Q) => H i (p.1.val, p.2)))
    (S : Finset Q) (hY : 4 * (#S) ^ 2 ≤ Fintype.card Y) (hYpos : 0 < Fintype.card Y) :
    (∑ i : ι, ((minValidSalt (H i) S sMax + 1 : ℕ) : ℝ)) / Fintype.card ι ≤ 2 := by
  have : Nonempty ι := hh.nonempty
  refine (expect_salt_of_tail_le (M := 0) (fun i => minValidSalt (H i) S sMax)
    (fun i => minValidSalt_le (H i) S sMax) fun r hr => ?_).trans_eq (by norm_num)
  simp only [Nat.not_lt_zero r, ↓reduceIte, Nat.sub_zero, Fintype.expect_boole]
  exact dens_le_minValidSalt_le hh S hY hYpos (Finset.mem_range.mp hr)

private theorem supMinValidSaltMasked_tail_le {ι Q : Type*} [Fintype ι]
    {b sMax : ℕ} {maskExp : ℕ → ℕ} {H : ι → ℕ × Q → Fin (2 ^ b)}
    (hh : IsKWiseIndependentHash (2 * sMax) (fun i (p : Fin sMax × Q) => H i (p.1.val, p.2)))
    (B : Finset Q) (hExp : ∀ m, 2 ≤ m → m ≤ #B → maskExp m ≤ b ∧ 4 * m ^ 2 ≤ 2 ^ maskExp m)
    {r : ℕ} (hr : r ∈ Finset.range sMax) (hge : #B ≤ r) :
    (𝔼 i : ι, if r + 1 ≤ supMinValidSaltMasked maskExp (H i) B sMax then (1 : ℝ) else 0) ≤
      ((1 : ℝ) / 4) ^ (r - #B + 1) := by
  classical
  let subBkts := B.powerset.filter fun Q' => 2 ≤ #Q'
  have hpt (i : ι) :
      (if r + 1 ≤ supMinValidSaltMasked maskExp (H i) B sMax then (1 : ℝ) else 0) ≤
        ∑ Q' ∈ subBkts,
          if r + 1 ≤ minValidSalt (maskSaltHash (maskExp (#Q')) (H i)) Q' sMax
          then (1 : ℝ) else 0 := by
    by_cases hle : r + 1 ≤ supMinValidSaltMasked maskExp (H i) B sMax
    · simp only [hle, ↓reduceIte]
      have hex : ∃ Q' ∈ subBkts,
          r + 1 ≤ minValidSalt (maskSaltHash (maskExp (#Q')) (H i)) Q' sMax := by
        by_contra! hnone
        exact absurd hle (not_le.mpr (Nat.lt_succ_of_le
          (Finset.sup_le fun Q' hQ' => Nat.le_of_lt_succ (hnone Q' hQ'))))
      obtain ⟨Q', hQ', hrQ⟩ := hex
      have h1 := Finset.single_le_sum (s := subBkts)
        (f := fun Q'' => if r + 1 ≤ minValidSalt (maskSaltHash (maskExp (#Q'')) (H i)) Q'' sMax
          then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hQ'
      simpa only [hrQ, ↓reduceIte] using h1
    · simp only [hle, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hterm (Q' : Finset Q) (hQ' : Q' ∈ subBkts) :
      𝔼 i : ι, (if r + 1 ≤ minValidSalt (maskSaltHash (maskExp (#Q')) (H i)) Q' sMax
        then (1 : ℝ) else 0) ≤ ((1 : ℝ) / 4) ^ (r + 1) := by
    obtain ⟨hpow, h2⟩ := Finset.mem_filter.mp hQ'
    obtain ⟨hle_b, h4m⟩ := hExp (#Q') h2 (Finset.card_le_card (Finset.mem_powerset.mp hpow))
    rw [Fintype.expect_boole]
    exact dens_le_minValidSalt_le (hh.maskLowBits hle_b) Q'
      (by simpa [Fintype.card_fin] using h4m) (by simp [Fintype.card_fin])
      (Finset.mem_range.mp hr)
  have hexp_sum : (𝔼 i : ι,
      if r + 1 ≤ supMinValidSaltMasked maskExp (H i) B sMax then (1 : ℝ) else 0) ≤
      ((2 ^ #B : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ (r + 1) :=
    calc (𝔼 i : ι, _) ≤ ∑ Q' ∈ subBkts, 𝔼 i : ι, _ :=
          (Finset.expect_le_expect fun i _ => hpt i).trans_eq
            (Finset.expect_sum_comm Finset.univ subBkts _)
      _ ≤ ∑ _Q' ∈ subBkts, ((1 : ℝ) / 4) ^ (r + 1) := Finset.sum_le_sum hterm
      _ = (#subBkts : ℝ) * ((1 : ℝ) / 4) ^ (r + 1) := by simp [Finset.sum_const]
      _ ≤ ((2 ^ #B : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ (r + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast
            (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_powerset B))
            (by positivity)
  refine hexp_sum.trans ?_
  rw [show r + 1 = #B + (r - #B + 1) by omega, pow_add, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, ← mul_pow]
  have hhalf : ((2 : ℝ) * (1 / 4)) ^ #B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hhalf (by positivity)).trans_eq (one_mul _)

/-- Under `2 * sMax`-wise independence and `4 * m ^ 2 ≤ 2 ^ maskExp m` (`maskExp m ≤ b`), the
average subset-supremum `supMinValidSaltMasked maskExp (H i) B sMax + 1` is at most `#B + 2`. -/
theorem avg_sup_minValidSalt_succ_le_add_two {ι Q : Type*} [Fintype ι]
    {b sMax : ℕ} {maskExp : ℕ → ℕ} {H : ι → ℕ × Q → Fin (2 ^ b)}
    (hh : IsKWiseIndependentHash (2 * sMax) (fun i (p : Fin sMax × Q) => H i (p.1.val, p.2)))
    (B : Finset Q) (hExp : ∀ m, 2 ≤ m → m ≤ #B → maskExp m ≤ b ∧ 4 * m ^ 2 ≤ 2 ^ maskExp m) :
    (∑ i : ι, ((supMinValidSaltMasked maskExp (H i) B sMax + 1 : ℕ) : ℝ)) /
        Fintype.card ι ≤ (#B : ℝ) + 2 := by
  have : Nonempty ι := hh.nonempty
  refine expect_salt_of_tail_le (M := #B) (fun i => supMinValidSaltMasked maskExp (H i) B sMax)
    (fun i => supMinValidSaltMasked_le maskExp (H i) B sMax) fun r hr => ?_
  split_ifs with hlt
  · rw [Fintype.expect_boole]
    exact_mod_cast Finset.dens_le_one
  · exact supMinValidSaltMasked_tail_le hh B hExp hr (not_lt.mp hlt)

end SingleBucket

section LogSums

private theorem log_succ_le_sum_ite {v D : ℕ} (hD : Nat.log 2 (v + 1) ≤ D) :
    (Nat.log 2 (v + 1) : ℝ) ≤
      ∑ r ∈ Finset.range D, if 2 ^ (r + 1) ≤ v + 1 then (1 : ℝ) else 0 := by
  set lg := Nat.log 2 (v + 1)
  have hsub : Finset.range lg ⊆ Finset.range D := Finset.range_mono hD
  calc (lg : ℝ) = ∑ _r ∈ Finset.range lg, (1 : ℝ) := by simp [Finset.sum_const]
    _ ≤ ∑ r ∈ Finset.range lg, if 2 ^ (r + 1) ≤ v + 1 then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hpow : 2 ^ (r + 1) ≤ v + 1 :=
          (Nat.pow_le_pow_right two_pos (Finset.mem_range.mp hr)).trans
            (Nat.pow_log_le_self 2 (by omega))
        simp [hpow]
    _ ≤ ∑ r ∈ Finset.range D, if 2 ^ (r + 1) ≤ v + 1 then (1 : ℝ) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> norm_num

private theorem dens_pow_succ_le_minValidSalt_le {ι Q : Type*} [Fintype ι]
    {b sMax kDeg e : ℕ} {H : ι → ℕ × Q → Fin (2 ^ b)}
    (hh : IsKWiseIndependentHash kDeg (fun i (p : Fin sMax × Q) => H i (p.1.val, p.2)))
    (S : Finset Q) (he : e ≤ b) (h4S : 4 * (#S) ^ 2 ≤ 2 ^ e)
    (hk : ∀ r, 2 ^ r ≤ sMax → 2 * 2 ^ r ≤ kDeg) (r : ℕ) :
    (dens ({i : ι | 2 ^ (r + 1) ≤ minValidSalt (maskSaltHash e (H i)) S sMax + 1} :
      Finset ι) : ℝ) ≤ ((1 : ℝ) / 2) ^ (r + 1) := by
  classical
  by_cases hcap : 2 ^ r ≤ sMax
  · have hcomp : IsKWiseIndependentHash (2 * 2 ^ r)
        (fun i (p : Fin (2 ^ r) × Q) => H i (p.1.val, p.2)) :=
      (hh.mono (hk r hcap)).comp
        (e := fun p : Fin (2 ^ r) × Q => (⟨p.1.val, p.1.isLt.trans_le hcap⟩, p.2))
        (fun _ _ h => Prod.ext (Fin.ext (by simpa using congrArg (fun q => q.1.val) h))
          (by simpa using congrArg Prod.snd h))
    have hh_r : IsKWiseIndependentHash (2 * 2 ^ r)
        (fun i (p : Fin (2 ^ r) × Q) => maskSaltHash e (H i) (p.1.val, p.2)) :=
      hcomp.maskLowBits he
    have hcoll := dens_le_minValidSalt_le hh_r S (by simpa [Fintype.card_fin] using h4S)
      (by simp [Fintype.card_fin]) (r := 2 ^ r) le_rfl
    have hsub : ({i : ι | 2 ^ (r + 1) ≤ minValidSalt (maskSaltHash e (H i)) S sMax + 1} :
        Finset ι) ⊆
        ({i : ι | 2 ^ r ≤ minValidSalt (maskSaltHash e (H i)) S (2 ^ r)} : Finset ι) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      have h2r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hle_s : 2 ^ r ≤ minValidSalt (maskSaltHash e (H i)) S sMax := by omega
      exact ⟨Finset.mem_univ _, ((le_minValidSalt_iff _ S (2 ^ r) (2 ^ r)).mpr
        ⟨le_rfl, ((le_minValidSalt_iff _ S sMax (2 ^ r)).mp hle_s).2⟩)⟩
    have hpow_le : ((1 : ℝ) / 4) ^ (2 ^ r) ≤ ((1 : ℝ) / 2) ^ (r + 1) := by
      have h2_ge : r + 1 ≤ 2 * 2 ^ r := by
        have := @Nat.lt_two_pow_self r
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        omega
      calc ((1 : ℝ) / 4) ^ (2 ^ r) = ((1 : ℝ) / 2) ^ (2 * 2 ^ r) := by
            rw [show (1 : ℝ) / 4 = ((1 : ℝ) / 2) ^ 2 by norm_num, ← pow_mul]
        _ ≤ ((1 : ℝ) / 2) ^ (r + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) h2_ge
    exact ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hsub)).trans (hcoll.trans hpow_le)
  · have hemp : ({i : ι | 2 ^ (r + 1) ≤ minValidSalt (maskSaltHash e (H i)) S sMax + 1} :
        Finset ι) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hms := minValidSalt_le (maskSaltHash e (H i)) S sMax
      have h2r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      have : sMax < 2 ^ r := not_le.mp hcap
      omega
    rw [hemp, Finset.dens_empty, NNRat.cast_zero]
    positivity

private theorem avg_log_minValidSalt_succ_le_one {ι Q : Type*} [Fintype ι]
    {b sMax kDeg D : ℕ} {H : ι → ℕ × Q → Fin (2 ^ b)}
    (hh : IsKWiseIndependentHash kDeg (fun i (p : Fin sMax × Q) => H i (p.1.val, p.2)))
    (S : Finset Q) {e : ℕ} (he : e ≤ b) (h4S : 4 * (#S) ^ 2 ≤ 2 ^ e)
    (hk : ∀ r, 2 ^ r ≤ sMax → 2 * 2 ^ r ≤ kDeg) (hD : sMax + 1 ≤ 2 ^ D) :
    𝔼 i : ι, (Nat.log 2 (minValidSalt (maskSaltHash e (H i)) S sMax + 1) : ℝ) ≤ 1 := by
  classical
  have : Nonempty ι := hh.nonempty
  have hpt (i : ι) : (Nat.log 2 (minValidSalt (maskSaltHash e (H i)) S sMax + 1) : ℝ) ≤
      ∑ r ∈ Finset.range D,
        if 2 ^ (r + 1) ≤ minValidSalt (maskSaltHash e (H i)) S sMax + 1 then (1 : ℝ) else 0 :=
    log_succ_le_sum_ite
      ((Nat.log_mono_right (Nat.add_le_add_right (minValidSalt_le _ S sMax) 1)).trans
        ((Nat.log_le_clog 2 _).trans ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hD)))
  refine (Finset.expect_le_expect fun i _ => hpt i).trans ?_
  rw [Finset.expect_sum_comm]
  simp_rw [Fintype.expect_boole]
  calc ∑ r ∈ Finset.range D, (dens _ : ℝ)
      ≤ ∑ r ∈ Finset.range D, ((1 : ℝ) / 2) ^ (r + 1) :=
        Finset.sum_le_sum fun r _ => dens_pow_succ_le_minValidSalt_le hh S he h4S hk r
    _ = (1 / 2 : ℝ) * ∑ r ∈ Finset.range D, ((1 : ℝ) / 2) ^ r := by
        simp_rw [pow_succ' ((1 : ℝ) / 2), ← Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le D) (by norm_num)
    _ = 1 := by ring

private theorem dens_sum_log_restrict_gt_le {ι Q β : Type*} [Fintype ι]
    {b sMax m cap kDeg D : ℕ} (hm : 1 ≤ m) (hD_pos : 0 < D) (hsD : sMax + 1 ≤ 2 ^ D)
    {H : ι → ℕ × Q → Fin (2 ^ b)}
    (hh : IsKWiseIndependentHash kDeg (fun i (p : Fin sMax × Q) => H i (p.1.val, p.2)))
    (hk : 2 * m * (sMax * cap) ≤ kDeg)
    (I : Finset β) (S : β → Finset Q) (hS_cap : ∀ j ∈ I, #(S j) ≤ cap)
    (hS_disj : (I : Set β).PairwiseDisjoint S)
    (fn : ∀ j : β, (↥((Finset.univ : Finset (Fin sMax)) ×ˢ S j) → Fin (2 ^ b)) → ℕ)
    (hfn_le : ∀ j ∈ I, ∀ ρ, fn j ρ ≤ sMax)
    {μ a : ℝ} (hmean : ∑ j ∈ I, (𝔼 i : ι, (Nat.log 2 (fn j
      (((Finset.univ : Finset (Fin sMax)) ×ˢ S j).restrict
        (fun p => H i (p.1.val, p.2))) + 1) : ℝ)) ≤ μ * (D : ℝ))
    (hmμ : 2 * (m : ℝ) ≤ 3 * μ) (ha : 0 < a) :
    (dens ({i : ι | (μ + a) * (D : ℝ) < ∑ j ∈ I, (Nat.log 2 (fn j
      (((Finset.univ : Finset (Fin sMax)) ×ˢ S j).restrict
        (fun p => H i (p.1.val, p.2))) + 1) : ℝ)} : Finset ι) : ℝ) ≤
      2 * (3 * (m : ℝ) * μ / a ^ 2) ^ m := by
  classical
  have : Nonempty ι := hh.nonempty
  have : Nonempty (Fin (2 ^ b)) := ⟨⟨0, Nat.two_pow_pos b⟩⟩
  let B (j : β) : Finset (Fin sMax × Q) := (Finset.univ : Finset (Fin sMax)) ×ˢ S j
  have hB_card : ∀ j ∈ I, #(B j) ≤ sMax * cap := fun j hj => by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left sMax (hS_cap j hj)
  have hB_disj : (I : Set β).Pairwise fun j₁ j₂ => Disjoint (B j₁) (B j₂) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.disjoint_left]
    rintro ⟨_, u⟩ hu₁ hu₂
    exact Finset.disjoint_left.mp (hS_disj hj₁ hj₂ hne)
      (Finset.mem_product.mp hu₁).2 (Finset.mem_product.mp hu₂).2
  let D_r : ℝ := (D : ℝ)
  have hD_r : 0 < D_r := Nat.cast_pos.mpr hD_pos
  let score (j : β) (ρ : B j → Fin (2 ^ b)) : ℝ := (Nat.log 2 (fn j ρ + 1) : ℝ) / D_r
  have hscore_Icc : ∀ j ∈ I, ∀ ρ, score j ρ ∈ Set.Icc 0 1 := fun j hj ρ => by
    refine ⟨by positivity, (div_le_one hD_r).mpr ?_⟩
    dsimp only [D_r]
    exact_mod_cast (Nat.log_mono_right (Nat.add_le_add_right (hfn_le j hj ρ) 1)).trans
      ((Nat.log_le_clog 2 _).trans ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hsD))
  have hmean_sc : ∑ j ∈ I, (𝔼 i : ι, score j ((B j).restrict fun p => H i (p.1.val, p.2))) ≤ μ := by
    have heq (j : β) : (𝔼 i : ι, score j ((B j).restrict fun p => H i (p.1.val, p.2))) =
        (𝔼 i : ι,
          (Nat.log 2 (fn j ((B j).restrict fun p => H i (p.1.val, p.2)) + 1) : ℝ)) / D_r := by
      simp_rw [score, div_eq_mul_inv, ← Finset.expect_mul]
    simp_rw [heq, ← Finset.sum_div]
    exact (div_le_iff₀ hD_r).mpr hmean
  have hconc := dens_abs_sum_restrict_sub_expect_le hm hh hk I B hB_card hB_disj score hscore_Icc
    hmean_sc hmμ ha
  refine ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens fun i hi => ?_)).trans hconc
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [Finset.sum_sub_distrib]
  have hgt : μ + a < ∑ j ∈ I, score j ((B j).restrict fun p => H i (p.1.val, p.2)) := by
    dsimp only [score]
    rw [← Finset.sum_div, lt_div_iff₀ hD_r]
    exact hi.2
  exact (by linarith [hmean_sc] : a ≤ _).trans (le_abs_self _)

private def restrictBucketSalt {Q : Type*} [DecidableEq Q] {b sMax : ℕ}
    (S : Finset Q) (e : ℕ)
    (ρ : ↥((Finset.univ : Finset (Fin sMax)) ×ˢ S) → Fin (2 ^ b)) : ℕ × Q → Fin (2 ^ e) :=
  fun p =>
    if hs : p.1 < sMax then
      if hu : p.2 ∈ S then
        maskLowBits e (ρ ⟨(⟨p.1, hs⟩, p.2), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩⟩)
      else ⟨0, Nat.two_pow_pos e⟩
    else ⟨0, Nat.two_pow_pos e⟩

private theorem restrictBucketSalt_eq {Q : Type*} [DecidableEq Q] {b sMax : ℕ}
    (S : Finset Q) (e : ℕ) (h : ℕ × Q → Fin (2 ^ b)) :
    minValidSalt (restrictBucketSalt S e
      (((Finset.univ : Finset (Fin sMax)) ×ˢ S).restrict (fun p => h (p.1.val, p.2)))) S sMax =
      minValidSalt (maskSaltHash e h) S sMax := by
  refine minValidSalt_congr fun s hs u hu => ?_
  simp only [restrictBucketSalt, hs, ↓reduceDIte, hu, maskSaltHash, Finset.restrict_def]

/-- Moment-based density bound for `∑ j ∈ I, Nat.log 2 (minValidSalt ... (S j) sMax + 1)`
across pairwise disjoint buckets `S j` of cardinality `≤ cap`. -/
theorem dens_sum_log_minValidSalt_gt_le {ι Q β : Type*} [Fintype ι]
    {b sMax m cap kDeg D : ℕ} (hm : 1 ≤ m) (hD_pos : 0 < D) (hsD : sMax + 1 ≤ 2 ^ D)
    {maskExp : ℕ → ℕ} {H : ι → ℕ × Q → Fin (2 ^ b)}
    (hh : IsKWiseIndependentHash kDeg (fun i (p : Fin sMax × Q) => H i (p.1.val, p.2)))
    (hk : 2 * m * (sMax * cap) ≤ kDeg) (hcap_pos : 1 ≤ cap)
    (I : Finset β) (S : β → Finset Q) (hS_cap : ∀ j ∈ I, #(S j) ≤ cap)
    (hS_disj : (I : Set β).PairwiseDisjoint S)
    (hExp : ∀ j ∈ I, maskExp (#(S j)) ≤ b ∧ 4 * (#(S j)) ^ 2 ≤ 2 ^ maskExp (#(S j)))
    {μ a : ℝ} (hI_le : (#I : ℝ) ≤ μ * (D : ℝ))
    (hmμ : 2 * (m : ℝ) ≤ 3 * μ) (ha : 0 < a) :
    (dens ({i : ι | (μ + a) * (D : ℝ) < ∑ j ∈ I,
      (Nat.log 2 (minValidSalt (maskSaltHash (maskExp (#(S j))) (H i)) (S j) sMax + 1) : ℝ)} :
      Finset ι) : ℝ) ≤ 2 * (3 * (m : ℝ) * μ / a ^ 2) ^ m := by
  classical
  let fn (j : β) (ρ : ↥((Finset.univ : Finset (Fin sMax)) ×ˢ S j) → Fin (2 ^ b)) : ℕ :=
    minValidSalt (restrictBucketSalt (S j) (maskExp (#(S j))) ρ) (S j) sMax
  have hfn_eq (j : β) (i : ι) :
      fn j (((Finset.univ : Finset (Fin sMax)) ×ˢ S j).restrict (fun p => H i (p.1.val, p.2))) =
        minValidSalt (maskSaltHash (maskExp (#(S j))) (H i)) (S j) sMax :=
    restrictBucketSalt_eq (S j) (maskExp (#(S j))) (H i)
  have hk_r : ∀ r, 2 ^ r ≤ sMax → 2 * 2 ^ r ≤ kDeg := fun r hr =>
    (Nat.mul_le_mul_left 2 hr).trans ((calc
      2 * sMax = 2 * 1 * (sMax * 1) := by ring
      _ ≤ 2 * m * (sMax * cap) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) (Nat.mul_le_mul_left sMax hcap_pos)).trans hk)
  have hmean : ∑ j ∈ I, (𝔼 i : ι, (Nat.log 2 (fn j
      (((Finset.univ : Finset (Fin sMax)) ×ˢ S j).restrict
        (fun p => H i (p.1.val, p.2))) + 1) : ℝ)) ≤ μ * (D : ℝ) := by
    have hper (j : β) (hj : j ∈ I) :
        (𝔼 i : ι, (Nat.log 2 (fn j (((Finset.univ : Finset (Fin sMax)) ×ˢ S j).restrict
          (fun p => H i (p.1.val, p.2))) + 1) : ℝ)) ≤ 1 := by
      simp_rw [hfn_eq j]
      exact avg_log_minValidSalt_succ_le_one hh (S j) (hExp j hj).1 (hExp j hj).2 hk_r hsD
    exact (Finset.sum_le_sum hper).trans (by simpa [Finset.sum_const] using hI_le)
  have hd := dens_sum_log_restrict_gt_le hm hD_pos hsD hh hk I S hS_cap hS_disj fn
    (fun j _ _ => minValidSalt_le _ (S j) sMax) hmean hmμ ha
  refine hd.trans_eq' (congrArg (NNRat.cast : ℚ≥0 → ℝ) (congrArg Finset.dens ?_))
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfn_eq]

private noncomputable def supBucketSalt {Q : Type*} [DecidableEq Q] {b sMax : ℕ}
    (maskExp : ℕ → ℕ) (B : Finset Q)
    (ρ : ↥((Finset.univ : Finset (Fin sMax)) ×ˢ B) → Fin (2 ^ b)) : ℕ :=
  (B.powerset.filter fun Q' => 2 ≤ #Q').sup fun Q' =>
    minValidSalt (restrictBucketSalt B (maskExp (#Q')) ρ) Q' sMax

private theorem supBucketSalt_eq {Q : Type*} [DecidableEq Q] {b sMax : ℕ} (maskExp : ℕ → ℕ)
    (B : Finset Q) (h : ℕ × Q → Fin (2 ^ b)) :
    supBucketSalt maskExp B
      (((Finset.univ : Finset (Fin sMax)) ×ˢ B).restrict (fun p => h (p.1.val, p.2))) =
      supMinValidSaltMasked maskExp h B sMax := by
  unfold supBucketSalt supMinValidSaltMasked
  refine Finset.sup_congr rfl fun Q' hQ' => minValidSalt_congr fun s hs u hu => ?_
  have hsub : Q' ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hQ').1
  simp only [restrictBucketSalt, hs, ↓reduceDIte, hsub hu, Finset.restrict_def, maskSaltHash]

/-- Moment-based density bound for
`∑ j ∈ I, Nat.log 2 (supMinValidSaltMasked maskExp (H i) (S j) sMax + 1)` across pairwise
disjoint buckets `S j` of cardinality `≤ cap`. -/
theorem dens_sum_log_supMinValidSalt_gt_le {ι Q β : Type*} [Fintype ι]
    {b sMax m cap kDeg D : ℕ} (hm : 1 ≤ m) (hD_pos : 0 < D) (hsD : sMax + 1 ≤ 2 ^ D)
    {maskExp : ℕ → ℕ} {H : ι → ℕ × Q → Fin (2 ^ b)}
    (hh : IsKWiseIndependentHash kDeg (fun i (p : Fin sMax × Q) => H i (p.1.val, p.2)))
    (hk : 2 * m * (sMax * cap) ≤ kDeg) (hcap_pos : 1 ≤ cap)
    (I : Finset β) (S : β → Finset Q) (hS_cap : ∀ j ∈ I, #(S j) ≤ cap)
    (hS_disj : (I : Set β).PairwiseDisjoint S)
    (hExp : ∀ m', 2 ≤ m' → m' ≤ cap → maskExp m' ≤ b ∧ 4 * m' ^ 2 ≤ 2 ^ maskExp m')
    {μ a : ℝ} (hI_le : ∑ j ∈ I, ((#(S j) : ℝ) + 1) ≤ μ * (D : ℝ))
    (hmμ : 2 * (m : ℝ) ≤ 3 * μ) (ha : 0 < a) :
    (dens ({i : ι | (μ + a) * (D : ℝ) < ∑ j ∈ I,
      (Nat.log 2 (supMinValidSaltMasked maskExp (H i) (S j) sMax + 1) : ℝ)} :
      Finset ι) : ℝ) ≤ 2 * (3 * (m : ℝ) * μ / a ^ 2) ^ m := by
  classical
  have hk_2s : 2 * sMax ≤ kDeg := (calc
    2 * sMax = 2 * 1 * (sMax * 1) := by ring
    _ ≤ 2 * m * (sMax * cap) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) (Nat.mul_le_mul_left sMax hcap_pos)).trans hk
  have hmean : ∑ j ∈ I, (𝔼 i : ι, (Nat.log 2 (supBucketSalt maskExp (S j)
      (((Finset.univ : Finset (Fin sMax)) ×ˢ S j).restrict
        (fun p => H i (p.1.val, p.2))) + 1) : ℝ)) ≤ μ * (D : ℝ) := by
    have hper (j : β) (hj : j ∈ I) :
        (𝔼 i : ι, (Nat.log 2 (supBucketSalt maskExp (S j)
          (((Finset.univ : Finset (Fin sMax)) ×ˢ S j).restrict
            (fun p => H i (p.1.val, p.2))) + 1) : ℝ)) ≤ (#(S j) : ℝ) + 1 := by
      simp_rw [supBucketSalt_eq]
      have hsup := avg_sup_minValidSalt_succ_le_add_two (hh.mono hk_2s) (S j)
        fun m' hm2 hmS => hExp m' hm2 (hmS.trans (hS_cap j hj))
      rw [← Fintype.expect_eq_sum_div_card] at hsup
      have hlog_add : (𝔼 i : ι, (Nat.log 2
          (supMinValidSaltMasked maskExp (H i) (S j) sMax + 1) : ℝ)) + 1 ≤
          𝔼 i : ι, ((supMinValidSaltMasked maskExp (H i) (S j) sMax + 1 : ℕ) : ℝ) := by
        have : Nonempty ι := hh.nonempty
        rw [← Fintype.expect_const (ι := ι) (1 : ℝ), ← Finset.expect_add_distrib]
        exact Finset.expect_le_expect fun i _ => by
          exact_mod_cast Nat.log_lt_self 2 (Nat.succ_ne_zero _)
      linarith
    exact (Finset.sum_le_sum hper).trans hI_le
  have hd := dens_sum_log_restrict_gt_le hm hD_pos hsD hh hk I S hS_cap hS_disj
    (fun j => supBucketSalt maskExp (S j))
    (fun j _ ρ => by
      unfold supBucketSalt
      exact Finset.sup_le fun Q' _ => minValidSalt_le _ Q' sMax) hmean hmμ ha
  refine hd.trans_eq' (congrArg (NNRat.cast : ℚ≥0 → ℝ) (congrArg Finset.dens ?_))
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, supBucketSalt_eq]

end LogSums

end Cslib.Probability
