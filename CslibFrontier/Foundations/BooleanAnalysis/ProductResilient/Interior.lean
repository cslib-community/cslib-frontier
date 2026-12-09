/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.ProductResilient.Defs
import CslibFrontier.Foundations.BooleanAnalysis.FourierDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case analysis for interior product `(k - 2)`-resilient Boolean functions

Provides the four coordinate-bias support cases (`|S| ≥ 3`, `|S| = 2`, `|S| = 1`, `|S| = 0`)
for the open-cube `(0, 1)^k` classification of product `(k - 2)`-resilient `k`-variable Boolean
functions (`k ≥ 3`).

## Main results

* `Cslib.BitString.eq_const_xor_parityOn_of_pivotal`: Boolean functions whose pivotal coordinates
  are exactly `S` are affine parities `c ^^ parityOn S`.
* `Cslib.BitString.interior_card_ge_three_absurd`: eliminates `3 ≤ |S|` via 2-face parity
  contradictions.
* `Cslib.BitString.interior_card_two_npn`: identifies `|S| = 2` with
  `NpnEquiv · (goldreichPred2 k)`.
* `Cslib.BitString.interior_card_one_npn`, `Cslib.BitString.interior_card_zero_npn`: identify
  `|S| = 1` and `|S| = 0` with `NpnEquiv · (parity k)` or `NpnEquiv · (paddedParity k)`.
* `Cslib.BitString.isProductResilient_interior_iff_npn`: open-cube `(0, 1)^k` NPN
  classification for all `k ≥ 3`.
-/

public section

namespace Cslib.BitString

open Finset Cslib.Probability.PMF
open scoped BigOperators unitInterval

/-- A Boolean function whose pivotal coordinates are identically `S` equals `h 0 ^^ parityOn S`.
-/
theorem eq_const_xor_parityOn_of_pivotal {k : ℕ} (S : Finset (Fin k))
    {h : BitString k → Bool}
    (hpiv : ∀ i ∈ S, ∀ z : BitString k,
      h (Function.update z i false) ≠ h (Function.update z i true))
    (hconst : ∀ i ∉ S, ∀ z : BitString k,
      h (Function.update z i false) = h (Function.update z i true)) :
    ∀ z : BitString k, h z = (h (fun _ => false) ^^ parityOn S z) := by
  have hind : ∀ (m : ℕ) (z : BitString k),
      (univ.filter fun i : Fin k => z i = true).card = m →
        h z = (h (fun _ => false) ^^ parityOn S z) := by
    intro m
    induction m with
    | zero =>
      intro z hz
      have hzero : z = fun _ => false := by
        funext i
        by_contra hne
        have htrue : z i = true := Bool.eq_true_of_not_eq_false hne
        have hpos : 0 < (univ.filter fun i : Fin k => z i = true).card :=
          card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, htrue⟩⟩
        omega
      subst hzero
      have hp0 : parityOn S (fun _ => false) = false := by simp [parityOn]
      simp [hp0]
    | succ m ih =>
      intro z hz
      have hne : (univ.filter fun i : Fin k => z i = true).Nonempty :=
        card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      have hzi : z i = true := (mem_filter.mp hi).2
      let z' : BitString k := Function.update z i false
      have hz'_card : (univ.filter fun j : Fin k => z' j = true).card = m := by
        have heq :
            (univ.filter fun j : Fin k => z' j = true) =
              (univ.filter fun j : Fin k => z j = true).erase i := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [z']
          · simp [z', hji, Function.update_of_ne]
        rw [heq, card_erase_of_mem hi]
        omega
      have hih := ih z' hz'_card
      have hz_eq : z = Function.update z' i true := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [hzi]
        · simp [z', Function.update_of_ne hji]
      have hz'_upd : Function.update z' i false = z' := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [z']
        · simp [Function.update_of_ne hji]
      by_cases hiS : i ∈ S
      · have hflip : h z ≠ h z' := by
          conv_lhs => rw [hz_eq]
          conv_rhs => rw [← hz'_upd]
          exact (hpiv i hiS z').symm
        have hbool : h z = !h z' := by
          cases hza : h z <;> cases hzb : h z' <;> simp_all
        have hpar : parityOn S z = !parityOn S z' := by
          have hz_not : z = Function.update z' i (!z' i) := by
            rw [hz_eq]
            simp [z']
          rw [hz_not]
          exact parityOn_update_not hiS z'
        rw [hbool, hih, hpar]
        cases h (fun _ => false) <;> cases parityOn S z' <;> rfl
      · have hsame : h z = h z' := by
          conv_lhs => rw [hz_eq]
          conv_rhs => rw [← hz'_upd]
          exact (hconst i hiS z').symm
        have hpar : parityOn S z = parityOn S z' := by
          rw [hz_eq]
          exact parityOn_update_of_notMem hiS z' true
        rw [hsame, hih, hpar]
  exact fun z => hind _ z rfl

/-- Case `|S| ≥ 3` is impossible on `(0, 1)^k`. -/
theorem interior_card_ge_three_absurd {k : ℕ} {g : BooleanFunction k} {q : Fin k → I}
    (hq : ∀ i, (q i : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hadd : ∃ (b : ℝ) (a : Fin k → ℝ), ∀ x : BitString k,
      signVal (g x) = b * (∏ i, (signVal (x i) - (1 - 2 * (q i : ℝ)))) +
        ∑ r, a r * ∏ s ∈ univ.erase r, (signVal (x s) - (1 - 2 * (q s : ℝ))))
    {S : Finset (Fin k)} (hS : ∀ i ∈ S, 0 < 1 - 2 * (q i : ℝ))
    (hcard : 3 ≤ S.card) : False := by
  obtain ⟨b, a, hb⟩ := hadd
  have hS1 : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨i₁, hi₁⟩ := hS1
  have hS2 : (S.erase i₁).Nonempty := by
    rw [← card_pos, card_erase_of_mem hi₁]
    omega
  obtain ⟨i₂, hi₂⟩ := hS2
  have h12 : i₁ ≠ i₂ := (mem_erase.mp hi₂).1.symm
  have hi₂S : i₂ ∈ S := (mem_erase.mp hi₂).2
  have hS3 : ((S.erase i₁).erase i₂).Nonempty := by
    rw [← card_pos, card_erase_of_mem hi₂, card_erase_of_mem hi₁]
    omega
  obtain ⟨i₃, hi₃⟩ := hS3
  have h23 : i₂ ≠ i₃ := (mem_erase.mp hi₃).1.symm
  have h13 : i₁ ≠ i₃ := (mem_erase.mp (mem_erase.mp hi₃).2).1.symm
  have hi₃S : i₃ ∈ S := (mem_erase.mp (mem_erase.mp hi₃).2).2
  let μ : Fin k → ℝ := fun r => 1 - 2 * (q r : ℝ)
  have hμ_pos {i : Fin k} (hi : i ∈ S) : 0 < μ i ∧ μ i < 1 :=
    ⟨hS i hi, by linarith [(hq i).1]⟩
  have hbool_ne {a b : Bool} (hab : a ≠ b) : b = !a := by
    cases a <;> cases b <;> simp_all
  have hface {i j : Fin k} (hij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) (z : BitString k) :
      g (Function.update (Function.update z i false) j true) =
        g (Function.update (Function.update z i true) j false) ∧
      g (Function.update (Function.update z i true) j false) =
        g (Function.update (Function.update z i true) j true) ∧
      g (Function.update (Function.update z i false) j false) ≠
        g (Function.update (Function.update z i false) j true) := by
    have heq := twoFace_eq_zero_of_additive hb hij z
    have hpat := twoFace_sign_pattern_pos_pos (hμ_pos hi).1 (hμ_pos hi).2
      (hμ_pos hj).1 (hμ_pos hj).2 heq
    exact ⟨hpat.1, hpat.2.1, hpat.2.2.1⟩
  let z₀ : BitString k := fun _ => false
  let F : Bool → Bool → Bool → Bool := fun a b c =>
    g (Function.update (Function.update (Function.update z₀ i₁ a) i₂ b) i₃ c)
  let s : Bool := F false false false
  have hupd12 (a b c : Bool) :
      g (Function.update (Function.update (Function.update z₀ i₃ c) i₁ a) i₂ b) = F a b c := by
    dsimp only [F]
    rw [Function.update_comm h13.symm, Function.update_comm h23.symm]
  have hupd13 (a b c : Bool) :
      g (Function.update (Function.update (Function.update z₀ i₂ b) i₁ a) i₃ c) = F a b c := by
    dsimp only [F]
    rw [Function.update_comm h12.symm]
  have h12F := hface h12 hi₁ hi₂S (Function.update z₀ i₃ false)
  have h13F := hface h13 hi₁ hi₃S (Function.update z₀ i₂ false)
  have h23T := hface h23 hi₂S hi₃S (Function.update z₀ i₁ true)
  simp only [hupd12] at h12F
  simp only [hupd13] at h13F
  have eFTF : F false true false = !s := hbool_ne (h12F.2.2 : s ≠ F false true false)
  have eTFF : F true false false = !s := h12F.1.symm.trans eFTF
  have eFFT : F false false true = !s := hbool_ne (h13F.2.2 : s ≠ F false false true)
  have eTFT : F true false true = !s := h13F.2.1.symm.trans (h13F.1.symm.trans eFFT)
  have hne := h23T.2.2
  change F true false false ≠ F true false true at hne
  exact hne (eTFF.trans eTFT.symm)

/-- Case `|S| = 2` yields `NpnEquiv g (goldreichPred2 k)`. -/
theorem interior_card_two_npn {k : ℕ} (hk : 3 ≤ k) {g : BooleanFunction k}
    {q : Fin k → I} (hq : ∀ i, (q i : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hadd : ∃ (b : ℝ) (a : Fin k → ℝ), ∀ x : BitString k,
      signVal (g x) = b * (∏ i, (signVal (x i) - (1 - 2 * (q i : ℝ)))) +
        ∑ r, a r * ∏ s ∈ univ.erase r, (signVal (x s) - (1 - 2 * (q s : ℝ))))
    {S : Finset (Fin k)} (hS_pos : ∀ i ∈ S, 0 < 1 - 2 * (q i : ℝ))
    (hS_zero : ∀ i ∉ S, 1 - 2 * (q i : ℝ) = 0)
    (hcard : S.card = 2) : NpnEquiv g (goldreichPred2 k) := by
  obtain ⟨b, a, hb⟩ := hadd
  obtain ⟨i₁, i₂, hi12, hS_eq⟩ := card_eq_two.mp hcard
  have hi₁S : i₁ ∈ S := hS_eq ▸ mem_insert_self _ _
  have hi₂S : i₂ ∈ S := hS_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  let μ : Fin k → ℝ := fun r => 1 - 2 * (q r : ℝ)
  have hμ₁ : 0 < μ i₁ ∧ μ i₁ < 1 := ⟨hS_pos i₁ hi₁S, by linarith [(hq i₁).1]⟩
  have hμ₂ : 0 < μ i₂ ∧ μ i₂ < 1 := ⟨hS_pos i₂ hi₂S, by linarith [(hq i₂).1]⟩
  have hface₁₂ (z : BitString k) :=
    twoFace_sign_pattern_pos_pos hμ₁.1 hμ₁.2 hμ₂.1 hμ₂.2 (twoFace_eq_zero_of_additive hb hi12 z)
  let h : BitString k → Bool := fun z => g (Function.update (Function.update z i₁ true) i₂ true)
  have hg_eq (z : BitString k) :
      g z = (decide (z i₁ = false ∧ z i₂ = false) ^^ h z) := by
    have hp := hface₁₂ z
    have hupdate :
        Function.update (Function.update z i₁ (z i₁)) i₂ (z i₂) = z := by
      funext r
      by_cases hr2 : r = i₂
      · subst hr2; simp
      · by_cases hr1 : r = i₁
        · subst hr1; simp [Function.update_of_ne hi12]
        · simp [Function.update_of_ne hr2]
    cases hz1 : z i₁ <;> cases hz2 : z i₂
    · have hz' : Function.update (Function.update z i₁ false) i₂ false = z := by
        simpa [hz1, hz2] using hupdate
      have hne : g z ≠ h z := by
        dsimp only [h]
        conv_lhs => rw [← hz']
        intro heq
        exact hp.2.2.1 (heq.trans (hp.1.trans hp.2.1).symm)
      cases hgz : g z <;> cases hhz : h z <;> simp_all
    · have hz' : Function.update (Function.update z i₁ false) i₂ true = z := by
        simpa [hz1, hz2] using hupdate
      have heq : g z = h z := by
        dsimp only [h]
        conv_lhs => rw [← hz']
        exact hp.1.trans hp.2.1
      rw [heq]
      cases h z <;> rfl
    · have hz' : Function.update (Function.update z i₁ true) i₂ false = z := by
        simpa [hz1, hz2] using hupdate
      have heq : g z = h z := by
        dsimp only [h]
        conv_lhs => rw [← hz']
        exact hp.2.1
      rw [heq]
      cases h z <;> rfl
    · have hz' : Function.update (Function.update z i₁ true) i₂ true = z := by
        simpa [hz1, hz2] using hupdate
      have heq : g z = h z := by
        dsimp only [h]
        conv_rhs => rw [hz']
      rw [heq]
      cases h z <;> rfl
  let L' : Finset (Fin k) := (univ.erase i₁).erase i₂
  have hpiv : ∀ i ∈ L', ∀ z : BitString k,
      h (Function.update z i false) ≠ h (Function.update z i true) := by
    intro i hiL z
    have hi2 : i ≠ i₂ := (mem_erase.mp hiL).1
    have hi1 : i ≠ i₁ := (mem_erase.mp (mem_erase.mp hiL).2).1
    have hiS : i ∉ S := by
      rw [hS_eq]
      simp [hi1, hi2]
    have hμi : μ i = 0 := hS_zero i hiS
    have heq := twoFace_eq_zero_of_additive hb hi2 (Function.update z i₁ true)
    dsimp only at heq
    have hμi' : 1 - 2 * (q i : ℝ) = 0 := hμi
    rw [hμi'] at heq
    have hpat := twoFace_sign_pattern_zero_pos hμ₂.1 hμ₂.2 heq
    have h1 := hpat.2
    have hswap (b₀ : Bool) :
        Function.update (Function.update (Function.update z i₁ true) i b₀) i₂ true =
          Function.update (Function.update (Function.update z i b₀) i₁ true) i₂ true := by
      rw [Function.update_comm hi1]
    dsimp only [h]
    rwa [← hswap false, ← hswap true]
  have hconst : ∀ i ∉ L', ∀ z : BitString k,
      h (Function.update z i false) = h (Function.update z i true) := by
    intro i hiL z
    have hi12' : i = i₁ ∨ i = i₂ := by
      by_contra hnot
      push Not at hnot
      exact hiL (mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, mem_univ i⟩⟩)
    dsimp only [h]
    rcases hi12' with rfl | rfl
    · rw [Function.update_comm hi12, Function.update_idem, Function.update_comm hi12,
        Function.update_idem, Function.update_comm hi12]
    · simp only [Function.update_comm hi12, Function.update_idem]
  have hh_eq := eq_const_xor_parityOn_of_pivotal L' hpiv hconst
  let a₁ : Fin k := ⟨k - 2, by omega⟩
  let a₂ : Fin k := ⟨k - 1, by omega⟩
  have ha12 : a₁ ≠ a₂ := by simp [a₁, a₂, Fin.ext_iff]; omega
  let π₁ : Equiv.Perm (Fin k) := Equiv.swap a₁ i₁
  let π : Equiv.Perm (Fin k) := (Equiv.swap a₂ (π₁.symm i₂)).trans π₁
  have hπ1 : π a₁ = i₁ := by
    have hne1 : a₁ ≠ π₁.symm i₂ := fun h => by
      have : π₁ a₁ = i₂ := by rw [h, π₁.apply_symm_apply]
      rw [Equiv.swap_apply_left] at this
      exact hi12 this
    dsimp only [π]
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ha12 hne1, Equiv.swap_apply_left]
  have hπ2 : π a₂ = i₂ := by
    dsimp only [π]
    rw [Equiv.trans_apply, Equiv.swap_apply_left, π₁.apply_symm_apply]
  let mask : BitString k := fun j => decide (j = a₁ ∨ j = a₂)
  refine ⟨π, mask, h (fun _ => false), fun z => ?_⟩
  rw [hg_eq z, hh_eq z]
  let L : Finset (Fin k) := univ.filter fun j : Fin k => j.val + 2 < k
  have ha1_val : a₁.val = k - 2 := rfl
  have ha2_val : a₂.val = k - 1 := rfl
  have hL_image : L.map π.toEmbedding = L' := by
    ext r
    simp only [mem_map, Equiv.coe_toEmbedding, L, L', mem_filter, mem_univ, true_and, mem_erase,
      ne_eq, and_true]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hja1 : j ≠ a₁ := fun h => by subst h; rw [ha1_val] at hj; omega
      have hja2 : j ≠ a₂ := fun h => by subst h; rw [ha2_val] at hj; omega
      refine ⟨?_, ?_⟩
      · intro heq; apply hja2; apply π.injective; exact heq.trans hπ2.symm
      · intro heq; apply hja1; apply π.injective; exact heq.trans hπ1.symm
    · rintro ⟨hr2, hr1⟩
      refine ⟨π.symm r, ?_, π.apply_symm_apply r⟩
      have hna1 : (π.symm r).val ≠ k - 2 := fun heq =>
        hr1 (by
          have hsym : π.symm r = a₁ := Fin.ext (heq.trans ha1_val.symm)
          rw [← hπ1, ← hsym, π.apply_symm_apply])
      have hna2 : (π.symm r).val ≠ k - 1 := fun heq =>
        hr2 (by
          have hsym : π.symm r = a₂ := Fin.ext (heq.trans ha2_val.symm)
          rw [← hπ2, ← hsym, π.apply_symm_apply])
      have hlt := (π.symm r).isLt
      omega
  have hpar_eq :
      parityOn L (fun j => mask j ^^ z (π j)) = parityOn L' z := by
    have h1 :
        parityOn L (fun j => mask j ^^ z (π j)) = parityOn L (fun j => z (π j)) := by
      refine parityOn_congr fun j hj => ?_
      have hjL : j.val + 2 < k := (mem_filter.mp hj).2
      have hm : mask j = false := by
        simp only [mask, decide_eq_false_iff_not, not_or, Fin.ext_iff, ha1_val, ha2_val]
        omega
      simp [hm]
    rw [h1, ← hL_image, parityOn_eq_sum, parityOn_eq_sum, sum_map]
    rfl
  have hdec_eq :
      decide (∀ j : Fin k, k ≤ j.val + 2 → (mask j ^^ z (π j)) = true) =
        decide (z i₁ = false ∧ z i₂ = false) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · intro hall
      have h1 := hall a₁ (by rw [ha1_val]; omega)
      have h2 := hall a₂ (by rw [ha2_val]; omega)
      have hm1 : mask a₁ = true := by simp [mask]
      have hm2 : mask a₂ = true := by simp [mask]
      rw [hm1, hπ1] at h1
      rw [hm2, hπ2] at h2
      exact ⟨by revert h1; cases z i₁ <;> decide, by revert h2; cases z i₂ <;> decide⟩
    · rintro ⟨hz1, hz2⟩ j hj
      have hj12 : j = a₁ ∨ j = a₂ := by
        have hlt := j.isLt
        simp only [Fin.ext_iff, ha1_val, ha2_val]
        omega
      rcases hj12 with rfl | rfl
      · simp [mask, hπ1, hz1]
      · simp [mask, hπ2, hz2]
  change (decide (z i₁ = false ∧ z i₂ = false) ^^ (h (fun _ => false) ^^ parityOn L' z)) =
    (h (fun _ => false) ^^ (parityOn L (fun j => mask j ^^ z (π j)) ^^
      decide (∀ j : Fin k, k ≤ j.val + 2 → (mask j ^^ z (π j)) = true)))
  rw [hpar_eq, hdec_eq]
  cases decide (z i₁ = false ∧ z i₂ = false) <;>
    cases h (fun _ => false) <;> cases parityOn L' z <;> rfl

private lemma map_swap_last_filter_lt_eq_erase {k : ℕ} (hk : 1 ≤ k) (i₀ : Fin k) :
    (univ.filter fun j : Fin k => j.val + 1 < k).map
        (Equiv.swap ⟨k - 1, by omega⟩ i₀).toEmbedding =
      univ.erase i₀ := by
  let a₀ : Fin k := ⟨k - 1, by omega⟩
  let π : Equiv.Perm (Fin k) := Equiv.swap a₀ i₀
  have ha0_val : a₀.val = k - 1 := rfl
  ext r
  simp only [mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and, mem_erase, ne_eq,
    and_true]
  constructor
  · rintro ⟨j, hj, rfl⟩ heq
    have hj' : j = a₀ := π.injective (heq.trans (Equiv.swap_apply_left a₀ i₀).symm)
    subst hj'
    rw [ha0_val] at hj
    omega
  · intro hr
    refine ⟨π.symm r, ?_, π.apply_symm_apply r⟩
    have hne : (π.symm r).val ≠ k - 1 := fun heq => hr (by
      have hsym : π.symm r = a₀ := Fin.ext (heq.trans ha0_val.symm)
      have hpa : Equiv.swap a₀ i₀ a₀ = r := by
        change π a₀ = r
        rw [← hsym, π.apply_symm_apply]
      rw [Equiv.swap_apply_left] at hpa
      exact hpa.symm)
    have hlt := (π.symm r).isLt
    omega

/-- Case `|S| = 1` yields `NpnEquiv g (parity k) ∨ NpnEquiv g (paddedParity k)`. -/
theorem interior_card_one_npn {k : ℕ} (hk : 3 ≤ k) {g : BooleanFunction k}
    {q : Fin k → I} (hq : ∀ i, (q i : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hadd : ∃ (b : ℝ) (a : Fin k → ℝ), ∀ x : BitString k,
      signVal (g x) = b * (∏ i, (signVal (x i) - (1 - 2 * (q i : ℝ)))) +
        ∑ r, a r * ∏ s ∈ univ.erase r, (signVal (x s) - (1 - 2 * (q s : ℝ))))
    {S : Finset (Fin k)} (hS_pos : ∀ i ∈ S, 0 < 1 - 2 * (q i : ℝ))
    (hS_zero : ∀ i ∉ S, 1 - 2 * (q i : ℝ) = 0)
    (hcard : S.card = 1) : NpnEquiv g (parity k) ∨ NpnEquiv g (paddedParity k) := by
  obtain ⟨b, a, hb⟩ := hadd
  obtain ⟨i₀, hS_eq⟩ := card_eq_one.mp hcard
  have hi₀S : i₀ ∈ S := hS_eq ▸ mem_singleton_self i₀
  let μ : Fin k → ℝ := fun r => 1 - 2 * (q r : ℝ)
  have hμ₀ : 0 < μ i₀ ∧ μ i₀ < 1 := ⟨hS_pos i₀ hi₀S, by linarith [(hq i₀).1]⟩
  have hpiv (i : Fin k) (hi : i ∈ univ.erase i₀) (z : BitString k) :
      g (Function.update z i false) ≠ g (Function.update z i true) := by
    have hii₀ : i ≠ i₀ := (mem_erase.mp hi).1
    have hiS : i ∉ S := by rw [hS_eq]; simp [hii₀]
    have hμi : 1 - 2 * (q i : ℝ) = 0 := hS_zero i hiS
    have heq := twoFace_eq_zero_of_additive hb hii₀ z
    dsimp only at heq
    rw [hμi] at heq
    have hpat := twoFace_sign_pattern_zero_pos hμ₀.1 hμ₀.2 heq
    have hz_eq : Function.update z i₀ (z i₀) = z := Function.update_eq_self i₀ z
    cases hzi₀ : z i₀
    · have hz₀ : Function.update z i₀ false = z := by rw [← hzi₀, hz_eq]
      simpa [Function.update_comm hii₀, hz₀] using hpat.1
    · have hz₀ : Function.update z i₀ true = z := by rw [← hzi₀, hz_eq]
      simpa [Function.update_comm hii₀, hz₀] using hpat.2
  let g₀ : BitString k → Bool := fun z => g (Function.update z i₀ false)
  let g₁ : BitString k → Bool := fun z => g (Function.update z i₀ true)
  have hg_const (hfn : BitString k → Bool) (hfix : ∀ z, hfn (Function.update z i₀ false) =
      hfn z) (hp : ∀ i ∈ univ.erase i₀, ∀ z,
        hfn (Function.update z i false) ≠ hfn (Function.update z i true)) :
      ∀ z, hfn z = (hfn (fun _ => false) ^^ parityOn (univ.erase i₀) z) :=
    eq_const_xor_parityOn_of_pivotal (univ.erase i₀) hp fun i hi z => by
      have hieq : i = i₀ := by simpa using hi
      subst hieq
      rw [← hfix (Function.update z i false), ← hfix (Function.update z i true)]
      simp
  have hg₀_eq := hg_const g₀ (fun z => by simp [g₀]) fun i hi z => by
    dsimp only [g₀]
    have hii₀ : i ≠ i₀ := (mem_erase.mp hi).1
    rw [Function.update_comm hii₀, Function.update_comm hii₀]
    exact hpiv i hi (Function.update z i₀ false)
  have hg₁_eq := hg_const g₁ (fun z => by simp [g₁]) fun i hi z => by
    dsimp only [g₁]
    have hii₀ : i ≠ i₀ := (mem_erase.mp hi).1
    rw [Function.update_comm hii₀, Function.update_comm hii₀]
    exact hpiv i hi (Function.update z i₀ true)
  have hg0_val (z : BitString k) (hz : z i₀ = false) :
      g z = (g₀ (fun _ => false) ^^ parityOn (univ.erase i₀) z) := by
    have hupd : Function.update z i₀ false = z := by
      funext j; by_cases hj : j = i₀ <;> simp [hj, hz, Function.update_of_ne]
    simpa [g₀, hupd] using hg₀_eq z
  have hg1_val (z : BitString k) (hz : z i₀ = true) :
      g z = (g₁ (fun _ => false) ^^ parityOn (univ.erase i₀) z) := by
    have hupd : Function.update z i₀ true = z := by
      funext j; by_cases hj : j = i₀ <;> simp [hj, hz, Function.update_of_ne]
    simpa [g₁, hupd] using hg₁_eq z
  have hg_cases (z : BitString k) :
      (g₀ (fun _ => false) = g₁ (fun _ => false) →
        g z = (g₀ (fun _ => false) ^^ parityOn (univ.erase i₀) z)) ∧
      (g₀ (fun _ => false) ≠ g₁ (fun _ => false) →
        g z = (g₀ (fun _ => false) ^^ parity k z)) := by
    have hpar_split : parity k z = (z i₀ ^^ parityOn (univ.erase i₀) z) :=
      parityOn_eq_xor_erase (mem_univ i₀) z
    constructor
    · intro hsame
      cases hzi₀ : z i₀
      · exact hg0_val z hzi₀
      · rw [hg1_val z hzi₀, hsame]
    · intro hdiff
      rw [hpar_split]
      cases hzi₀ : z i₀
      · simpa [hzi₀] using hg0_val z hzi₀
      · rw [hg1_val z hzi₀]
        have h10 : g₁ (fun _ => false) = !g₀ (fun _ => false) := by
          cases h0 : g₀ (fun _ => false) <;> cases h1 : g₁ (fun _ => false) <;>
            simp [h0, h1] at hdiff ⊢
        rw [h10]
        cases g₀ (fun _ => false) <;> cases parityOn (univ.erase i₀) z <;> rfl
  by_cases hsame : g₀ (fun _ => false) = g₁ (fun _ => false)
  · right
    let π : Equiv.Perm (Fin k) := Equiv.swap ⟨k - 1, by omega⟩ i₀
    let L : Finset (Fin k) := univ.filter fun j : Fin k => j.val + 1 < k
    have hL_image : L.map π.toEmbedding = univ.erase i₀ :=
      map_swap_last_filter_lt_eq_erase (by omega) i₀
    refine ⟨π, fun _ => false, g₀ (fun _ => false), fun z => ?_⟩
    rw [(hg_cases z).1 hsame]
    simp only [paddedParity, Bool.false_xor]
    congr 1
    rw [← hL_image, parityOn_eq_sum, parityOn_eq_sum, sum_map]
    rfl
  · left
    refine ⟨Equiv.refl _, fun _ => false, g₀ (fun _ => false), fun z => ?_⟩
    rw [(hg_cases z).2 hsame]
    simp

/-- Case `|S| = 0` yields `NpnEquiv g (parity k) ∨ NpnEquiv g (paddedParity k)`. -/
theorem interior_card_zero_npn {k : ℕ} (hk : 3 ≤ k) {g : BooleanFunction k}
    {q : Fin k → I} (hres : IsProductResilient q (k - 2) g)
    (hq_half : ∀ i : Fin k, (q i : ℝ) = 1 / 2) :
    NpnEquiv g (parity k) ∨ NpnEquiv g (paddedParity k) := by
  have hfourier : ∀ T : Finset (Fin k), T.card ≤ k - 2 →
      fourierCoeff (fun x => signVal (g x)) T = 0 := by
    intro T hT
    have h0 := (isProductResilient_iff_prodBernoulliAvg q (k - 2) g).mp hres T hT
    have hw (x : BitString k) :
        prodBernoulliWeight (fun i => (q i : ℝ)) x = 1 / 2 ^ k := by
      simp only [prodBernoulliWeight, hq_half]
      have hterm (i : Fin k) : (if x i = true then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := by
        split_ifs <;> ring
      simp_rw [hterm, prod_const, card_univ, Fintype.card_fin]
      rw [div_pow, one_pow]
    simp only [prodBernoulliAvg, hw, ← mul_sum] at h0
    rw [fourierCoeff_eq_sum, Fintype.card_fin]
    have hsum0 : ∑ x : BitString k, signVal (g x) * chi ℝ T x = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by positivity)
    rw [hsum0, zero_div]
  let h : BooleanFunction k := fun x => g x ^^ parity k x
  have hdeg1 : ∀ U : Finset (Fin k), 1 < U.card →
      fourierCoeff (fun x => signVal (h x)) U = 0 := by
    intro U hU
    have hfun : (fun x => signVal (h x)) = fun x => chi ℝ univ x * signVal (g x) := by
      funext x
      simp only [h, signVal_xor, parity, ← chi_eq_signVal_parityOn]
      ring
    rw [hfun, fourierCoeff_chi_mul]
    have hcard_le : (symmDiff univ U).card ≤ k - 2 := by
      have heq : symmDiff univ U = univ \ U := by ext i; simp [mem_symmDiff]
      rw [heq, card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
      omega
    exact hfourier _ hcard_le
  rcases (fourierCoeff_signVal_eq_zero_iff_eq_const_or_exists_eq_xor h).mp hdeg1 with
    ⟨c, hc⟩ | ⟨i₀, c, hic⟩
  · left
    refine ⟨Equiv.refl _, fun _ => false, c, fun z => ?_⟩
    have hz : (g z ^^ parity k z) = c := congrFun hc z
    have hgx : g z = (c ^^ parity k z) := by
      rw [← hz]
      cases g z <;> cases parity k z <;> rfl
    simpa using hgx
  · right
    let π : Equiv.Perm (Fin k) := Equiv.swap ⟨k - 1, by omega⟩ i₀
    let L : Finset (Fin k) := univ.filter fun j : Fin k => j.val + 1 < k
    have hL_image : L.map π.toEmbedding = univ.erase i₀ :=
      map_swap_last_filter_lt_eq_erase (by omega) i₀
    refine ⟨π, fun _ => false, c, fun z => ?_⟩
    have hz : (g z ^^ parity k z) = (c ^^ z i₀) := congrFun hic z
    have hpar_split : parity k z = (z i₀ ^^ parityOn (univ.erase i₀) z) :=
      parityOn_eq_xor_erase (mem_univ i₀) z
    have hgx : g z = (c ^^ parityOn (univ.erase i₀) z) := by
      rw [hpar_split] at hz
      have hbc : c = ((g z ^^ (z i₀ ^^ parityOn (univ.erase i₀) z)) ^^ z i₀) := by
        rw [hz]
        cases c <;> cases z i₀ <;> rfl
      rw [hbc]
      cases g z <;> cases z i₀ <;> cases parityOn (univ.erase i₀) z <;> rfl
    rw [hgx]
    simp only [paddedParity, Bool.false_xor]
    congr 1
    rw [← hL_image, parityOn_eq_sum, parityOn_eq_sum, sum_map]
    rfl

private lemma exists_preimage_npnPushBias_Ioo {k : ℕ} (π : Equiv.Perm (Fin k))
    (a : BitString k) {q : Fin k → I} (hq : ∀ j, (q j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ p : Fin k → I, (∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧ npnPushBias π a p = q := by
  let p : Fin k → I :=
    fun i => if a (π.symm i) then unitInterval.symm (q (π.symm i)) else q (π.symm i)
  have hsymm (u : I) : (unitInterval.symm u : ℝ) = 1 - (u : ℝ) := rfl
  refine ⟨p, fun i => ?_, funext fun j => Subtype.ext ?_⟩
  · dsimp only [p]
    split_ifs
    · rw [hsymm]
      exact ⟨by linarith [(hq (π.symm i)).2], by linarith [(hq (π.symm i)).1]⟩
    · exact hq (π.symm i)
  · rw [npnPushBias_apply]
    dsimp only [p]
    rw [π.symm_apply_apply]
    split_ifs
    · simp only [hsymm]; ring
    · ring

/-- **Open-cube `(0, 1)^k` NPN classification** (`k ≥ 3`): a Boolean function `f` is product
`(k - 2)`-resilient at some strictly interior `p ∈ (0, 1)^k` if and only if `f` is NPN-equivalent
to `parity k`, `paddedParity k`, or Goldreich's predicate `goldreichPred2 k`. -/
theorem isProductResilient_interior_iff_npn {k : ℕ} (hk : 3 ≤ k) (f : BooleanFunction k) :
    (∃ p : Fin k → I,
        (∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧ IsProductResilient p (k - 2) f) ↔
      NpnEquiv f (parity k) ∨ NpnEquiv f (paddedParity k) ∨ NpnEquiv f (goldreichPred2 k) := by
  constructor
  · rintro ⟨p, hpIoo, hres⟩
    let a : BitString k := fun i => decide (1 / 2 < (p i : ℝ))
    let g : BooleanFunction k := fun y => f (fun i => a i ^^ y i)
    have hfg_Npn : NpnEquiv f g := by
      refine ⟨Equiv.refl _, a, false, fun x => ?_⟩
      simp only [Equiv.refl_apply, Bool.false_xor]
      congr 1
      funext i
      dsimp only
      cases a i <;> cases x i <;> rfl
    have hg_res : IsProductResilient (npnPushBias (Equiv.refl _) a p) (k - 2) g := by
      refine (isProductResilient_npn (π := Equiv.refl _) (a := a) (b := false)
        (fun x => ?_) p).mp hres
      simp only [Equiv.refl_apply, Bool.false_xor]
      congr 1
      funext i
      dsimp only
      cases a i <;> cases x i <;> rfl
    let q : Fin k → I := npnPushBias (Equiv.refl _) a p
    have hqIoo : ∀ i, (q i : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      (npnPushBias_mem_Ioo_iff (Equiv.refl _) a p).mpr hpIoo
    have hμ_nonneg : ∀ i, 0 ≤ 1 - 2 * (q i : ℝ) := fun i => by
      dsimp only [q]
      rw [npnPushBias_apply, Equiv.refl_apply]
      by_cases hgt : 1 / 2 < (p i : ℝ)
      · simp only [a, hgt, decide_true, ↓reduceIte]; linarith
      · simp only [a, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith
    have hadd : ∃ (b : ℝ) (c : Fin k → ℝ), ∀ x : BitString k,
        signVal (g x) = b * (∏ i, (signVal (x i) - (1 - 2 * (q i : ℝ)))) +
          ∑ r, c r * ∏ s ∈ univ.erase r, (signVal (x s) - (1 - 2 * (q s : ℝ))) := by
      refine eq_top_add_sum_erase_of_orthog hqIoo fun T hT => ?_
      rw [Fintype.card_fin] at hT
      exact (isProductResilient_iff_prodBernoulliAvg q (k - 2) g).mp hg_res T (by omega)
    let S : Finset (Fin k) := univ.filter fun i : Fin k => 0 < 1 - 2 * (q i : ℝ)
    have hS_pos : ∀ i ∈ S, 0 < 1 - 2 * (q i : ℝ) := fun i hi => (mem_filter.mp hi).2
    have hS_zero : ∀ i ∉ S, 1 - 2 * (q i : ℝ) = 0 := fun i hi => by
      have hnot : ¬ 0 < 1 - 2 * (q i : ℝ) := fun hpos => hi (mem_filter.mpr ⟨mem_univ i, hpos⟩)
      linarith [hμ_nonneg i]
    rcases lt_or_ge S.card 3 with hlt | hge
    · have hg_npn :
          NpnEquiv g (parity k) ∨ NpnEquiv g (paddedParity k) ∨ NpnEquiv g (goldreichPred2 k) := by
        interval_cases hc : S.card
        · have hq_half : ∀ i : Fin k, (q i : ℝ) = 1 / 2 := fun i => by
            have hiS : i ∉ S := fun hi => by
              have : 0 < S.card := card_pos.mpr ⟨i, hi⟩
              omega
            linarith [hS_zero i hiS]
          rcases interior_card_zero_npn hk hg_res hq_half with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        · rcases interior_card_one_npn hk hqIoo hadd hS_pos hS_zero hc with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (interior_card_two_npn hk hqIoo hadd hS_pos hS_zero hc))
      rcases hg_npn with h1 | h2 | h3
      · exact Or.inl (npnEquiv_trans hfg_Npn h1)
      · exact Or.inr (Or.inl (npnEquiv_trans hfg_Npn h2))
      · exact Or.inr (Or.inr (npnEquiv_trans hfg_Npn h3))
    · exact False.elim (interior_card_ge_three_absurd hqIoo hadd hS_pos hge)
  · have hhalf : ∀ {g : BooleanFunction k} {π : Equiv.Perm (Fin k)} {a : BitString k} {b : Bool},
        (∀ x, f x = (b ^^ g (fun i => a i ^^ x (π i)))) →
        IsProductResilient (fun _ : Fin k => ⟨1 / 2, by norm_num, by norm_num⟩) (k - 2) g →
        ∃ p : Fin k → I, (∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧ IsProductResilient p (k - 2) f := by
      intro g π a b hfg hg
      let q : Fin k → I := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
      have hq : ∀ i, (q i : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun _ => ⟨by norm_num, by norm_num⟩
      obtain ⟨p, hp, hpush⟩ := exists_preimage_npnPushBias_Ioo π a hq
      refine ⟨p, hp, (isProductResilient_npn hfg p).mpr ?_⟩
      rwa [hpush]
    rintro (⟨π, a, b, hfg⟩ | ⟨π, a, b, hfg⟩ | ⟨π, a, b, hfg⟩)
    · refine hhalf hfg ?_
      rw [isProductResilient_parity_iff (by omega)]
      have hZ : (univ.filter fun _ : Fin k =>
          ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ) = 1 / 2) = univ :=
        ext fun _ => by simp
      rw [hZ, card_univ, Fintype.card_fin]
      omega
    · refine hhalf hfg ?_
      rw [isProductResilient_paddedParity_iff hk]
      intro _ _; rfl
    · let q : Fin k → I := fun i =>
        if i.val = k - 2 then ⟨3 / 4, by norm_num, by norm_num⟩
        else if i.val = k - 1 then ⟨2 / 3, by norm_num, by norm_num⟩
        else ⟨1 / 2, by norm_num, by norm_num⟩
      have hq : ∀ i, (q i : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun i => by
        dsimp only [q]
        split_ifs <;> exact ⟨by norm_num, by norm_num⟩
      obtain ⟨p, hp, hpush⟩ := exists_preimage_npnPushBias_Ioo π a hq
      refine ⟨p, hp, (isProductResilient_npn hfg p).mpr ?_⟩
      rw [hpush, isProductResilient_goldreichPred2_iff hk]
      constructor
      · intro i hi
        dsimp only [q]
        rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]
      · dsimp only [q]
        have h1ne : (⟨k - 2, by omega⟩ : Fin k).val = k - 2 := rfl
        have h2ne1 : ¬ (⟨k - 1, by omega⟩ : Fin k).val = k - 2 := by
          change ¬ k - 1 = k - 2; omega
        have h2ne2 : (⟨k - 1, by omega⟩ : Fin k).val = k - 1 := rfl
        rw [ite_eq_left h1ne, ite_eq_right h2ne1, ite_eq_left h2ne2]
        norm_num

end Cslib.BitString
