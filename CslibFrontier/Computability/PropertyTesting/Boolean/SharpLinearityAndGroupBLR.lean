/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Group.HomomorphismTesting
public import CslibFrontier.Foundations.BooleanAnalysis.Linearity
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Affinity
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BCHKS Boolean Linearity Identities & Witnesses, and Coppersmith `2 / 9` Abelian-Group / `ZMod` BLR

1. **Bellare–Coppersmith–Håstad–Kiwi–Sudan (1996) Boolean BLR ingredients & extremal witnesses**
   [BellareCoppersmithHastadKiwiSudan1996]:
   exact Schur-triple identity `1 - blrAcceptance f = 3 δ - 6 δ² + 4 p₃` (`schur_identity`),
   4-cycle fourth-moment bound `(3 / 8) (1 - ∑ F̂(T)⁴) ≤ 1 - blrAcceptance f` (`four_cycle_bound`),
   and exact `45 / 128` evaluations on `thrFourThree` (`n = 4`, `thrFourThree_blr`) and `majFive`
   (`n = 5`, `majFive_blr_and_dist`, distance `≥ 5 / 16` from every parity).
   *(Scope note: the full BCHKS `45 / 128` plateau theorem on `δ_lin ∈ [5 / 16, 45 / 128]` remains
   open and is not claimed here.)*
2. **Sharp Coppersmith `2 / 9` finite-abelian-group & `ZMod m` BLR soundness**
   [BlumLubyRubinfeld1993, BenOrCoppersmithLubyRubinfeld2008]:
   strengthens `Cslib.HomomorphismTesting` from `< 1 / 6` and `δ ≤ 2 ε` to the tight `< 2 / 9`
   threshold and exact `δ ≤ ε` + `3 δ - 6 δ² ≤ ε` with unique homomorphism decoding
   (`coppersmith_group_decoding`), exact bridge to `HomomorphismTesting.rejection`
   (`rejection_eq_blrFailCount_div`), unique `ZMod m`-linear form extraction for every `m ≠ 0`
   (in particular every prime field `𝔽_p = ZMod p`; `zmod_blr_decoding`), and Coppersmith's
   `ZMod 9 → ZMod 3` witness attaining exact rejection `18 / 81 = 2 / 9` at Hamming distance
   `6 / 9 = 2 / 3` from every homomorphism (`coppersmithMod9_blrFailCount`,
   `coppersmithMod9_hammingDist_ge`).

## Main definitions

* `Cslib.BitString.thrFourThree`, `Cslib.BitString.majFive`: extremal `4`-bit threshold and `5`-bit
  majority witnesses attaining `1 - blrAcceptance = 45 / 128`.
* `Cslib.GroupBLR.blrFailCount`: exact integer BLR failure count over finite abelian groups.
* `Cslib.GroupBLR.coppersmithMod9`: Coppersmith's extremal `ZMod 9 → ZMod 3` witness attaining
  `blrFailCount = 18` (`2 / 9`) at Hamming distance `6` (`2 / 3`) from every homomorphism.

## Main results

* `Cslib.BitString.schur_identity`: exact BCHKS Schur-triple identity `1 - blrAcceptance f =
  3 δ - 6 δ² + 4 p₃`.
* `Cslib.BitString.four_cycle_bound`: BCHKS 4-cycle fourth-moment bound
  `(3 / 8) * (1 - ∑ F̂(T)⁴) ≤ 1 - blrAcceptance f`.
* `Cslib.BitString.thrFourThree_blr`, `Cslib.BitString.majFive_blr_and_dist`: exact `45 / 128`
  BLR rejection witnesses (with `majFive` parity distance `≥ 5 / 16`).
* `Cslib.GroupBLR.rejection_eq_blrFailCount_div`: bridge from `blrFailCount` to
  `HomomorphismTesting.rejection`.
* `Cslib.GroupBLR.coppersmith_group_decoding`: sharp `< 2 / 9` finite-abelian-group BLR unique
  decoding with `3 δ < 1`, `δ ≤ ε`, and `3 δ - 6 δ² ≤ ε`.
* `Cslib.GroupBLR.zmod_blr_decoding`: `Fin n → ZMod m` (`m ≠ 0`, including prime fields `ZMod p`)
  unique linear-form extraction with both `δ ≤ ε` and `3 δ - 6 δ² ≤ ε`.
* `Cslib.GroupBLR.coppersmithMod9_blrFailCount`, `Cslib.GroupBLR.coppersmithMod9_hammingDist_ge`:
  tightness witness (`18 / 81 = 2 / 9` rejection, Hamming distance `≥ 6`).

## References

* [M. Blum, M. Luby, R. Rubinfeld, *Self-testing/correcting with applications to numerical
  problems*][BlumLubyRubinfeld1993] (including Coppersmith's `< 2 / 9` theorem and
  `ZMod 9 → ZMod 3` example)
* [M. Bellare, D. Coppersmith, J. Håstad, M. Kiwi, M. Sudan, *Linearity testing in characteristic
  two*][BellareCoppersmithHastadKiwiSudan1996]
* [M. Ben-Or, D. Coppersmith, M. Luby, R. Rubinfeld, *Non-abelian homomorphism testing, and
  distributions close to their self-convolutions*][BenOrCoppersmithLubyRubinfeld2008]
-/

public section

namespace Cslib

open Finset
open scoped BigOperators

namespace BitString

section BCHKS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extremal `4`-bit threshold witness (`3 ≤ weight x`) attaining `1 - blrAcceptance = 45 / 128`. -/
@[expose] def thrFourThree (x : BitString 4) : Bool := decide (3 ≤ weight x)

/-- Extremal `5`-bit majority witness (`3 ≤ weight x`) attaining `1 - blrAcceptance = 45 / 128`. -/
@[expose] def majFive (x : BitString 5) : Bool := decide (3 ≤ weight x)

/-- Exact BCHKS Schur-triple identity [BellareCoppersmithHastadKiwiSudan1996]:
`1 - blrAcceptance f = 3 δ - 6 δ² + 4 p₃`, where `δ` is the normalized Hamming distance to
`parityOn S` and `p₃` is the joint error probability on `(x, y, x + y)`. -/
theorem schur_identity (f : (ι → Bool) → Bool) (S : Finset ι) :
    let δ : ℝ := (hammingDist f (parityOn S) : ℝ) / 2 ^ Fintype.card ι
    1 - blrAcceptance f = 3 * δ - 6 * δ ^ 2 +
      4 * (𝔼 x, 𝔼 y, if f x ≠ parityOn S x ∧ f y ≠ parityOn S y ∧
        f (x + y) ≠ parityOn S (x + y) then (1 : ℝ) else 0) := by
  intro δ
  let a : (ι → Bool) → ℝ := fun x => if f x ≠ parityOn S x then 1 else 0
  have ha_exp : (𝔼 x, a x) = δ := by
    have hcard : (Fintype.card (ι → Bool) : ℝ) = 2 ^ Fintype.card ι := by
      rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    simpa only [a, δ, hcard] using (hammingDist_div_eq_expect (𝕜 := ℝ) f (parityOn S)).symm
  have h1 : (𝔼 x, 𝔼 _y : ι → Bool, a x) = δ := by
    simp only [Fintype.expect_const, ha_exp]
  have h2 : (𝔼 _x : ι → Bool, 𝔼 y, a y) = δ := by
    simp only [Fintype.expect_const, ha_exp]
  have h3 : (𝔼 x, 𝔼 y, a (x + y)) = δ := by
    simp_rw [Fintype.expect_add_left, Fintype.expect_const, ha_exp]
  have h12 : (𝔼 x, 𝔼 y, a x * a y) = δ ^ 2 := by
    simp_rw [← mul_expect, ← expect_mul, ha_exp, sq]
  have h13 : (𝔼 x, 𝔼 y, a x * a (x + y)) = δ ^ 2 := by
    simp_rw [← mul_expect, Fintype.expect_add_left, ← expect_mul, ha_exp, sq]
  have h23 : (𝔼 x, 𝔼 y, a y * a (x + y)) = δ ^ 2 := by
    rw [expect_comm]
    simp_rw [add_comm, ← mul_expect, Fintype.expect_add_left, ← expect_mul, ha_exp, sq]
  have hpt (x y : ι → Bool) :
      1 - (if (f x ^^ f y) = f (x + y) then (1 : ℝ) else 0) =
        a x + a y + a (x + y) - 2 * (a x * a y) - 2 * (a x * a (x + y)) - 2 * (a y * a (x + y)) +
          4 * (if f x ≠ parityOn S x ∧ f y ≠ parityOn S y ∧
            f (x + y) ≠ parityOn S (x + y) then (1 : ℝ) else 0) := by
    dsimp only [a]
    rw [parityOn_add]
    cases f x <;> cases f y <;> cases f (x + y) <;> cases parityOn S x <;> cases parityOn S y <;>
      norm_num
  have hsub : 1 - blrAcceptance f =
      𝔼 x, 𝔼 y, (1 - if (f x ^^ f y) = f (x + y) then (1 : ℝ) else 0) := by
    simp only [blrAcceptance, expect_sub_distrib, Fintype.expect_const]
  rw [hsub]
  simp_rw [hpt]
  simp only [expect_add_distrib, expect_sub_distrib]
  simp_rw [← mul_expect (a := (2 : ℝ)), ← mul_expect (a := (4 : ℝ))]
  rw [h1, h2, h3, h12, h13, h23]
  ring

private lemma four_cycle_sign_nonneg (a b c d e g : Bool) :
    (0 : ℝ) ≤ 1 + signVal a * signVal c * signVal d * signVal e +
      signVal a * signVal b * signVal c * signVal g +
      signVal b * signVal d * signVal e * signVal g -
      (signVal a * signVal b * signVal d + signVal b * signVal c * signVal e +
        signVal d * signVal c * signVal g + signVal a * signVal e * signVal g) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> norm_num

private lemma expect_four_cycle_shifts (F : (ι → Bool) → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 z, F x * F z * F (x + y) * F (y + z)) =
      ∑ T : Finset ι, fourierCoeff F T ^ 4 ∧
    (𝔼 x, 𝔼 y, 𝔼 z, F y * F (x + y) * F (y + z) * F (x + y + z)) =
      ∑ T : Finset ι, fourierCoeff F T ^ 4 := by
  have hF4 := expect_mul_mul_mul_eq_sum_fourierCoeff_pow_four F
  constructor
  · have hstep (x z : ι → Bool) :
        (𝔼 y, F x * F z * F (x + y) * F (y + z)) = 𝔼 c, F x * F z * F c * F (x + z + c) :=
      Fintype.expect_equiv (Equiv.addLeft x) _ _ fun y => by
        have heq : x + z + (x + y) = y + z := by
          funext i
          simp only [Pi.add_apply]
          cases x i <;> cases y i <;> cases z i <;> decide
        simp only [Equiv.coe_addLeft, heq]
    rw [expect_congr rfl fun x _ => expect_comm _ _ _]
    simpa only [hstep] using hF4
  · have hstep (y : ι → Bool) :
        (𝔼 x, 𝔼 z, F y * F (x + y) * F (y + z) * F (x + y + z)) =
          𝔼 a, 𝔼 b, F y * F a * F b * F (y + a + b) :=
      Fintype.expect_equiv (Equiv.addRight y) _ _ fun x =>
        Fintype.expect_equiv (Equiv.addLeft y) _ _ fun z => by
          have heq : y + (x + y) + (y + z) = x + y + z := by
            funext i
            simp only [Pi.add_apply]
            cases x i <;> cases y i <;> cases z i <;> decide
          simp only [Equiv.coe_addRight, Equiv.coe_addLeft, heq]
    rw [expect_comm]
    simpa only [hstep] using hF4

/-- BCHKS 4-cycle fourth-moment lower bound on BLR rejection
[BellareCoppersmithHastadKiwiSudan1996]:
`(3 / 8) * (1 - ∑ T, fourierCoeff (signVal ∘ f) T ^ 4) ≤ 1 - blrAcceptance f`. -/
theorem four_cycle_bound (f : (ι → Bool) → Bool) :
    (3 / 8 : ℝ) * (1 - ∑ T : Finset ι, fourierCoeff (fun x => signVal (f x)) T ^ 4) ≤
      1 - blrAcceptance f := by
  let F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hF3 : (𝔼 x, 𝔼 y, F x * F y * F (x + y)) = 2 * blrAcceptance f - 1 := by
    have hpt (x y : ι → Bool) :
        F x * F y * F (x + y) = 2 * (if (f x ^^ f y) = f (x + y) then (1 : ℝ) else 0) - 1 := by
      dsimp only [F]
      cases f x <;> cases f y <;> cases f (x + y) <;> norm_num
    simp only [hpt, blrAcceptance, expect_sub_distrib, Fintype.expect_const]
    simp_rw [← mul_expect (a := (2 : ℝ))]
  have hF4 := expect_mul_mul_mul_eq_sum_fourierCoeff_pow_four F
  obtain ⟨h4_12, h4_14⟩ := expect_four_cycle_shifts F
  have h3c : (𝔼 x, 𝔼 y, 𝔼 z, F (x + y) * F z * F (x + y + z)) = 2 * blrAcceptance f - 1 := by
    have hshift (y : ι → Bool) :
        (𝔼 x, 𝔼 z, F (x + y) * F z * F (x + y + z)) = 𝔼 w, 𝔼 z, F w * F z * F (w + z) :=
      Fintype.expect_equiv (Equiv.addRight y) _ _ fun _ => rfl
    rw [expect_comm]
    simp only [hshift, Fintype.expect_const, hF3]
  have h3d : (𝔼 x, 𝔼 y, 𝔼 z, F x * F (y + z) * F (x + y + z)) = 2 * blrAcceptance f - 1 := by
    have hshift (x z : ι → Bool) :
        (𝔼 y, F x * F (y + z) * F (x + y + z)) = 𝔼 w, F x * F w * F (x + w) :=
      Fintype.expect_equiv (Equiv.addRight z) _ _ fun y => by
        rw [add_assoc x y z]
        rfl
    simp_rw [expect_comm (s := (univ : Finset (ι → Bool))) (t := univ)
      (f := fun y z => F _ * F (y + z) * F (_ + y + z)), hshift, Fintype.expect_const, hF3]
  have hnonneg : (0 : ℝ) ≤ 𝔼 x, 𝔼 y, 𝔼 z,
      (1 + F x * F z * F (x + y) * F (y + z) + F x * F y * F z * F (x + y + z) +
        F y * F (x + y) * F (y + z) * F (x + y + z) -
        (F x * F y * F (x + y) + F y * F z * F (y + z) +
          F (x + y) * F z * F (x + y + z) + F x * F (y + z) * F (x + y + z))) :=
    expect_nonneg fun x _ => expect_nonneg fun y _ => expect_nonneg fun z _ =>
      four_cycle_sign_nonneg (f x) (f y) (f z) (f (x + y)) (f (y + z)) (f (x + y + z))
  simp only [expect_sub_distrib, expect_add_distrib, Fintype.expect_const] at hnonneg
  rw [hF3, h3c, h3d, hF4, h4_12, h4_14] at hnonneg
  linarith

private def sumCube : ∀ {n : ℕ}, (BitString n → ℕ) → ℕ
  | 0, g => g Fin.elim0
  | _ + 1, g => sumCube (fun y => g (Fin.cons false y)) + sumCube (fun y => g (Fin.cons true y))

private theorem sum_eq_sumCube : ∀ {n : ℕ} (g : BitString n → ℕ),
    ∑ x : BitString n, g x = sumCube g
  | 0, g => by
    rw [Fintype.sum_unique]
    exact congrArg g (funext fun i => i.elim0)
  | _ + 1, g => by
    rw [Fin.sum_univ_cons_bool, sumCube, sum_eq_sumCube, sum_eq_sumCube]

private theorem hammingDist_eq_sumCube {n : ℕ} (f g : BitString n → Bool) :
    hammingDist f g = sumCube (fun x => if f x ≠ g x then 1 else 0) := by
  rw [hammingDist, card_filter, sum_eq_sumCube]

private theorem fourierCoeff_eq_of_weight_symm {n : ℕ} {f : BitString n → Bool}
    (hsym : ∀ (e : Equiv.Perm (Fin n)) (x : BitString n), f (x ∘ e) = f x)
    {S T : Finset (Fin n)} (hST : #S = #T) :
    fourierCoeff (fun x => signVal (f x)) S = fourierCoeff (fun x => signVal (f x)) T := by
  have hc : ∀ U : Finset (Fin n), Fintype.card {i // i ∉ U} = #Uᶜ := fun U => by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp
  let e1 : {i // i ∈ S} ≃ {i // i ∈ T} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hST])
  let e2 : {i // i ∉ S} ≃ {i // i ∉ T} :=
    Fintype.equivOfCardEq (by rw [hc, hc, card_compl, card_compl, hST])
  let e : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((e1.sumCongr e2).trans (Equiv.sumCompl (· ∈ T)))
  have he_mem : ∀ i : Fin n, e i ∈ T ↔ i ∈ S := fun i => by
    by_cases hi : i ∈ S
    · have he : e i = (e1 ⟨i, hi⟩).val := by simp [e, Equiv.sumCompl_symm_apply_of_pos hi]
      rw [he]
      exact ⟨fun _ => hi, fun _ => (e1 ⟨i, hi⟩).property⟩
    · have he : e i = (e2 ⟨i, hi⟩).val := by simp [e, Equiv.sumCompl_symm_apply_of_neg hi]
      rw [he]
      exact ⟨fun h => absurd h (e2 ⟨i, hi⟩).property, fun h => absurd h hi⟩
  have hchi (x : BitString n) : chi ℝ S (x ∘ e) = chi ℝ T x := by
    simp only [chi, Function.comp_apply]
    refine prod_nbij e (fun i hi => (he_mem i).2 hi) (e.injective.injOn) ?_ (fun _ _ => rfl)
    intro j hj
    have hjT : j ∈ T := mem_coe.1 hj
    exact ⟨e.symm j, (he_mem (e.symm j)).1 (by simpa only [Equiv.apply_symm_apply] using hjT),
      Equiv.apply_symm_apply e j⟩
  simp only [fourierCoeff]
  rw [← Fintype.expect_comp_arrowCongr e.symm (fun x => signVal (f x) * chi ℝ S x)]
  refine expect_congr rfl fun x _ => ?_
  change signVal (f (x ∘ e)) * chi ℝ S (x ∘ e) = signVal (f x) * chi ℝ T x
  rw [hsym e x, hchi x]

private theorem sum_pow_three_of_symm {n : ℕ} {f : BitString n → Bool}
    (hsym : ∀ (e : Equiv.Perm (Fin n)) (x : BitString n), f (x ∘ e) = f x)
    (val : ℕ → ℝ)
    (hval : ∀ k ≤ n, fourierCoeff (fun x => signVal (f x))
      (univ.filter fun i : Fin n => i.val < k) = val k) :
    (∀ S : Finset (Fin n), fourierCoeff (fun x => signVal (f x)) S = val #S) ∧
    (∑ S : Finset (Fin n), fourierCoeff (fun x => signVal (f x)) S ^ 3) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * val k ^ 3 := by
  have hcard_init (k : ℕ) (hk : k ≤ n) : #(univ.filter fun i : Fin n => i.val < k) = k := by
    have hbij : #(univ.filter fun i : Fin n => i.val < k) = #(range k) := by
      refine card_bij (fun i _ => i.val) (fun i hi => mem_range.2 (mem_filter.1 hi).2)
        (fun _ _ _ _ h => Fin.ext h) (fun m hm => ?_)
      have hmk : m < k := mem_range.1 hm
      exact ⟨⟨m, lt_of_lt_of_le hmk hk⟩, mem_filter.2 ⟨mem_univ _, hmk⟩, rfl⟩
    rw [hbij, card_range]
  have hS : ∀ S : Finset (Fin n), fourierCoeff (fun x => signVal (f x)) S = val #S := fun S => by
    have hk : #S ≤ n := by simpa only [Fintype.card_fin] using card_le_univ S
    rw [fourierCoeff_eq_of_weight_symm hsym (hcard_init #S hk).symm, hval #S hk]
  refine ⟨hS, ?_⟩
  simp_rw [hS]
  have hfib : (∑ S : Finset (Fin n), val #S ^ 3) =
      ∑ k ∈ range (n + 1), ∑ S ∈ univ.filter (fun S : Finset (Fin n) => #S = k), val #S ^ 3 :=
    (sum_fiberwise_of_maps_to (fun S _ => mem_range.2 (Nat.lt_succ_of_le
      (by simpa only [Fintype.card_fin] using card_le_univ S))) _).symm
  rw [hfib]
  refine sum_congr rfl fun k _ => ?_
  have hconst : (∑ S ∈ univ.filter (fun S : Finset (Fin n) => #S = k), val #S ^ 3) =
      (#(univ.filter (fun S : Finset (Fin n) => #S = k)) : ℝ) * val k ^ 3 := by
    rw [sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2], sum_const, nsmul_eq_mul]
  rw [hconst]
  congr 1
  have hpow : (univ.filter fun S : Finset (Fin n) => #S = k) = powersetCard k univ := by
    ext S
    simp [mem_powersetCard]
  rw [hpow, card_powersetCard, card_univ, Fintype.card_fin]

private theorem weight_symm_fourier_and_blr {n : ℕ} (f : BitString n → Bool)
    (hsym : ∀ (e : Equiv.Perm (Fin n)) (x : BitString n), f (x ∘ e) = f x)
    (dist : ℕ → ℕ)
    (hdist : ∀ k : Fin (n + 1),
      sumCube (fun x =>
        if f x ≠ parityOn (univ.filter fun i : Fin n => i.val < k.val) x
        then 1 else 0) = dist k.val) :
    (∀ S : Finset (Fin n),
      fourierCoeff (fun x => signVal (f x)) S = 1 - 2 * (dist #S : ℝ) / 2 ^ n) ∧
    1 - blrAcceptance f =
      1 / 2 - 1 / 2 * ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (1 - 2 * (dist k : ℝ) / 2 ^ n) ^ 3 := by
  let val : ℕ → ℝ := fun k => 1 - 2 * (dist k : ℝ) / 2 ^ n
  have hval : ∀ k ≤ n, fourierCoeff (fun x => signVal (f x))
      (univ.filter fun i : Fin n => i.val < k) = val k := fun k hk => by
    rw [fourierCoeff_signVal, hammingDist_eq_sumCube, Fintype.card_fin,
      hdist ⟨k, Nat.lt_succ_of_le hk⟩]
  obtain ⟨hcoeff, hsum⟩ := sum_pow_three_of_symm hsym val hval
  refine ⟨hcoeff, ?_⟩
  rw [blrAcceptance_eq_sum_fourierCoeff_pow_three, hsum]
  ring

/-- Exact BLR rejection probability `45 / 128` for the `4`-bit threshold function `thrFourThree`
[BellareCoppersmithHastadKiwiSudan1996]. -/
theorem thrFourThree_blr : 1 - blrAcceptance thrFourThree = 45 / 128 := by
  have h := (weight_symm_fourier_and_blr thrFourThree
    (fun e x => by simp only [thrFourThree, weight_comp_equiv])
    (fun k => if k = 0 ∨ k = 1 ∨ k = 4 then 5 else 9) (by decide)).2
  rw [h]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  norm_num [Nat.choose]

/-- Exact BLR rejection probability `45 / 128` and normalized parity distance `≥ 5 / 16` for the
`5`-bit majority function `majFive` [BellareCoppersmithHastadKiwiSudan1996]. -/
theorem majFive_blr_and_dist :
    1 - blrAcceptance majFive = 45 / 128 ∧
    ∀ T : Finset (Fin 5), (5 / 16 : ℝ) ≤ (hammingDist majFive (parityOn T) : ℝ) / 2 ^ 5 := by
  let dist : ℕ → ℕ := fun k => if k = 1 ∨ k = 5 then 10 else if k = 3 then 18 else 16
  obtain ⟨hcoeff, hblr⟩ := weight_symm_fourier_and_blr majFive
    (fun e x => by simp only [majFive, weight_comp_equiv]) dist (by decide)
  refine ⟨?_, fun T => ?_⟩
  · rw [hblr]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, dist]
    norm_num [Nat.choose]
  · have hle : (10 : ℝ) ≤ (dist #T : ℝ) := by
      dsimp only [dist]
      split_ifs <;> norm_num
    have hfc := fourierCoeff_signVal majFive T
    rw [Fintype.card_fin, hcoeff T] at hfc
    linarith

end BCHKS

end BitString

namespace GroupBLR

/-- Integer BLR failure count `#{(x, y) : G × G | f x + f y ≠ f (x + y)}`. -/
@[expose] def blrFailCount {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [DecidableEq H] (f : G → H) : ℕ :=
  #{p : G × G | f p.1 + f p.2 ≠ f (p.1 + p.2)}

/-- Coppersmith's extremal `ZMod 9 → ZMod 3` witness (`blrFailCount = 18`, `hammingDist ≥ 6`)
[BlumLubyRubinfeld1993]. -/
@[expose] def coppersmithMod9 (x : ZMod 9) : ZMod 3 :=
  if x.val ∈ ({2, 3, 4} : Finset ℕ) then 1 else if x.val ∈ ({5, 6, 7} : Finset ℕ) then 2 else 0

/-- Exact normalization bridge between `Cslib.HomomorphismTesting.rejection` and
`Cslib.GroupBLR.blrFailCount`. -/
theorem rejection_eq_blrFailCount_div {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [DecidableEq H] (f : G → H) :
    HomomorphismTesting.rejection f = (blrFailCount f : ℝ) / (Fintype.card G : ℝ) ^ 2 := by
  have hcongr : HomomorphismTesting.rejection f =
      𝔼 p : G × G, if f p.1 + f p.2 ≠ f (p.1 + p.2) then (1 : ℝ) else 0 :=
    expect_congr rfl fun p _ => by split_ifs <;> rfl
  rw [hcongr, Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_prod, Nat.cast_mul, ← sq]
  rfl

private lemma sum_sq_le_sq_add_one_sub_sq {H : Type*} {S : Finset H} {q : H → ℝ}
    {m : H} (hm : m ∈ S) (hq_nn : ∀ v ∈ S, 0 ≤ q v) (hq_sum : ∑ v ∈ S, q v = 1) :
    ∑ v ∈ S, q v ^ 2 ≤ q m ^ 2 + (1 - q m) ^ 2 := by
  classical
  have hsum_erase : ∑ v ∈ S.erase m, q v = 1 - q m := by linarith [add_sum_erase S q hm]
  rw [← add_sum_erase S (fun v => q v ^ 2) hm]
  have herase : ∑ v ∈ S.erase m, q v ^ 2 ≤ (∑ v ∈ S.erase m, q v) ^ 2 := calc
    ∑ v ∈ S.erase m, q v ^ 2 ≤ ∑ v ∈ S.erase m, q v * ∑ w ∈ S.erase m, q w :=
      sum_le_sum fun v hv => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (single_le_sum (fun w hw => hq_nn w (mem_of_mem_erase hw)) hv)
          (hq_nn v (mem_of_mem_erase hv))
    _ = (∑ v ∈ S.erase m, q v) ^ 2 := by rw [← sum_mul, sq]
  rw [hsum_erase] at herase
  linarith

private lemma plurality_mass_gt_two_thirds {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [DecidableEq H] (f : G → H) (φ : G → H)
    (hφ : ∀ x v, #{y : G | HomomorphismTesting.vote f x y = v} ≤
      #{y : G | HomomorphismTesting.vote f x y = φ x})
    (hε : HomomorphismTesting.rejection f < 2 / 9) (x : G) :
    (2 / 3 : ℝ) < 𝔼 y, if HomomorphismTesting.vote f x y = φ x then 1 else 0 := by
  have hGpos : (0 : ℝ) < Fintype.card G :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨(0 : G)⟩)
  let S : Finset H := univ.image (HomomorphismTesting.vote f x)
  let q : H → ℝ := fun v => 𝔼 y, if HomomorphismTesting.vote f x y = v then 1 else 0
  have hq_nonneg : ∀ v : H, 0 ≤ q v := fun v => expect_nonneg fun _ _ => by positivity
  have hq_le : ∀ v : H, q v ≤ q (φ x) := fun v => by
    dsimp only [q]
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, sum_boole, sum_boole]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hφ x v) hGpos.le
  have hq_sum : ∑ v ∈ S, q v = 1 := by
    dsimp only [q]
    rw [← expect_sum_comm]
    have hpt (y : G) :
        (∑ v ∈ S, if HomomorphismTesting.vote f x y = v then (1 : ℝ) else 0) = 1 := by
      rw [sum_ite_eq, ite_eq_left (mem_image.2 ⟨y, mem_univ y, rfl⟩)]
    simp only [hpt, Fintype.expect_const]
  have hcoll : 1 - 2 * HomomorphismTesting.rejection f ≤ ∑ v ∈ S, q v ^ 2 := by
    have hpt (a b : G) :
        (if HomomorphismTesting.vote f x a = HomomorphismTesting.vote f x b then (1 : ℝ) else 0) =
          ∑ v ∈ S, (if HomomorphismTesting.vote f x a = v then (1 : ℝ) else 0) *
            (if HomomorphismTesting.vote f x b = v then 1 else 0) := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq, ite_eq_left (mem_image.2 ⟨a, mem_univ a, rfl⟩)]
      simp only [eq_comm]
    have hcoll_eq :
        (𝔼 a, 𝔼 b, if HomomorphismTesting.vote f x a = HomomorphismTesting.vote f x b
          then (1 : ℝ) else 0) = ∑ v ∈ S, q v ^ 2 := by
      rw [expect_congr rfl fun a _ => expect_congr rfl fun b _ => hpt a b]
      simp_rw [expect_sum_comm, ← mul_expect, ← expect_mul]
      exact sum_congr rfl fun v _ => (sq (q v)).symm
    rw [← hcoll_eq]
    refine (HomomorphismTesting.collision_lower f x).trans_eq ?_
    exact expect_congr rfl fun a _ => expect_congr rfl fun b _ => by split_ifs <;> rfl
  have hsum_le_p : ∑ v ∈ S, q v ^ 2 ≤ q (φ x) := calc
    ∑ v ∈ S, q v ^ 2 ≤ ∑ v ∈ S, q (φ x) * q v := sum_le_sum fun v _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hq_le v) (hq_nonneg v)
    _ = q (φ x) := by rw [← mul_sum, hq_sum, mul_one]
  have hφ_mem : φ x ∈ S := by
    by_contra hnot
    have hq0 : q (φ x) = 0 := by
      dsimp only [q]
      have hzero (y : G) : (if HomomorphismTesting.vote f x y = φ x then (1 : ℝ) else 0) = 0 :=
        ite_eq_right fun heq => hnot (mem_image.2 ⟨y, mem_univ y, heq⟩)
      simp only [hzero, expect_const_zero]
    linarith
  have hsum_sq_le := sum_sq_le_sq_add_one_sub_sq hφ_mem (fun v _ => hq_nonneg v) hq_sum
  change (2 / 3 : ℝ) < q (φ x)
  nlinarith

private lemma coppersmith_hom_unique {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [DecidableEq H] (f : G → H)
    (hε_nat : 9 * blrFailCount f < 2 * Fintype.card G ^ 2) {g g' : G →+ H}
    (h3d : 3 * hammingDist f g < Fintype.card G)
    (hquad : 3 * Fintype.card G * hammingDist f g ≤ blrFailCount f + 6 * hammingDist f g ^ 2)
    (h3d' : 3 * hammingDist f g' < Fintype.card G)
    (hquad' : 3 * Fintype.card G * hammingDist f g' ≤ blrFailCount f + 6 * hammingDist f g' ^ 2) :
    g' = g := by
  have hlt_ninth : ∀ h : G →+ H, 3 * hammingDist f h < Fintype.card G →
      3 * Fintype.card G * hammingDist f h ≤ blrFailCount f + 6 * hammingDist f h ^ 2 →
      9 * hammingDist f h < Fintype.card G := fun h h1 h2 => by
    have h1z : (3 : ℤ) * hammingDist f h < Fintype.card G := by exact_mod_cast h1
    have h2z : (27 : ℤ) * Fintype.card G * hammingDist f h <
        2 * (Fintype.card G : ℤ) ^ 2 + 54 * (hammingDist f h : ℤ) ^ 2 := by
      have h9z : (9 : ℤ) * blrFailCount f < 2 * (Fintype.card G : ℤ) ^ 2 := by exact_mod_cast hε_nat
      have hqz : (3 : ℤ) * Fintype.card G * hammingDist f h ≤
          blrFailCount f + 6 * (hammingDist f h : ℤ) ^ 2 := by exact_mod_cast h2
      linarith
    have h9 : (9 : ℤ) * hammingDist f h < Fintype.card G := by nlinarith
    exact_mod_cast h9
  have hg1 := hlt_ninth g h3d hquad
  have hg2 := hlt_ninth g' h3d' hquad'
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 (fun h => hne (DFunLike.ext' h))
  have hinj : #{y : G | g' y = g y} ≤ #{y : G | g' y ≠ g y} := by
    refine card_le_card_of_injOn (x₀ + ·) (fun y hy => ?_) (fun a _ b _ h => add_left_cancel h)
    refine mem_filter.2 ⟨mem_univ _, fun heq => hx₀ ?_⟩
    rw [map_add, map_add, (mem_filter.1 hy).2] at heq
    exact add_right_cancel heq
  have hsplit := card_filter_eq_add_hammingDist (g' : G → H) (g : G → H)
  change #{y : G | g' y = g y} ≤ hammingDist g' g at hinj
  have htri := hammingDist_triangle (g' : G → H) f (g : G → H)
  rw [hammingDist_comm (g' : G → H) f] at htri
  omega

/-- **Coppersmith `< 2 / 9` finite-abelian-group BLR unique decoding** [BlumLubyRubinfeld1993,
BenOrCoppersmithLubyRubinfeld2008] (strengthening `Cslib.HomomorphismTesting` from `< 1 / 6` and
`δ ≤ 2 ε`): any map `f : G → H` with `9 * blrFailCount f < 2 * |G| ^ 2` admits a unique
homomorphism `g : G →+ H` satisfying `3 * hammingDist f g < |G|`,
`|G| * hammingDist f g ≤ blrFailCount f` (`δ ≤ ε`), and
`3 * |G| * hammingDist f g ≤ blrFailCount f + 6 * hammingDist f g ^ 2` (`3 δ - 6 δ² ≤ ε`). -/
theorem coppersmith_group_decoding {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [DecidableEq H] (f : G → H)
    (hε_nat : 9 * blrFailCount f < 2 * Fintype.card G ^ 2) :
    ∃! g : G →+ H, 3 * hammingDist f g < Fintype.card G ∧
      Fintype.card G * hammingDist f g ≤ blrFailCount f ∧
      3 * Fintype.card G * hammingDist f g ≤ blrFailCount f + 6 * hammingDist f g ^ 2 := by
  have hGpos : (0 : ℝ) < Fintype.card G :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨(0 : G)⟩)
  have hε_eq := rejection_eq_blrFailCount_div f
  have hε : HomomorphismTesting.rejection f < 2 / 9 := by
    rw [hε_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    cast_linarith
  obtain ⟨φ, hφ⟩ := HomomorphismTesting.exists_plurality f
  have hp_gt : ∀ x : G,
      (2 / 3 : ℝ) < 𝔼 y, if HomomorphismTesting.vote f x y = φ x then 1 else 0 :=
    plurality_mass_gt_two_thirds f φ (fun x v => by convert hφ x v) hε
  have hadd : ∀ x y : G, φ (x + y) = φ x + φ y :=
    HomomorphismTesting.add_of_two_thirds_lt_vote_mass f φ (fun x => by convert hp_gt x)
  have hclose : (2 / 3 : ℝ) * ((hammingDist f φ : ℝ) / Fintype.card G) ≤
      HomomorphismTesting.rejection f := by
    convert HomomorphismTesting.mul_disagreement_le_rejection_of_le_vote_mass f φ (c := 2 / 3)
      (fun x => le_of_lt (by convert hp_gt x))
  let g : G →+ H := AddMonoidHom.mk' φ hadd
  have hd_lt : (hammingDist f g : ℝ) / Fintype.card G < 1 / 3 := by
    change (2 / 3 : ℝ) * ((hammingDist f g : ℝ) / Fintype.card G) ≤ _ at hclose
    linarith
  have hquad_g : 3 * ((hammingDist f g : ℝ) / Fintype.card G) -
      6 * ((hammingDist f g : ℝ) / Fintype.card G) ^ 2 ≤ HomomorphismTesting.rejection f := by
    convert HomomorphismTesting.three_mul_disagreement_sub_six_sq_le_rejection f g
  have h3d : 3 * hammingDist f g < Fintype.card G := by
    rw [div_lt_div_iff₀ hGpos (by norm_num)] at hd_lt
    exact_mod_cast (show (3 * hammingDist f g : ℝ) < Fintype.card G by linarith)
  have hd_le_eps : Fintype.card G * hammingDist f g ≤ blrFailCount f := by
    set d : ℝ := (hammingDist f g : ℝ) / Fintype.card G
    have hd_le : d ≤ HomomorphismTesting.rejection f := by nlinarith [show 0 ≤ d by positivity]
    rw [hε_eq, div_le_div_iff₀ hGpos (by positivity)] at hd_le
    exact_mod_cast (show (Fintype.card G : ℝ) * (hammingDist f g : ℝ) ≤ blrFailCount f by nlinarith)
  have hquad_nat :
      3 * Fintype.card G * hammingDist f g ≤ blrFailCount f + 6 * hammingDist f g ^ 2 := by
    rw [hε_eq] at hquad_g
    have hmul := mul_le_mul_of_nonneg_right hquad_g (sq_nonneg (Fintype.card G : ℝ))
    have hGne : (Fintype.card G : ℝ) ≠ 0 := ne_of_gt hGpos
    have hcl : (3 * ((hammingDist f g : ℝ) / Fintype.card G) -
          6 * ((hammingDist f g : ℝ) / Fintype.card G) ^ 2) * (Fintype.card G : ℝ) ^ 2 =
        3 * Fintype.card G * hammingDist f g - 6 * (hammingDist f g : ℝ) ^ 2 := by field_simp
    rw [hcl, div_mul_cancel₀ _ (pow_ne_zero 2 hGne)] at hmul
    exact_mod_cast (show (3 * Fintype.card G * hammingDist f g : ℝ) ≤
      (blrFailCount f : ℝ) + 6 * (hammingDist f g : ℝ) ^ 2 by linarith)
  exact ⟨g, ⟨h3d, hd_le_eps, hquad_nat⟩, fun g' ⟨h3d', _, hquad'⟩ =>
    coppersmith_hom_unique f hε_nat h3d hquad_nat h3d' hquad'⟩

/-- **`ZMod m` (and prime-field `𝔽_p = ZMod p`) BLR unique linear-form extraction** (`< 2 / 9`
threshold) [BlumLubyRubinfeld1993]: transfers uniqueness (`∃! c`), `3 δ < 1`, linear (`δ ≤ ε`),
and sharp quadratic (`3 δ - 6 δ² ≤ ε`) bounds from `coppersmith_group_decoding` to
`Fin n → ZMod m` for every nonzero modulus `m`. -/
theorem zmod_blr_decoding (m n : ℕ) [NeZero m]
    (h : (Fin n → ZMod m) → ZMod m)
    (hfail : 9 * blrFailCount h < 2 * m ^ (2 * n)) :
    ∃! c : Fin n → ZMod m,
      3 * hammingDist h (fun x => ∑ i, c i * x i) < m ^ n ∧
      m ^ n * hammingDist h (fun x => ∑ i, c i * x i) ≤ blrFailCount h ∧
      3 * m ^ n * hammingDist h (fun x => ∑ i, c i * x i) ≤
        blrFailCount h + 6 * hammingDist h (fun x => ∑ i, c i * x i) ^ 2 := by
  have hcard : Fintype.card (Fin n → ZMod m) = m ^ n := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hfail' : 9 * blrFailCount h < 2 * Fintype.card (Fin n → ZMod m) ^ 2 := by
    rw [hcard, ← pow_mul, mul_comm n 2]
    exact hfail
  obtain ⟨g, ⟨hg_lt, hg_lin, hg_quad⟩, huniq⟩ := coppersmith_group_decoding h hfail'
  have hg_eq : (g : (Fin n → ZMod m) → ZMod m) =
      fun x => ∑ i : Fin n, g (Pi.single i 1) * x i := by
    funext x
    have hx : x = ∑ i : Fin n, (x i).val • Pi.single i (1 : ZMod m) := by
      funext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val]
      rw [sum_ite_eq, ite_eq_left (mem_univ j)]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  refine ⟨fun i => g (Pi.single i 1), ?_, ?_⟩
  · dsimp only
    rw [← hg_eq, ← hcard]
    exact ⟨hg_lt, hg_lin, hg_quad⟩
  · intro c ⟨hc_lt, hc_lin, hc_quad⟩
    let φ : (Fin n → ZMod m) →+ ZMod m := {
      toFun := fun x => ∑ i : Fin n, c i * x i
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, sum_add_distrib]
    }
    have hφ_fn : (φ : (Fin n → ZMod m) → ZMod m) = fun x => ∑ i : Fin n, c i * x i := rfl
    have hφ : φ = g := huniq φ ⟨by rw [hφ_fn, hcard]; exact hc_lt,
      by rw [hφ_fn, hcard]; exact hc_lin,
      by rw [hφ_fn, hcard]; exact hc_quad⟩
    funext i
    have hi : φ (Pi.single i 1) = g (Pi.single i 1) := congrArg (fun f => f (Pi.single i 1)) hφ
    simpa [φ, Pi.single_apply] using hi

/-- Exact BLR failure count `18` (`18 / 81 = 2 / 9`) for Coppersmith's `ZMod 9 → ZMod 3` map
[BlumLubyRubinfeld1993]. -/
theorem coppersmithMod9_blrFailCount : blrFailCount coppersmithMod9 = 18 := by decide

/-- Coppersmith's `coppersmithMod9` map lies at Hamming distance `≥ 6` (`6 / 9 = 2 / 3`) from
every additive homomorphism `ZMod 9 →+ ZMod 3` [BlumLubyRubinfeld1993]. -/
theorem coppersmithMod9_hammingDist_ge (φ : ZMod 9 →+ ZMod 3) :
    6 ≤ hammingDist coppersmithMod9 φ := by
  have hφ_eq : (φ : ZMod 9 → ZMod 3) = fun x => x.val • φ 1 := by
    funext x
    have hx : x = x.val • (1 : ZMod 9) := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    conv_lhs => rw [hx]
    rw [map_nsmul]
  rw [hφ_eq]
  have hall : ∀ a : ZMod 3, 6 ≤ hammingDist coppersmithMod9 (fun x : ZMod 9 => x.val • a) := by
    decide
  exact hall (φ 1)

end GroupBLR

end Cslib
