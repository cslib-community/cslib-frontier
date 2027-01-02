/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TrellisLinearDistance
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Wyner–Ash codes

A Wyner–Ash code is a convolutional code with one check symbol in each block. Its generator matrix
is the identity with one more column of the entries `1 + X * g i`, for distinct nonzero polynomials
`g i`. The free distance is at least three, and it is three if the constant `1` is among the `g i`.

## Main definitions

* `Cslib.Code.wynerAsh`: the generator matrix.

## Main results

* `Cslib.Code.three_le_freeDist_wynerAsh`: the free distance is at least three.
* `Cslib.Code.freeDist_wynerAsh`: it is three if the constant `1` is among the `g i`.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 14.22, p. 512][Roth2006]
-/

public section

open Polynomial Matrix

namespace Cslib.Code

variable {F : Type*} {k : ℕ}

/-- The identity matrix with one more column of entries `1 + X * g i`, [Roth2006], Problem 14.22,
p. 512. -/
@[expose] noncomputable def wynerAsh [Semiring F] (g : Fin k → F[X]) :
    Matrix (Fin k) (Fin (k + 1)) F[X] :=
  Matrix.of fun i => Fin.snoc (Pi.single i 1) (1 + X * g i)

variable [CommRing F]

section

variable (g : Fin k → F[X]) {u : ℕ → Fin k → F} {c : ℕ → Fin (k + 1) → F}
  (h : LinearStateMachine.series c =
    LinearStateMachine.series u ᵥ* (wynerAsh g).map coeToPowerSeries.ringHom)

include h

private theorem apply_castSucc (t : ℕ) (i : Fin k) : c t i.castSucc = u t i := by
  rw [← LinearStateMachine.coeff_series c, h, ← LinearStateMachine.coeff_series u]
  congr 1
  simp only [vecMul, dotProduct, map_apply, wynerAsh, of_apply, Fin.snoc_castSucc]
  rw [Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj.symm, map_zero, mul_zero],
    Pi.single_eq_same, map_one, mul_one]

private theorem apply_last (t : ℕ) : c t (Fin.last k) =
    PowerSeries.coeff t (∑ i, LinearStateMachine.series u i * ((1 + X * g i : F[X]) :
      PowerSeries F)) := by
  rw [← LinearStateMachine.coeff_series c, h]
  simp only [vecMul, dotProduct, map_apply, wynerAsh, of_apply, Fin.snoc_last,
    coeToPowerSeries.ringHom_apply]

/-- At the time `r` of the first nonzero input symbols, the check symbol is their sum. -/
private theorem last_eq_sum {r : ℕ} (hr : ∀ t < r, u t = 0) :
    c r (Fin.last k) = ∑ i, u r i := by
  rw [apply_last g h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (r, 0)]
  · simp [LinearStateMachine.coeff_series]
  · rintro ⟨a, b⟩ hab hne
    have hab := Finset.mem_antidiagonal.mp hab
    have ha : a < r := by
      refine lt_of_le_of_ne (by omega) fun ha => hne (Prod.ext ha ?_)
      change a + b = r at hab
      change b = 0
      omega
    rw [LinearStateMachine.coeff_series, hr a ha, Pi.zero_apply, zero_mul]
  · intro h0
    exact absurd (Finset.mem_antidiagonal.mpr (add_zero r)) h0

/-- If all input symbols are at time `r`, the check symbols after that time are coefficients of a
combination of the polynomials `g i`. -/
private theorem last_add {r : ℕ} (hr : ∀ t ≠ r, u t = 0) (t : ℕ) :
    c (r + 1 + t) (Fin.last k) = ∑ i, u r i * (g i).coeff t := by
  rw [apply_last g h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (r, t + 1)]
  · simp [LinearStateMachine.coeff_series]
  · rintro ⟨a, b⟩ hab hne
    have hab : a + b = r + 1 + t := Finset.mem_antidiagonal.mp hab
    have ha : a ≠ r := fun ha => hne (Prod.ext ha (by change b = t + 1; omega))
    rw [LinearStateMachine.coeff_series, hr a ha, Pi.zero_apply, zero_mul]
  · intro h0
    exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h0

/-- The weight of the output is the weight of the input plus the number of nonzero check symbols. -/
private theorem streamWeight_eq : LinearStateMachine.streamWeight c =
    {p : ℕ × Fin k | u p.1 p.2 ≠ 0}.encard + {t | c t (Fin.last k) ≠ 0}.encard := by
  have h₁ : Function.Injective (Prod.map id Fin.castSucc : ℕ × Fin k → ℕ × Fin (k + 1)) :=
    Function.injective_id.prodMap (Fin.castSucc_injective k)
  have h₂ : Function.Injective fun t : ℕ => (t, Fin.last k) := fun _ _ e => congrArg Prod.fst e
  rw [← h₁.injOn.encard_image, ← h₂.injOn.encard_image, ← Set.encard_union_eq]
  · refine congrArg Set.encard (Set.ext fun ⟨t, j⟩ => ?_)
    induction j using Fin.lastCases with
    | last => simp [(Fin.castSucc_lt_last _).ne]
    | cast j => simp [apply_castSucc g h, (Fin.castSucc_lt_last _).ne']
  · rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ ⟨t, -, e⟩
    exact (Fin.castSucc_lt_last p.2).ne (congrArg Prod.snd e).symm

private theorem three_le [IsDomain F] (hg : Function.Injective g) (hg₀ : ∀ i, g i ≠ 0)
    (hu : ∃ t, u t ≠ 0) :
    3 ≤ LinearStateMachine.streamWeight c := by
  classical
  let r := Nat.find hu
  have hr : ∀ t < r, u t = 0 := fun t ht => not_ne_iff.mp (Nat.find_min hu ht)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (Nat.find_spec hu)
  change u r i ≠ 0 at hi
  rw [streamWeight_eq g h]
  by_cases hj : ∃ j ≠ i, u r j ≠ 0
  · obtain ⟨j, hji, hj⟩ := hj
    by_cases hp : ∃ p : ℕ × Fin k, u p.1 p.2 ≠ 0 ∧ p ≠ (r, i) ∧ p ≠ (r, j)
    · obtain ⟨p, hp, hpi, hpj⟩ := hp
      refine le_add_right ((Set.encard_eq_three.mpr
        ⟨p, (r, i), (r, j), hpi, hpj, by simp [hji.symm], rfl⟩).symm.trans_le ?_)
      exact Set.encard_le_encard (by simp [Set.insert_subset_iff, hp, hi, hj])
    push Not at hp
    have hz : ∀ t ≠ r, u t = 0 := fun t ht => funext fun l => by
      by_contra hl
      exact ht (congrArg Prod.fst (hp (t, l) hl fun e => ht (congrArg Prod.fst e)))
    have pair (f : Fin k → F) : ∑ l, u r l * f l = u r i * f i + u r j * f j := by
      refine Fintype.sum_eq_add i j hji.symm fun l hl => ?_
      rw [not_ne_iff.mp fun h0 => hl.2 (congrArg Prod.snd (hp (r, l) h0 (by simp [hl.1]))),
        zero_mul]
    have h₂ : 2 ≤ {p : ℕ × Fin k | u p.1 p.2 ≠ 0}.encard := by
      rw [← Set.encard_pair (show (r, i) ≠ (r, j) by simp [hji.symm])]
      exact Set.encard_le_encard (by simp [Set.insert_subset_iff, hi, hj])
    refine (add_le_add h₂ (Set.one_le_encard_iff_nonempty.mpr ?_)).trans' (by norm_num)
    by_contra hT
    have hT (t : ℕ) : c t (Fin.last k) = 0 := by
      by_contra ht
      exact hT ⟨t, ht⟩
    have h₁ : u r i + u r j = 0 := by
      simpa using (pair 1).symm.trans (by simpa using (last_eq_sum g h hr).symm.trans (hT r))
    refine hji (hg (AddMonoidAlgebra.ext (Finsupp.ext fun t => ?_))).symm
    have e := (pair fun l => (g l).coeff t).symm.trans ((last_add g h hz t).symm.trans (hT _))
    rw [eq_neg_of_add_eq_zero_right h₁, neg_mul, ← sub_eq_add_neg, ← mul_sub] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hi)
  push Not at hj
  have single (f : Fin k → F) : ∑ l, u r l * f l = u r i * f i :=
    Fintype.sum_eq_single i fun l hl => by rw [hj l hl, zero_mul]
  have hcr : c r (Fin.last k) ≠ 0 :=
    (last_eq_sum g h hr).trans_ne (by simpa using (single 1).trans_ne (by simpa using hi))
  by_cases hp : ∃ p : ℕ × Fin k, u p.1 p.2 ≠ 0 ∧ p ≠ (r, i)
  · obtain ⟨p, hp, hpi⟩ := hp
    have h₂ : 2 ≤ {p : ℕ × Fin k | u p.1 p.2 ≠ 0}.encard := by
      rw [← Set.encard_pair hpi]
      exact Set.encard_le_encard (by simp [Set.insert_subset_iff, hi, hp])
    exact (add_le_add h₂ (Set.one_le_encard_iff_nonempty.mpr ⟨r, hcr⟩)).trans' (by norm_num)
  push Not at hp
  have hz : ∀ t ≠ r, u t = 0 := fun t ht => funext fun l => by
    by_contra hl
    exact ht (congrArg Prod.fst (hp (t, l) hl))
  obtain ⟨t, ht⟩ : ∃ t, (g i).coeff t ≠ 0 := by
    by_contra! h0
    exact hg₀ i (AddMonoidAlgebra.ext (Finsupp.ext h0))
  have h₂ : 2 ≤ {t | c t (Fin.last k) ≠ 0}.encard := by
    rw [← Set.encard_pair (show r ≠ r + 1 + t by omega)]
    refine Set.encard_le_encard (Set.insert_subset hcr (Set.singleton_subset_iff.mpr ?_))
    exact ((last_add g h hz t).trans (single _)).trans_ne (mul_ne_zero hi ht)
  exact (add_le_add (Set.one_le_encard_iff_nonempty.mpr ⟨(r, i), hi⟩) h₂).trans' (by norm_num)

end

private theorem series_output {g : Fin k → F[X]} {m : ℕ} (G : LinearStateMachine F k (k + 1) m)
    (hG : G.response = (wynerAsh g).map coeToPowerSeries.ringHom) (u : ℕ → Fin k → F) :
    LinearStateMachine.series (G.output 0 u) =
      LinearStateMachine.series u ᵥ* (wynerAsh g).map coeToPowerSeries.ringHom := by
  rw [LinearStateMachine.series_output_zero, hG]

/-- The free distance is at least three if the `g i` are distinct and nonzero. -/
theorem three_le_freeDist_wynerAsh [IsDomain F] [DecidableEq F] {g : Fin k → F[X]}
    (hg : Function.Injective g) (hg₀ : ∀ i, g i ≠ 0) {m : ℕ}
    (G : LinearStateMachine F k (k + 1) m)
    (hG : G.response = (wynerAsh g).map coeToPowerSeries.ringHom) :
    3 ≤ G.encoder.freeDist 0 := by
  rw [LinearStateMachine.freeDist_eq_iInf_streamWeight]
  refine le_iInf₂ fun u hu => three_le g (series_output G hG u) hg hg₀ ?_
  by_contra! h0
  rw [show u = 0 from funext h0] at hu
  exact hu (funext fun t => by simp [LinearStateMachine.output, LinearStateMachine.label,
    LinearStateMachine.state_zero])

/-- **Wyner–Ash codes have free distance three**, [Roth2006], Problem 14.22, p. 512. The source
takes for the `g i` all nonzero polynomials of degree less than a positive number. It is enough that
they are distinct and nonzero and include the constant `1`. The code is given by any linear state
machine with this response. -/
theorem freeDist_wynerAsh [IsDomain F] [DecidableEq F] {g : Fin k → F[X]}
    (hg : Function.Injective g)
    (hg₀ : ∀ i, g i ≠ 0) (h₁ : 1 ∈ Set.range g) {m : ℕ} (G : LinearStateMachine F k (k + 1) m)
    (hG : G.response = (wynerAsh g).map coeToPowerSeries.ringHom) :
    G.encoder.freeDist 0 = 3 := by
  refine le_antisymm ?_ (three_le_freeDist_wynerAsh hg hg₀ G hG)
  rw [LinearStateMachine.freeDist_eq_iInf_streamWeight]
  obtain ⟨i, hi⟩ := h₁
  let u : ℕ → Fin k → F := fun t => if t = 0 then Pi.single i 1 else 0
  have hr : ∀ t ≠ 0, u t = 0 := fun t ht => ite_eq_right ht
  have hu0 : u 0 = Pi.single i 1 := rfl
  have hout := series_output G hG u
  refine iInf₂_le_of_le u (fun h => ?_) ?_
  · have h0 := apply_castSucc g hout 0 i
    rw [h, hu0, Pi.single_eq_same] at h0
    exact zero_ne_one h0
  rw [streamWeight_eq g hout]
  refine (add_le_add (Set.encard_le_encard (t := {(0, i)}) fun p hp => ?_)
    (Set.encard_le_encard (t := {0, 1}) fun t ht => ?_)).trans_eq
      (by rw [Set.encard_singleton, Set.encard_pair zero_ne_one]; norm_num)
  · obtain ⟨t, j⟩ := p
    change u t j ≠ 0 at hp
    obtain rfl : t = 0 := by
      by_contra ht
      exact hp (congrFun (hr t ht) j)
    have hj : j = i := by
      by_contra hj
      exact hp (by rw [hu0, Pi.single_eq_of_ne hj])
    rw [hj, Set.mem_singleton_iff]
  · match t with
    | 0 => simp
    | 1 => simp
    | t + 2 =>
      refine absurd ?_ ht
      rw [show t + 2 = 0 + 1 + (t + 1) by omega, last_add g hout hr, hu0]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = i
      · rw [hl, hi, coeff_one, ite_eq_right (Nat.succ_ne_zero t), mul_zero]
      · rw [Pi.single_eq_of_ne hl, zero_mul]

end Cslib.Code
