/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.RotationOrbit
public import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Divergence

/-!
# Entropies of the walk on rotation orbits

**[OpenAI2026HamiltonianPermanent, proof of Lemma 6.3].** The orbit of a uniform word has entropy
at least `p log₂ n - log₂ p`, since an orbit contains at most `p` words
(`Cslib.RotationOrbit.entropy_orbitLaw_ge`). A word reachable in `t` lazy steps of the walk on
words is determined by the numbers `c_i` of updates in each coordinate, `∑ c_i ≤ t`, and by the
letters reached in each coordinate within `c_i` lazy steps of `G`. There are at most `2^{t+p}`
such count vectors and `(D + 1)^t` letters, so a step of the averaged lazy walk on orbits has
entropy at most `t + p + t log₂ (D + 1)` (`Cslib.RotationOrbit.entropy_cesaro_le`). Counting
updates per coordinate instead of ordering them avoids a factor `log p`.

## Main results

* `Cslib.RotationOrbit.entropy_orbitLaw_ge` and `Cslib.RotationOrbit.entropy_cesaro_le`.
* `Cslib.RotationOrbit.cesaro_isStationary` and `Cslib.RotationOrbit.cesaro_apply`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Cslib.Probability Cslib.Probability.MarkovChain

namespace Cslib.RotationOrbit

variable {p : ℕ} [NeZero p] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

/-- The orbit of a uniform word. -/
noncomputable abbrev orbitLaw (p : ℕ) [NeZero p] (A : Type) [Fintype A] [Nonempty A] :
    PMF (Orbit p A) :=
  (PMF.uniformOfFintype (Fin p → A)).map mk

omit [DecidableEq A] [Nonempty A] in
open scoped Classical in
/-- An orbit contains at most `p` words. -/
private theorem card_fiber_le (v : Orbit p A) :
    (univ.filter fun x : Fin p → A => mk x = v).card ≤ p := by
  classical
  calc (univ.filter fun x : Fin p → A => mk x = v).card
      ≤ (univ.image fun k : Fin p => rotW k (Quotient.out v)).card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hv : mk (Quotient.out v) = mk x := by
          rw [hx]; exact Quotient.out_eq v
        obtain ⟨k, hk⟩ := mk_eq_mk_iff.1 hv
        exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk.symm⟩
    _ ≤ p := Finset.card_image_le.trans (by simp)

omit [DecidableEq A] in
/-- **The entropy of the orbit of a uniform word** is at least `p log₂ |A| - log₂ p`. -/
theorem entropy_orbitLaw_ge :
    p * Real.logb 2 (Fintype.card A) - Real.logb 2 p ≤ PMF.entropy (orbitLaw p A) := by
  classical
  set N := (Fintype.card (Fin p → A) : ℝ)
  have hN : 0 < N := by
    have : 0 < Fintype.card (Fin p → A) := Fintype.card_pos
    change (0 : ℝ) < (Fintype.card (Fin p → A) : ℝ)
    exact_mod_cast this
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hmass : ∀ v, ((orbitLaw p A) v).toReal ≤ p / N := fun v => by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
      split_ifs <;> simp)]
    simp only [PMF.uniformOfFintype_apply]
    calc ∑ x : Fin p → A, (if v = mk x then ((Fintype.card (Fin p → A) : ENNReal))⁻¹ else 0).toReal
        = ∑ x ∈ univ.filter (fun x : Fin p → A => mk x = v), N⁻¹ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : mk x = v
          · simp [h, N]
          · simp [Ne.symm h, h]
      _ ≤ p * N⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber_le v) (by positivity)
      _ = p / N := by ring
  rw [PMF.entropy_eq_sum_surprisal]
  have hsum : ∑ v, ((orbitLaw p A) v).toReal = 1 := PMF.sum_toReal _
  have hlow : Real.logb 2 (N / p) ≤ ∑ v, ((orbitLaw p A) v).toReal *
      PMF.surprisal (orbitLaw p A) v := by
    calc Real.logb 2 (N / p) = ∑ v, ((orbitLaw p A) v).toReal * Real.logb 2 (N / p) := by
          rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun v _ => by
          rcases (ENNReal.toReal_nonneg (a := (orbitLaw p A) v)).eq_or_lt with h0 | hpos
          · rw [← h0]; simp
          refine mul_le_mul_of_nonneg_left ?_ hpos.le
          rw [PMF.surprisal, ← Real.logb_inv]
          refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
          rw [le_inv_comm₀ (by positivity) hpos, inv_div]
          exact hmass v
  have hNp : Real.logb 2 (N / p) = p * Real.logb 2 (Fintype.card A) - Real.logb 2 p := by
    rw [Real.logb_div hN.ne' hp.ne']
    congr 1
    simp only [N, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.logb_pow]
  linarith

/-! ### Counting reachable words -/

section Reach

variable {Dg : Type} [Fintype Dg] [Nonempty Dg] (G : RotationMap A Dg)

/-- The letters reachable from `a` in at most `k` lazy steps of `G`. -/
private def GR (a : A) : ℕ → Finset A
  | 0 => {a}
  | k + 1 => GR a k ∪ (GR a k).biUnion fun b => univ.image (G.neighbor b)

omit [Fintype A] [Nonempty A] [Nonempty Dg] in
private theorem card_GR_le (a : A) : ∀ k, (GR G a k).card ≤ (Fintype.card Dg + 1) ^ k
  | 0 => by simp [GR]
  | k + 1 => by
    have ih := card_GR_le a k
    calc (GR G a (k + 1)).card
        ≤ (GR G a k).card + (GR G a k).card * Fintype.card Dg := by
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
          refine Finset.card_biUnion_le.trans ?_
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun b _ => Finset.card_image_le.trans (by simp)
      _ = (GR G a k).card * (Fintype.card Dg + 1) := by ring
      _ ≤ (Fintype.card Dg + 1) ^ k * (Fintype.card Dg + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

omit [Fintype A] [Nonempty A] [Nonempty Dg] in
private theorem neighbor_mem_GR {a b : A} {k : ℕ} (hb : b ∈ GR G a k) (d : Dg) :
    G.neighbor b d ∈ GR G a (k + 1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨d, by simp, rfl⟩⟩)

end Reach

/-- The count vectors of total at most `j`. -/
private def tuples (p j : ℕ) : Finset (Fin p → ℕ) :=
  (Fintype.piFinset fun _ => range (j + 1)).filter fun c => ∑ i, c i ≤ j

private theorem mem_tuples {p j : ℕ} {c : Fin p → ℕ} : c ∈ tuples p j ↔ ∑ i, c i ≤ j := by
  simp only [tuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have := Finset.single_le_sum (f := c) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private theorem sum_range_two_pow_le (j : ℕ) : ∑ t ∈ range (j + 1), 2 ^ (j - t) ≤ 2 ^ (j + 1) := by
  have hr := Finset.sum_range_reflect (fun u => 2 ^ u) (j + 1)
  simp only [Nat.add_sub_cancel] at hr
  rw [hr]
  have : ∀ n, ∑ u ∈ range n, 2 ^ u < 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  exact (this (j + 1)).le

/-- **Count vectors**: there are at most `2^{j+p}` vectors of `p` natural numbers with total at
most `j`. -/
private theorem card_tuples_le : ∀ p j : ℕ, (tuples p j).card ≤ 2 ^ (j + p)
  | 0, j => by
    calc (tuples 0 j).card ≤ (univ : Finset (Fin 0 → ℕ)).card := Finset.card_le_univ _
      _ = 1 := by simp
      _ ≤ _ := Nat.one_le_two_pow
  | p + 1, j => by
    have hsub : tuples (p + 1) j ⊆ (range (j + 1)).biUnion fun t =>
        (tuples p (j - t)).map ⟨Fin.cons t, Fin.cons_right_injective (α := fun _ => ℕ) t⟩ := by
      intro c hc
      rw [mem_tuples, Fin.sum_univ_succ] at hc
      refine Finset.mem_biUnion.2 ⟨c 0, Finset.mem_range.2 (by omega), Finset.mem_map.2
        ⟨Fin.tail c, mem_tuples.2 ?_, Fin.cons_self_tail c⟩⟩
      simp only [Fin.tail]
      omega
    calc (tuples (p + 1) j).card
        ≤ ∑ t ∈ range (j + 1), (tuples p (j - t)).card := by
          refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
          exact Finset.sum_le_sum fun t _ => by rw [Finset.card_map]
      _ ≤ ∑ t ∈ range (j + 1), 2 ^ (j - t) * 2 ^ p :=
          Finset.sum_le_sum fun t _ => by rw [← pow_add]; exact card_tuples_le p (j - t)
      _ = (∑ t ∈ range (j + 1), 2 ^ (j - t)) * 2 ^ p := by rw [Finset.sum_mul]
      _ ≤ 2 ^ (j + 1) * 2 ^ p := Nat.mul_le_mul_right _ (sum_range_two_pow_le j)
      _ = 2 ^ (j + (p + 1)) := by rw [← pow_add]; ring_nf

section Reach

variable {Dg : Type} [Fintype Dg] [Nonempty Dg] (G : RotationMap A Dg)

/-- The words reachable from `x` in at most `j` lazy steps: at most `c i` updates in coordinate
`i`, with `∑ c ≤ j`. -/
private def Reach (x : Fin p → A) (j : ℕ) : Finset (Fin p → A) :=
  (tuples p j).biUnion fun c => Fintype.piFinset fun i => GR G (x i) (c i)

omit [NeZero p] [Fintype A] [Nonempty A] [Nonempty Dg] in
private theorem mem_Reach {x y : Fin p → A} {j : ℕ} :
    y ∈ Reach G x j ↔ ∃ c : Fin p → ℕ, ∑ i, c i ≤ j ∧ ∀ i, y i ∈ GR G (x i) (c i) := by
  simp only [Reach, Finset.mem_biUnion, Fintype.mem_piFinset, mem_tuples]

omit [NeZero p] [Fintype A] [Nonempty A] [Nonempty Dg] in
/-- **The number of reachable words.** -/
private theorem card_Reach_le (x : Fin p → A) (j : ℕ) :
    (Reach G x j).card ≤ 2 ^ (j + p) * (Fintype.card Dg + 1) ^ j := by
  calc (Reach G x j).card
      ≤ ∑ c ∈ tuples p j, (Fintype.piFinset fun i => GR G (x i) (c i)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ tuples p j, (Fintype.card Dg + 1) ^ j := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [Fintype.card_piFinset]
        calc ∏ i, (GR G (x i) (c i)).card ≤ ∏ i, (Fintype.card Dg + 1) ^ c i :=
              Finset.prod_le_prod fun i _ => card_GR_le G (x i) (c i)
          _ = (Fintype.card Dg + 1) ^ ∑ i, c i := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (mem_tuples.1 hc)
    _ = (tuples p j).card * (Fintype.card Dg + 1) ^ j := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_tuples_le p j)

omit [NeZero p] [Fintype A] [Nonempty A] [Nonempty Dg] in
private theorem update_mem_Reach {x y : Fin p → A} {j : ℕ} (hy : y ∈ Reach G x j)
    (i : Fin p) (d : Dg) :
    Function.update y i (G.neighbor (y i) d) ∈ Reach G x (j + 1) := by
  obtain ⟨c, hc, hy⟩ := (mem_Reach G).1 hy
  refine (mem_Reach G).2 ⟨Function.update c i (c i + 1), ?_, fun k => ?_⟩
  · rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
    have := Finset.sum_erase_add univ c (Finset.mem_univ i)
    rw [← Finset.sdiff_singleton_eq_erase] at this
    omega
  · by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; exact neighbor_mem_GR G (hy k) d
    · simp only [Function.update_of_ne hk]; exact hy k

end Reach

/-! ### Steps of the averaged lazy walk -/

section Steps

variable {Dg : Type} [Fintype Dg] [Nonempty Dg] (G : RotationMap A Dg)

omit [NeZero p] [Fintype A] [Nonempty A] [Nonempty Dg] in
private theorem Reach_mono_le (x : Fin p → A) {a b : ℕ} (hab : a ≤ b) : Reach G x a ⊆ Reach G x b :=
  fun y hy => by
    obtain ⟨c, hc, hy⟩ := (mem_Reach G).1 hy
    exact (mem_Reach G).2 ⟨c, hc.trans hab, hy⟩

omit [Fintype A] [Nonempty A] in
/-- **Lazy steps of the walk on words stay among the reachable words.** -/
private theorem lazy_pow_ne_zero (x : Fin p → A) :
    ∀ j (y : Fin p → A), ((wordWalk (p := p) G).lazy ^ j) x y ≠ 0 → y ∈ Reach G x j
  | 0, y, hy => by
    rw [pow_zero, MarkovChain.one_apply] at hy
    have : y = x := by
      by_contra h
      exact hy (PMF.pure_apply_of_ne _ _ h)
    subst this
    exact (mem_Reach G).2 ⟨0, by simp, fun i => by simp [GR]⟩
  | j + 1, y, hy => by
    rw [MarkovChain.pow_succ_apply, PMF.bind_apply] at hy
    obtain ⟨z, hz⟩ : ∃ z, ((wordWalk G).lazy ^ j) x z * (wordWalk G).lazy z y ≠ 0 := by
      by_contra h
      push Not at h
      exact hy (tsum_eq_zero_iff.2 h)
    obtain ⟨hz1, hz2⟩ := mul_ne_zero_iff.1 hz
    have hzR := lazy_pow_ne_zero x j z hz1
    rw [MarkovChain.lazy_apply_eq] at hz2
    by_cases hw : (wordWalk G) z y = 0
    · rw [hw, mul_zero, zero_add] at hz2
      have : y = z := by
        by_contra h
        exact hz2 (by rw [PMF.pure_apply_of_ne _ _ h, mul_zero])
      subst this
      exact Reach_mono_le G x (Nat.le_succ j) hzR
    · rw [RotationMap.randomWalk_apply_eq_map] at hw
      obtain ⟨⟨i, d⟩, -, hq⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hw)
      rw [wordRot_neighbor] at hq
      subst hq
      exact update_mem_Reach G hzR i d

/-- The time average of the first `T` powers of the lazy version of a chain. -/
@[expose] noncomputable def cesaro {β : Type*} (K : MarkovChain β) (T : ℕ) [NeZero T] :
    MarkovChain β :=
  ⟨fun v => (PMF.uniformOfFintype (Fin T)).bind fun j => (K.lazy ^ (j.val + 1)) v⟩

theorem cesaro_isStationary {β : Type*} {K : MarkovChain β} {μ : PMF β} (hK : K.IsStationary μ)
    (T : ℕ) [NeZero T] : (cesaro K T).IsStationary μ := by
  change μ.bind (fun v => (PMF.uniformOfFintype (Fin T)).bind fun j => (K.lazy ^ (j.val + 1)) v) = μ
  rw [PMF.bind_comm]
  have : ∀ j : Fin T, μ.bind (fun v => (K.lazy ^ (j.val + 1)) v) = μ := fun j =>
    (hK.lazy.pow (j.val + 1))
  simp only [this, PMF.bind_const]

theorem cesaro_apply {β : Type*} (K : MarkovChain β) (T : ℕ) [NeZero T] (v w : β) :
    (cesaro K T v w).toReal = (∑ j : Fin T, ((K.lazy ^ (j.val + 1)) v w).toReal) / T := by
  change (((PMF.uniformOfFintype (Fin T)).bind fun j => (K.lazy ^ (j.val + 1)) v) w).toReal = _
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top
    (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fin]
  simp only [ENNReal.toReal_natCast]
  ring

omit [Fintype A] [DecidableEq A] [Nonempty A] in
/-- **A step of the averaged lazy walk on orbits has small entropy**: at most
`T + p + T log₂ (D + 1)` bits. -/
theorem entropy_cesaro_le [Finite A] (T : ℕ) [NeZero T] (v : Orbit p A) :
    PMF.entropy (cesaro (orbitWalk p G) T v) ≤
      (T + p) + T * Real.logb 2 (Fintype.card Dg + 1) := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨x, rfl⟩ := exists_mk v
  have hsupp : ∀ w, cesaro (orbitWalk p G) T (mk x) w ≠ 0 → w ∈ (Reach G x T).image mk := by
    intro w hw
    change ((PMF.uniformOfFintype (Fin T)).bind fun j =>
      ((orbitWalk p G).lazy ^ (j.val + 1)) (mk x)) w ≠ 0 at hw
    rw [PMF.bind_apply] at hw
    obtain ⟨j, hj⟩ : ∃ j : Fin T, (PMF.uniformOfFintype (Fin T)) j *
        ((orbitWalk p G).lazy ^ (j.val + 1)) (mk x) w ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (tsum_eq_zero_iff.2 h)
    have hj2 := (mul_ne_zero_iff.1 hj).2
    rw [((orbitWalk_mk G).lazy.pow (j.val + 1)) x] at hj2
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hj2)
    exact Finset.mem_image_of_mem _ (Reach_mono_le G x (by omega)
      (lazy_pow_ne_zero G x _ y ((PMF.mem_support_iff _ _).1 hy)))
  refine (PMF.entropy_le_logb_card_of_support_subset _ (s := (Reach G x T).image mk)
    (fun {w} hw => hsupp w hw)).trans ?_
  have hc : ((Reach G x T).image mk).card ≤ 2 ^ (T + p) * (Fintype.card Dg + 1) ^ T :=
    Finset.card_image_le.trans (card_Reach_le G x T)
  have hpos : (0 : ℝ) < ((Reach G x T).image mk).card := by
    have : x ∈ Reach G x T := Reach_mono_le G x (Nat.zero_le T)
      ((mem_Reach G).2 ⟨0, by simp, fun i => by simp [GR]⟩)
    exact_mod_cast Finset.card_pos.2 ⟨mk x, Finset.mem_image_of_mem _ this⟩
  calc Real.logb 2 ((Reach G x T).image mk).card
      ≤ Real.logb 2 ((2 : ℝ) ^ (T + p) * (Fintype.card Dg + 1) ^ T) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hc)
    _ = _ := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        push_cast
        ring

end Steps

end Cslib.RotationOrbit
