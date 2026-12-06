/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.MatchingVectorZ6
public import CslibFrontier.Foundations.FieldTheory.Finite.UnitSum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matched prime-modulus controls and sharpness boundaries for `ZMod 6` catalytic TreeEval

Certifies the structural separation and tightness boundaries surrounding `ZMod 6` matching-vector
catalytic TreeEval (`Cslib.TreeEval.MVZ6`):

1. **Prime-modulus matching-vector ceilings (`f2_mv_card_le`, `f3_mv_card_le`):** over prime
   fields `ZMod 2` and `ZMod 3`, matching-vector families in dimension `D` are bounded by `D + 1`
   (linear, `≤ D` for odd `D`) over `ZMod 2` and `D * (D + 1) / 2 + 1` (quadratic Veronese, `≤ 7`
   at `D = 3`) over `ZMod 3`—contrasting `MVFamilyZ6.quadratic`, which produces `D²` matching
   vectors over composite `ZMod 6 ^ D` for every `D` (`9 ≥ 8` at `D = 3`).
2. **Phase-1 self-normalization necessity (`phase1_beta_impossible_mod2`,
   `phase1_beta_impossible_mod3`):** coset-sum obstructions prove that no `τ`-independent CRT
   indicator can recover a nonzero constant over `F4` or `ZMod 3`, showing Phase-1 normalization in
   `fusedWalk` is unavoidable.
3. **Sharp Cook–Mertz `u = ∞` leading-coefficient unmasking (`sum_units_eval_add_coeff`,
   `sum_units_eval_mul_add_add_coeff`, `cook_mertz_degree_card_sharp`):** adding the
   degree-`(|K| - 1)` leading coefficient tightens Cook–Mertz unmasking from `deg < |K| - 1` to
   `deg ≤ |K| - 1` (`|K| ≥ 2b + 1`), and `cook_mertz_degree_card_sharp` proves for every finite
   field `K` that two degree-`|K|` polynomials agree on `Kˣ` and share the same leading coefficient
   while differing at `0`, certifying `|K| = 2b` fails.
4. **Chunked `ZMod 6` algebraic AM-GM inequality (`chunked_z6_amgm_ceiling`):**
   `27 * q ^ 2 * D * h ^ 2 ≤ 4 * (q * D + q * h) ^ 3`, the algebraic AM-GM bound underlying the
   `Ω(t ^ (2 / 3) / (log t) ^ (1 / 3))` chunked-space trade-off for any chunk count `q ≥ 1`.

## Main results

* `Cslib.TreeEval.MVZ6.f2_mv_impossible_of_even_gt`, `Cslib.TreeEval.MVZ6.f2_mv_card_le`:
  general prime-`2` matching-vector upper bound (`M ≤ D + 1`, and `M ≤ D` for even `M`).
* `Cslib.TreeEval.MVZ6.f3_mv_impossible_of_quad_gt`, `Cslib.TreeEval.MVZ6.f3_mv_card_le`:
  general prime-`3` quadratic-Veronese matching-vector upper bound (`M ≤ D * (D + 1) / 2 + 1`).
* `Cslib.TreeEval.MVZ6.phase1_beta_impossible_mod2`,
  `Cslib.TreeEval.MVZ6.phase1_beta_impossible_mod3`: unavoidable Phase-1 normalization over `F4`
  and `ZMod 3`.
* `Cslib.TreeEval.MVZ6.sum_units_eval_add_coeff`,
  `Cslib.TreeEval.MVZ6.sum_units_eval_mul_add_add_coeff`: sharp `deg ≤ |K| - 1` Cook–Mertz
  leading-coefficient unmasking over every finite field `K`.
* `Cslib.TreeEval.MVZ6.cook_mertz_degree_card_sharp`: universal finite-field sharpness obstruction
  at `deg = |K|` (`(X + 1) ^ |K|` vs `(X + 1) * X ^ (|K| - 1)`).
* `Cslib.TreeEval.MVZ6.chunked_z6_amgm_ceiling`: algebraic AM-GM inequality underlying the chunked
  `ZMod 6` space trade-off.

## References

* [J. Cook and I. Mertz, *Tree Evaluation is in Space O(log n · log log n)*][CookMertz2024]
* [V. Grolmusz, *A Note on Set Systems with No Union of Cardinality 0 Modulo m*][Grolmusz2003]
-/

public section

namespace Cslib.TreeEval.MVZ6

/-! ## 1. Prime-Field Matching-Vector Impossibility Controls (`ZMod 2` and `ZMod 3`) -/

private theorem exists_nonzero_ker {R α : Type*} [Ring R] [Fintype R] [Fintype α]
    (hR : 1 < Fintype.card R) {M : ℕ} (hM : Fintype.card α < M) (A : Fin M → α → R) :
    ∃ c : Fin M → R, (∃ i, c i ≠ 0) ∧ ∀ a : α, ∑ i : Fin M, c i * A i a = 0 := by
  classical
  let φ : (Fin M → R) → (α → R) := fun c a => ∑ i : Fin M, c i * A i a
  have hlt : Fintype.card (α → R) < Fintype.card (Fin M → R) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_lt_pow_right hR hM
  obtain ⟨c1, c2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hlt
  refine ⟨fun i => c1 i - c2 i, ?_, fun a => ?_⟩
  · by_contra h
    push Not at h
    exact hne (funext fun i => sub_eq_zero.mp (h i))
  · have h1 := congrFun heq a
    dsimp only [φ] at h1
    simp only [sub_mul, Finset.sum_sub_distrib, h1, sub_self]

private theorem sum_ite_ne_eq_sub {R : Type*} [AddCommGroup R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : ι → R) (j : ι) :
    (∑ i : ι, if i = j then 0 else f i) = (∑ i : ι, f i) - f j := by
  have hsplit : ∑ i : ι, f i =
      (∑ i : ι, if i = j then f i else 0) + (∑ i : ι, if i = j then 0 else f i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_ite_eq'] at hsplit
  simp only [Finset.mem_univ, ↓reduceIte] at hsplit
  exact eq_sub_of_add_eq' hsplit.symm

private theorem sum_sub_self_eq_zero_absurd {R : Type*} [CommRing R] {M : ℕ} {c : Fin M → R}
    (hne : ∃ i, c i ≠ 0) (hc : ∀ j : Fin M, (∑ i : Fin M, c i) - c j = 0)
    (hM : ∀ x : R, x = (M : R) * x → x = 0) : False := by
  set s : R := ∑ i : Fin M, c i
  have hce : ∀ j : Fin M, c j = s := fun j => (sub_eq_zero.mp (hc j)).symm
  have hs0 : s = 0 := by
    have hsum : s = ∑ _j : Fin M, s := Finset.sum_congr rfl fun j _ => hce j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact hM s hsum
  obtain ⟨i, hi⟩ := hne
  exact hi (by rw [hce i, hs0])

/-- **Prime `ZMod 2` matching-vector obstruction (even `M > D`):** no `M` vectors in `ZMod 2 ^ D`
can satisfy `u_i · v_i = 0` and `u_i · v_j = 1` for all `i ≠ j` when `D < M` and `M` is even. -/
theorem f2_mv_impossible_of_even_gt {D M : ℕ} (hD : D < M) (heven : Even M) :
    ¬ ∃ (u v : Fin M → Fin D → ZMod 2),
      (∀ i, ∑ k : Fin D, u i k * v i k = 0) ∧
      (∀ i j, i ≠ j → ∑ k : Fin D, u i k * v j k = 1) := by
  rintro ⟨u, v, hdiag, hoff⟩
  obtain ⟨c, hc_ne, hc_ker⟩ :=
    exists_nonzero_ker (R := ZMod 2) (by decide) (by simpa using hD) u
  have hcj : ∀ j : Fin M, (∑ i : Fin M, c i) - c j = 0 := fun j => by
    have hdot : ∑ k : Fin D, (∑ i : Fin M, c i * u i k) * v j k = 0 := by simp [hc_ker]
    have hswap : ∑ k : Fin D, (∑ i : Fin M, c i * u i k) * v j k =
        ∑ i : Fin M, c i * (∑ k : Fin D, u i k * v j k) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have hterm : ∀ i : Fin M,
        c i * (∑ k : Fin D, u i k * v j k) = if i = j then 0 else c i := fun i => by
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · simp [hij, hoff i j hij]
    rw [hswap] at hdot
    simp_rw [hterm] at hdot
    rwa [sum_ite_ne_eq_sub] at hdot
  refine sum_sub_self_eq_zero_absurd hc_ne hcj fun x hx => ?_
  obtain ⟨m, rfl⟩ := heven
  have hz : ((m + m : ℕ) : ZMod 2) = 0 := by
    rw [show m + m = 2 * m by omega, Nat.cast_mul, Nat.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  rwa [hz, zero_mul] at hx

/-- **General prime `ZMod 2` matching-vector ceiling (`M ≤ D + 1`):** for every dimension `D` and
every `M > D + 1`, no `M` vectors in `ZMod 2 ^ D` form a matching-vector family. -/
theorem f2_mv_card_le {D M : ℕ} (hM : D + 1 < M) :
    ¬ ∃ (u v : Fin M → Fin D → ZMod 2),
      (∀ i, ∑ k : Fin D, u i k * v i k = 0) ∧
      (∀ i j, i ≠ j → ∑ k : Fin D, u i k * v j k = 1) := by
  rintro ⟨u, v, hdiag, hoff⟩
  let M' := 2 * (D / 2 + 1)
  have hle : M' ≤ M := by omega
  have hD : D < M' := by omega
  have heven : Even M' := ⟨D / 2 + 1, by omega⟩
  refine f2_mv_impossible_of_even_gt hD heven
    ⟨fun i => u (Fin.castLE hle i), fun i => v (Fin.castLE hle i),
      fun i => hdiag _, fun i j hij => hoff _ _ (fun h => hij (Fin.castLE_injective hle h))⟩

private theorem card_upperTri (D : ℕ) :
    Fintype.card {p : Fin D × Fin D // p.1 ≤ p.2} = D * (D + 1) / 2 := by
  induction D with
  | zero =>
    have : IsEmpty {p : Fin 0 × Fin 0 // p.1 ≤ p.2} := ⟨fun p => Fin.elim0 p.val.1⟩
    simp
  | succ D ih =>
    let e : {p : Fin (D + 1) × Fin (D + 1) // p.1 ≤ p.2} ≃
        {p : Fin D × Fin D // p.1 ≤ p.2} ⊕ Fin (D + 1) :=
      { toFun := fun ⟨(a, b), hab⟩ =>
          if hb : b.val < D then
            Sum.inl ⟨(⟨a.val, lt_of_le_of_lt hab hb⟩, ⟨b.val, hb⟩), hab⟩
          else Sum.inr a
        invFun := fun s =>
          match s with
          | Sum.inl ⟨(a, b), hab⟩ => ⟨(a.castSucc, b.castSucc), hab⟩
          | Sum.inr a => ⟨(a, Fin.last D), Fin.le_last a⟩
        left_inv := fun ⟨(a, b), hab⟩ => by
          by_cases hb : b.val < D
          · simp [hb]
          · have hbl : b = Fin.last D := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hb) b.isLt)
            subst hbl
            simp
        right_inv := fun s => by
          rcases s with ⟨⟨a, b⟩, hab⟩ | a
          · simp [b.isLt]
          · simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin]
    have heven : 2 ∣ D * (D + 1) := Nat.even_mul_succ_self D |>.two_dvd
    obtain ⟨t, ht⟩ := heven
    have h1 : D * (D + 1) / 2 = t := by omega
    have h2 : (D + 1) * (D + 1 + 1) = 2 * (t + (D + 1)) := by
      have : (D + 1) * (D + 1 + 1) = D * (D + 1) + 2 * (D + 1) := by ring
      omega
    omega

private theorem f3_mv_quad_step {D M : ℕ} (u v : Fin M → Fin D → ZMod 3)
    (hdiag : ∀ i, ∑ k : Fin D, u i k * v i k = 0)
    (hoff : ∀ i j, i ≠ j → ∑ k : Fin D, u i k * v j k ≠ 0)
    (c : Fin M → ZMod 3) (hc_quad : ∀ a b : Fin D, ∑ i : Fin M, c i * (u i a * u i b) = 0)
    (j : Fin M) : (∑ i : Fin M, c i) - c j = 0 := by
  have hsq0 : ∑ i : Fin M, c i * (∑ k : Fin D, u i k * v j k) ^ 2 = 0 := by
    have hexp : ∀ i : Fin M, (∑ k : Fin D, u i k * v j k) ^ 2 =
        ∑ a : Fin D, ∑ b : Fin D, (u i a * u i b) * (v j a * v j b) := fun i => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hfac : ∑ i : Fin M, c i * (u i a * u i b * (v j a * v j b)) =
        (∑ i : Fin M, c i * (u i a * u i b)) * (v j a * v j b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfac, hc_quad a b, zero_mul]
  have hz3 : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
  have hterm : ∀ i : Fin M,
      c i * (∑ k : Fin D, u i k * v j k) ^ 2 = if i = j then 0 else c i := fun i => by
    by_cases hij : i = j
    · subst hij; simp [hdiag]
    · simp [hij, hz3 _ (hoff i j hij)]
  simp_rw [hterm] at hsq0
  rwa [sum_ite_ne_eq_sub] at hsq0

/-- **Prime `ZMod 3` quadratic-Veronese obstruction (`M > D(D+1)/2`, `M % 3 ≠ 1`):** no `M`
vectors in `ZMod 3 ^ D` satisfy `u_i · v_i = 0` and `u_i · v_j ≠ 0` (`i ≠ j`). At `D = 3, M = 8`,
this contrasts `MVFamilyZ6.quadratic`, which achieves `9 ≥ 8` vectors over `ZMod 6 ^ 3`. -/
theorem f3_mv_impossible_of_quad_gt {D M : ℕ} (hD : D * (D + 1) / 2 < M) (hmod : M % 3 ≠ 1) :
    ¬ ∃ (u v : Fin M → Fin D → ZMod 3),
      (∀ i, ∑ k : Fin D, u i k * v i k = 0) ∧
      (∀ i j, i ≠ j → ∑ k : Fin D, u i k * v j k ≠ 0) := by
  rintro ⟨u, v, hdiag, hoff⟩
  obtain ⟨c, hc_ne, hc_tri⟩ :=
    exists_nonzero_ker (R := ZMod 3) (by decide) (by simpa [card_upperTri] using hD)
      (fun i (p : {p : Fin D × Fin D // p.1 ≤ p.2}) => u i p.val.1 * u i p.val.2)
  have hc_quad : ∀ a b : Fin D, ∑ i : Fin M, c i * (u i a * u i b) = 0 := fun a b => by
    rcases le_total a b with hab | hba
    · exact hc_tri ⟨(a, b), hab⟩
    · simpa only [mul_comm (u _ a)] using hc_tri ⟨(b, a), hba⟩
  refine sum_sub_self_eq_zero_absurd hc_ne (f3_mv_quad_step u v hdiag hoff c hc_quad) fun x hx => ?_
  have hm_ne1 : (M : ZMod 3) ≠ 1 := by
    intro h1
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    exact hmod hv
  have hzero : ∀ (a x : ZMod 3), a ≠ 1 → x = a * x → x = 0 := by decide
  exact hzero (M : ZMod 3) x hm_ne1 hx

/-- **General prime `ZMod 3` matching-vector ceiling (`M ≤ D(D+1)/2 + 1`):** for every `D` and
every `M > D * (D + 1) / 2 + 1`, no `M` vectors in `ZMod 3 ^ D` satisfy `u_i · v_i = 0` and
`u_i · v_j ≠ 0` (`i ≠ j`). -/
theorem f3_mv_card_le {D M : ℕ} (hM : D * (D + 1) / 2 + 1 < M) :
    ¬ ∃ (u v : Fin M → Fin D → ZMod 3),
      (∀ i, ∑ k : Fin D, u i k * v i k = 0) ∧
      (∀ i j, i ≠ j → ∑ k : Fin D, u i k * v j k ≠ 0) := by
  by_cases hm : M % 3 = 1
  · rintro ⟨u, v, hdiag, hoff⟩
    have hle : M - 1 ≤ M := by omega
    refine f3_mv_impossible_of_quad_gt (D := D) (M := M - 1) (by omega) (by omega)
      ⟨fun i => u (Fin.castLE hle i), fun i => v (Fin.castLE hle i),
        fun i => hdiag _, fun i j hij => hoff _ _ (fun h => hij (Fin.castLE_injective hle h))⟩
  · exact f3_mv_impossible_of_quad_gt (by omega) hm

/-! ## 2. Phase-1 Self-Normalization Necessity (`F4` and `ZMod 3`) -/

private theorem sum_coset3 {α : Type} [AddCommMonoid α] (f : ZMod 6 → α) :
    ∑ k ∈ ({0, 2, 4} : Finset (ZMod 6)), f k = f 0 + f 2 + f 4 := by
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

private theorem sum_coset3_shift {α : Type} [AddCommMonoid α] (f : ZMod 6 → α)
    (d : ZMod 6) (hd : d = 0 ∨ d = 2 ∨ d = 4) :
    ∑ k ∈ ({0, 2, 4} : Finset (ZMod 6)), f (k + d) =
      ∑ k ∈ ({0, 2, 4} : Finset (ZMod 6)), f k := by
  simp only [sum_coset3]
  rcases hd with rfl | rfl | rfl
  · simp
  · have h0 : (0 : ZMod 6) + 2 = 2 := by decide
    have h2 : (2 : ZMod 6) + 2 = 4 := by decide
    have h4 : (4 : ZMod 6) + 2 = 0 := by decide
    rw [h0, h2, h4]; ac_rfl
  · have h0 : (0 : ZMod 6) + 4 = 4 := by decide
    have h2 : (2 : ZMod 6) + 4 = 0 := by decide
    have h4 : (4 : ZMod 6) + 4 = 2 := by decide
    rw [h0, h2, h4]; ac_rfl

private theorem sum_coset2 {α : Type} [AddCommMonoid α] (f : ZMod 6 → α) :
    ∑ k ∈ ({0, 3} : Finset (ZMod 6)), f k = f 0 + f 3 :=
  Finset.sum_pair (by decide)

private theorem sum_coset2_shift {α : Type} [AddCommMonoid α] (f : ZMod 6 → α)
    (d : ZMod 6) (hd : d = 0 ∨ d = 3) :
    ∑ k ∈ ({0, 3} : Finset (ZMod 6)), f (k + d) =
      ∑ k ∈ ({0, 3} : Finset (ZMod 6)), f k := by
  simp only [sum_coset2]
  rcases hd with rfl | rfl
  · simp
  · have h0 : (0 : ZMod 6) + 3 = 3 := by decide
    have h3 : (3 : ZMod 6) + 3 = 0 := by decide
    rw [h0, h3, add_comm]

/-- **Phase-1 `β` impossibility (`mod2` / `F4`):** no `τ`-independent constant `c ≠ 0` can be
achieved by any CRT indicator over `F4` without Phase-1 self-normalization. -/
theorem phase1_beta_impossible_mod2 (w : ZMod 6 → Q2 → F4) (c : F4)
    (hw : ∀ τ z : ZMod 6, z ∈ ([0, 1, 3, 4] : List (ZMod 6)) →
      ∑ q : Q2, w (τ + qOff q * z) q = if z = 0 then c else 0) : c = 0 := by
  have h1 : ∀ k : ZMod 6, ∑ q : Q2, w k q = c := fun k => by
    have := hw k 0 (by decide)
    simpa using this
  have hsum0 : ∑ k ∈ ({0, 2, 4} : Finset (ZMod 6)), ∑ q : Q2, w k q = c + c + c := by
    rw [sum_coset3, h1, h1, h1]
  have hsum4 : ∑ k ∈ ({0, 2, 4} : Finset (ZMod 6)), ∑ q : Q2, w (k + qOff q * 4) q = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have := hw k 4 (by decide)
    have h4 : (4 : ZMod 6) ≠ 0 := by decide
    simpa [h4] using this
  have hd4 : ∀ q : Q2, qOff q * 4 = 0 ∨ qOff q * 4 = 2 ∨ qOff q * 4 = 4 := by decide
  have hperm : ∀ q : Q2,
      ∑ k ∈ ({0, 2, 4} : Finset (ZMod 6)), w (k + qOff q * 4) q =
      ∑ k ∈ ({0, 2, 4} : Finset (ZMod 6)), w k q := fun q =>
    sum_coset3_shift (fun k => w k q) (qOff q * 4) (hd4 q)
  have heq : c + c + c = 0 := by
    rw [← hsum0, Finset.sum_comm]
    simp_rw [← hperm]
    rw [Finset.sum_comm]
    exact hsum4
  have hc3 : ∀ x : F4, x + x + x = x := fun ⟨a, b⟩ => by
    fin_cases a <;> fin_cases b <;> decide
  rw [hc3] at heq
  exact heq

/-- **Phase-1 `β` impossibility (`mod3` / `ZMod 3`):** no `τ`-independent constant `c ≠ 0` can be
achieved by any CRT indicator over `ZMod 3` without Phase-1 self-normalization. -/
theorem phase1_beta_impossible_mod3 (w : ZMod 6 → Q2 → ZMod 3) (c : ZMod 3)
    (hw : ∀ τ z : ZMod 6, z ∈ ([0, 1, 3, 4] : List (ZMod 6)) →
      ∑ q : Q2, w (τ + qOff q * z) q = if z = 0 then c else 0) : c = 0 := by
  have h1 : ∀ k : ZMod 6, ∑ q : Q2, w k q = c := fun k => by
    have := hw k 0 (by decide)
    simpa using this
  have hsum0 : ∑ k ∈ ({0, 3} : Finset (ZMod 6)), ∑ q : Q2, w k q = c + c := by
    rw [sum_coset2, h1, h1]
  have hsum3 : ∑ k ∈ ({0, 3} : Finset (ZMod 6)), ∑ q : Q2, w (k + qOff q * 3) q = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have := hw k 3 (by decide)
    have h3 : (3 : ZMod 6) ≠ 0 := by decide
    simpa [h3] using this
  have hd3 : ∀ q : Q2, qOff q * 3 = 0 ∨ qOff q * 3 = 3 := by decide
  have hperm : ∀ q : Q2,
      ∑ k ∈ ({0, 3} : Finset (ZMod 6)), w (k + qOff q * 3) q =
      ∑ k ∈ ({0, 3} : Finset (ZMod 6)), w k q := fun q =>
    sum_coset2_shift (fun k => w k q) (qOff q * 3) (hd3 q)
  have heq : c + c = 0 := by
    rw [← hsum0, Finset.sum_comm]
    simp_rw [← hperm]
    rw [Finset.sum_comm]
    exact hsum3
  have hzero : ∀ x : ZMod 3, x + x = 0 → x = 0 := by decide
  exact hzero c heq

/-! ## 3. Sharp Cook–Mertz `u = ∞` Leading-Coefficient Unmasking (`|K| ≥ 2b + 1`) -/

/-- **Univariate Cook–Mertz `u = ∞` unmasking (`deg ≤ |K| - 1`):** over any finite field `K`,
adding the degree-`(|K| - 1)` coefficient cancels the top-degree unit sum, tightening
`FiniteField.sum_units_eval` from `natDegree < |K| - 1` to `natDegree ≤ |K| - 1`. -/
theorem sum_units_eval_add_coeff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {g : Polynomial K} (hg : g.natDegree ≤ Fintype.card K - 1) :
    ∑ u : Kˣ, g.eval (u : K) + g.coeff (Fintype.card K - 1) = -g.eval 0 := by
  set d := Fintype.card K - 1
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hd_pos : 0 < d := by omega
  let r : Polynomial K := g - Polynomial.C (g.coeff d) * Polynomial.X ^ d
  have hdecomp : g = Polynomial.C (g.coeff d) * Polynomial.X ^ d + r := by ring
  have hr_deg : r.natDegree < d := by
    by_cases hr0 : r = 0
    · simp [hr0, hd_pos]
    · rw [Polynomial.natDegree_lt_iff_degree_lt hr0]
      refine (Polynomial.degree_lt_iff_coeff_zero r d).mpr fun m hm => ?_
      simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rcases eq_or_lt_of_le hm with rfl | hlt
      · simp
      · have hne : m ≠ d := Nat.ne_of_gt hlt
        simp [hne, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hlt)]
  have hsum_r : ∑ u : Kˣ, r.eval (u : K) = -r.eval 0 := FiniteField.sum_units_eval hr_deg
  have hcard_units : (Fintype.card Kˣ : K) = -1 := by
    have hq0 : (Fintype.card K : K) = 0 := by simp
    have hadd : (d : K) + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card K), hq0]
    rw [Fintype.card_units]
    exact eq_neg_of_add_eq_zero_left hadd
  have hsum_top : ∑ u : Kˣ, (Polynomial.C (g.coeff d) * Polynomial.X ^ d).eval (u : K) =
      -g.coeff d := by
    have hpow : ∀ u : Kˣ, ((u : K) ^ d) = 1 := fun u =>
      FiniteField.pow_card_sub_one_eq_one (u : K) u.ne_zero
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hpow,
      mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_units, neg_one_mul]
  have h0 : g.eval 0 = r.eval 0 := by
    conv_lhs => rw [hdecomp]
    simp [zero_pow (Nat.ne_of_gt hd_pos)]
  conv_lhs =>
    arg 1
    arg 2
    ext u
    rw [hdecomp, Polynomial.eval_add]
  rw [Finset.sum_add_distrib, hsum_top, hsum_r, h0]
  ring

/-- **Multivariate Cook–Mertz `u = ∞` unmasking (`totalDegree ≤ |K| - 1`):** tightens
`FiniteField.sum_units_eval_mul_add` to `p.totalDegree ≤ Fintype.card K - 1` (`|K| ≥ 2b + 1` for
binary `b`-bit gates) by adding the degree-`(|K| - 1)` coefficient of the line restriction. -/
theorem sum_units_eval_mul_add_add_coeff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {ι : Type*} {p : MvPolynomial ι K} (hp : p.totalDegree ≤ Fintype.card K - 1) (τ x : ι → K) :
    ∑ u : Kˣ, MvPolynomial.eval (fun i => (u : K) * τ i + x i) p +
      (p.eval₂ Polynomial.C fun i => Polynomial.C (τ i) * Polynomial.X + Polynomial.C (x i)).coeff
        (Fintype.card K - 1) = -MvPolynomial.eval x p := by
  have hg (t : K) := FiniteField.eval_eval₂_line p τ x t
  have h0 : MvPolynomial.eval x p =
      (p.eval₂ Polynomial.C fun i => Polynomial.C (τ i) * Polynomial.X + Polynomial.C (x i)).eval
        0 := by
    simp only [hg, zero_mul, zero_add]
  simp_rw [h0, ← hg]
  exact sum_units_eval_add_coeff ((FiniteField.natDegree_eval₂_line_le p τ x).trans hp)

/-- **Sharpness of `deg ≤ |K| - 1` (`u = ∞` obstruction at `deg = |K|`):** over every finite field
`K`, the two degree-`|K|` polynomials `(X + 1) ^ |K|` and `(X + 1) * X ^ (|K| - 1)` agree at every
unit `u ∈ Kˣ` and share the same leading (`X ^ |K|`) coefficient, yet differ at `0` (`1 ≠ 0`).
Thus `sum_units_eval_add_coeff` cannot be extended to `natDegree ≤ |K|` (so `|K| = 2b` fails for
degree-`2b` gates). -/
theorem cook_mertz_degree_card_sharp (K : Type*) [Field K] [Fintype K] :
    ∃ g₁ g₂ : Polynomial K,
      g₁.natDegree = Fintype.card K ∧
      g₂.natDegree = Fintype.card K ∧
      g₁.coeff (Fintype.card K) = g₂.coeff (Fintype.card K) ∧
      (∀ u : Kˣ, g₁.eval (u : K) = g₂.eval (u : K)) ∧
      g₁.eval 0 ≠ g₂.eval 0 := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let p1 : Polynomial K := Polynomial.X + 1
  have hp1_monic : p1.Monic := Polynomial.monic_X_add_C 1
  have hp1_deg : p1.natDegree = 1 := Polynomial.natDegree_X_add_C 1
  let g₁ : Polynomial K := p1 ^ q
  let g₂ : Polynomial K := p1 * Polynomial.X ^ (q - 1)
  have hg1_monic : g₁.Monic := hp1_monic.pow q
  have hg2_monic : g₂.Monic := hp1_monic.mul (Polynomial.monic_X_pow (q - 1))
  have hg1_deg : g₁.natDegree = q := by
    rw [Polynomial.natDegree_pow, hp1_deg, mul_one]
  have hg2_deg : g₂.natDegree = q := by
    rw [Polynomial.natDegree_mul hp1_monic.ne_zero (Polynomial.monic_X_pow (q - 1)).ne_zero,
      hp1_deg, Polynomial.natDegree_X_pow]
    omega
  refine ⟨g₁, g₂, hg1_deg, hg2_deg, ?_, ?_, ?_⟩
  · have h1 := hg1_monic.coeff_natDegree
    have h2 := hg2_monic.coeff_natDegree
    rw [hg1_deg] at h1
    rw [hg2_deg] at h2
    rw [h1, h2]
  · intro u
    simp only [g₁, g₂, p1, q, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, FiniteField.pow_card,
      FiniteField.pow_card_sub_one_eq_one (u : K) u.ne_zero, mul_one]
  · simp [g₁, g₂, p1, zero_pow (by omega : q - 1 ≠ 0)]

/-! ## 4. Chunked `ZMod 6`-MV Algebraic AM-GM Inequality -/

/-- **Chunked `ZMod 6`-MV algebraic AM-GM inequality:**
`27 * q ^ 2 * D * h ^ 2 ≤ 27 * (q * D) * (q * h) ^ 2 ≤ 4 * (q * D + q * h) ^ 3`, the algebraic
bound underlying the `Ω(t ^ (2 / 3) / (log t) ^ (1 / 3))` chunked-space trade-off for `q ≥ 1`. -/
theorem chunked_z6_amgm_ceiling (q D h : ℕ) :
    27 * q ^ 2 * D * h ^ 2 ≤ 4 * (q * D + q * h) ^ 3 := by
  have h1 : 27 * (q * D) * (q * h) ^ 2 ≤ 4 * (q * D + q * h) ^ 3 := by
    zify
    have hid : 4 * ((q : ℤ) * D + (q : ℤ) * h) ^ 3 - 27 * ((q : ℤ) * D) * ((q : ℤ) * h) ^ 2 =
        (2 * ((q : ℤ) * D) - (q : ℤ) * h) ^ 2 * ((q : ℤ) * D + 4 * ((q : ℤ) * h)) := by ring
    have hnn : 0 ≤ (2 * ((q : ℤ) * D) - (q : ℤ) * h) ^ 2 * ((q : ℤ) * D + 4 * ((q : ℤ) * h)) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  have h2 : 27 * q ^ 2 * D * h ^ 2 ≤ 27 * (q * D) * (q * h) ^ 2 := by
    have hmul : 27 * (q * D) * (q * h) ^ 2 = (27 * q ^ 2 * D * h ^ 2) * q := by ring
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · simp
    · rw [hmul]
      exact Nat.le_mul_of_pos_right _ hqp
  exact le_trans h2 h1

end Cslib.TreeEval.MVZ6
