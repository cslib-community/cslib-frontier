/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Algebra.Graphs.Families
import CslibFrontier.Foundations.CryptoNotes.Algebra.Graphs.Multigraph
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # The Margulis–Gabber–Galil expander

The graph has degree 8 and vertices `ZMod n × ZMod n`. Its nontrivial eigenvalues have absolute
value at most 7.3.

The proof is Boppana's. On the Fourier side the generators act as shears, and each product of two
Fourier coefficients
is bounded by a weighted sum of their squares. A small frequency is mostly moved away from the
origin, which the weights
reward. A large frequency is damped by the translation.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



open _root_.Finset

namespace Margulis
variable {n : ℕ}

/-- The map `(x, y) ↦ (x + 2y + c, y)`. -/
def shear (c : ZMod n) : Equiv.Perm (ZMod n × ZMod n) where
  toFun v := (v.1 + (2 * v.2 + c), v.2)
  invFun v := (v.1 - (2 * v.2 + c), v.2)
  left_inv v := by simp
  right_inv v := by simp

/-- The map `(x, y) ↦ (x, y + 2x + c)`. -/
def shear' (c : ZMod n) : Equiv.Perm (ZMod n × ZMod n) where
  toFun v := (v.1, v.2 + (2 * v.1 + c))
  invFun v := (v.1, v.2 - (2 * v.1 + c))
  left_inv v := by simp
  right_inv v := by simp

@[simp] theorem shear_apply (c : ZMod n) (v) : shear c v = (v.1 + (2 * v.2 + c), v.2) := rfl

@[simp] theorem shear'_apply (c : ZMod n) (v) : shear' c v = (v.1, v.2 + (2 * v.1 + c)) := rfl

/-- The four generators. -/
def generators (n : ℕ) : Fin 4 → Equiv.Perm (ZMod n × ZMod n) := ![shear 0, shear 1, shear' 0,
    shear' 1]

/-- The four generators and their inverses. -/
def family (n : ℕ) : Fin 4 ⊕ Fin 4 → Equiv.Perm (ZMod n × ZMod n) :=
  Sum.elim (generators n) fun i => (generators n i).symm

variable [NeZero n]

/-! ## The Fourier transform -/

private def χ (a : ZMod n) : ℂ := ZMod.stdAddChar a

private theorem χ_eq_exp (a : ZMod n) : χ a = Complex.exp ((2 * Real.pi * a.valMinAbs / n : ℝ)
    * Complex.I) := by
  conv_lhs => rw [χ, ← a.coe_valMinAbs, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private theorem χ_add (a b : ZMod n) : χ (a + b) = χ a * χ b := AddChar.map_add_eq_mul ..

private theorem χ_zero : χ (0 : ZMod n) = 1 := AddChar.map_zero_eq_one _

private theorem χ_neg (a : ZMod n) : χ (-a) = starRingEnd ℂ (χ a) := AddChar.map_neg_eq_conj ..

private theorem sum_χ (u : ZMod n) : ∑ a, χ (a * u) = if u = 0 then (n : ℂ) else 0 := by
  simpa [χ] using AddChar.sum_mulShift u (ZMod.isPrimitive_stdAddChar n)

private theorem parseval_line (f g : ZMod n → ℂ) :
    ∑ a, (∑ u, f u * χ (-(a * u))) * starRingEnd ℂ (∑ u, g u * χ (-(a * u))) = n * ∑ u,
        f u * starRingEnd ℂ (g u) := by
  have (a u v : ZMod n) : f u * χ (-(a * u)) * starRingEnd ℂ (g v * χ (-(a * v))) =
      f u * starRingEnd ℂ (g v) * χ (a * (v - u)) := by
    rw [map_mul, ← χ_neg, mul_sub, sub_eq_add_neg, χ_add, neg_neg]; ring
  simp only [map_sum, sum_mul_sum, this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_χ]
  simp [sub_eq_zero, mul_comm]

private def hat (x : ZMod n → ZMod n → ℝ) (a b : ZMod n) : ℂ := ∑ v, (∑ u,
    x u v * χ (-(a * u))) * χ (-(b * v))

private theorem parseval (x y : ZMod n → ZMod n → ℝ) :
    ∑ a, ∑ b, hat x a b * starRingEnd ℂ (hat y a b) = (n ^ 2 * ∑ u, ∑ v, x u v * y u v : ℝ) := by
  simp only [hat, parseval_line, ← mul_sum]
  rw [sum_comm]
  simp only [parseval_line, ← mul_sum, Complex.conj_ofReal]
  rw [sum_comm]; push_cast; ring

private theorem hat_swap (x : ZMod n → ZMod n → ℝ) (a b : ZMod n) : hat (fun u v =>
    x v u) a b = hat x b a := by
  simp only [hat, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..

private theorem hat_shear (x : ZMod n → ZMod n → ℝ) (c a b : ZMod n) :
    hat (fun u v => x (u + (2 * v + c)) v) a b = χ (a * c) * hat x a (b - 2 * a) := by
  simp only [hat, sum_mul, mul_sum]
  refine sum_congr rfl fun v _ => Fintype.sum_equiv (Equiv.addRight (2 * v + c)) _ _ fun u => ?_
  simp only [Equiv.coe_addRight, mul_assoc, ← χ_add]
  rw [mul_left_comm, ← χ_add]
  congr 2; ring

/-! ## The weights -/

private def size (a : ZMod n) : ℕ := a.valMinAbs.natAbs

private def weight (s t : ℕ) : ℕ := if t < s then 25 else if s < t then 16 else 20

/-- The total weight of the two shears that change `b`. -/
private def load (a b : ZMod n) : ℕ :=
    weight (size b) (size (b - 2 * a)) + weight (size b) (size (b + 2 * a))

private theorem two_mul_size_le (a : ZMod n) : 2 * size a ≤ n := by
  have := ZMod.natAbs_valMinAbs_le a
  unfold size; omega

private theorem size_intCast {k : ℤ} (hk : k.natAbs ≤ n) : size (k : ZMod n)
    = min k.natAbs (n - k.natAbs) := by
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k (k : ZMod n).valMinAbs n).1 (by simp)
  have := two_mul_size_le (k : ZMod n)
  have hn := NeZero.pos n
  unfold size at *
  have h₁ : j < 2 := lt_of_mul_lt_mul_left (a := (n : ℤ)) (by omega) (by omega)
  have h₂ : -2 < j := lt_of_mul_lt_mul_left (a := (n : ℤ)) (by omega) (by omega)
  obtain rfl | rfl | rfl : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  all_goals omega

private theorem load_le_of_small {a b : ZMod n} (h : 2 * (size a + size b) < n) :
    load a b ≤ 41 ∧ (size b < size a → load a b ≤ 32) ∧ (0 < size a → size b = size a → load a b
        ≤ 36) := by
  have hp := size_intCast (n := n) (k := b.valMinAbs + 2 * a.valMinAbs) (by unfold size at h; omega)
  have hq := size_intCast (n := n) (k := b.valMinAbs - 2 * a.valMinAbs) (by unfold size at h; omega)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, ZMod.coe_valMinAbs, Int.cast_ofNat] at hp hq
  have w (t) : weight (size b) t ≤ 25 ∧ (size b ≤ t → weight (size b) t ≤ 20) ∧ (size b < t
      → weight (size b) t ≤ 16) := by
    unfold weight; split_ifs <;> omega
  have key (P Q : ℕ) (hP : P = size b + 2 * size a) (hQ : Q + size b = 2 * size a ∨ Q + 2 * size a
      = size b) (l : ℕ)
      (hl : l = weight (size b) (min P (n - P)) + weight (size b) (min Q (n - Q))) :
      l ≤ 41 ∧ (size b < size a → l ≤ 32) ∧ (0 < size a → size b = size a → l ≤ 36) := by
    have := w (min P (n - P)); have := w (min Q (n - Q))
    clear hp hq; omega
  rw [load, hp, hq]
  clear hp hq
  by_cases e : (b.valMinAbs + 2 * a.valMinAbs).natAbs = size b + 2 * size a
  · exact key _ _ e (by unfold size at e ⊢; omega) _ (add_comm ..)
  · exact key _ _ (by unfold size at e ⊢; omega) (by unfold size at e ⊢; omega) _ rfl

private theorem norm_one_add_χ_sq (a : ZMod n) : ‖1 + χ a‖ ^ 2 = 2 + 2 * Real.cos (2 * Real.pi
    * size a / n) := by
  have : Real.cos (2 * Real.pi * size a / n) = Real.cos (2 * Real.pi * a.valMinAbs / n) := by
    obtain h |
        h : a.valMinAbs = size a ∨ a.valMinAbs = -size a := Int.natAbs_eq _ <;> simp [h, neg_div]
  rw [this, Complex.sq_norm, Complex.normSq_apply, χ_eq_exp]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * a.valMinAbs / n)]

private theorem total_load_le {a b : ZMod n} (h : ¬(a = 0 ∧ b = 0)) :
    ‖1 + χ a‖ * load a b + ‖1 + χ b‖ * load b a ≤ 146 := by
  have ha := norm_nonneg (1 + χ a); have hb := norm_nonneg (1 + χ b)
  obtain small | large := lt_or_ge (2 * (size a + size b)) n
  · have h₁ := load_le_of_small small
    have h₂ := load_le_of_small (a := b) (b := a) (by omega)
    have : ¬(size a = 0 ∧ size b = 0) := by simpa [size] using h
    have : (load a b + load b a : ℝ) ≤ 73 := by exact_mod_cast (by omega : load a b + load b a ≤ 73)
    have two (c d : ZMod n) : ‖1 + χ c‖ * load c d ≤ 2 * load c d := mul_le_mul_of_nonneg_right
      (by
          linarith [norm_one_add_χ_sq c, Real.cos_le_one (2 * Real.pi * size c / n),
          sq_nonneg (‖1 + χ c‖ - 2)])
      (Nat.cast_nonneg _)
    linarith [two a b, two b a]
  · have fifty (c d : ZMod n) : ‖1 + χ c‖ * load c d ≤ ‖1 + χ c‖ * 50 := mul_le_mul_of_nonneg_left
      (by
          exact_mod_cast (by
          unfold load weight; split_ifs <;> omega : load c d ≤ 50)) (norm_nonneg _)
    have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
    have angle (c : ZMod n) : 2 * Real.pi * size c / n ≤ Real.pi := by
      have : (2 * size c : ℝ) ≤ n := by exact_mod_cast two_mul_size_le c
      rw [div_le_iff₀ hn]; linarith [mul_le_mul_of_nonneg_left this Real.pi_pos.le]
    have : Real.cos (2 * Real.pi * size a / n) ≤ Real.cos (Real.pi - 2 * Real.pi * size b / n) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.2 (angle b)) (angle a) ?_
      have : (n : ℝ) ≤ 2 * (size a + size b) := by exact_mod_cast large
      rw [sub_le_iff_le_add, ← add_div,
          le_div_iff₀ hn]; linarith [mul_le_mul_of_nonneg_left this Real.pi_pos.le]
    rw [Real.cos_pi_sub] at this
    linarith [fifty a b, fifty b a, norm_one_add_χ_sq a, norm_one_add_χ_sq b,
        sq_nonneg (2 * ‖1 + χ a‖ - 3),
      sq_nonneg (2 * ‖1 + χ b‖ - 3)]

/-- The contribution of the two generators that change the first coordinate. -/
private theorem half_le (x : ZMod n → ZMod n → ℝ) :
    40 * |n ^ 2 * ∑ u, ∑ v, x u v * x (u + (2 * v + 0)) v + n ^ 2 * ∑ u, ∑ v,
        x u v * x (u + (2 * v + 1)) v| ≤
      ∑ a, ∑ b, ‖1 + χ a‖ * load a b * ‖hat x a b‖ ^ 2 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_add, ← parseval, ← parseval,
      ← sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  have amgm (s t : ℕ) (p q : ℝ) : 40 * (p * q) ≤ weight s t * p ^ 2 + weight t s * q ^ 2 := by
    unfold weight
    split_ifs <;> push_cast <;>
      first |
          omega | linarith [sq_nonneg (5 * p - 4 * q), sq_nonneg (4 * p - 5 * q), sq_nonneg (p - q)]
  rw [← sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ b, (‖1 + χ a‖ * weight (size b) (size (b - 2 * a)) * ‖hat x a b‖ ^ 2 +
          ‖1 + χ a‖ * weight (size (b - 2 * a)) (size b) * ‖hat x a (b - 2 * a)‖ ^ 2) :=
              sum_le_sum fun b _ => by
      rw [hat_shear, hat_shear, ← mul_add, ← map_add, ← add_mul, mul_zero, mul_one, χ_zero,
          norm_mul, Complex.norm_conj, norm_mul]
      linarith [mul_le_mul_of_nonneg_left (amgm (size b) (size (b - 2
          * a)) ‖hat x a b‖ ‖hat x a (b - 2 * a)‖)
        (norm_nonneg (1 + χ a))]
    _ = _ := by
      simp only [load, Nat.cast_add, mul_add, add_mul, sum_add_distrib]
      congr 1
      exact (Fintype.sum_equiv (Equiv.addRight (2 * a)) _ _ (by simp)).symm

/-- The nontrivial eigenvalues of the Margulis–Gabber–Galil graph have absolute value at most `7.3`,
out of the degree 8. -/
private theorem quadratic_le (f : ZMod n × ZMod n → ℝ) (hf : ∑ v, f v = 0) :
    |∑ i, ∑ v, f v * f (generators n i v)| ≤ 73 / 80 * Fintype.card (Fin 4) * ∑ v, f v ^ 2 := by
  obtain ⟨x, rfl⟩ : ∃ x : ZMod n → ZMod n → ℝ, f = fun v => x v.1 v.2 := ⟨fun u v => f (u, v), rfl⟩
  have h₁ := half_le x
  have h₂ := half_le fun u v => x v u
  simp only [hat_swap x] at h₂
  rw [sum_comm, sum_comm (f := fun u v => x v u * x v (u + (2 * v + 1))),
    sum_comm (f := fun a b => ‖1 + χ a‖ * load a b * ‖hat x b a‖ ^ 2)] at h₂
  have zero : hat x 0 0 = 0 := by
    rw [Fintype.sum_prod_type, sum_comm] at hf
    simpa [hat, χ_zero] using congrArg Complex.ofReal hf
  have norm : ∑ a, ∑ b, ‖hat x a b‖ ^ 2 = n ^ 2 * ∑ u, ∑ v, x u v * x u v :=
      Complex.ofReal_injective <| by
    rw [← parseval]; simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.mul_conj]
  have total : ∑ a, ∑ b, (‖1 + χ a‖ * load a b + ‖1 + χ b‖ * load b a) * ‖hat x a b‖ ^ 2 ≤ ∑ a, ∑ b,
      146 * ‖hat x a b‖ ^ 2 :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => by
      by_cases h : a = 0 ∧ b = 0
      · simp [h.1, h.2, zero]
      · exact mul_le_mul_of_nonneg_right (total_load_le h) (sq_nonneg _)
  simp only [add_mul, sum_add_distrib, ← mul_sum, norm] at total
  have hn : (0 : ℝ) < n ^ 2 := by have := NeZero.pos n; positivity
  refine le_of_mul_le_mul_left ?_ hn
  rw [← mul_add, abs_mul, abs_of_pos hn] at h₁ h₂
  have split : ∑ i, ∑ v : ZMod n × ZMod n, x v.1 v.2 * x (generators n i v).1 (generators n i v).2 =
      (∑ u, ∑ v, x u v * x (u + (2 * v + 0)) v + ∑ u, ∑ v, x u v * x (u + (2 * v + 1)) v) +
      (∑ u, ∑ v, x u v * x u (v + (2 * u + 0)) + ∑ u, ∑ v, x u v * x u (v + (2 * u + 1))) := by
    rw [Fin.sum_univ_four, add_assoc]; simp only [Fintype.sum_prod_type]; rfl
  rw [split]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hn.le).trans ?_
  simp only [Fintype.sum_prod_type, pow_two (x _ _), Fintype.card_fin, Nat.cast_ofNat]
  linarith

/-- The Margulis–Gabber–Galil graph. The edge `(i, v)` joins `v` to its image under the generator
`i`. -/
def graph (n : ℕ) : Multigraph (ZMod n × ZMod n) (Fin 4 × ZMod n × ZMod n) :=
    .ofPerms (generators n)

theorem graph_regular (n : ℕ) [NeZero n] : (graph n).IsRegularOfDegree 8 :=
    Multigraph.ofPerms_regular (generators n)

theorem isSpectralExpander (n : ℕ) [NeZero n] : (graph n).IsSpectralExpander 8 (73 / 10) := by
  refine ⟨graph_regular n, fun x hx => ?_⟩
  have := abs_le.1 (quadratic_le x hx)
  rw [Multigraph.dotProduct_adjMatrix_mulVec, sum_congr rfl (g := fun e =>
      2 * (x e.2 * x (generators n e.1 e.2))) fun e _ => by
    simp only [graph, Multigraph.ofPerms]; ring, ← mul_sum, Fintype.sum_prod_type, abs_le]
  simp only [pow_two, dotProduct, Fintype.card_fin, Nat.cast_ofNat] at this ⊢
  constructor <;> linarith [this.1, this.2]

theorem isEdgeExpander (n : ℕ) [NeZero n] : (graph n).IsEdgeExpander (7 / 20) := by
  rw [show (7 / 20 : ℝ) = ((8 : ℕ) - 73 / 10) / 2 by norm_num]
  exact (isSpectralExpander n).hasSpectralGap.isEdgeExpander

theorem isExpandingFamily (n : ℕ) [NeZero n] : IsExpandingFamily (family n) (73 / 80) :=
    .of_quadratic quadratic_le

end Margulis

end Cslib.CryptoNotes
