/-
Copyright (c) 2027 Yuki Obuchi, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuki Obuchi, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Complexity
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.LinearCombination

/-!
# Six AND gates beat seven

Obuchi's quadratic map `Q : 𝔽₂⁶ → 𝔽₂⁵` ([Obuchi2026SixSeven], §2) has five homogeneous quadratic
outputs
```
q₁ = x₁₂ + x₁₃ + x₁₄
q₂ = x₁₃ + x₁₄ + x₃₄
q₃ = x₁₂ + x₁₃ + x₂₃ + x₂₄ + x₃₄
q₄ = x₁₃ + x₂₃ + x₁₄ + x₃₄ + x₁₅ + x₃₅ + x₄₅ + x₂₆ + x₄₆
q₅ = x₁₃ + x₂₃ + x₁₄ + x₁₅ + x₂₅ + x₄₅ + x₄₆
```
where `xᵢⱼ = xᵢ xⱼ`. Its multiplicative complexity is six, but every quadratic circuit for it needs
seven AND gates. The six-gate circuit computes three cubic intermediate functions with the same
cubic part, which cancels in the outputs. So allowing AND gates of depth two can save an AND gate
even for a family of quadratic forms. This answers the general question of Mirwald and Schnorr
and of Boyar and Find negatively.

Both lower bounds are proved for every circuit computing all five outputs at once, with gates
shared between outputs counted once. The quadratic lower bound is a linear-algebra argument with a
finite certificate. If a quadratic circuit had at most six gates, the quadratic parts of its gates
would lie in `W ∪ (W + σ)` for the span `W` of the outputs and one extra vector `σ`. For each of
the `1024` possible classes of `σ`, a stored linear functional vanishes on every product of two
linear forms in that set but not on `W`. The kernel checks this for all `64 × 64` pairs of linear
forms.

Adapted from the MIT-licensed Lean 4 formalization accompanying [Obuchi2026SixSeven]
(`github.com/ObuchiYuki/quadratic-mc-gap`, commit `ec22ac16`, modules `SixVsSeven.MCLower`,
`SixVsSeven.QLower`, `SixVsSeven.Cert` and `SixVsSeven.Upper`), with values in `Bool` instead of
`ZMod 2` and a counting argument in place of the dimension count.

## Main definitions

* `Cslib.Circuits.Boolean.Zhegalkin.sixVsSevenMap`: Obuchi's quadratic map `Q`.

## Main results

* `Cslib.Circuits.Boolean.Zhegalkin.multiplicativeComplexity_sixVsSevenMap`: `MC(Q) = 6`.
* `Cslib.Circuits.Boolean.Zhegalkin.quadraticMultiplicativeComplexity_sixVsSevenMap`: `qMC(Q) = 7`.

## References

* [Y. Obuchi, *Six AND Gates Beat Seven: A Counterexample to Quadratic-Circuit Optimality over
  F2*, Theorem in §1, proofs in §2, §4 and §5][Obuchi2026SixSeven]
* [R. Mirwald, C.-P. Schnorr, *The multiplicative complexity of quadratic Boolean forms*,
  §5][MirwaldSchnorr1992]
* [J. Boyar, M. G. Find, *Multiplicative complexity of vector valued Boolean functions*,
  §4][BoyarFind2018]
-/

public section

namespace Cslib.Circuits.Boolean.Zhegalkin

open Finset

/-- Obuchi's homogeneous quadratic map `Q : 𝔽₂⁶ → 𝔽₂⁵` ([Obuchi2026SixSeven], §2), with the
inputs `x₁, …, x₆` as `x 0, …, x 5` and the outputs `q₁, …, q₅` as `0, …, 4`. -/
@[expose] def sixVsSevenMap (x : Fin 6 → Bool) : Fin 5 → Bool :=
  ![x 0 * x 1 + x 0 * x 2 + x 0 * x 3,
    x 0 * x 2 + x 0 * x 3 + x 2 * x 3,
    x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3,
    x 0 * x 2 + x 1 * x 2 + x 0 * x 3 + x 2 * x 3 + x 0 * x 4 + x 2 * x 4 + x 3 * x 4 +
      x 1 * x 5 + x 3 * x 5,
    x 0 * x 2 + x 1 * x 2 + x 0 * x 3 + x 0 * x 4 + x 1 * x 4 + x 3 * x 4 + x 3 * x 5]

/-! ### Quadratic coefficients -/

/-- The `15` pairs `i < j` of variables. -/
private def pr : Fin 15 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5),
    (3, 4), (3, 5), (4, 5)]

private def e (i : Fin 6) : Fin 6 → Bool := Pi.single i 1

/-- The coefficient of `xᵢ xⱼ`, `(i, j) = pr p`, in the algebraic normal form of `f`. -/
private def coef (f : (Fin 6 → Bool) → Bool) (p : Fin 15) : Bool :=
  f (e (pr p).1 + e (pr p).2) + f (e (pr p).1) + f (e (pr p).2) + f 0

/-- The wedge of two linear forms in the coordinates `pr`. -/
private def wedgeF (u v : Fin 6 → Bool) : Fin 15 → Bool :=
  fun p => u (pr p).1 * v (pr p).2 + u (pr p).2 * v (pr p).1

private def lin6 (a x : Fin 6 → Bool) : Bool := ∑ k, a k * x k

private theorem lin6_e (a : Fin 6 → Bool) (i : Fin 6) : lin6 a (e i) = a i := by
  simp [lin6, e, Pi.single_apply]

private theorem lin6_add (a x y : Fin 6 → Bool) : lin6 a (x + y) = lin6 a x + lin6 a y := by
  simp [lin6, mul_add, sum_add_distrib]

private theorem lin6_zero (a : Fin 6 → Bool) : lin6 a 0 = 0 := by simp [lin6]

private theorem coef_add (f g : (Fin 6 → Bool) → Bool) (p : Fin 15) :
    coef (fun x => f x + g x) p = coef f p + coef g p := by
  simp only [coef]; ring

private theorem coef_smul (c : Bool) (f : (Fin 6 → Bool) → Bool) (p : Fin 15) :
    coef (fun x => c * f x) p = c * coef f p := by
  simp only [coef]; ring

private theorem coef_sum {ι : Type} (s : Finset ι) (f : ι → (Fin 6 → Bool) → Bool) (p : Fin 15) :
    coef (fun x => ∑ k ∈ s, f k x) p = ∑ k ∈ s, coef (f k) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coef]
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [coef_add (fun x => f k x) (fun x => ∑ k ∈ s, f k x), ih]

/-- Affine functions have no quadratic part. -/
private theorem coef_affine (c : Bool) (a : Fin 6 → Bool) (p : Fin 15) :
    coef (fun x => c + lin6 a x) p = 0 := by
  simp only [coef, lin6_add, lin6_e, lin6_zero]
  generalize a (pr p).1 = u; generalize a (pr p).2 = v
  revert c u v; decide

/-- The quadratic part of a product of two affine functions is the wedge of their linear parts. -/
private theorem coef_mul (c d : Bool) (a b : Fin 6 → Bool) (p : Fin 15) :
    coef (fun x => (c + lin6 a x) * (d + lin6 b x)) p = wedgeF a b p := by
  simp only [coef, wedgeF, lin6_add, lin6_e, lin6_zero]
  generalize a (pr p).1 = a1; generalize a (pr p).2 = a2
  generalize b (pr p).1 = b1; generalize b (pr p).2 = b2
  revert c d a1 a2 b1 b2; decide

/-- A bit vector stored as the binary digits of a natural number. -/
private def bits {w : ℕ} (k : ℕ) : Fin w → Bool := fun i => k.testBit i

/-- The quadratic coefficient vectors of `q₁, …, q₅` (bit `p` is the coefficient of `pr p`). -/
private def Qlit (a : Fin 5) : Fin 15 → Bool := bits (![7, 518, 611, 14126, 12462] a)

private theorem coef_sixVsSevenMap :
    ∀ a p, coef (fun x => sixVsSevenMap x a) p = Qlit a p := by
  decide +kernel

/-! ### `MC(Q) ≥ 6` ([Obuchi2026SixSeven], §5) -/

/-- `f (x + e i) + f x` does not depend on `x`. -/
private def Sh (f : (Fin 6 → Bool) → Bool) (i : Fin 6) : Prop :=
  ∀ x, f (x + e i) + f x = f (e i) + f 0

private theorem Sh.add {f g : (Fin 6 → Bool) → Bool} {i : Fin 6} (hf : Sh f i) (hg : Sh g i) :
    Sh (fun x => f x + g x) i := by
  intro x; linear_combination hf x + hg x

private theorem Sh.smul {f : (Fin 6 → Bool) → Bool} {i : Fin 6} (c : Bool) (hf : Sh f i) :
    Sh (fun x => c * f x) i := by
  intro x; linear_combination c * hf x

private theorem Sh.const (c : Bool) (i : Fin 6) : Sh (fun _ => c) i := fun _ => rfl

private theorem Sh.lin (a : Fin 6 → Bool) (i : Fin 6) : Sh (fun x => lin6 a x) i := by
  intro x
  simp only [lin6_add, lin6_zero]
  generalize lin6 a x = u; generalize lin6 a (e i) = v
  revert u v; decide

private theorem Sh.sum {ι : Type} (s : Finset ι) (f : ι → (Fin 6 → Bool) → Bool) (i : Fin 6)
    (h : ∀ k ∈ s, Sh (f k) i) : Sh (fun x => ∑ k ∈ s, f k x) i := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x; simp
  | insert k s hk ih =>
    have H := (h k (mem_insert_self k s)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))
    intro x
    simp only [sum_insert hk]
    exact H x

private theorem Sh.affine {k : ℕ} (A : AffineForm 6 k) (G : Fin k → (Fin 6 → Bool) → Bool)
    (i : Fin 6) (hG : ∀ j, Sh (G j) i) : Sh (fun x => A.eval x (fun j => G j x)) i :=
  (Sh.add (Sh.const _ _) (Sh.lin _ _)).add (Sh.sum univ (fun j x => A.gate j * G j x) i
    fun j _ => (hG j).smul _)

private theorem sixVsSevenMap_shift :
    ∀ (x : Fin 6 → Bool) (a : Fin 5) (i : Fin 6), a.val < 3 → 4 ≤ i.val →
      sixVsSevenMap (x + e i) a = sixVsSevenMap x a := by
  decide +kernel

private theorem Qlit_inj : ∀ y y' : Fin 5 → Bool,
    (∀ p, ∑ a, y a * Qlit a p = ∑ a, y' a * Qlit a p) → y = y' := by
  decide +kernel

private theorem Qlit_45 : ∀ d : Fin 5 → Bool, ∑ a, d a * Qlit a 14 = 0 := by
  decide +kernel

/-- Pair indices `(i, 4)` and `(i, 5)` for `i < 4`. -/
private def p4 : Fin 4 → Fin 15 := ![3, 7, 10, 12]
private def p5 : Fin 4 → Fin 15 := ![4, 8, 11, 13]

private theorem pr_p4 : ∀ i : Fin 4, pr (p4 i) = (Fin.castLE (by norm_num) i, 4) := by decide
private theorem pr_p5 : ∀ i : Fin 4, pr (p5 i) = (Fin.castLE (by norm_num) i, 5) := by decide
private theorem pr_14 : pr 14 = (4, 5) := by decide

/-- The final finite contradiction of §5: no product has the mixed coefficients of `W \ S`. -/
private theorem fin_contra : ∀ (d : Fin 5 → Bool), (d 3 ≠ 0 ∨ d 4 ≠ 0) →
    ∀ (a5 a6 b5 b6 : Bool), a5 * b6 + a6 * b5 = 0 →
    ∃ i : Fin 4, ∀ T P : Bool, ¬ ((∑ a, d a * Qlit a (p4 i)) = a5 * T + b5 * P ∧
      (∑ a, d a * Qlit a (p5 i)) = a6 * T + b6 * P) := by
  decide +kernel

private theorem alg_i (L0 L1 L4 L14 R0 R1 R4 R14 : Bool) (hL : L14 + L1 = L4 + L0)
    (hR : R14 + R1 = R4 + R0) :
    L14 * R14 + L1 * R1 + L4 * R4 + L0 * R0 = (L4 + L0) * (R1 + R0) + (R4 + R0) * (L1 + L0) := by
  revert L0 L1 L4 L14 R0 R1 R4 R14; decide

private theorem alg_45 (L0 L4 L5 L45 R0 R4 R5 R45 : Bool) (hL : L45 + L4 = L5 + L0)
    (hR : R45 + R4 = R5 + R0) :
    L45 * R45 + L4 * R4 + L5 * R5 + L0 * R0 = (L4 + L0) * (R5 + R0) + (L5 + L0) * (R4 + R0) := by
  revert L0 L4 L5 L45 R0 R4 R5 R45; decide

private theorem coef_prod_i (Lf Rf : (Fin 6 → Bool) → Bool) (hL : Sh Lf 4) (hR : Sh Rf 4)
    (hL5 : Sh Lf 5) (hR5 : Sh Rf 5) (i : Fin 4) :
    coef (fun x => Lf x * Rf x) (p4 i) =
      (Lf (e 4) + Lf 0) * (Rf (e (Fin.castLE (by norm_num) i)) + Rf 0) +
      (Rf (e 4) + Rf 0) * (Lf (e (Fin.castLE (by norm_num) i)) + Lf 0) ∧
    coef (fun x => Lf x * Rf x) (p5 i) =
      (Lf (e 5) + Lf 0) * (Rf (e (Fin.castLE (by norm_num) i)) + Rf 0) +
      (Rf (e 5) + Rf 0) * (Lf (e (Fin.castLE (by norm_num) i)) + Lf 0) := by
  simp only [coef, pr_p4, pr_p5]
  exact ⟨alg_i _ _ _ _ _ _ _ _ (hL _) (hR _), alg_i _ _ _ _ _ _ _ _ (hL5 _) (hR5 _)⟩

private theorem coef_prod_45 (Lf Rf : (Fin 6 → Bool) → Bool) (hL5 : Sh Lf 5) (hR5 : Sh Rf 5) :
    coef (fun x => Lf x * Rf x) 14 =
      (Lf (e 4) + Lf 0) * (Rf (e 5) + Rf 0) + (Lf (e 5) + Lf 0) * (Rf (e 4) + Rf 0) := by
  simp only [coef, pr_14]
  exact alg_45 _ _ _ _ _ _ _ _ (hL5 _) (hR5 _)

private theorem bool_add_self (u : Bool) : u + u = 0 := by revert u; decide

private theorem two_cancel (a b c : Bool) (h : a = b + c) : c = a + b := by
  subst h; revert b c; decide

/-- Every XOR–AND circuit computing `Q` has at least six AND gates ([Obuchi2026SixSeven], §5).
Suppose five suffice. The quadratic parts of the gates then span exactly the five-dimensional
span `W` of the outputs, and each gate is a combination of outputs and affine terms. The first
gate whose quadratic part leaves `S = ⟨q₁, q₂, q₃⟩` multiplies two functions whose dependence on
`x₅, x₆` is affine, so its mixed coefficients are dependent, which no element of `W \ S` allows. -/
private theorem six_le_size (C : XorAndCircuit 6 5) (hC : C.eval = sixVsSevenMap) :
    6 ≤ C.size := by
  by_contra hlt
  push Not at hlt
  obtain ⟨G, hG⟩ : ∃ G : Fin C.size → (Fin 6 → Bool) → Bool,
      ∀ k x, G k x = C.gateValues x k := ⟨_, fun _ _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Fin 5 → (Fin 6 → Bool) → Bool,
      ∀ a x, A a x = (C.output a).const + lin6 (C.output a).input x := ⟨_, fun _ _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin 5 → Bool) → (Fin C.size → Bool),
      ∀ y k, φ y k = ∑ a, y a * (C.output a).gate k := ⟨_, fun _ _ => rfl⟩
  have hQ : ∀ x a, sixVsSevenMap x a = A a x + ∑ k, (C.output a).gate k * G k x := by
    intro x a
    rw [← hC, hA]
    simp only [hG]
    rfl
  have hcomb : ∀ (y : Fin 5 → Bool) x,
      ∑ a, y a * sixVsSevenMap x a = ∑ a, y a * A a x + ∑ k, φ y k * G k x := by
    intro y x
    simp only [hQ, mul_add, sum_add_distrib, hφ, sum_mul, mul_sum]
    congr 1
    rw [sum_comm]; simp only [mul_assoc]
  have hA0 : ∀ a p, coef (fun x => A a x) p = 0 := by
    intro a p
    rw [show (fun x => A a x) = fun x => (C.output a).const + lin6 (C.output a).input x from
      funext (hA a)]
    exact coef_affine _ _ _
  have hcoef : ∀ (y : Fin 5 → Bool) p,
      ∑ a, y a * Qlit a p = ∑ k, φ y k * coef (fun x => G k x) p := by
    intro y p
    have h2 := congrArg (fun f => coef f p) (funext (hcomb y))
    simp only [coef_add, coef_sum, coef_smul, hA0, mul_zero, sum_const_zero, zero_add,
      coef_sixVsSevenMap] at h2
    exact h2
  have hinj : Function.Injective φ := by
    intro y y' h
    apply Qlit_inj
    intro p; rw [hcoef, hcoef, h]
  have hs : C.size = 5 := by
    have h := Fintype.card_le_of_injective φ hinj
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h
    omega
  have hsurj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hinj, by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hs]⟩).2
  choose d hd using fun k : Fin C.size => hsurj (Pi.single k 1)
  have hgate : ∀ k x, G k x = ∑ a, d k a * sixVsSevenMap x a + ∑ a, d k a * A a x := by
    intro k x
    have h := hcomb (d k) x
    rw [hd k] at h
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true] at h
    exact two_cancel _ _ _ h
  have hgcoef : ∀ k p, coef (fun x => G k x) p = ∑ a, d k a * Qlit a p := by
    intro k p
    rw [show (fun x => G k x) = fun x => ∑ a, d k a * sixVsSevenMap x a + ∑ a, d k a * A a x from
      funext (hgate k)]
    simp only [coef_add, coef_sum, coef_smul, hA0, mul_zero, sum_const_zero, add_zero,
      coef_sixVsSevenMap]
  have hex : ∃ k, d k 3 ≠ 0 := by
    by_contra hno
    push Not at hno
    have key : φ (fun a => ∑ k, φ (Pi.single 3 1) k * d k a) = φ (Pi.single 3 1) := by
      funext j
      rw [hφ]
      simp only [sum_mul, mul_assoc]
      rw [sum_comm]
      simp only [← mul_sum, ← hφ, hd, Pi.single_apply, mul_ite, mul_one, mul_zero,
        sum_ite_eq, mem_univ, ite_true]
    have := congrFun (hinj key) 3
    simp [hno] at this
  have hShgood : ∀ j, d j 3 = 0 → d j 4 = 0 → ∀ i : Fin 6, 4 ≤ i.val → Sh (G j) i := by
    intro j h3 h4 i hi
    rw [show G j = fun x => ∑ a, d j a * sixVsSevenMap x a + ∑ a, d j a * A a x from
      funext (hgate j)]
    refine Sh.add (Sh.sum _ _ _ fun a _ => ?_) (Sh.sum _ _ _ fun a _ => ?_)
    · by_cases ha : a.val < 3
      · intro x
        have h0 := sixVsSevenMap_shift 0 a i ha hi
        rw [zero_add] at h0
        simp only [sixVsSevenMap_shift x a i ha hi, h0, bool_add_self]
      · have hda : d j a = 0 := by
          have : a = 3 ∨ a = 4 := by omega
          rcases this with rfl | rfl <;> assumption
        simp only [hda, zero_mul]; exact Sh.const 0 i
    · refine Sh.smul _ ?_
      have H := Sh.add (Sh.const ((C.output a).const) i) (Sh.lin (C.output a).input i)
      intro x; simp only [hA]; exact H x
  have main : ∀ n, ∀ k : Fin C.size, k.val = n → d k 3 = 0 ∧ d k 4 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro k hk
    by_contra hbad
    have hd' : d k 3 ≠ 0 ∨ d k 4 ≠ 0 := by tauto
    have hprev : ∀ j : Fin k.val, ∀ i : Fin 6, 4 ≤ i.val → Sh (G (Fin.castLE k.isLt.le j)) i := by
      intro j i hi
      have h := ih j.val (hk ▸ j.isLt) (Fin.castLE k.isLt.le j) rfl
      exact hShgood _ h.1 h.2 i hi
    let Lf : (Fin 6 → Bool) → Bool := fun x =>
      (C.left k).eval x (fun j => G (Fin.castLE k.isLt.le j) x)
    let Rf : (Fin 6 → Bool) → Bool := fun x =>
      (C.right k).eval x (fun j => G (Fin.castLE k.isLt.le j) x)
    have hL : ∀ i : Fin 6, 4 ≤ i.val → Sh Lf i := fun i hi =>
      Sh.affine _ _ i fun j => hprev j i hi
    have hR : ∀ i : Fin 6, 4 ≤ i.val → Sh Rf i := fun i hi =>
      Sh.affine _ _ i fun j => hprev j i hi
    have hgk : (fun x => G k x) = fun x => Lf x * Rf x := by
      funext x
      simp only [Lf, Rf, hG]
      exact C.gateValues_apply x k
    have hab := coef_prod_45 Lf Rf (hL 5 (by decide)) (hR 5 (by decide))
    rw [← hgk, hgcoef, Qlit_45] at hab
    obtain ⟨i, hi⟩ := fin_contra (d k) hd' _ _ _ _ hab.symm
    have hpi := coef_prod_i Lf Rf (hL 4 (by decide)) (hR 4 (by decide)) (hL 5 (by decide))
      (hR 5 (by decide)) i
    rw [← hgk, hgcoef, hgcoef] at hpi
    exact hi _ _ hpi
  obtain ⟨k, hk⟩ := hex
  exact hk (main k.val k rfl).1

/-! ### `qMC(Q) ≥ 7` ([Obuchi2026SixSeven], §4, checked with a finite certificate) -/

private def dot (f w : Fin 15 → Bool) : Bool := ∑ p, f p * w p

/-- Ten linear functionals on `Λ²𝔽₂⁶` vanishing on `W`; `piF w` is the image of `w` in `Λ²/W`. -/
private def Gm (i : Fin 10) : Fin 15 → Bool :=
  bits (![16, 46, 70, 392, 645, 1160, 2048, 4104, 8200, 16384] i)

private def piF (w : Fin 15 → Bool) : Fin 10 → Bool := fun i => dot (Gm i) w

/-- The number in `0, …, 1023` whose binary digits are a vector of `𝔽₂¹⁰`. -/
private def idx (s : Fin 10 → Bool) : ℕ := ∑ i, (s i).toNat * 2 ^ (i : ℕ)

/-- The certificate functionals of [Obuchi2026SixSeven]'s Lean development, fifteen bits each:
bit `15 * s + p` is coefficient `p` of the functional for the class with index `s`. The number is
written in base `10 ^ 90`, most significant digit first. -/
private def certData : ℕ :=
  [
    1615796654537832719676997559381,
    151340019968248919020621944224931536047731003490323821810261323086995314817130244248677056,
    283298309476569351655648637090100708710466670997606276869734078167466648609043036036761427,
    624498118413448013734245052747076206304426286421613455809024073129775271086829057075325416,
    104879885049514007666365777023243188739861887991452688437410237216086499589321668485843477,
    808898208795910104378311888053447998775548944562746846172932338333966655264214089609697915,
    278784833897961857010500917138812474108202427031830783092393762301961746278565043665684638,
    442006141706354256348464656951992182048191535375395091447897609839910303832418458351480491,
    201974882220669701697041921961939230836033443990704017228406193321818374002701856944624754,
    429320117256360255258889962106038484886496865033729671503002498536229680930349665279326967,
    870629007873242411810967596625599026878275294710797455067214007049255478725293631818311242,
    817537125055862881874956069457866658503862577225798722900181889389939151848349521760402084,
    632066528055107020886223920897682130512370953060924022402691352028182634266101799324787913,
    513210856202492750532223058977317748670447764098862211975401922255624415209695868772821618,
    958820393669251520735878147958057424821589497538844105744048608608019783510032642393505903,
    203554561482789705083567833906279527030582724810168925200717194909834651766667682414656380,
    317581403063521108259255570027359875475241733542836193207841485528346092696756650429769949,
    656342957340831991250466966402345182020648412283084425077599655975489310515473743813159693,
    274401169252627344891322358002382748701049206504261068630093079349788169935743075577273794,
    980112859973802520044165550918047859279142275431622098148228991763827622506242399313935415,
    368810305051245934018401304123906088556213185879785782324444107637953897523645667285601770,
    596858347757998895356226388879851847819853037903731756553547163232532454346756894108266050,
    977549054064521893925685389693660971091492517268934555016574358047324605916854376635770137,
    592603199873380751218270956905824889475759732514881356604531648080978672559071510064318804,
    60448837154328222121254792008644655731225685096138706472984045009237828266982724248606134,
    69952002159873724275198766664285358413399789813398400332870866236387728424030658962644033,
    995093973690888065917531157050915490452981602726453548478566559602138220316191820011625601,
    386171590373748238301710560796927438616078996972132705078866505479435396021513126450270067,
    747157637894454399030052427469295984236289281950845938110266686365576839494937462392057143,
    842679442221962795820142500247143380823759417591257314559718905078908786781246528554862398,
    730795641485778754401316471444018783075258668715674605025827501534267224858045777257841651,
    297872386688620786290892096977277540326142308311744224623109423818705938755327170561959867,
    634496113457554570075945149846718622798875114617478289056776680878529550219024893009303935,
    157795974816105554387675385213992223958194528431569010092791298360219433092478570189237990,
    831196417322208163827469514592144901442609549300807663802312929790553499472612275146801489,
    817017995848260883688773115974896092919027281024035315820994060797975343346830003109559047,
    412133308395295192826958460197566356403959630766509707364302605210379808015458362698796604,
    835729525793540996239069909062009570093259039993676955102517105875833324901854592731181909,
    221408711708139382037016121236053752537127709949347581509290069927248952488860524146212113,
    926708252010542367053568528061665058635726759210396681744115867961243662304738830413296637,
    162108788383225963910447390610188470051063707348477046875435265908128009914658293034650851,
    219482551295630139008549389195866513991779604914449404565202722639508686093899567296004747,
    567998792078571736453866057728411789282030978910834056557575591829774368614529888351667717,
    12951962308353617270272308097288756407190222537291782521293341163819535183346280394440207,
    237240365726099203515204997873903511387710696862134959553497542453415853513202168166244563,
    7163461307781864386056794240561032160385389579509342865552828390277541066212664407770176,
    473213326173301900887609388612944661865915300699127085317529323871456512296781124292220414,
    652212130737587949972013912342017491838502613947500582029944183792213746701140431252923959,
    784593714136686559932234885745647614214856638526269462998692638273784694642824761787086328,
    437850750685659898715117980049607573381702869477031482216200990217243942850939001700533615,
    17827676841731353534723934491443736013761267969398025694760836642511546337954429496134469,
    379997520111839923902057354094639517375544325138982581357582637554320301424947864061345800
  ].foldl (fun acc c => acc * 10 ^ 90 + c) 0

private def certI (s : ℕ) : Fin 15 → Bool := fun p => certData.testBit (15 * s + p)

/-- A linear form on `𝔽₂⁶` from the binary digits of a number below `64`. -/
private def dec (n : Fin 64) : Fin 6 → Bool := bits n.val

private theorem dec_surj : ∀ u : Fin 6 → Bool, ∃ n : Fin 64, dec n = u := by decide +kernel

private theorem Gm_ann : ∀ i a, dot (Gm i) (Qlit a) = 0 := by decide +kernel

private theorem Qlit_indep :
    ∀ g : Fin 5 → Bool, (∀ p, ∑ a, g a * Qlit a p = 0) → ∀ a, g a = 0 := by
  decide +kernel

private theorem idx_lt : ∀ s : Fin 10 → Bool, idx s < 1024 := by decide +kernel

/-- Each certificate vanishes on `q₁, q₂, q₃`. -/
private theorem cert_S :
    ∀ s : Fin 1024, ∀ a : Fin 3, dot (certI s) (Qlit (Fin.castLE (by omega) a)) = 0 := by
  decide +kernel

/-- Each certificate is nonzero on some `qₐ`. -/
private theorem cert_W : ∀ s : Fin 1024, ∃ a : Fin 5, dot (certI s) (Qlit a) = 1 := by
  decide +kernel

/-- Boolean equality test for coefficient vectors. -/
private def eqb {w : ℕ} (f g : Fin w → Bool) : Bool := (List.finRange w).all fun p => f p == g p

private theorem eqb_spec {w : ℕ} (f g : Fin w → Bool) (h : eqb f g = true) : f = g := by
  funext p
  simp only [eqb, List.all_eq_true, beq_iff_eq] at h
  exact h p (List.mem_finRange p)

/-- The property checked for every pair of linear forms: the certificate of the class of their
wedge vanishes on it, and a wedge in `W` is `0`, `q₁`, `q₂` or `q₃`. -/
private def pairOK (u v : Fin 64) : Bool :=
  let w := wedgeF (dec u) (dec v)
  (dot (certI (idx (piF w))) w == 0) &&
    (!(eqb (piF w) 0) || eqb w 0 || eqb w (Qlit 0) || eqb w (Qlit 1) || eqb w (Qlit 2))

private theorem pairOK_spec (u v : Fin 64) (h : pairOK u v = true) :
    dot (certI (idx (piF (wedgeF (dec u) (dec v))))) (wedgeF (dec u) (dec v)) = 0 ∧
      (piF (wedgeF (dec u) (dec v)) = 0 → wedgeF (dec u) (dec v) = 0 ∨
        wedgeF (dec u) (dec v) = Qlit 0 ∨ wedgeF (dec u) (dec v) = Qlit 1 ∨
        wedgeF (dec u) (dec v) = Qlit 2) := by
  simp only [pairOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun h0 => ?_⟩
  have hz : eqb (piF (wedgeF (dec u) (dec v))) 0 = true := by
    simp only [eqb, List.all_eq_true, beq_iff_eq]; intro p _; rw [h0]
  rcases h.2 with (((h1 | h1) | h1) | h1) | h1
  · rw [hz] at h1; exact absurd h1 (by decide)
  · exact Or.inl (eqb_spec _ _ h1)
  · exact Or.inr (Or.inl (eqb_spec _ _ h1))
  · exact Or.inr (Or.inr (Or.inl (eqb_spec _ _ h1)))
  · exact Or.inr (Or.inr (Or.inr (eqb_spec _ _ h1)))

/-- All pairs with first form in `[lo, lo + len)`. -/
private def pairsOK (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun u =>
    if h : u < 64 then (List.finRange 64).all (pairOK ⟨u, h⟩) else true

private theorem pairsOK_spec (lo len : ℕ) (h : pairsOK lo len = true) (u v : Fin 64)
    (hu : lo ≤ u.val) (hu' : u.val < lo + len) : pairOK u v = true := by
  simp only [pairsOK, List.all_eq_true, List.mem_range'_1] at h
  have := h u.val ⟨hu, hu'⟩
  simp only [u.isLt, dite_true, List.all_eq_true] at this
  exact this v (List.mem_finRange v)

private theorem check0 : pairsOK 0 16 = true := by decide +kernel
private theorem check1 : pairsOK 16 16 = true := by decide +kernel
private theorem check2 : pairsOK 32 16 = true := by decide +kernel
private theorem check3 : pairsOK 48 16 = true := by decide +kernel

private theorem allPairs (u v : Fin 64) : pairOK u v = true := by
  have hu := u.isLt
  by_cases h0 : u.val < 16
  · exact pairsOK_spec 0 16 check0 u v (by omega) (by omega)
  by_cases h1 : u.val < 32
  · exact pairsOK_spec 16 16 check1 u v (by omega) (by omega)
  by_cases h2 : u.val < 48
  · exact pairsOK_spec 32 16 check2 u v (by omega) (by omega)
  · exact pairsOK_spec 48 16 check3 u v (by omega) (by omega)

/-- The certificate of the class `σ` vanishes on every wedge in `W ∪ (W + σ)`. -/
private theorem cert_wedge (σ : Fin 10 → Bool) (u v : Fin 6 → Bool)
    (h : piF (wedgeF u v) = 0 ∨ piF (wedgeF u v) = σ) :
    dot (certI (idx σ)) (wedgeF u v) = 0 := by
  obtain ⟨n, rfl⟩ := dec_surj u
  obtain ⟨m, rfl⟩ := dec_surj v
  have hp := pairOK_spec n m (allPairs n m)
  rcases h with h | h
  · rcases hp.2 h with h0 | h0 | h0 | h0
    · rw [h0]; simp [dot]
    · rw [h0]; exact cert_S ⟨idx σ, idx_lt σ⟩ 0
    · rw [h0]; exact cert_S ⟨idx σ, idx_lt σ⟩ 1
    · rw [h0]; exact cert_S ⟨idx σ, idx_lt σ⟩ 2
  · have := hp.1; rw [h] at this; exact this

/-- An additive map from `𝔽₂ᵗ` into a group, `t ≤ 6`, whose kernel contains an injective image of
`𝔽₂⁵`, takes at most two values. -/
private theorem card_range_le_two {t : ℕ} (ht : t ≤ 6) {H : Type} [AddCommGroup H]
    (P : (Fin t → Bool) →+ H) (ψ : (Fin 5 → Bool) → (Fin t → Bool))
    (hψ : Function.Injective ψ) (hker : ∀ g, P (ψ g) = 0) : Nat.card P.range ≤ 2 := by
  have hk : 32 ≤ Nat.card P.ker := by
    have := Nat.card_le_card_of_injective (fun g => (⟨ψ g, hker g⟩ : P.ker))
      (fun g g' h => hψ (congrArg Subtype.val h))
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using this
  have hmul := P.ker.card_mul_index
  rw [AddSubgroup.index_ker] at hmul
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hmul
  have hpow : 2 ^ t ≤ 64 := by
    calc 2 ^ t ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) ht
      _ = 64 := by norm_num
  by_contra hgt
  push Not at hgt
  have : 32 * 3 ≤ Nat.card P.ker * Nat.card P.range :=
    Nat.mul_le_mul hk hgt
  omega

/-- Every quadratic circuit computing `Q` has at least seven AND gates ([Obuchi2026SixSeven], §4).
Suppose at most six suffice. The quadratic parts `w k` of the gates span `W`, and the output rows
are five independent kernel vectors of `y ↦ ∑ yₖ π(w k)` into `Λ²/W`. So this map takes at most
two values and every `π(w k)` is `0` or one class `σ`. The certificate of `σ` vanishes on every
`w k` but not on `W`. -/
private theorem seven_le_size (C : XorAndCircuit 6 5) (hq : C.IsQuadratic)
    (hC : C.eval = sixVsSevenMap) : 7 ≤ C.size := by
  by_contra hlt
  push Not at hlt
  let a : Fin C.size → Fin 6 → Bool := fun k => (C.left k).input
  let b : Fin C.size → Fin 6 → Bool := fun k => (C.right k).input
  let w : Fin C.size → Fin 15 → Bool := fun k => wedgeF (a k) (b k)
  let ρ : Fin 5 → Fin C.size → Bool := fun j k => (C.output j).gate k
  have hgate : ∀ x k, C.gateValues x k =
      ((C.left k).const + lin6 (a k) x) * ((C.right k).const + lin6 (b k) x) := by
    intro x k
    rw [C.gateValues_apply]
    simp only [AffineForm.eval, (hq k).1, (hq k).2, Pi.zero_apply, zero_mul, sum_const_zero,
      add_zero]
    rfl
  have hout : ∀ x j, sixVsSevenMap x j =
      ((C.output j).const + lin6 (C.output j).input x) + ∑ k, ρ j k * C.gateValues x k := by
    intro x j
    rw [← hC]
    rfl
  have hcoef : ∀ j p, Qlit j p = ∑ k, ρ j k * w k p := by
    intro j p
    rw [← coef_sixVsSevenMap]
    rw [show (fun x => sixVsSevenMap x j) = fun x => ((C.output j).const +
        lin6 (C.output j).input x) + ∑ k, ρ j k * C.gateValues x k from funext fun x => hout x j]
    rw [coef_add, coef_affine, zero_add, coef_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coef_smul]
    congr 1
    simp_rw [hgate]
    exact coef_mul _ _ _ _ p
  let P : (Fin C.size → Bool) →+ (Fin 10 → Bool) :=
    AddMonoidHom.mk' (fun y i => ∑ k, piF (w k) i * y k) (by
      intro y z; funext i; simp [mul_add, Finset.sum_add_distrib])
  let ψ : (Fin 5 → Bool) → (Fin C.size → Bool) := fun g k => ∑ j, g j * ρ j k
  have hψ : Function.Injective ψ := by
    intro g g' h
    funext j
    have hdiff : ∀ p, ∑ a, (g a + g' a) * Qlit a p = 0 := by
      intro p
      have hk : ∀ k, ∑ j, (g j + g' j) * ρ j k = 0 := by
        intro k
        have := congrFun h k
        simp only [ψ] at this
        simp only [add_mul, sum_add_distrib, this, bool_add_self]
      calc ∑ a, (g a + g' a) * Qlit a p = ∑ k, (∑ j, (g j + g' j) * ρ j k) * w k p := by
            simp_rw [hcoef, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by simp [hk]
    have := Qlit_indep _ hdiff j
    revert this
    generalize g j = u
    generalize g' j = v
    revert u v
    decide
  have hker : ∀ g, P (ψ g) = 0 := by
    intro g
    funext i
    change ∑ k, (∑ p, Gm i p * w k p) * (∑ j, g j * ρ j k) = 0
    have : ∑ k, (∑ p, Gm i p * w k p) * (∑ j, g j * ρ j k) =
        ∑ j, g j * ∑ p, Gm i p * Qlit j p := by
      simp_rw [hcoef, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    simp [show ∀ j, ∑ p, Gm i p * Qlit j p = 0 from Gm_ann i]
  have hcard := card_range_le_two (by omega) P ψ hψ hker
  have hPk : ∀ k, P (Pi.single k 1) = piF (w k) := by
    intro k
    funext i
    change ∑ k', piF (w k') i * (Pi.single k (1 : Bool) : Fin C.size → Bool) k' = piF (w k) i
    simp [Pi.single_apply]
  obtain ⟨σ, hcol⟩ : ∃ σ : Fin 10 → Bool, ∀ k, piF (w k) = 0 ∨ piF (w k) = σ := by
    by_cases hnz : ∃ k, piF (w k) ≠ 0
    · obtain ⟨k₀, hk₀⟩ := hnz
      refine ⟨piF (w k₀), fun k => ?_⟩
      by_contra hne
      push Not at hne
      have hsub : ({0, piF (w k₀), piF (w k)} : Set (Fin 10 → Bool)) ⊆ P.range := by
        rintro _ (rfl | rfl | rfl)
        · exact P.range.zero_mem
        · exact ⟨_, hPk k₀⟩
        · exact ⟨_, hPk k⟩
      have h3 : ({0, piF (w k₀), piF (w k)} : Set (Fin 10 → Bool)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by
            rintro (h | h)
            · exact hk₀ h.symm
            · exact hne.1 h.symm),
          Set.ncard_pair hne.2.symm]
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [h3, ← Nat.card_coe_set_eq] at hle
      exact absurd (hle.trans hcard) (by norm_num)
    · push Not at hnz
      exact ⟨0, fun k => Or.inl (hnz k)⟩
  let f := certI (idx σ)
  have hfw : ∀ k, dot f (w k) = 0 := fun k => cert_wedge σ _ _ (hcol k)
  obtain ⟨j, hj⟩ := cert_W ⟨idx σ, idx_lt σ⟩
  have hzero : dot f (Qlit j) = 0 := by
    have : dot f (Qlit j) = ∑ k, ρ j k * dot f (w k) := by
      simp only [dot]
      simp_rw [hcoef, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by ring
    rw [this]
    simp [hfw]
  have : (1 : Bool) = 0 := by rw [← hj]; exact hzero
  exact absurd this (by decide)

/-! ### The circuits ([Obuchi2026SixSeven], §2) -/

/-- An affine form `∑ lin i * x i + ∑ gat j * g j` over gates before `r`, with coefficients read
from vectors indexed by all six gates. -/
private def aff {r : ℕ} (hr : r ≤ 6) (lin gat : Fin 6 → Bool) : AffineForm 6 r :=
  ⟨0, lin, fun j => gat (Fin.castLE hr j)⟩

/-- The six-gate circuit of §2: `g₄, g₅, g₆` read `a = g₁ + g₂ + x₂ + x₃ + x₅` and
`b = g₃ + x₁ + x₂ + x₆`. -/
private def sixGateCircuit : XorAndCircuit 6 5 where
  size := 6
  left r := aff r.isLt.le (![![0, 1, 1, 1, 0, 0], ![1, 0, 0, 1, 0, 0], ![1, 1, 0, 1, 0, 0],
    ![0, 1, 1, 0, 1, 0], ![0, 0, 1, 1, 1, 0], ![0, 1, 1, 1, 1, 0]] r)
    (![0, 0, 0, ![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0]] r)
  right r := aff r.isLt.le (![![1, 1, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![1, 0, 1, 1, 0, 0],
    ![1, 1, 0, 0, 0, 1], ![0, 1, 1, 1, 0, 1], ![0, 0, 0, 1, 0, 1]] r)
    (![0, 0, 0, ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0]] r)
  output j := aff le_rfl (![![0, 1, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 0],
    ![1, 1, 0, 1, 0, 0], ![1, 1, 1, 1, 0, 0]] j)
    (![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 1, 1, 0],
      ![1, 1, 1, 1, 0, 1]] j)

private theorem eval_sixGateCircuit : sixGateCircuit.eval = sixVsSevenMap := by
  funext x j
  revert x j
  decide +kernel

/-- The seven quadratic products of §2 and their output combinations. -/
private def sevenGateCircuit : XorAndCircuit 6 5 :=
  XorAndCircuit.ofProducts
    (fun r => ⟨0, ![![0, 1, 1, 1, 0, 0], ![1, 0, 0, 1, 0, 0], ![1, 1, 0, 1, 0, 0],
      ![1, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]] r,
      Fin.elim0⟩)
    (fun r => ⟨0, ![![1, 1, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![1, 0, 1, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0], ![1, 1, 0, 0, 1, 1], ![0, 0, 1, 0, 1, 0], ![1, 0, 0, 0, 1, 1]] r,
      Fin.elim0⟩)
    (fun j => ⟨0, ![![0, 1, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 0],
      ![1, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0]] j,
      ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
        ![0, 0, 1, 1, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 1]] j⟩)

private theorem eval_sevenGateCircuit : sevenGateCircuit.eval = sixVsSevenMap := by
  funext x j
  revert x j
  decide +kernel

/-! ### Main results -/

/-- **Six AND gates suffice for `Q`** ([Obuchi2026SixSeven], Theorem in §1 with §2 and §5): the
multiplicative complexity of `Q` over `{⊕, ∧, 1}` is six. The circuits compute all five outputs
at once, with depth and the number of XOR gates unrestricted. -/
theorem multiplicativeComplexity_sixVsSevenMap : multiplicativeComplexity sixVsSevenMap = 6 :=
  le_antisymm (eval_sixGateCircuit ▸ sixGateCircuit.multiplicativeComplexity_eval_le)
    (le_multiplicativeComplexity_iff.mpr six_le_size)

/-- **Seven AND gates are needed for `Q` by quadratic circuits** ([Obuchi2026SixSeven], Theorem in
§1 with §2 and §4): every XOR–AND circuit computing `Q` in which no AND gate reads another AND gate
has at least seven AND gates, and seven suffice. -/
theorem quadraticMultiplicativeComplexity_sixVsSevenMap :
    quadraticMultiplicativeComplexity sixVsSevenMap = 7 :=
  le_antisymm (eval_sevenGateCircuit ▸
      sevenGateCircuit.quadraticMultiplicativeComplexity_eval_le
        (XorAndCircuit.ofProducts_isQuadratic _ _ _))
    (le_quadraticMultiplicativeComplexity_iff.mpr seven_le_size)

end Cslib.Circuits.Boolean.Zhegalkin
