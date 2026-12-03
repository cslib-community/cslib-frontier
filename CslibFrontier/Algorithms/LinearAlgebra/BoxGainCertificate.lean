/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign

/-!
# Gain bounds over a box of parameters, by first-order dominance on cells

A transfer function whose numerator and denominator are polynomials in `s` and in `m` component
values (resistances, capacitances) is certified against a bound `γ |Y (i ω)|² < |X (i ω)|²` for
**every** component vector of a box and every `ω` with `ω² ≥ u₀`, where `X` and `Y` are such
polynomials (for an attenuation relative to DC, `X = N (0, p) D (s, p)` and
`Y = D (0, p) N (s, p)`).
This is the certified monotonicity reduction of #10449 (milestone 3) in its first-order form: on a
cell of the box, the bound holds at the cell's anchor corner and grows (or shrinks by a certified
amount) along every coordinate, uniformly in `ω`.

## Representation

A `ParPoly` is a list of terms, each a monomial in the parameter variables (a list of variable
indices) and a coefficient list in `s`. Each variable is a box coordinate less a fixed shift
(`BoxSpec`); several variables may share a coordinate, so products such as `N (0, p) D (s, p)` are
again `ParPoly`s (`ParPoly.mul`).

## The bound on a cell

On a cell with anchor `a` and widths `w` (`Frame`), the variable values are `a + w τ` with
`0 ≤ τ ≤ 1`. Expanding each monomial (`firstCoefs`, `remCoefs`, `abs_prod_sub_first_le`) gives
`X = X₀ + ∑ τᵢ X₁ᵢ + R` with `|R| ≤ ∑ τᵢ Eᵢ`, `Eᵢ = ∑ₖ ρₖᵢ |cₖ (i ω)|`
(`norm_eval_sub_le`), each higher-order monomial being charged to its first variable. Then
(`dominance`)

  `|X|² - γ |Y|² ≥ |X₀|² - γ |Y₀|² + ∑ τᵢ Cᵢ`,

with `Cᵢ` the dominance coefficient (`domCoeff`): `2 Re (X₁ᵢ conj X₀)` less AM–GM and Cauchy–Schwarz
charges for the remainders. The remainders are bounded through the exact squared moduli
`|cₖ (i ω)|²` with weights (`sq_rem_le`), so every quantity is a polynomial in `u = ω²` with
rational coefficients (`coordPolys`).

## The checks

On a band piece `[u₁, u₂]` (or `[u₁, ∞)`) each coordinate has a mode (`modes_pos`):
`Chᵢ + εᵢ C₀ ≥ 0` is checked, or `Chᵢ ≤ 0` is checked and `Chᵢ` is charged, or the a-priori bound
`Cᵢ ≥ -Mᵢ` is charged. The combination is checked positive with the Sturm checks of
`CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign` (`pieceOk`, `posOnBand`). A
`BoxTree` subdivides the box; every leaf carries pieces covering `[u₀, ∞)` (`cellCheck`,
`boxCheck`).

## Main results

* `Cslib.LinearAlgebra.BoxGain.boxCheck_sound`: an accepted `boxCheck` proves
  `γ |Y (i ω)|² < |X (i ω)|²` for all box coordinates in `[0, 1]` and all `ω² ≥ u₀`.
* `Cslib.LinearAlgebra.BoxGain.pieceOk_sound`: the same on one cell and one piece.
* `Cslib.LinearAlgebra.BoxGain.dominance`, `Cslib.LinearAlgebra.BoxGain.norm_eval_sub_le`: the
  first-order dominance inequality and the expansion bound behind it.
-/

public section

open Polynomial Complex Set

namespace Cslib.LinearAlgebra.BoxGain

/-! ### Products of perturbed factors -/

/-- The product of the values `a j` over a list of variables. -/
@[expose] def prodA (a : ℕ → ℚ) (L : List ℕ) : ℚ := (L.map a).prod

/-- For the product `∏ⱼ (a j + d j)` over a list `L`, the coefficient of each first-order term
`d j`: the pairs `(j, ∏_{l ≠ j} a l)`, one for each position of the list. -/
@[expose] def firstCoefs (a : ℕ → ℚ) : List ℕ → List (ℕ × ℚ)
  | [] => []
  | l :: L => (l, prodA a L) :: (firstCoefs a L).map fun x => (x.1, a l * x.2)

/-- The weights of the bound on the higher-order part of `∏ⱼ (a j + d j)` with `|d j| ≤ b j`:
for each position `k` of the list, the pair `(j, ∏_{l before k} a l · (∏_{l after k} (a l + b l) -
∏_{l after k} a l))` with `j` the variable at position `k`. Each higher-order monomial is charged
to the first variable of the list that it contains. -/
@[expose] def remCoefs (a b : ℕ → ℚ) : List ℕ → List (ℕ × ℚ)
  | [] => []
  | l :: L => (l, prodA (fun j => a j + b j) L - prodA a L) ::
      (remCoefs a b L).map fun x => (x.1, a l * x.2)

/-- The weighted sum `∑ f j · c` over pairs `(j, c)`. -/
@[expose] noncomputable def wsum (f : ℕ → ℝ) (l : List (ℕ × ℚ)) : ℝ :=
  (l.map fun x => f x.1 * (x.2 : ℝ)).sum

@[simp] private theorem wsum_nil (f : ℕ → ℝ) : wsum f [] = 0 := rfl

private theorem wsum_cons (f : ℕ → ℝ) (x : ℕ × ℚ) (l : List (ℕ × ℚ)) :
    wsum f (x :: l) = f x.1 * x.2 + wsum f l := by
  simp [wsum]

private theorem wsum_scale (f : ℕ → ℝ) (c : ℚ) (l : List (ℕ × ℚ)) :
    wsum f (l.map fun x => (x.1, c * x.2)) = c * wsum f l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, wsum_cons, ih]
    push_cast
    ring

private theorem wsum_nonneg {f : ℕ → ℝ} {l : List (ℕ × ℚ)} (hf : ∀ x ∈ l, 0 ≤ f x.1)
    (hl : ∀ x ∈ l, 0 ≤ x.2) : 0 ≤ wsum f l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [wsum_cons]
    have h1 := hf x (by simp)
    have h2 : (0 : ℝ) ≤ x.2 := by exact_mod_cast hl x (by simp)
    have := ih (fun y hy => hf y (by simp [hy])) (fun y hy => hl y (by simp [hy]))
    positivity

private theorem cast_prodA (a : ℕ → ℚ) (L : List ℕ) :
    ((prodA a L : ℚ) : ℝ) = (L.map fun j => (a j : ℝ)).prod := by
  simp [prodA, Rat.cast_list_prod, List.map_map, Function.comp_def]

private theorem prodA_nonneg {a : ℕ → ℚ} {L : List ℕ} (ha : ∀ j ∈ L, 0 ≤ a j) : 0 ≤ prodA a L := by
  induction L with
  | nil => simp [prodA]
  | cons l L ih =>
    simp only [prodA, List.map_cons, List.prod_cons] at ih ⊢
    exact mul_nonneg (ha l (by simp)) (ih fun j hj => ha j (by simp [hj]))

private theorem prodA_mono {a b : ℕ → ℚ} {L : List ℕ} (ha : ∀ j ∈ L, 0 ≤ a j)
    (hb : ∀ j ∈ L, 0 ≤ b j) :
    prodA a L ≤ prodA (fun j => a j + b j) L := by
  induction L with
  | nil => simp [prodA]
  | cons l L ih =>
    simp only [prodA, List.map_cons, List.prod_cons] at ih ⊢
    have h1 := ha l (by simp)
    have h2 := hb l (by simp)
    have h3 := ih (fun j hj => ha j (by simp [hj])) (fun j hj => hb j (by simp [hj]))
    have h4 := prodA_nonneg (a := a) (L := L) fun j hj => ha j (by simp [hj])
    simp only [prodA] at h4
    nlinarith

/-- The weights of `remCoefs` are nonnegative for nonnegative anchors and bounds. -/
theorem remCoefs_nonneg {a b : ℕ → ℚ} {L : List ℕ} (ha : ∀ j ∈ L, 0 ≤ a j)
    (hb : ∀ j ∈ L, 0 ≤ b j) : ∀ x ∈ remCoefs a b L, 0 ≤ x.2 := by
  induction L with
  | nil => simp [remCoefs]
  | cons l L ih =>
    intro x hx
    simp only [remCoefs, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact sub_nonneg.2 (prodA_mono (fun j hj => ha j (by simp [hj]))
        (fun j hj => hb j (by simp [hj])))
    · exact mul_nonneg (ha l (by simp))
        (ih (fun j hj => ha j (by simp [hj])) (fun j hj => hb j (by simp [hj])) y hy)

variable {a w : ℕ → ℚ} {τ : ℕ → ℝ}

/-- The zeroth-order bound: `|∏ (a + w τ) - ∏ a| ≤ ∏ (a + |w|) - ∏ a` for `a ≥ 0`,
`0 ≤ τ ≤ 1`. -/
theorem abs_prod_sub_le {L : List ℕ} (ha : ∀ j ∈ L, 0 ≤ a j)
    (hτ : ∀ j ∈ L, 0 ≤ τ j ∧ τ j ≤ 1) :
    |(L.map fun j => (a j : ℝ) + w j * τ j).prod - (L.map fun j => (a j : ℝ)).prod| ≤
      (L.map fun j => (a j : ℝ) + |(w j : ℝ)|).prod - (L.map fun j => (a j : ℝ)).prod := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.prod_cons]
    set P := (L.map fun j => (a j : ℝ) + w j * τ j).prod
    set Q := (L.map fun j => (a j : ℝ)).prod
    set B := (L.map fun j => (a j : ℝ) + |(w j : ℝ)|).prod
    have hPQ := ih (fun j hj => ha j (by simp [hj])) (fun j hj => hτ j (by simp [hj]))
    have hQ : 0 ≤ Q := List.prod_nonneg fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact_mod_cast ha j (by simp [hj])
    have hP : |P| ≤ B := by
      have := abs_sub_abs_le_abs_sub P Q
      rw [abs_of_nonneg hQ] at this
      linarith
    have hal : (0 : ℝ) ≤ a l := by exact_mod_cast ha l (by simp)
    obtain ⟨ht0, ht1⟩ := hτ l (by simp)
    have key : ((a l : ℝ) + w l * τ l) * P - a l * Q = a l * (P - Q) + w l * τ l * P := by ring
    rw [key]
    calc |(a l : ℝ) * (P - Q) + w l * τ l * P|
        ≤ |(a l : ℝ) * (P - Q)| + |(w l : ℝ) * τ l * P| := abs_add_le _ _
      _ = a l * |P - Q| + |(w l : ℝ)| * τ l * |P| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hal, abs_of_nonneg ht0]
      _ ≤ a l * (B - Q) + |(w l : ℝ)| * 1 * B := by
          gcongr
      _ = ((a l : ℝ) + |(w l : ℝ)|) * B - a l * Q := by ring

/-- **First-order expansion of a product.** For `a ≥ 0` and `0 ≤ τ ≤ 1`,
`∏ (a + w τ) - ∏ a - ∑ⱼ w j τ j ∏_{l ≠ j} a l` is bounded by `∑ⱼ |w j| τ j ρ j` with the weights
`ρ` of `remCoefs`. -/
theorem abs_prod_sub_first_le {L : List ℕ} (ha : ∀ j ∈ L, 0 ≤ a j)
    (hτ : ∀ j ∈ L, 0 ≤ τ j ∧ τ j ≤ 1) :
    |(L.map fun j => (a j : ℝ) + w j * τ j).prod - (L.map fun j => (a j : ℝ)).prod -
        wsum (fun j => w j * τ j) (firstCoefs a L)| ≤
      wsum (fun j => |(w j : ℝ)| * τ j) (remCoefs a (fun j => |w j|) L) := by
  induction L with
  | nil => simp [firstCoefs, remCoefs]
  | cons l L ih =>
    simp only [List.map_cons, List.prod_cons, firstCoefs, remCoefs, wsum_cons, wsum_scale]
    set P := (L.map fun j => (a j : ℝ) + w j * τ j).prod
    set Q := (L.map fun j => (a j : ℝ)).prod
    set S1 := wsum (fun j => w j * τ j) (firstCoefs a L)
    set S2 := wsum (fun j => |(w j : ℝ)| * τ j) (remCoefs a (fun j => |w j|) L)
    have h1 := ih (fun j hj => ha j (by simp [hj])) (fun j hj => hτ j (by simp [hj]))
    have h0 := abs_prod_sub_le (w := w) (τ := τ) (L := L) (fun j hj => ha j (by simp [hj]))
      (fun j hj => hτ j (by simp [hj]))
    have hal : (0 : ℝ) ≤ a l := by exact_mod_cast ha l (by simp)
    obtain ⟨ht0, ht1⟩ := hτ l (by simp)
    have hQ : ((prodA a L : ℚ) : ℝ) = Q := cast_prodA a L
    have hB : ((prodA (fun j => a j + |w j|) L : ℚ) : ℝ) =
        (L.map fun j => (a j : ℝ) + |(w j : ℝ)|).prod := by
      rw [cast_prodA]; push_cast; rfl
    push_cast
    rw [hQ, hB]
    have key : ((a l : ℝ) + w l * τ l) * P - a l * Q - (w l * τ l * Q + a l * S1) =
        a l * (P - Q - S1) + w l * τ l * (P - Q) := by ring
    rw [key]
    calc |(a l : ℝ) * (P - Q - S1) + w l * τ l * (P - Q)|
        ≤ |(a l : ℝ) * (P - Q - S1)| + |(w l : ℝ) * τ l * (P - Q)| := abs_add_le _ _
      _ = a l * |P - Q - S1| + |(w l : ℝ)| * τ l * |P - Q| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hal, abs_of_nonneg ht0]
      _ ≤ a l * S2 + |(w l : ℝ)| * τ l *
            ((L.map fun j => (a j : ℝ) + |(w j : ℝ)|).prod - Q) := by
          gcongr
      _ = |(w l : ℝ)| * τ l * ((L.map fun j => (a j : ℝ) + |(w j : ℝ)|).prod - Q) +
            a l * S2 := by ring


/-! ### Polynomials in `s` with parameter monomials -/

/-- A polynomial in `s` whose coefficients are polynomials in parameter variables, as a list of
terms: a monomial (a list of variable indices, repetitions allowed) and a coefficient list in `s`
(constant coefficient first). -/
abbrev ParPoly := List (List ℕ × List ℚ)

/-- The value of a `ParPoly` at the variable values `p` and the complex point `z`. -/
@[expose] noncomputable def ParPoly.eval (P : ParPoly) (p : ℕ → ℝ) (z : ℂ) : ℂ :=
  (P.map fun t => aeval z (ofCoeffList t.2) * (((t.1.map p).prod : ℝ) : ℂ)).sum

/-- Insert a variable into a sorted list of variables (structural, so the kernel evaluates it). -/
@[expose] def insertVar (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: l => if x ≤ y then x :: y :: l else y :: insertVar x l

/-- Merge a list of variables into a sorted one. -/
@[expose] def mergeVars (xs ys : List ℕ) : List ℕ := xs.foldr insertVar ys

/-- `insertVar` permutes. -/
theorem insertVar_perm (x : ℕ) (l : List ℕ) : (insertVar x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertVar]
  | cons y l ih =>
    unfold insertVar
    split_ifs
    · exact List.Perm.refl _
    · exact ((ih.cons y).trans (List.Perm.swap x y l))

/-- `mergeVars` is a permutation of the concatenation. -/
theorem mergeVars_perm (xs ys : List ℕ) : (mergeVars xs ys).Perm (xs ++ ys) := by
  induction xs with
  | nil => simp [mergeVars]
  | cons x xs ih =>
    simp only [mergeVars, List.foldr_cons] at ih ⊢
    exact (insertVar_perm x _).trans (ih.cons x)

/-- The product of two `ParPoly`s, term by term; the monomials are merged as sorted lists. -/
@[expose] def ParPoly.mul (P Q : ParPoly) : ParPoly :=
  P.flatMap fun t => Q.map fun t' => (mergeVars t.1 t'.1, CoeffList.mul t.2 t'.2)

/-- The value of a product of `ParPoly`s is the product of the values. -/
theorem ParPoly.eval_mul (P Q : ParPoly) (p : ℕ → ℝ) (z : ℂ) :
    (P.mul Q).eval p z = P.eval p z * Q.eval p z := by
  induction P with
  | nil => simp [ParPoly.mul, ParPoly.eval]
  | cons t P ih =>
    simp only [ParPoly.mul, ParPoly.eval, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_mul]
    congr 1
    rw [← List.sum_map_mul_left, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t' _
    simp only [Function.comp, CoeffList.ofCoeffList_mul, map_mul]
    rw [((mergeVars_perm t.1 t'.1).map p).prod_eq, List.map_append, List.prod_append]
    push_cast
    ring

/-- Anchors `a`, signed widths `w` and coordinates `nu` of the variables on a cell: variable `j`
takes the value `a j + w j τ (nu j)` for the cell coordinates `0 ≤ τ ≤ 1`. -/
structure Frame where
  /-- The anchor of each variable. -/
  a : ℕ → ℚ
  /-- The signed width of each variable. -/
  w : ℕ → ℚ
  /-- The coordinate of each variable. -/
  nu : ℕ → ℕ

/-- The value of each variable at the cell coordinates `τ`. -/
@[expose] noncomputable def Frame.val (F : Frame) (τ : ℕ → ℝ) (j : ℕ) : ℝ :=
  F.a j + F.w j * τ (F.nu j)

/-- The sum of a list of coefficient lists. -/
@[expose] def lsum (l : List (List ℚ)) : List ℚ := l.foldr CoeffList.add []

/-- `lsum` represents the sum of the polynomials. -/
theorem ofCoeffList_lsum (l : List (List ℚ)) :
    ofCoeffList (lsum l) = (l.map fun c => ofCoeffList c).sum := by
  induction l with
  | nil => simp [lsum]
  | cons c l ih => simp only [lsum, List.foldr_cons] at ih ⊢; simp [CoeffList.ofCoeffList_add, ih]

/-- The first-order coefficient of a monomial `t` in the coordinate `i`. -/
@[expose] def sigma1 (F : Frame) (t : List ℕ) (i : ℕ) : ℚ :=
  (((firstCoefs F.a t).filter fun x => F.nu x.1 == i).map fun x => F.w x.1 * x.2).sum

/-- The weight of a monomial `t` in the remainder bound of the coordinate `i`. -/
@[expose] def rho (F : Frame) (t : List ℕ) (i : ℕ) : ℚ :=
  (((remCoefs F.a (fun j => |F.w j|) t).filter fun x => F.nu x.1 == i).map
    fun x => |F.w x.1| * x.2).sum

/-- The value of a `ParPoly` at the anchor of a cell, as a coefficient list in `s`. -/
@[expose] def taylor0 (F : Frame) (P : ParPoly) : List ℚ :=
  lsum (P.map fun t => CoeffList.smul (prodA F.a t.1) t.2)

/-- The first-order coefficient of a `ParPoly` in the cell coordinate `i`. -/
@[expose] def taylor1 (F : Frame) (P : ParPoly) (i : ℕ) : List ℚ :=
  lsum (P.map fun t => CoeffList.smul (sigma1 F t.1 i) t.2)

private theorem mem_firstCoefs_fst {a : ℕ → ℚ} {L : List ℕ} {x : ℕ × ℚ} (hx : x ∈ firstCoefs a L) :
    x.1 ∈ L := by
  induction L generalizing x with
  | nil => simp [firstCoefs] at hx
  | cons l L ih =>
    simp only [firstCoefs, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · simp
    · exact List.mem_cons_of_mem _ (ih (x := y) hy)

private theorem mem_remCoefs_fst {a b : ℕ → ℚ} {L : List ℕ} {x : ℕ × ℚ} (hx : x ∈ remCoefs a b L) :
    x.1 ∈ L := by
  induction L generalizing x with
  | nil => simp [remCoefs] at hx
  | cons l L ih =>
    simp only [remCoefs, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · simp
    · exact List.mem_cons_of_mem _ (ih (x := y) hy)

/-- Regrouping a weighted sum by coordinates. -/
private theorem wsum_regroup (nu : ℕ → ℕ) (m : ℕ) (τ : ℕ → ℝ) (v : ℕ → ℚ) (l : List (ℕ × ℚ))
    (hl : ∀ x ∈ l, nu x.1 < m) :
    wsum (fun j => v j * τ (nu j)) l = ∑ i ∈ Finset.range m,
      τ i * (((l.filter fun x => nu x.1 == i).map fun x => v x.1 * x.2).sum : ℚ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [wsum_cons, ih fun y hy => hl y (by simp [hy])]
    have hx := hl x (by simp)
    have : ∀ i ∈ Finset.range m,
        τ i * ((((x :: l).filter fun y => nu y.1 == i).map fun y => v y.1 * y.2).sum : ℚ) =
          (if nu x.1 = i then τ i * ((v x.1 * x.2 : ℚ) : ℝ) else 0) +
            τ i * ((((l.filter fun y => nu y.1 == i).map fun y => v y.1 * y.2).sum : ℚ) : ℝ) := by
      intro i _
      by_cases h : nu x.1 = i
      · simp [h]; ring
      · simp [h]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_range, hx, ite_true]
    push_cast
    ring

/-- **The first-order expansion of a `ParPoly` on a cell.** At cell coordinates `0 ≤ τ ≤ 1`, the
value differs from the anchor value plus the first-order terms by at most
`∑ᵢ τ i ∑ₖ ρ k i ‖cₖ z‖`, where `cₖ` is the coefficient of the `k`-th term. -/
theorem norm_eval_sub_le (F : Frame) (P : ParPoly) (m : ℕ)
    (hnu : ∀ t ∈ P, ∀ j ∈ t.1, F.nu j < m) (ha : ∀ t ∈ P, ∀ j ∈ t.1, 0 ≤ F.a j)
    {τ : ℕ → ℝ} (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1) (z : ℂ) :
    ‖P.eval (F.val τ) z - aeval z (ofCoeffList (taylor0 F P)) -
        ∑ i ∈ Finset.range m, (τ i : ℂ) * aeval z (ofCoeffList (taylor1 F P i))‖ ≤
      ∑ i ∈ Finset.range m, τ i *
        (P.map fun t => (rho F t.1 i : ℝ) * ‖aeval z (ofCoeffList t.2)‖).sum := by
  induction P with
  | nil => simp [ParPoly.eval, taylor0, taylor1, lsum]
  | cons t P ih =>
    have ih' := ih (fun t' ht j hj => hnu t' (by simp [ht]) j hj)
      (fun t' ht j hj => ha t' (by simp [ht]) j hj)
    set c := aeval z (ofCoeffList t.2)
    have hfirst := wsum_regroup F.nu m τ F.w (firstCoefs F.a t.1)
      (fun x hx => hnu t (by simp) x.1 (mem_firstCoefs_fst hx))
    have hrem := wsum_regroup F.nu m τ (fun j => |F.w j|) (remCoefs F.a (fun j => |F.w j|) t.1)
      (fun x hx => hnu t (by simp) x.1 (mem_remCoefs_fst hx))
    have hb := abs_prod_sub_first_le (a := F.a) (w := F.w) (τ := fun j => τ (F.nu j)) (L := t.1)
      (fun j hj => ha t (by simp) j hj) (fun j _ => hτ _)
    simp only [Rat.cast_abs] at hrem hb
    rw [hfirst] at hb
    rw [hrem] at hb
    have hv : F.val τ = fun j => (F.a j : ℝ) + F.w j * τ (F.nu j) := rfl
    have hc : ((prodA F.a t.1 : ℚ) : ℂ) = ((((prodA F.a t.1 : ℚ)) : ℝ) : ℂ) :=
      (Complex.ofReal_ratCast _).symm
    have hhead : ‖c * (((t.1.map (F.val τ)).prod : ℝ) : ℂ) -
        c * ((prodA F.a t.1 : ℚ) : ℂ) -
        ∑ i ∈ Finset.range m, (τ i : ℂ) * (c * ((sigma1 F t.1 i : ℚ) : ℂ))‖ ≤
        ‖c‖ * ∑ i ∈ Finset.range m, τ i * (rho F t.1 i : ℝ) := by
      have e : c * (((t.1.map (F.val τ)).prod : ℝ) : ℂ) - c * ((prodA F.a t.1 : ℚ) : ℂ) -
          ∑ i ∈ Finset.range m, (τ i : ℂ) * (c * ((sigma1 F t.1 i : ℚ) : ℂ)) =
          c * (((((t.1.map (F.val τ)).prod - (t.1.map fun j => (F.a j : ℝ)).prod -
            ∑ i ∈ Finset.range m, τ i * (sigma1 F t.1 i : ℝ)) : ℝ)) : ℂ) := by
        rw [hc, cast_prodA]
        push_cast
        rw [mul_sub, mul_sub, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      rw [hv]
      simpa [sigma1, rho] using hb
    have e0 : ParPoly.eval (t :: P) (F.val τ) z =
        c * (((t.1.map (F.val τ)).prod : ℝ) : ℂ) + ParPoly.eval P (F.val τ) z := by
      simp [ParPoly.eval, c]
    have e1 : aeval z (ofCoeffList (taylor0 F (t :: P))) =
        c * ((prodA F.a t.1 : ℚ) : ℂ) + aeval z (ofCoeffList (taylor0 F P)) := by
      simp only [taylor0, lsum, List.map_cons, List.foldr_cons, CoeffList.ofCoeffList_add,
        CoeffList.ofCoeffList_smul, map_add, map_mul, aeval_C, eq_ratCast, c]
      ring
    have e2 : ∀ i, aeval z (ofCoeffList (taylor1 F (t :: P) i)) =
        c * ((sigma1 F t.1 i : ℚ) : ℂ) + aeval z (ofCoeffList (taylor1 F P i)) := by
      intro i
      simp only [taylor1, lsum, List.map_cons, List.foldr_cons, CoeffList.ofCoeffList_add,
        CoeffList.ofCoeffList_smul, map_add, map_mul, aeval_C, eq_ratCast, c]
      ring
    have hsplit : ParPoly.eval (t :: P) (F.val τ) z - aeval z (ofCoeffList (taylor0 F (t :: P))) -
        ∑ i ∈ Finset.range m, (τ i : ℂ) * aeval z (ofCoeffList (taylor1 F (t :: P) i)) =
        (c * (((t.1.map (F.val τ)).prod : ℝ) : ℂ) - c * ((prodA F.a t.1 : ℚ) : ℂ) -
          ∑ i ∈ Finset.range m, (τ i : ℂ) * (c * ((sigma1 F t.1 i : ℚ) : ℂ))) +
        (ParPoly.eval P (F.val τ) z - aeval z (ofCoeffList (taylor0 F P)) -
          ∑ i ∈ Finset.range m, (τ i : ℂ) * aeval z (ofCoeffList (taylor1 F P i))) := by
      rw [e0, e1, Finset.sum_congr rfl fun i _ => by rw [e2 i]]
      simp only [mul_add, Finset.sum_add_distrib]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hsum : ∑ i ∈ Finset.range m, τ i *
        ((t :: P).map fun t => (rho F t.1 i : ℝ) * ‖aeval z (ofCoeffList t.2)‖).sum =
        ‖c‖ * ∑ i ∈ Finset.range m, τ i * (rho F t.1 i : ℝ) +
        ∑ i ∈ Finset.range m, τ i *
          (P.map fun t => (rho F t.1 i : ℝ) * ‖aeval z (ofCoeffList t.2)‖).sum := by
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsum]
    exact add_le_add hhead ih'


/-! ### Cauchy–Schwarz with weights, and first-order dominance -/

private theorem cs_step {r w c S A B : ℝ} (hr : 0 ≤ r) (hw : 0 < w) (hc : 0 ≤ c) (hS : 0 ≤ S)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : S ^ 2 ≤ A * B) :
    (r * c + S) ^ 2 ≤ (r * w + A) * (r * c ^ 2 / w + B) := by
  have hq : w * B * (A * c ^ 2 / w) = A * B * c ^ 2 := by field_simp
  have h1 : (2 * S * c) ^ 2 ≤ (w * B + A * c ^ 2 / w) ^ 2 := by
    nlinarith [sq_nonneg (w * B - A * c ^ 2 / w), sq_nonneg c]
  have h2 : 2 * S * c ≤ w * B + A * c ^ 2 / w :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have e : (r * w + A) * (r * c ^ 2 / w + B) =
      r ^ 2 * c ^ 2 + r * (w * B + A * c ^ 2 / w) + A * B := by field_simp; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h2 hr]

/-- **Weighted Cauchy–Schwarz** over a list of triples `(r, w, c)` with `r ≥ 0`, `w > 0`,
`c ≥ 0`: `(∑ r c)² ≤ (∑ r w) (∑ r c² / w)`. -/
theorem sq_sum_le_mul (l : List (ℝ × ℝ × ℝ)) (h : ∀ x ∈ l, 0 ≤ x.1 ∧ 0 < x.2.1 ∧ 0 ≤ x.2.2) :
    (l.map fun x => x.1 * x.2.2).sum ^ 2 ≤
      (l.map fun x => x.1 * x.2.1).sum * (l.map fun x => x.1 * x.2.2 ^ 2 / x.2.1).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hr, hw, hc⟩ := h x (by simp)
    have h' : ∀ y ∈ l, 0 ≤ y.1 ∧ 0 < y.2.1 ∧ 0 ≤ y.2.2 := fun y hy => h y (by simp [hy])
    have hS : 0 ≤ (l.map fun x => x.1 * x.2.2).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        obtain ⟨a, b, c⟩ := h' z hz
        positivity
    have hA : 0 ≤ (l.map fun x => x.1 * x.2.1).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        obtain ⟨a, b, c⟩ := h' z hz
        positivity
    have hB : 0 ≤ (l.map fun x => x.1 * x.2.2 ^ 2 / x.2.1).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        obtain ⟨a, b, c⟩ := h' z hz
        positivity
    simp only [List.map_cons, List.sum_cons]
    exact cs_step hr hw hc hS hA hB (ih h')

/-- The same over a `Finset`. -/
private theorem sq_finset_sum_le_mul {ι : Type*} (s : Finset ι) (r w c : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ r i ∧ 0 < w i ∧ 0 ≤ c i) :
    (∑ i ∈ s, r i * c i) ^ 2 ≤ (∑ i ∈ s, r i * w i) * ∑ i ∈ s, r i * c i ^ 2 / w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have h' : ∀ i ∈ s, 0 ≤ r i ∧ 0 < w i ∧ 0 ≤ c i := fun i hi => h i (by simp [hi])
    obtain ⟨hr, hw, hc⟩ := h a (by simp)
    have hS : 0 ≤ ∑ i ∈ s, r i * c i := Finset.sum_nonneg fun i hi => by
      obtain ⟨a, b, c⟩ := h' i hi; positivity
    have hA : 0 ≤ ∑ i ∈ s, r i * w i := Finset.sum_nonneg fun i hi => by
      obtain ⟨a, b, c⟩ := h' i hi; positivity
    have hB : 0 ≤ ∑ i ∈ s, r i * c i ^ 2 / w i := Finset.sum_nonneg fun i hi => by
      obtain ⟨a, b, c⟩ := h' i hi; positivity
    exact cs_step hr hw hc hS hA hB (ih h')

/-- `2 x y ≤ λ x² + y² / λ` for `λ > 0`. -/
theorem two_mul_le_amgm {x y lam : ℝ} (hl : 0 < lam) : 2 * x * y ≤ lam * x ^ 2 + y ^ 2 / lam := by
  have : 0 ≤ (lam * x - y) ^ 2 / lam := by positivity
  have e : (lam * x - y) ^ 2 / lam = lam * x ^ 2 - 2 * x * y + y ^ 2 / lam := by
    field_simp; ring
  linarith

/-- The first-order dominance coefficient of the coordinate `i`. -/
@[expose] noncomputable def domCoeff (X0 Y0 X1 Y1 : ℂ) (EX EY lam mu Fq : ℝ) (γ : ℝ) : ℝ :=
  2 * (X1 * (starRingEnd ℂ) X0).re - lam * normSq X0 - EX ^ 2 / lam -
    γ * (2 * (Y1 * (starRingEnd ℂ) Y0).re + mu * normSq Y0 + EY ^ 2 / mu + Fq)

/-- **First-order dominance.** If `X` is within `∑ τ EX` of its first-order expansion
`X0 + ∑ τ X1` and `Y` within `∑ τ EY` of `Y0 + ∑ τ Y1`, then for `0 ≤ τ ≤ 1`,
`|X|² - γ |Y|²` is at least `|X0|² - γ |Y0|² + ∑ τ i Cᵢ` with the coefficients `domCoeff`, the
square of the first-order part of `Y` being charged through the weights `β`. -/
theorem dominance (m : ℕ) {X X0 Y Y0 : ℂ} {X1 Y1 : ℕ → ℂ} {τ EX EY lam mu beta : ℕ → ℝ}
    {γ : ℝ} (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1) (hγ : 0 ≤ γ)
    (hX : ‖X - X0 - ∑ i ∈ Finset.range m, (τ i : ℂ) * X1 i‖ ≤
      ∑ i ∈ Finset.range m, τ i * EX i)
    (hY : ‖Y - Y0 - ∑ i ∈ Finset.range m, (τ i : ℂ) * Y1 i‖ ≤
      ∑ i ∈ Finset.range m, τ i * EY i)
    (hEY : ∀ i, 0 ≤ EY i) (hlam : ∀ i < m, 0 < lam i)
    (hmu : ∀ i < m, 0 < mu i) (hbeta : ∀ i < m, 0 < beta i) :
    normSq X0 - γ * normSq Y0 + ∑ i ∈ Finset.range m, τ i * domCoeff X0 Y0 (X1 i) (Y1 i)
      (EX i) (EY i) (lam i) (mu i)
      ((‖Y1 i‖ + EY i) ^ 2 * (∑ j ∈ Finset.range m, beta j) / beta i) γ ≤
      normSq X - γ * normSq Y := by
  set s := Finset.range m
  set LX := ∑ i ∈ s, (τ i : ℂ) * X1 i
  set LY := ∑ i ∈ s, (τ i : ℂ) * Y1 i
  set RX := X - X0 - LX
  set RY := Y - Y0 - LY
  have hτ0 : ∀ i, 0 ≤ τ i := fun i => (hτ i).1
  -- lower bound for |X|²
  have hXexp : normSq X =
      normSq X0 + normSq (LX + RX) + 2 * ((LX + RX) * (starRingEnd ℂ) X0).re := by
    have : X = X0 + (LX + RX) := by simp [RX]
    rw [this, normSq_add]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hReLX : ((LX) * (starRingEnd ℂ) X0).re = ∑ i ∈ s, τ i * (X1 i * (starRingEnd ℂ) X0).re := by
    simp only [LX, Finset.sum_mul, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [mul_assoc, Complex.re_ofReal_mul]
  have hReRX : -(‖X0‖ * ∑ i ∈ s, τ i * EX i) ≤ (RX * (starRingEnd ℂ) X0).re := by
    have h1 := Complex.abs_re_le_norm (RX * (starRingEnd ℂ) X0)
    have h2 : ‖RX * (starRingEnd ℂ) X0‖ ≤ ‖X0‖ * ∑ i ∈ s, τ i * EX i := by
      rw [norm_mul, Complex.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_left hX (norm_nonneg _)
    linarith [(abs_le.1 h1).1]
  have hamX : 2 * ‖X0‖ * ∑ i ∈ s, τ i * EX i ≤
      ∑ i ∈ s, τ i * (lam i * normSq X0 + EX i ^ 2 / lam i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i hi
    have := two_mul_le_amgm (x := ‖X0‖) (y := EX i) (hlam i (Finset.mem_range.1 hi))
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [hτ0 i]
  -- upper bound for |Y|²
  have hYexp : normSq Y =
      normSq Y0 + normSq (LY + RY) + 2 * ((LY + RY) * (starRingEnd ℂ) Y0).re := by
    have : Y = Y0 + (LY + RY) := by simp [RY]
    rw [this, normSq_add]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hReLY : ((LY) * (starRingEnd ℂ) Y0).re = ∑ i ∈ s, τ i * (Y1 i * (starRingEnd ℂ) Y0).re := by
    simp only [LY, Finset.sum_mul, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [mul_assoc, Complex.re_ofReal_mul]
  have hReRY : (RY * (starRingEnd ℂ) Y0).re ≤ ‖Y0‖ * ∑ i ∈ s, τ i * EY i := by
    have h1 := Complex.re_le_norm (RY * (starRingEnd ℂ) Y0)
    rw [norm_mul, Complex.norm_conj] at h1
    have h2 := mul_le_mul_of_nonneg_left hY (norm_nonneg Y0)
    have e : ‖RY‖ * ‖Y0‖ = ‖Y0‖ * ‖RY‖ := mul_comm _ _
    linarith
  have hamY : 2 * ‖Y0‖ * ∑ i ∈ s, τ i * EY i ≤
      ∑ i ∈ s, τ i * (mu i * normSq Y0 + EY i ^ 2 / mu i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i hi
    have := two_mul_le_amgm (x := ‖Y0‖) (y := EY i) (hmu i (Finset.mem_range.1 hi))
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [hτ0 i]
  have hnLY : ‖LY + RY‖ ≤ ∑ i ∈ s, τ i * (‖Y1 i‖ + EY i) := by
    calc ‖LY + RY‖ ≤ ‖LY‖ + ‖RY‖ := norm_add_le _ _
      _ ≤ ∑ i ∈ s, τ i * ‖Y1 i‖ + ∑ i ∈ s, τ i * EY i := by
          gcongr
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro i _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hτ0 i)]
      _ = _ := by rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  have hcs := sq_finset_sum_le_mul s (fun i => τ i) (fun i => beta i)
    (fun i => ‖Y1 i‖ + EY i) fun i hi =>
      ⟨hτ0 i, hbeta i (Finset.mem_range.1 hi), by have := hEY i; positivity⟩
  have hβ : ∑ i ∈ s, τ i * beta i ≤ ∑ j ∈ s, beta j :=
    Finset.sum_le_sum fun i hi => by nlinarith [hτ i, hbeta i (Finset.mem_range.1 hi)]
  have hq : normSq (LY + RY) ≤ ∑ i ∈ s, τ i *
      ((‖Y1 i‖ + EY i) ^ 2 * (∑ j ∈ s, beta j) / beta i) := by
    rw [Complex.normSq_eq_norm_sq]
    have h0 : 0 ≤ ∑ i ∈ s, τ i * (‖Y1 i‖ + EY i) := Finset.sum_nonneg fun i _ => by
      have := hEY i; have := hτ0 i; positivity
    have hB0 : 0 ≤ ∑ i ∈ s, τ i * (‖Y1 i‖ + EY i) ^ 2 / beta i := Finset.sum_nonneg fun i hi => by
      have := hEY i; have := hτ0 i; have := hbeta i (Finset.mem_range.1 hi); positivity
    calc ‖LY + RY‖ ^ 2 ≤ (∑ i ∈ s, τ i * (‖Y1 i‖ + EY i)) ^ 2 := by gcongr
      _ ≤ (∑ i ∈ s, τ i * beta i) * ∑ i ∈ s, τ i * (‖Y1 i‖ + EY i) ^ 2 / beta i := hcs
      _ ≤ (∑ j ∈ s, beta j) * ∑ i ∈ s, τ i * (‖Y1 i‖ + EY i) ^ 2 / beta i := by gcongr
      _ = _ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
          have := hbeta i (Finset.mem_range.1 hi)
          field_simp
  -- assemble
  have hsumC : ∑ i ∈ s, τ i * domCoeff X0 Y0 (X1 i) (Y1 i) (EX i) (EY i) (lam i) (mu i)
      ((‖Y1 i‖ + EY i) ^ 2 * (∑ j ∈ s, beta j) / beta i) γ =
      2 * ∑ i ∈ s, τ i * (X1 i * (starRingEnd ℂ) X0).re -
        ∑ i ∈ s, τ i * (lam i * normSq X0 + EX i ^ 2 / lam i) -
        γ * (2 * ∑ i ∈ s, τ i * (Y1 i * (starRingEnd ℂ) Y0).re +
          ∑ i ∈ s, τ i * (mu i * normSq Y0 + EY i ^ 2 / mu i) +
          ∑ i ∈ s, τ i * ((‖Y1 i‖ + EY i) ^ 2 * (∑ j ∈ s, beta j) / beta i)) := by
    simp only [domCoeff, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hsumC, hXexp, hYexp, add_mul, add_mul, Complex.add_re, Complex.add_re, hReLX, hReLY]
  have hnX : 0 ≤ normSq (LX + RX) := normSq_nonneg _
  nlinarith [hReRX, hReRY, hamX, hamY, hq, hγ, norm_nonneg X0, norm_nonneg Y0]

private theorem list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-! ### Positivity on a band from no root and a positive value -/

/-- Positivity of a rational polynomial on `[a, b]` or `[a, ∞)`: no root there and a positive
value at `a`. -/
@[expose] def posOnBand (cs : List ℚ) (a : ℚ) (hi : Option ℚ) : Bool :=
  RealRoot.rootFreeOn cs a hi && decide (0 < RealRoot.evalAt cs a)

/-- **Soundness of `posOnBand`.** The polynomial is positive on the band. -/
theorem eval_pos_of_posOnBand {cs : List ℚ} {a : ℚ} {hi : Option ℚ}
    (h : posOnBand cs a hi = true) {x : ℝ} (hx : x ∈ RealRoot.bandSet a hi) :
    0 < ((ofCoeffList cs).map (algebraMap ℚ ℝ)).eval x := by
  simp only [posOnBand, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hr, ha⟩ := h
  set f := (ofCoeffList cs).map (algebraMap ℚ ℝ)
  have hfa : 0 < f.eval (a : ℝ) := by
    rw [eval_map_algebraMap, RealRoot.aeval_ratCast]
    exact_mod_cast ha
  by_contra hneg
  push Not at hneg
  obtain ⟨hax, hxb⟩ := hx
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ Icc (a : ℝ) x, f.eval y = 0 :=
    intermediate_value_Icc' hax f.continuous.continuousOn ⟨hneg, hfa.le⟩
  exact RealRoot.eval_ne_zero_of_rootFreeOn hr ⟨hy.1, fun b hb => hy.2.trans (hxb b hb)⟩ hy0

/-! ### Modes of the coordinates -/

/-- **Combining the coordinates.** Each coordinate `i < m` has a mode: `0` (a lower bound
`Ch i ≥ -ε i C₀` is checked), `1` (`Ch i ≤ 0` is checked) or `2` (the a-priori bound
`C i ≥ -M i` is used). If the combination `T = (1 - ∑ ε) C₀ + ∑_{mode 1} Ch - ∑_{mode 2} M` is
positive and `∑ ε < 1`, then `C₀ + ∑ τ i C i > 0` for all `0 ≤ τ ≤ 1`. -/
theorem modes_pos (m : ℕ) {τ C Ch M eps : ℕ → ℝ} {mode : ℕ → ℕ} {C0 : ℝ}
    (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1) (hCh : ∀ i < m, Ch i ≤ C i) (hM : ∀ i < m, -M i ≤ C i)
    (hM0 : ∀ i < m, 0 ≤ M i) (heps : ∀ i < m, 0 ≤ eps i)
    (hP : ∀ i < m, mode i = 0 → 0 ≤ Ch i + eps i * C0)
    (hN : ∀ i < m, mode i = 1 → Ch i ≤ 0)
    (hE : ∑ i ∈ Finset.range m, (if mode i = 0 then eps i else 0) < 1)
    (hT : 0 < C0 + ∑ i ∈ Finset.range m,
      (if mode i = 0 then -(eps i * C0) else if mode i = 1 then Ch i else -M i)) :
    0 < C0 + ∑ i ∈ Finset.range m, τ i * C i := by
  set E := ∑ i ∈ Finset.range m, (if mode i = 0 then eps i else 0)
  have hC0 : 0 < C0 := by
    have hle : ∑ i ∈ Finset.range m,
        (if mode i = 0 then -(eps i * C0) else if mode i = 1 then Ch i else -M i) ≤ -(E * C0) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum; intro i hi
      have hi' := Finset.mem_range.1 hi
      by_cases h0 : mode i = 0
      · simp [h0]
      · by_cases h1 : mode i = 1
        · simp [h1, hN i hi' h1]
        · simp [h0, h1, hM0 i hi']
    nlinarith
  calc 0 < C0 + ∑ i ∈ Finset.range m,
        (if mode i = 0 then -(eps i * C0) else if mode i = 1 then Ch i else -M i) := hT
    _ ≤ C0 + ∑ i ∈ Finset.range m, τ i * C i := by
      gcongr with i hi
      have hi' := Finset.mem_range.1 hi
      obtain ⟨h0τ, h1τ⟩ := hτ i
      by_cases h0 : mode i = 0
      · simp only [h0, ite_true]
        have hP' := hP i hi' h0
        have a1 : τ i * Ch i ≤ τ i * C i := mul_le_mul_of_nonneg_left (hCh i hi') h0τ
        have a2 : 0 ≤ τ i * (Ch i + eps i * C0) := mul_nonneg h0τ hP'
        have a3 : 0 ≤ (1 - τ i) * (eps i * C0) :=
          mul_nonneg (by linarith) (mul_nonneg (heps i hi') hC0.le)
        nlinarith
      · simp only [h0, ite_false]
        by_cases h1 : mode i = 1
        · simp only [h1, ite_true]
          have hN' := hN i hi' h1
          have a1 : τ i * Ch i ≤ τ i * C i := mul_le_mul_of_nonneg_left (hCh i hi') h0τ
          have a2 : 0 ≤ (1 - τ i) * (-Ch i) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        · simp only [h1, ite_false]
          have a1 : τ i * (-M i) ≤ τ i * C i := mul_le_mul_of_nonneg_left (hM i hi') h0τ
          have a2 : 0 ≤ (1 - τ i) * M i := mul_nonneg (by linarith) (hM0 i hi')
          nlinarith

/-! ### Values of coefficient lists -/

/-- The real value at `x` of the polynomial with rational coefficient list `l`. -/
@[expose] noncomputable def ev (l : List ℚ) (x : ℝ) : ℝ := aeval x (ofCoeffList l)

/-- `ev` of a sum of coefficient lists. -/
@[simp] theorem ev_add (p q : List ℚ) (x : ℝ) : ev (CoeffList.add p q) x = ev p x + ev q x := by
  simp [ev, CoeffList.ofCoeffList_add]

/-- `ev` of a scaled coefficient list. -/
@[simp] theorem ev_smul (c : ℚ) (p : List ℚ) (x : ℝ) :
    ev (CoeffList.smul c p) x = c * ev p x := by
  simp [ev, CoeffList.ofCoeffList_smul]

/-- `ev` of the empty list. -/
@[simp] theorem ev_nil (x : ℝ) : ev [] x = 0 := by simp [ev]

/-- `ev` as the evaluation of the mapped real polynomial. -/
theorem ev_eq_eval_map (l : List ℚ) (x : ℝ) :
    ev l x = ((ofCoeffList l).map (algebraMap ℚ ℝ)).eval x := by
  rw [ev, eval_map_algebraMap]

/-- `|f (i ω)|²` is `ev (sqAbsImag f) (ω²)`. -/
theorem normSq_eq_ev (f : List ℚ) (ω : ℝ) :
    normSq (aeval ((ω : ℂ) * I) (ofCoeffList f)) = ev (sqAbsImag f) (ω ^ 2) :=
  normSq_aeval f ω

/-- `Re (f (i ω) conj (g (i ω)))` is `ev (mulConjParts f g).1 (ω²)`. -/
theorem re_mul_conj_eq_ev (f g : List ℚ) (ω : ℝ) :
    (aeval ((ω : ℂ) * I) (ofCoeffList f) *
      (starRingEnd ℂ) (aeval ((ω : ℂ) * I) (ofCoeffList g))).re =
      ev (mulConjParts f g).1 (ω ^ 2) := by
  rw [aeval_mul_conj]
  simp [ev]

/-- `ev` of `lsum`. -/
theorem ev_lsum (l : List (List ℚ)) (x : ℝ) : ev (lsum l) x = (l.map fun c => ev c x).sum := by
  simp only [ev, ofCoeffList_lsum, map_list_sum, List.map_map, Function.comp_def]

/-! ### Even and odd parts without shared recursion -/

/-- The even part `E` of `f (i ω) = E (ω²) + i ω O (ω²)`, by a two-step recursion that the kernel
evaluates in linear time. -/
@[expose] def evenPart : List ℚ → List ℚ
  | [] => []
  | [a] => CoeffList.sub [a] (CoeffList.shift 1 [])
  | a :: _ :: l => CoeffList.sub [a] (CoeffList.shift 1 (evenPart l))

/-- The odd part `O` of `f (i ω) = E (ω²) + i ω O (ω²)`. -/
@[expose] def oddPart : List ℚ → List ℚ
  | [] => []
  | [_] => []
  | _ :: b :: l => CoeffList.sub [b] (CoeffList.shift 1 (oddPart l))

/-- `evenPart` and `oddPart` are the two components of `evenOdd`. -/
theorem evenPart_oddPart : ∀ f : List ℚ, evenPart f = (evenOdd f).1 ∧ oddPart f = (evenOdd f).2
  | [] => by simp [evenPart, oddPart, evenOdd]
  | [a] => by simp [evenPart, oddPart, evenOdd]
  | a :: b :: l => by
    obtain ⟨h1, h2⟩ := evenPart_oddPart l
    simp [evenPart, oddPart, evenOdd, h1, h2]

/-- `Re (f (i ω) conj (g (i ω)))` as a polynomial in `ω²`, from `evenPart` and `oddPart`. -/
@[expose] def reConj (f g : List ℚ) : List ℚ :=
  CoeffList.add (CoeffList.mul (evenPart f) (evenPart g))
    (CoeffList.shift 1 (CoeffList.mul (oddPart f) (oddPart g)))

/-- `reConj` is the real part computed by `mulConjParts`. -/
theorem reConj_eq (f g : List ℚ) : reConj f g = (mulConjParts f g).1 := by
  simp [reConj, mulConjParts, (evenPart_oddPart f).1, (evenPart_oddPart f).2,
    (evenPart_oddPart g).1, (evenPart_oddPart g).2]

/-- `reConj f f` is `sqAbsImag f`. -/
theorem reConj_self (f : List ℚ) : reConj f f = sqAbsImag f := by
  rw [reConj_eq]; rfl

/-! ### Remainder weights, shared across the coordinates -/

/-- The remainder weights of a monomial for all coordinates `< m`, computing `remCoefs` once. -/
@[expose] def rhoRow (F : Frame) (t : List ℕ) (m : ℕ) : List ℚ :=
  let rc := remCoefs F.a (fun j => |F.w j|) t
  (List.range m).map fun i =>
    ((rc.filter fun x => F.nu x.1 == i).map fun x => |F.w x.1| * x.2).sum

/-- The entries of `rhoRow` are the weights `rho`. -/
theorem rhoRow_getD (F : Frame) (t : List ℕ) {m i : ℕ} (hi : i < m) :
    (rhoRow F t m).getD i 0 = rho F t i := by
  simp [rhoRow, rho, List.getD_eq_getElem?_getD, hi]

/-- The first-order coefficients of a monomial for all coordinates `< m`. -/
@[expose] def sigRow (F : Frame) (t : List ℕ) (m : ℕ) : List ℚ :=
  let fc := firstCoefs F.a t
  (List.range m).map fun i => ((fc.filter fun x => F.nu x.1 == i).map fun x => F.w x.1 * x.2).sum

/-- The entries of `sigRow` are the coefficients `sigma1`. -/
theorem sigRow_getD (F : Frame) (t : List ℕ) {m i : ℕ} (hi : i < m) :
    (sigRow F t m).getD i 0 = sigma1 F t i := by
  simp [sigRow, sigma1, List.getD_eq_getElem?_getD, hi]

/-- The per-term table of a cell: the coefficient list, its squared modulus on the imaginary axis
and the remainder weights. -/
@[expose] def termTable (F : Frame) (P : ParPoly) (m : ℕ) : List (List ℚ × List ℚ × List ℚ) :=
  P.map fun t => (t.2, reConj t.2 t.2, rhoRow F t.1 m)

/-- The first-order coefficient lists of all coordinates `< m`, sharing `firstCoefs`. -/
@[expose] def taylor1s (F : Frame) (P : ParPoly) (m : ℕ) : List (List ℚ) :=
  let S := P.map fun t => (sigRow F t.1 m, t.2)
  (List.range m).map fun i => lsum (S.map fun x => CoeffList.smul (x.1.getD i 0) x.2)

/-- The entries of `taylor1s` are the first-order coefficients `taylor1`. -/
theorem taylor1s_getD (F : Frame) (P : ParPoly) {m i : ℕ} (hi : i < m) :
    (taylor1s F P m).getD i [] = taylor1 F P i := by
  simp only [taylor1s, taylor1, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  change CoeffList.smul ((sigRow F t.1 m)[i]?.getD 0) t.2 = _
  rw [← List.getD_eq_getElem?_getD, sigRow_getD F t.1 hi]

/-- The Cauchy–Schwarz weight sum `∑ ρ w` of the coordinate `i`, for weights `w`. -/
@[expose] def abA (i : ℕ) : List (List ℚ × List ℚ × List ℚ) → List ℚ → ℚ
  | x :: l, wk :: ws => x.2.2.getD i 0 * wk + abA i l ws
  | _, _ => 0

/-- The Cauchy–Schwarz polynomial `∑ (ρ / w) |c|²` of the coordinate `i`, for weights `w`. -/
@[expose] def abB (i : ℕ) : List (List ℚ × List ℚ × List ℚ) → List ℚ → List ℚ
  | x :: l, wk :: ws =>
    CoeffList.add (CoeffList.smul (x.2.2.getD i 0 / wk) x.2.1) (abB i l ws)
  | _, _ => []

/-- The Cauchy–Schwarz pair `(∑ ρ w, ∑ (ρ / w) |c|²)` of the coordinate `i`, for weights `w`. -/
@[expose] def abSum (i : ℕ) (l : List (List ℚ × List ℚ × List ℚ)) (w : List ℚ) : ℚ × List ℚ :=
  (abA i l w, abB i l w)

/-- The remainder weights are nonnegative for nonnegative anchors. -/
theorem rho_nonneg (F : Frame) {t : List ℕ} (ha : ∀ j ∈ t, 0 ≤ F.a j) (i : ℕ) :
    0 ≤ rho F t i := by
  unfold rho
  apply List.sum_nonneg
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have hx' := (List.mem_filter.1 hx).1
  exact mul_nonneg (abs_nonneg _)
    (remCoefs_nonneg ha (fun j _ => abs_nonneg _) x hx')

/-- **The Cauchy–Schwarz bound on the remainder.** -/
private theorem sq_rem_le (F : Frame) (P : ParPoly) (m : ℕ) {i : ℕ} (hi : i < m) :
    ∀ (w : List ℚ), w.length = P.length → (∀ x ∈ w, 0 < x) →
      (∀ t ∈ P, ∀ j ∈ t.1, 0 ≤ F.a j) → ∀ ω : ℝ,
      0 ≤ (P.map fun t => (rho F t.1 i : ℝ) * ‖aeval ((ω : ℂ) * I) (ofCoeffList t.2)‖).sum ∧
      0 ≤ ((abSum i (termTable F P m) w).1 : ℝ) ∧
      0 ≤ ev (abSum i (termTable F P m) w).2 (ω ^ 2) ∧
      (P.map fun t => (rho F t.1 i : ℝ) * ‖aeval ((ω : ℂ) * I) (ofCoeffList t.2)‖).sum ^ 2 ≤
        (abSum i (termTable F P m) w).1 * ev (abSum i (termTable F P m) w).2 (ω ^ 2) := by
  induction P with
  | nil => intro w _ _ _ ω; cases w <;> simp [abSum, abA, abB, termTable]
  | cons t P ih =>
    intro w hw hpos ha ω
    cases w with
    | nil => simp at hw
    | cons wk ws =>
      simp only [List.length_cons, add_left_inj] at hw
      obtain ⟨hS, hA, hB, hle⟩ := ih ws hw (fun x hx => hpos x (by simp [hx]))
        (fun t' ht j hj => ha t' (by simp [ht]) j hj) ω
      have hwk : (0 : ℝ) < wk := by exact_mod_cast hpos wk (by simp)
      have hr : (0 : ℝ) ≤ rho F t.1 i := by
        exact_mod_cast rho_nonneg F (fun j hj => ha t (by simp) j hj) i
      have hrow : (rhoRow F t.1 m).getD i 0 = rho F t.1 i := rhoRow_getD F t.1 hi
      have hc := normSq_eq_ev t.2 ω
      rw [Complex.normSq_eq_norm_sq] at hc
      have eS : ((t :: P).map fun t => (rho F t.1 i : ℝ) *
          ‖aeval ((ω : ℂ) * I) (ofCoeffList t.2)‖).sum =
          (rho F t.1 i : ℝ) * ‖aeval ((ω : ℂ) * I) (ofCoeffList t.2)‖ +
          (P.map fun t => (rho F t.1 i : ℝ) * ‖aeval ((ω : ℂ) * I) (ofCoeffList t.2)‖).sum := by
        simp
      have eA : ((abSum i (termTable F (t :: P) m) (wk :: ws)).1 : ℝ) =
          (rho F t.1 i : ℝ) * wk + (abSum i (termTable F P m) ws).1 := by
        simp only [termTable, List.map_cons, abSum, abA, hrow]
        push_cast; ring
      have eB : ev (abSum i (termTable F (t :: P) m) (wk :: ws)).2 (ω ^ 2) =
          (rho F t.1 i : ℝ) * ‖aeval ((ω : ℂ) * I) (ofCoeffList t.2)‖ ^ 2 / wk +
          ev (abSum i (termTable F P m) ws).2 (ω ^ 2) := by
        simp only [termTable, List.map_cons, abSum, abB, hrow, ev_add, ev_smul, reConj_self]
        rw [← hc]
        push_cast; ring
      rw [eS, eA, eB]
      refine ⟨add_nonneg (mul_nonneg hr (norm_nonneg _)) hS, add_nonneg (mul_nonneg hr hwk.le) hA,
        add_nonneg (div_nonneg (mul_nonneg hr (sq_nonneg _)) hwk.le) hB, ?_⟩
      exact cs_step hr hwk (norm_nonneg _) hS hA hB hle

/-! ### The check on a cell and a band piece -/

/-- The certificate of a band piece `[lo, hi]` (or `[lo, ∞)`) of `u = ω²` on a cell: the index
of the Cauchy–Schwarz weights, the parameters `λ`, `μ`, `β`, `κ`, `κ'` of the bounds and the mode
and slack `ε` of each coordinate (`0`: lower bound checked, `1`: nonpositive, `2`: a-priori
bound). -/
structure PieceCert where
  /-- The lower end of the piece, in `u = ω²`. -/
  lo : ℚ
  /-- The upper end, or `none` for `∞`. -/
  hi : Option ℚ
  /-- The index of the weight lists. -/
  ref : ℕ
  /-- The AM–GM parameters of the remainder of `X`. -/
  lam : List ℚ
  /-- The AM–GM parameters of the remainder of `Y`. -/
  mu : List ℚ
  /-- The Cauchy–Schwarz weights of the square of the first-order part of `Y`. -/
  beta : List ℚ
  /-- The AM–GM parameters of the a-priori bound, for `X`. -/
  kap : List ℚ
  /-- The AM–GM parameters of the a-priori bound, for `Y`. -/
  kapY : List ℚ
  /-- The slack of each coordinate in mode `0`. -/
  eps : List ℚ
  /-- The mode of each coordinate. -/
  mode : List ℕ

/-- The data of a cell computed once for all its pieces. -/
structure CellTables where
  /-- The anchor value of `X`. -/
  x0 : List ℚ
  /-- The first-order coefficients of `X`, one per coordinate. -/
  x1 : List (List ℚ)
  /-- The term table of `X`. -/
  tx : List (List ℚ × List ℚ × List ℚ)
  /-- The anchor value of `Y`. -/
  y0 : List ℚ
  /-- The first-order coefficients of `Y`, one per coordinate. -/
  y1 : List (List ℚ)
  /-- The term table of `Y`. -/
  ty : List (List ℚ × List ℚ × List ℚ)

/-- The tables of `X` and `Y` on the cell with frame `F`. -/
@[expose] def cellTables (F : Frame) (X Y : ParPoly) (m : ℕ) : CellTables where
  x0 := taylor0 F X
  x1 := taylor1s F X m
  tx := termTable F X m
  y0 := taylor0 F Y
  y1 := taylor1s F Y m
  ty := termTable F Y m

/-- The polynomial bound `Ch i` (first component) and the a-priori bound `M i` (second component)
of the coordinate `i` on a piece. -/
@[expose] def coordPolys (T : CellTables) (γ : ℚ) (wX wY : List ℚ) (pc : PieceCert) (bs : ℚ)
    (i : ℕ) : List ℚ × List ℚ :=
  let nX := reConj T.x0 T.x0
  let nY := reConj T.y0 T.y0
  let x1 := T.x1.getD i []
  let y1 := T.y1.getD i []
  let lam := pc.lam.getD i 0
  let mu := pc.mu.getD i 0
  let ax := abSum i T.tx wX
  let ay := abSum i T.ty wY
  let G := CoeffList.add (CoeffList.smul 2 (reConj y1 y1)) (CoeffList.smul (2 * ay.1) ay.2)
  let ex := CoeffList.smul (ax.1 / lam) ax.2
  let ey := CoeffList.smul (ay.1 / mu) ay.2
  let fq := CoeffList.smul (bs / pc.beta.getD i 0) G
  let yb := lsum [CoeffList.smul 2 (reConj y1 T.y0), CoeffList.smul mu nY, ey, fq]
  let ch := lsum [CoeffList.smul 2 (reConj x1 T.x0), CoeffList.smul (-lam) nX,
    CoeffList.smul (-1) ex, CoeffList.smul (-γ) yb]
  let kap := pc.kap.getD i 0
  let kapY := pc.kapY.getD i 0
  let M := lsum [CoeffList.smul (kap + lam) nX, CoeffList.smul (1 / kap) (reConj x1 x1), ex,
    CoeffList.smul γ (lsum [CoeffList.smul (kapY + mu) nY, CoeffList.smul (1 / kapY) (reConj y1 y1),
      ey, fq])]
  (ch, M)

/-- **The check of a band piece on a cell.** -/
@[expose] def pieceOk (m : ℕ) (T : CellTables) (γ : ℚ) (W : List (List ℚ × List ℚ))
    (pc : PieceCert) : Bool :=
  let w := W.getD pc.ref ([], [])
  let bs := ((List.range m).map fun i => pc.beta.getD i 0).sum
  let c0 := CoeffList.add (reConj T.x0 T.x0) (CoeffList.smul (-γ) (reConj T.y0 T.y0))
  let rows := (List.range m).map (coordPolys T γ w.1 w.2 pc bs)
  let contrib := fun i =>
    let r := rows.getD i ([], [])
    if pc.mode.getD i 0 = 0 then CoeffList.smul (-(pc.eps.getD i 0)) c0
    else if pc.mode.getD i 0 = 1 then r.1 else CoeffList.smul (-1) r.2
  (List.range m).all (fun i => decide (0 < pc.lam.getD i 0) && decide (0 < pc.mu.getD i 0) &&
    decide (0 < pc.beta.getD i 0) && decide (0 < pc.kap.getD i 0) &&
    decide (0 < pc.kapY.getD i 0) && decide (0 ≤ pc.eps.getD i 0) &&
    (if pc.mode.getD i 0 = 0 then
      RealRoot.nonnegOn (CoeffList.add (rows.getD i ([], [])).1
        (CoeffList.smul (pc.eps.getD i 0) c0)) pc.lo pc.hi
    else if pc.mode.getD i 0 = 1 then
      RealRoot.nonnegOn (CoeffList.smul (-1) (rows.getD i ([], [])).1) pc.lo pc.hi
    else true)) &&
  decide (((List.range m).map fun i => if pc.mode.getD i 0 = 0 then pc.eps.getD i 0 else 0).sum
    < 1) &&
  posOnBand (lsum (c0 :: (List.range m).map contrib)) pc.lo pc.hi


/-- Soundness of `nonnegOn` through `ev`. -/
theorem ev_nonneg_of_nonnegOn {cs : List ℚ} {a : ℚ} {hi : Option ℚ}
    (h : RealRoot.nonnegOn cs a hi = true) {x : ℝ} (hx : x ∈ RealRoot.bandSet a hi) :
    0 ≤ ev cs x := by
  rw [ev_eq_eval_map]; exact RealRoot.eval_nonneg_of_nonnegOn h hx

/-- The anchor value `X0 (i ω)` of a `ParPoly` on a cell. -/
@[expose] noncomputable def v0 (F : Frame) (P : ParPoly) (ω : ℝ) : ℂ :=
  aeval ((ω : ℂ) * I) (ofCoeffList (taylor0 F P))

/-- The first-order coefficient `X1ᵢ (i ω)` of a `ParPoly` on a cell. -/
@[expose] noncomputable def v1 (F : Frame) (P : ParPoly) (i : ℕ) (ω : ℝ) : ℂ :=
  aeval ((ω : ℂ) * I) (ofCoeffList (taylor1 F P i))

/-- The remainder bound `Eᵢ (ω) = ∑ₖ ρₖᵢ |cₖ (i ω)|` of a `ParPoly` on a cell. -/
@[expose] noncomputable def vE (F : Frame) (P : ParPoly) (i : ℕ) (ω : ℝ) : ℝ :=
  (P.map fun t => (rho F t.1 i : ℝ) * ‖aeval ((ω : ℂ) * I) (ofCoeffList t.2)‖).sum

/-- The dominance coefficient of the coordinate `i` on a cell and piece. -/
@[expose] noncomputable def vC (F : Frame) (X Y : ParPoly) (γ : ℚ) (pc : PieceCert) (bs : ℚ)
    (i : ℕ) (ω : ℝ) : ℝ :=
  domCoeff (v0 F X ω) (v0 F Y ω) (v1 F X i ω) (v1 F Y i ω) (vE F X i ω) (vE F Y i ω)
    (pc.lam.getD i 0) (pc.mu.getD i 0)
    ((‖v1 F Y i ω‖ + vE F Y i ω) ^ 2 * bs / pc.beta.getD i 0) γ

set_option maxHeartbeats 1000000 in
-- The proof unfolds the nested coefficient-list definitions of `coordPolys`.
/-- The bounds of one coordinate: the polynomial `Ch i` is below the dominance coefficient, which
is above `-M i`, and `M i ≥ 0`. -/
private theorem coordPolys_bounds {F : Frame} {X Y : ParPoly} {m : ℕ} {γ : ℚ} (hγ : 0 ≤ γ)
    {wX wY : List ℚ} {pc : PieceCert} {bs : ℚ} (hbs : 0 ≤ bs) {i : ℕ} (hi : i < m)
    (hXa : ∀ t ∈ X, ∀ j ∈ t.1, 0 ≤ F.a j) (hYa : ∀ t ∈ Y, ∀ j ∈ t.1, 0 ≤ F.a j)
    (hwX : wX.length = X.length) (hwX' : ∀ x ∈ wX, 0 < x)
    (hwY : wY.length = Y.length) (hwY' : ∀ x ∈ wY, 0 < x)
    (hlam : 0 < pc.lam.getD i 0) (hmu : 0 < pc.mu.getD i 0) (hbeta : 0 < pc.beta.getD i 0)
    (hkap : 0 < pc.kap.getD i 0) (hkapY : 0 < pc.kapY.getD i 0) (ω : ℝ) :
    ev (coordPolys (cellTables F X Y m) γ wX wY pc bs i).1 (ω ^ 2) ≤ vC F X Y γ pc bs i ω ∧
      -ev (coordPolys (cellTables F X Y m) γ wX wY pc bs i).2 (ω ^ 2) ≤ vC F X Y γ pc bs i ω ∧
      0 ≤ ev (coordPolys (cellTables F X Y m) γ wX wY pc bs i).2 (ω ^ 2) := by
  obtain ⟨hS, hA, hB, hle⟩ := sq_rem_le F X m hi wX hwX hwX' hXa ω
  obtain ⟨hSy, hAy, hBy, hley⟩ := sq_rem_le F Y m hi wY hwY hwY' hYa ω
  have hx1 : (taylor1s F X m).getD i [] = taylor1 F X i := taylor1s_getD F X hi
  have hy1 : (taylor1s F Y m).getD i [] = taylor1 F Y i := taylor1s_getD F Y hi
  -- names for the real quantities
  obtain ⟨X0, hX0⟩ : ∃ v, v = v0 F X ω := ⟨_, rfl⟩
  obtain ⟨Y0, hY0⟩ : ∃ v, v = v0 F Y ω := ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ v, v = v1 F X i ω := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ v, v = v1 F Y i ω := ⟨_, rfl⟩
  obtain ⟨EX, hEX⟩ : ∃ v, v = vE F X i ω := ⟨_, rfl⟩
  obtain ⟨EY, hEY⟩ : ∃ v, v = vE F Y i ω := ⟨_, rfl⟩
  obtain ⟨Ax, hAx⟩ : ∃ v : ℝ, v = ((abSum i (termTable F X m) wX).1 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Bx, hBx⟩ : ∃ v, v = ev (abSum i (termTable F X m) wX).2 (ω ^ 2) := ⟨_, rfl⟩
  obtain ⟨Ay, hAy'⟩ : ∃ v : ℝ, v = ((abSum i (termTable F Y m) wY).1 : ℝ) := ⟨_, rfl⟩
  obtain ⟨By, hBy'⟩ : ∃ v, v = ev (abSum i (termTable F Y m) wY).2 (ω ^ 2) := ⟨_, rfl⟩
  have hle' : EX ^ 2 ≤ Ax * Bx := by rw [hEX, hAx, hBx]; exact hle
  have hley' : EY ^ 2 ≤ Ay * By := by rw [hEY, hAy', hBy']; exact hley
  have hAx0 : 0 ≤ Ax := hAx ▸ hA
  have hBx0 : 0 ≤ Bx := hBx ▸ hB
  have hAy0 : 0 ≤ Ay := hAy' ▸ hAy
  have hBy0 : 0 ≤ By := hBy' ▸ hBy
  have hEY0 : 0 ≤ EY := hEY ▸ hSy
  have hnX : ev (reConj (taylor0 F X) (taylor0 F X)) (ω ^ 2) = normSq X0 := by
    rw [reConj_self, hX0]; exact (normSq_eq_ev _ ω).symm
  have hnY : ev (reConj (taylor0 F Y) (taylor0 F Y)) (ω ^ 2) = normSq Y0 := by
    rw [reConj_self, hY0]; exact (normSq_eq_ev _ ω).symm
  have hsX : ev (reConj (taylor1 F X i) (taylor1 F X i)) (ω ^ 2) = normSq X1 := by
    rw [reConj_self, hX1]; exact (normSq_eq_ev _ ω).symm
  have hsY : ev (reConj (taylor1 F Y i) (taylor1 F Y i)) (ω ^ 2) = normSq Y1 := by
    rw [reConj_self, hY1]; exact (normSq_eq_ev _ ω).symm
  have hrX : ev (reConj (taylor1 F X i) (taylor0 F X)) (ω ^ 2) =
      (X1 * (starRingEnd ℂ) X0).re := by
    rw [reConj_eq, hX1, hX0]; exact (re_mul_conj_eq_ev _ _ ω).symm
  have hrY : ev (reConj (taylor1 F Y i) (taylor0 F Y)) (ω ^ 2) =
      (Y1 * (starRingEnd ℂ) Y0).re := by
    rw [reConj_eq, hY1, hY0]; exact (re_mul_conj_eq_ev _ _ ω).symm
  have hlR : (0 : ℝ) < pc.lam.getD i 0 := by exact_mod_cast hlam
  have hmR : (0 : ℝ) < pc.mu.getD i 0 := by exact_mod_cast hmu
  have hbR : (0 : ℝ) < pc.beta.getD i 0 := by exact_mod_cast hbeta
  have hkR : (0 : ℝ) < pc.kap.getD i 0 := by exact_mod_cast hkap
  have hkYR : (0 : ℝ) < pc.kapY.getD i 0 := by exact_mod_cast hkapY
  set lam : ℝ := (pc.lam.getD i 0 : ℝ)
  set mu : ℝ := (pc.mu.getD i 0 : ℝ)
  set be : ℝ := (pc.beta.getD i 0 : ℝ)
  set ka : ℝ := (pc.kap.getD i 0 : ℝ)
  set kaY : ℝ := (pc.kapY.getD i 0 : ℝ)
  have hγR : (0 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hbsR : (0 : ℝ) ≤ bs := by exact_mod_cast hbs
  -- the pieces of the bounds
  set exq : ℝ := Ax / lam * Bx
  set eyq : ℝ := Ay / mu * By
  set Q : ℝ := bs / be * (2 * normSq Y1 + 2 * Ay * By)
  set Yb : ℝ := 2 * (Y1 * (starRingEnd ℂ) Y0).re + mu * normSq Y0 + eyq + Q
  set YM : ℝ := kaY * normSq Y0 + mu * normSq Y0 + 1 / kaY * normSq Y1 + eyq + Q
  set Xm : ℝ := ka * normSq X0 + lam * normSq X0 + 1 / ka * normSq X1 + exq
  have e1 : ev (coordPolys (cellTables F X Y m) γ wX wY pc bs i).1 (ω ^ 2) =
      2 * (X1 * (starRingEnd ℂ) X0).re - lam * normSq X0 - exq - γ * Yb := by
    simp only [coordPolys, cellTables, hx1, hy1, lsum, List.foldr_cons, List.foldr_nil,
      ev_add, ev_smul, ev_nil, hnX, hnY, hsY, hrX, hrY]
    push_cast
    rw [← hAx, ← hBx, ← hAy', ← hBy']
    simp only [exq, eyq, Q, Yb, lam, mu, be]
    ring
  have e2 : ev (coordPolys (cellTables F X Y m) γ wX wY pc bs i).2 (ω ^ 2) = Xm + γ * YM := by
    simp only [coordPolys, cellTables, hx1, hy1, lsum, List.foldr_cons, List.foldr_nil,
      ev_add, ev_smul, ev_nil, hnX, hnY, hsX, hsY]
    push_cast
    rw [← hAx, ← hBx, ← hAy', ← hBy']
    simp only [exq, eyq, Q, YM, Xm, lam, mu, be, ka, kaY]
    ring
  have hC : vC F X Y γ pc bs i ω = 2 * (X1 * (starRingEnd ℂ) X0).re - lam * normSq X0 -
      EX ^ 2 / lam - γ * (2 * (Y1 * (starRingEnd ℂ) Y0).re + mu * normSq Y0 + EY ^ 2 / mu +
        (‖Y1‖ + EY) ^ 2 * bs / be) := by
    rw [vC, domCoeff, ← hX0, ← hY0, ← hX1, ← hY1, ← hEX, ← hEY]
  have hEX2 : EX ^ 2 / lam ≤ exq := by
    simp only [exq]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hle' hlR.le
  have hEY2 : EY ^ 2 / mu ≤ eyq := by
    simp only [eyq]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hley' hmR.le
  have hG : (‖Y1‖ + EY) ^ 2 ≤ 2 * normSq Y1 + 2 * Ay * By := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖Y1‖ - EY)]
  have hFq : (‖Y1‖ + EY) ^ 2 * bs / be ≤ Q := by
    simp only [Q]
    rw [div_mul_eq_mul_div, mul_comm (bs : ℝ) _]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG hbsR) hbR.le
  have hreX : -(ka * normSq X0 + 1 / ka * normSq X1) ≤ 2 * (X1 * (starRingEnd ℂ) X0).re := by
    have h1 := Complex.abs_re_le_norm (X1 * (starRingEnd ℂ) X0)
    have h2 := two_mul_le_amgm (x := ‖X0‖) (y := ‖X1‖) hkR
    rw [norm_mul, Complex.norm_conj] at h1
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, one_div_mul_eq_div]
    have h3 := abs_le.1 h1
    have e : ‖X1‖ * ‖X0‖ = ‖X0‖ * ‖X1‖ := mul_comm _ _
    linarith [h3.1, h3.2]
  have hreY : 2 * (Y1 * (starRingEnd ℂ) Y0).re ≤ kaY * normSq Y0 + 1 / kaY * normSq Y1 := by
    have h1 := Complex.abs_re_le_norm (Y1 * (starRingEnd ℂ) Y0)
    have h2 := two_mul_le_amgm (x := ‖Y0‖) (y := ‖Y1‖) hkYR
    rw [norm_mul, Complex.norm_conj] at h1
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, one_div_mul_eq_div]
    have h3 := abs_le.1 h1
    have e : ‖Y1‖ * ‖Y0‖ = ‖Y0‖ * ‖Y1‖ := mul_comm _ _
    linarith [h3.1, h3.2]
  have hexq : 0 ≤ exq := mul_nonneg (div_nonneg hAx0 hlR.le) hBx0
  have heyq : 0 ≤ eyq := mul_nonneg (div_nonneg hAy0 hmR.le) hBy0
  have hQ : 0 ≤ Q := mul_nonneg (div_nonneg hbsR hbR.le) (by
    have := normSq_nonneg Y1; have := mul_nonneg hAy0 hBy0; nlinarith)
  have hX0n := normSq_nonneg X0
  have hY0n := normSq_nonneg Y0
  have hX1n := normSq_nonneg X1
  have hY1n := normSq_nonneg Y1
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, hC]
    have hYb : 2 * (Y1 * (starRingEnd ℂ) Y0).re + mu * normSq Y0 + EY ^ 2 / mu +
        (‖Y1‖ + EY) ^ 2 * bs / be ≤ Yb := by simp only [Yb]; linarith
    have := mul_le_mul_of_nonneg_left hYb hγR
    linarith
  · rw [e2, hC]
    have hYb : 2 * (Y1 * (starRingEnd ℂ) Y0).re + mu * normSq Y0 + EY ^ 2 / mu +
        (‖Y1‖ + EY) ^ 2 * bs / be ≤ YM := by simp only [YM]; linarith
    have := mul_le_mul_of_nonneg_left hYb hγR
    have hXp : -Xm ≤ 2 * (X1 * (starRingEnd ℂ) X0).re - lam * normSq X0 - EX ^ 2 / lam := by
      simp only [Xm]; linarith
    linarith
  · rw [e2]
    have h1 : 0 ≤ Xm := by
      simp only [Xm]
      have := mul_nonneg hkR.le hX0n; have := mul_nonneg hlR.le hX0n
      have := mul_nonneg (one_div_nonneg.2 hkR.le) hX1n
      linarith
    have h2 : 0 ≤ YM := by
      simp only [YM]
      have := mul_nonneg hkYR.le hY0n; have := mul_nonneg hmR.le hY0n
      have := mul_nonneg (one_div_nonneg.2 hkYR.le) hY1n
      linarith
    have := mul_nonneg hγR h2
    linarith

/-- **Soundness of the piece check.** On an accepted piece of a cell with frame `F`, for all cell
coordinates `0 ≤ τ ≤ 1` and all `ω` with `ω²` in the piece, `γ |Y (i ω)|² < |X (i ω)|²`. -/
theorem pieceOk_sound {F : Frame} {X Y : ParPoly} {m : ℕ} {γ : ℚ}
    {W : List (List ℚ × List ℚ)} {pc : PieceCert} (hγ : 0 ≤ γ)
    (hX : ∀ t ∈ X, ∀ j ∈ t.1, 0 ≤ F.a j ∧ F.nu j < m)
    (hY : ∀ t ∈ Y, ∀ j ∈ t.1, 0 ≤ F.a j ∧ F.nu j < m)
    (hwX : (W.getD pc.ref ([], [])).1.length = X.length)
    (hwX' : ∀ x ∈ (W.getD pc.ref ([], [])).1, 0 < x)
    (hwY : (W.getD pc.ref ([], [])).2.length = Y.length)
    (hwY' : ∀ x ∈ (W.getD pc.ref ([], [])).2, 0 < x)
    (h : pieceOk m (cellTables F X Y m) γ W pc = true)
    {τ : ℕ → ℝ} (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1) {ω : ℝ}
    (hω : ω ^ 2 ∈ RealRoot.bandSet pc.lo pc.hi) :
    γ * normSq (Y.eval (F.val τ) ((ω : ℂ) * I)) < normSq (X.eval (F.val τ) ((ω : ℂ) * I)) := by
  simp only [pieceOk] at h
  set w := W.getD pc.ref ([], [])
  set bs : ℚ := ((List.range m).map fun i => pc.beta.getD i 0).sum
  set T := cellTables F X Y m
  set rows := (List.range m).map (coordPolys T γ w.1 w.2 pc bs)
  set c0 := CoeffList.add (reConj T.x0 T.x0) (CoeffList.smul (-γ) (reConj T.y0 T.y0))
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hall, hE⟩, hT⟩ := h
  have hXa : ∀ t ∈ X, ∀ j ∈ t.1, 0 ≤ F.a j := fun t ht j hj => (hX t ht j hj).1
  have hYa : ∀ t ∈ Y, ∀ j ∈ t.1, 0 ≤ F.a j := fun t ht j hj => (hY t ht j hj).1
  have hpar : ∀ i < m, 0 < pc.lam.getD i 0 ∧ 0 < pc.mu.getD i 0 ∧ 0 < pc.beta.getD i 0 ∧
      0 < pc.kap.getD i 0 ∧ 0 < pc.kapY.getD i 0 ∧ 0 ≤ pc.eps.getD i 0 := by
    intro i hi
    have := hall i (List.mem_range.2 hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1.1.1.1, this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2,
      this.1.2⟩
  have hbs : 0 ≤ bs := List.sum_nonneg fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact (hpar i (List.mem_range.1 hi)).2.2.1.le
  have hbsR : (∑ j ∈ Finset.range m, ((pc.beta.getD j 0 : ℚ) : ℝ)) = (bs : ℝ) := by
    simp only [bs]; rw [list_sum_range]; push_cast; rfl
  have eX := norm_eval_sub_le F X m (fun t ht j hj => (hX t ht j hj).2) hXa hτ ((ω : ℂ) * I)
  have eY := norm_eval_sub_le F Y m (fun t ht j hj => (hY t ht j hj).2) hYa hτ ((ω : ℂ) * I)
  have hdom := dominance m (X0 := v0 F X ω) (Y0 := v0 F Y ω) (X1 := fun i => v1 F X i ω)
    (Y1 := fun i => v1 F Y i ω) (EX := fun i => vE F X i ω) (EY := fun i => vE F Y i ω)
    (lam := fun i => (pc.lam.getD i 0 : ℝ)) (mu := fun i => (pc.mu.getD i 0 : ℝ))
    (beta := fun i => (pc.beta.getD i 0 : ℝ)) (γ := γ) hτ (by exact_mod_cast hγ) eX eY
    (fun i => List.sum_nonneg fun y hy => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
      have : (0 : ℝ) ≤ rho F t.1 i := by exact_mod_cast rho_nonneg F (hYa t ht) i
      positivity)
    (fun i hi => by exact_mod_cast (hpar i hi).1) (fun i hi => by exact_mod_cast (hpar i hi).2.1)
    (fun i hi => by exact_mod_cast (hpar i hi).2.2.1)
  rw [hbsR] at hdom
  have hb := fun i (hi : i < m) => coordPolys_bounds (F := F) (X := X) (Y := Y) hγ hbs hi hXa
    hYa hwX hwX' hwY hwY' (hpar i hi).1 (hpar i hi).2.1 (hpar i hi).2.2.1 (hpar i hi).2.2.2.1
    (hpar i hi).2.2.2.2.1 ω
  have hrow : ∀ i < m, rows.getD i ([], []) = coordPolys T γ w.1 w.2 pc bs i := fun i hi => by
    simp [rows, List.getD_eq_getElem?_getD, hi]
  have hc0 : ev c0 (ω ^ 2) = normSq (v0 F X ω) - γ * normSq (v0 F Y ω) := by
    simp only [c0, T, cellTables, ev_add, ev_smul, v0, reConj_self, ← normSq_eq_ev]
    push_cast; ring
  have hEr : ∑ i ∈ Finset.range m,
      (if pc.mode.getD i 0 = 0 then ((pc.eps.getD i 0 : ℚ) : ℝ) else 0) < 1 := by
    rw [list_sum_range] at hE
    have h2 : ((∑ i ∈ Finset.range m,
        (if pc.mode.getD i 0 = 0 then pc.eps.getD i 0 else 0) : ℚ) : ℝ) < 1 := by
      exact_mod_cast hE
    push_cast at h2
    convert h2 using 2 with i
    split_ifs <;> simp
  have hTr := eval_pos_of_posOnBand hT hω
  rw [← ev_eq_eval_map, ev_lsum, List.map_cons, List.sum_cons, List.map_map,
    list_sum_range] at hTr
  have hpos := modes_pos m (τ := τ) (C0 := ev c0 (ω ^ 2))
    (C := fun i => vC F X Y γ pc bs i ω)
    (Ch := fun i => ev (rows.getD i ([], [])).1 (ω ^ 2))
    (M := fun i => ev (rows.getD i ([], [])).2 (ω ^ 2))
    (eps := fun i => (pc.eps.getD i 0 : ℝ)) (mode := fun i => pc.mode.getD i 0) hτ
    (fun i hi => by rw [hrow i hi]; exact (hb i hi).1)
    (fun i hi => by rw [hrow i hi]; exact (hb i hi).2.1)
    (fun i hi => by rw [hrow i hi]; exact (hb i hi).2.2)
    (fun i hi => by exact_mod_cast (hpar i hi).2.2.2.2.2)
    (fun i hi hm => by
      have := hall i (List.mem_range.2 hi)
      simp only [Bool.and_eq_true, hm, ↓reduceIte] at this
      have h' := ev_nonneg_of_nonnegOn this.2 hω
      rw [ev_add, ev_smul] at h'
      exact h')
    (fun i hi hm => by
      have := hall i (List.mem_range.2 hi)
      simp only [Bool.and_eq_true, hm, ↓reduceIte, one_ne_zero] at this
      have h' := ev_nonneg_of_nonnegOn this.2 hω
      rw [ev_smul] at h'
      push_cast at h'
      linarith)
    hEr
    (by
      convert hTr using 2
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp]
      split_ifs <;> simp [ev_smul])
  rw [hc0] at hpos
  have : normSq (v0 F X ω) - γ * normSq (v0 F Y ω) +
      ∑ i ∈ Finset.range m, τ i * vC F X Y γ pc bs i ω ≤
      normSq (X.eval (F.val τ) ((ω : ℂ) * I)) - γ * normSq (Y.eval (F.val τ) ((ω : ℂ) * I)) :=
    hdom
  linarith

/-! ### Boxes and cells -/

/-- A subdivision of a box of coordinates: a leaf with its data, or a split of the coordinate `i`
at `c`. -/
inductive BoxTree (α : Type) where
  | leaf (d : α)
  | split (i : ℕ) (c : ℚ) (l r : BoxTree α)

/-- Whether every leaf of a tree on the box `[lo, hi]` passes the leaf check. -/
@[expose] def BoxTree.check {α : Type} (cell : α → (ℕ → ℚ) → (ℕ → ℚ) → Bool) :
    BoxTree α → (ℕ → ℚ) → (ℕ → ℚ) → Bool
  | .leaf d, lo, hi => cell d lo hi
  | .split i c l r, lo, hi =>
    l.check cell lo (fun k => if k = i then c else hi k) &&
      r.check cell (fun k => if k = i then c else lo k) hi

/-- **Every point of the box lies in an accepted leaf.** -/
theorem BoxTree.exists_leaf {α : Type} {cell : α → (ℕ → ℚ) → (ℕ → ℚ) → Bool} (t : BoxTree α)
    {lo hi : ℕ → ℚ} (h : t.check cell lo hi = true) {x : ℕ → ℝ}
    (hx : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) :
    ∃ d lo' hi', cell d lo' hi' = true ∧ ∀ i, (lo' i : ℝ) ≤ x i ∧ x i ≤ hi' i := by
  induction t generalizing lo hi with
  | leaf d => exact ⟨d, lo, hi, h, hx⟩
  | split i c l r ihl ihr =>
    simp only [BoxTree.check, Bool.and_eq_true] at h
    by_cases hc : x i ≤ c
    · refine ihl h.1 fun k => ⟨(hx k).1, ?_⟩
      by_cases hk : k = i
      · subst hk; simpa using hc
      · simp only [hk, ite_false]; exact (hx k).2
    · refine ihr h.2 fun k => ⟨?_, (hx k).2⟩
      by_cases hk : k = i
      · subst hk; simpa using (not_le.1 hc).le
      · simp only [hk, ite_false]; exact (hx k).1


/-! ### The whole box -/

/-- The value of a `ParPoly` depends only on the values of its variables. -/
theorem ParPoly.eval_congr {P : ParPoly} {p p' : ℕ → ℝ} (h : ∀ t ∈ P, ∀ j ∈ t.1, p j = p' j)
    (z : ℂ) : P.eval p z = P.eval p' z := by
  unfold ParPoly.eval
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [List.map_congr_left (h t ht)]

/-- A box of parameters: `m` coordinates, each between its value `fast` at `t = 0` and its value
`slow` at `t = 1`, and the variables, each a coordinate minus a shift. -/
structure BoxSpec where
  /-- The number of coordinates. -/
  m : ℕ
  /-- The value of each coordinate at `t = 0`. -/
  fast : List ℚ
  /-- The value of each coordinate at `t = 1`. -/
  slow : List ℚ
  /-- The coordinate and the shift of each variable. -/
  vars : List (ℕ × ℚ)

/-- The value of the variable `j` at the box coordinates `t`. -/
@[expose] noncomputable def BoxSpec.val (B : BoxSpec) (t : ℕ → ℝ) (j : ℕ) : ℝ :=
  let v := B.vars.getD j (0, 0)
  B.fast.getD v.1 0 + (B.slow.getD v.1 0 - B.fast.getD v.1 0) * t v.1 - v.2

/-- The frame of the cell `[lo, hi]` of the box. -/
@[expose] def BoxSpec.frame (B : BoxSpec) (lo hi : ℕ → ℚ) : Frame where
  a j := let v := B.vars.getD j (0, 0)
    B.fast.getD v.1 0 + (B.slow.getD v.1 0 - B.fast.getD v.1 0) * lo v.1 - v.2
  w j := let v := B.vars.getD j (0, 0)
    (B.slow.getD v.1 0 - B.fast.getD v.1 0) * (hi v.1 - lo v.1)
  nu j := (B.vars.getD j (0, 0)).1

/-- Whether the pieces cover `[u₀, ∞)`: the first starts at `u₀`, each next one starts where the
previous one ends, and the last one is unbounded. -/
@[expose] def coversFrom (u0 : ℚ) : List PieceCert → Bool
  | [] => false
  | p :: ps => decide (p.lo = u0) && match p.hi with
    | none => true
    | some b => decide (u0 < b) && coversFrom b ps

/-- A point of `[u₀, ∞)` lies in a piece of a covering list. -/
theorem exists_piece {u0 : ℚ} {ps : List PieceCert} (h : coversFrom u0 ps = true) {x : ℝ}
    (hx : (u0 : ℝ) ≤ x) : ∃ p ∈ ps, x ∈ RealRoot.bandSet p.lo p.hi := by
  induction ps generalizing u0 with
  | nil => simp [coversFrom] at h
  | cons p ps ih =>
    simp only [coversFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    cases hb : p.hi with
    | none => exact ⟨p, by simp, hx, by simp [hb]⟩
    | some b =>
      rw [hb] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hxb : x ≤ b
      · exact ⟨p, by simp, hx, by simp [hb, hxb]⟩
      · obtain ⟨q, hq, hqx⟩ := ih h.2 (not_le.1 hxb).le
        exact ⟨q, by simp [hq], hqx⟩

/-- The weights of the reference `r` fit `X` and `Y`: right lengths and positive. -/
@[expose] def weightsOk (W : List (List ℚ × List ℚ)) (r : ℕ) (X Y : ParPoly) : Bool :=
  let w := W.getD r ([], [])
  decide (w.1.length = X.length) && w.1.all (fun x => decide (0 < x)) &&
    decide (w.2.length = Y.length) && w.2.all (fun x => decide (0 < x))

/-- The check of a cell `[lo, hi]` with its pieces. -/
@[expose] def cellCheck (B : BoxSpec) (X Y : ParPoly) (γ u0 : ℚ) (W : List (List ℚ × List ℚ))
    (pcs : List PieceCert) (lo hi : ℕ → ℚ) : Bool :=
  let F := B.frame lo hi
  (List.range B.m).all (fun i => decide (lo i < hi i)) &&
  X.all (fun t => t.1.all fun j => decide (0 ≤ F.a j) && decide (F.nu j < B.m)) &&
  Y.all (fun t => t.1.all fun j => decide (0 ≤ F.a j) && decide (F.nu j < B.m)) &&
  coversFrom u0 pcs &&
  let T := cellTables F X Y B.m
  pcs.all fun pc => weightsOk W pc.ref X Y && pieceOk B.m T γ W pc

/-- **The check of a box.** Every leaf cell of the tree is accepted on `[u₀, ∞)` (in `u = ω²`). -/
@[expose] def boxCheck (B : BoxSpec) (X Y : ParPoly) (γ u0 : ℚ) (W : List (List ℚ × List ℚ))
    (tree : BoxTree (List PieceCert)) : Bool :=
  decide (0 ≤ γ) && tree.check (cellCheck B X Y γ u0 W) (fun _ => 0) (fun _ => 1)

/-- **Soundness of the box check.** For all box coordinates `0 ≤ t ≤ 1` and all real `ω` with
`ω² ≥ u₀`, `γ |Y (i ω)|² < |X (i ω)|²`. -/
theorem boxCheck_sound {B : BoxSpec} {X Y : ParPoly} {γ u0 : ℚ} {W : List (List ℚ × List ℚ)}
    {tree : BoxTree (List PieceCert)} (h : boxCheck B X Y γ u0 W tree = true) {t : ℕ → ℝ}
    (ht : ∀ i < B.m, 0 ≤ t i ∧ t i ≤ 1) {ω : ℝ} (hω : (u0 : ℝ) ≤ ω ^ 2) :
    γ * normSq (Y.eval (B.val t) ((ω : ℂ) * I)) < normSq (X.eval (B.val t) ((ω : ℂ) * I)) := by
  simp only [boxCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hγ, h⟩ := h
  set x : ℕ → ℝ := fun i => if i < B.m then t i else 0
  obtain ⟨pcs, lo, hi, hc, hx⟩ := tree.exists_leaf h (x := x) fun i => by
    by_cases hi : i < B.m
    · simp [x, hi, ht i hi]
    · simp [x, hi]
  simp only [cellCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hlh, hXc⟩, hYc⟩, hcov⟩, hpcs⟩ := hc
  set F := B.frame lo hi
  set τ : ℕ → ℝ := fun i => if i < B.m then (x i - lo i) / (hi i - lo i) else 0
  have hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ 1 := fun i => by
    by_cases hi' : i < B.m
    · have hl : (lo i : ℝ) < hi i := by exact_mod_cast hlh i (List.mem_range.2 hi')
      simp only [τ, hi', ite_true]
      constructor
      · exact div_nonneg (by linarith [(hx i).1]) (by linarith)
      · rw [div_le_one (by linarith)]; linarith [(hx i).2]
    · simp [τ, hi']
  have hval : ∀ P : ParPoly, (∀ s ∈ P, ∀ j ∈ s.1, F.nu j < B.m) →
      P.eval (F.val τ) ((ω : ℂ) * I) = P.eval (B.val t) ((ω : ℂ) * I) := by
    intro P hP
    apply ParPoly.eval_congr
    intro s hs j hj
    have hj' := hP s hs j hj
    simp only [F, BoxSpec.frame] at hj'
    have hl : (lo (B.vars.getD j (0, 0)).1 : ℝ) < hi (B.vars.getD j (0, 0)).1 := by
      exact_mod_cast hlh _ (List.mem_range.2 hj')
    simp only [Frame.val, F, BoxSpec.frame, BoxSpec.val, τ, x, hj', ite_true]
    push_cast
    field_simp
    ring
  have hXc' : ∀ s ∈ X, ∀ j ∈ s.1, 0 ≤ F.a j ∧ F.nu j < B.m := fun s hs j hj => by
    have := hXc s hs j hj; simpa [Bool.and_eq_true, decide_eq_true_eq] using this
  have hYc' : ∀ s ∈ Y, ∀ j ∈ s.1, 0 ≤ F.a j ∧ F.nu j < B.m := fun s hs j hj => by
    have := hYc s hs j hj; simpa [Bool.and_eq_true, decide_eq_true_eq] using this
  obtain ⟨pc, hpc, hu⟩ := exists_piece hcov hω
  have hp := hpcs pc hpc
  simp only [weightsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨hl1, hp1⟩, hl2⟩, hp2⟩, hok⟩ := hp
  have := pieceOk_sound (F := F) (X := X) (Y := Y) (m := B.m) (W := W) (pc := pc) hγ hXc' hYc'
    hl1 hp1 hl2 hp2 hok hτ hu
  rwa [hval X fun s hs j hj => (hXc' s hs j hj).2, hval Y fun s hs j hj => (hYc' s hs j hj).2]
    at this

/-- The value at `0` of a coefficient list is its head. -/
theorem aeval_zero_ofCoeffList {A : Type*} [CommRing A] [Algebra ℚ A] (l : List ℚ) :
    aeval (0 : A) (ofCoeffList l) = algebraMap ℚ A (l.headD 0) := by
  cases l with
  | nil => simp
  | cons a l => simp [ofCoeffList_cons]

/-- The value of a `ParPoly` at `s = 0`: only the constant coefficients count. -/
theorem ParPoly.eval_zero (P : ParPoly) (p : ℕ → ℝ) :
    P.eval p 0 = ((P.map fun t => ((t.2.headD 0 : ℚ) : ℂ) * (((t.1.map p).prod : ℝ) : ℂ)).sum) := by
  unfold ParPoly.eval
  congr 1
  apply List.map_congr_left
  intro t _
  rw [aeval_zero_ofCoeffList, eq_ratCast]

/-- The terms of a `ParPoly` with a nonzero constant coefficient, with that coefficient. -/
@[expose] def ParPoly.constTerms (P : ParPoly) : List (List ℕ × ℚ) :=
  (P.filter fun t => t.2.headD 0 != 0).map fun t => (t.1, t.2.headD 0)

/-- The value at `s = 0` through the constant terms. -/
theorem ParPoly.eval_zero' (P : ParPoly) (p : ℕ → ℝ) :
    P.eval p 0 = ((P.constTerms.map fun t => (((t.2 : ℝ) * (t.1.map p).prod : ℝ) : ℂ)).sum) := by
  rw [ParPoly.eval_zero]
  induction P with
  | nil => simp [ParPoly.constTerms]
  | cons t P ih =>
    obtain ⟨vs, cs⟩ := t
    cases cs with
    | nil =>
      simp only [List.map_cons, List.sum_cons, List.headD_nil, Rat.cast_zero, zero_mul, zero_add]
      rw [ih]
      simp [ParPoly.constTerms]
    | cons a cs =>
      simp only [List.map_cons, List.sum_cons, List.headD_cons]
      rw [ih]
      by_cases ha : a = 0
      · simp [ParPoly.constTerms, ha]
      · simp [ParPoly.constTerms, List.filter_cons, ha]

/-- A sum of positive coefficients times products of positive values is positive. -/
theorem sum_const_pos {l : List (List ℕ × ℚ)} {p : ℕ → ℝ} (hl : l ≠ [])
    (hc : ∀ t ∈ l, 0 < t.2) (hp : ∀ t ∈ l, ∀ j ∈ t.1, 0 < p j) :
    0 < (l.map fun t => (t.2 : ℝ) * (t.1.map p).prod).sum := by
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil l hl
  apply List.sum_pos
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    have h1 : (0 : ℝ) < s.2 := by exact_mod_cast hc s hs
    have h2 : 0 < (s.1.map p).prod := List.prod_pos fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      exact hp s hs j hj
    positivity
  · simpa using hl

/-- Casting a list sum to `ℂ`. -/
theorem ofReal_list_sum_map {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map fun t => ((f t : ℝ) : ℂ)).sum = (((l.map f).sum : ℝ) : ℂ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- With zero widths, a `ParPoly` is its anchor value `taylor0`. -/
theorem eval_eq_taylor0 (F : Frame) (P : ParPoly) (hw : ∀ j, F.w j = 0)
    (ha : ∀ t ∈ P, ∀ j ∈ t.1, 0 ≤ F.a j) (τ : ℕ → ℝ) (z : ℂ) :
    P.eval (F.val τ) z = aeval z (ofCoeffList (taylor0 F P)) := by
  set m := (P.flatMap fun t => t.1.map F.nu).foldr max 0 + 1
  have hnu : ∀ t ∈ P, ∀ j ∈ t.1, F.nu j < m := by
    intro t ht j hj
    have : F.nu j ∈ P.flatMap fun t => t.1.map F.nu :=
      List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨j, hj, rfl⟩⟩
    have hle : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.foldr max 0 := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_max_left _ _
        · exact (ih x hx).trans (le_max_right _ _)
    exact Nat.lt_succ_of_le (hle _ _ this)
  have h := norm_eval_sub_le F P m hnu ha (τ := fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) z
  have hv : F.val (fun _ => 0) = F.val τ := by funext j; simp [Frame.val, hw]
  rw [hv] at h
  simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, sub_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (le_trans h (by simp)))

end Cslib.LinearAlgebra.BoxGain
