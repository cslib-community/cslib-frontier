/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazParams
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Valid Subsets and Lagrange Interpolation (`d`-Wise Independence)

Defines column-injective ("valid") subsets `IsValid` of `Fin m × Fin q` and proves exact
`d`-wise independence of uniform degree-`< d_k` finite-field polynomial graphs `hrGraph k ℓ P`
via Lagrange interpolation over `GaloisField 2 (hrBits k ℓ)` (Harnik and Raz (2000)).

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.IsValid`: subset `T ⊆ Fin m × Fin q` with at most one entry
  per column.
* `Cslib.Circuits.Monotone.RealWPluck.hrQEquiv`: canonical bijection
  `Fin (hrQ k ℓ) ≃ GaloisField 2 (hrBits k ℓ)`.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.isValid_empty`,
  `Cslib.Circuits.Monotone.RealWPluck.isValid_singleton`,
  `Cslib.Circuits.Monotone.RealWPluck.isValid_subset`,
  `Cslib.Circuits.Monotone.RealWPluck.isValid_hrGraph`: closure properties of `IsValid`.
* `Cslib.Circuits.Monotone.RealWPluck.subset_hrGraph_iff`: pointwise characterization of
  `T ⊆ hrGraph k ℓ P`.
* `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_subset_hrGraph`: exact `d_k`-wise independence
  `Pr_P[T ⊆ Γ(P)] = q_k^{-|T|}` for valid `T` with `|T| ≤ d_k`.
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open scoped BigOperators

/-- A subset `T ⊆ Fin m × Fin q` is valid (column-functional) if distinct entries have distinct
first coordinates. -/
@[expose] def IsValid {m q : ℕ} (T : Finset (Fin m × Fin q)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a.fst = b.fst → a.snd = b.snd

/-- The empty set is valid. -/
theorem isValid_empty {m q : ℕ} : IsValid (∅ : Finset (Fin m × Fin q)) := fun a ha =>
  absurd ha (Finset.notMem_empty a)

/-- Every singleton set is valid. -/
theorem isValid_singleton {m q : ℕ} (e : Fin m × Fin q) :
    IsValid ({e} : Finset (Fin m × Fin q)) := by
  intro a ha b hb _
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]

/-- Validity is downward-closed under subset inclusion. -/
theorem isValid_subset {m q : ℕ} {T₁ T₂ : Finset (Fin m × Fin q)}
    (hsub : T₁ ⊆ T₂) (h₂ : IsValid T₂) : IsValid T₁ :=
  fun a ha b hb hfst => h₂ a (hsub ha) b (hsub hb) hfst

/-- Every polynomial graph `hrGraph k ℓ P` is valid. -/
theorem isValid_hrGraph (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)) :
    IsValid (hrGraph k ℓ P) := by
  intro a ha b hb hfst
  unfold hrGraph at ha hb
  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
  dsimp only at hfst ⊢
  rw [hfst]

/-- `T ⊆ hrGraph k ℓ P` iff `P` evaluates to `a.snd` on `hrColElem k ℓ a.fst` for all `a ∈ T`. -/
theorem subset_hrGraph_iff (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ))
    (T : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ))) :
    T ⊆ hrGraph k ℓ P ↔ ∀ a ∈ T, hrPolyEval k ℓ P (hrColElem k ℓ a.fst) = a.snd := by
  constructor
  · intro hsub a ha
    have hmem := hsub ha
    unfold hrGraph at hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    have h1 : i = a.fst := (Prod.mk.inj hi).left
    have h2 : hrPolyEval k ℓ P (hrColElem k ℓ i) = a.snd := (Prod.mk.inj hi).right
    rwa [← h1]
  · intro hall a ha
    unfold hrGraph
    exact Finset.mem_image.mpr ⟨a.fst, Finset.mem_univ _, Prod.ext rfl (hall a ha)⟩

/-- Defining identity `hrQ k ℓ = 2 ^ hrBits k ℓ`. -/
theorem hrQ_eq_pow (k ℓ : ℕ) : hrQ k ℓ = 2 ^ hrBits k ℓ := rfl

/-- Canonical bijection `Fin (hrQ k ℓ) ≃ GaloisField 2 (hrBits k ℓ)`. -/
@[expose] noncomputable def hrQEquiv (k ℓ : ℕ) : Fin (hrQ k ℓ) ≃ GaloisField 2 (hrBits k ℓ) :=
  (finCongr (hrQ_eq_pow k ℓ)).trans (gf2Equiv (hrBits k ℓ) (by unfold hrBits; omega))

private theorem hrQEquiv_eq_gf2 (k ℓ : ℕ) (a : Fin (hrQ k ℓ)) (hb : hrBits k ℓ ≠ 0) :
    hrQEquiv k ℓ a = gf2Equiv (hrBits k ℓ) hb a := by
  unfold hrQEquiv
  dsimp only [Equiv.trans_apply, finCongr_apply]
  congr 1

private theorem hrPolyEval_apply_equiv (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ))
    (x : Fin (hrQ k ℓ)) (hb : hrBits k ℓ ≠ 0) :
    gf2Equiv (hrBits k ℓ) hb (hrPolyEval k ℓ P x) =
      ∑ j : Fin (hrD k ℓ),
        gf2Equiv (hrBits k ℓ) hb (P j) * (gf2Equiv (hrBits k ℓ) hb x) ^ j.val := by
  unfold hrPolyEval; dsimp only; rw [Equiv.apply_symm_apply]

/-- `hrQEquiv` conjugates `hrPolyEval` to polynomial evaluation over
`GaloisField 2 (hrBits k ℓ)`. -/
theorem hrQEquiv_hrPolyEval (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)) (x : Fin (hrQ k ℓ)) :
    hrQEquiv k ℓ (hrPolyEval k ℓ P x) =
      ∑ j : Fin (hrD k ℓ), hrQEquiv k ℓ (P j) * (hrQEquiv k ℓ x) ^ j.val := by
  have hb : hrBits k ℓ ≠ 0 := by unfold hrBits; omega
  rw [hrQEquiv_eq_gf2 k ℓ _ hb, hrPolyEval_apply_equiv k ℓ P x hb]
  exact Finset.sum_congr rfl fun j _ => by
    rw [hrQEquiv_eq_gf2 k ℓ (P j) hb, hrQEquiv_eq_gf2 k ℓ x hb]

private theorem eval_fiber_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] (d : ℕ) (hcard : Fintype.card ι ≤ d)
    (x : ι → F) (hx_inj : Function.Injective x) (target : ι → F) :
    Fintype.card F ^ d =
      Fintype.card F ^ Fintype.card ι *
        (Finset.univ.filter (fun c : Fin d → F =>
          (fun p : ι => ∑ j : Fin d, c j * (x p) ^ j.val) = target)).card := by
  classical
  let ev : (Fin d → F) → (ι → F) := fun c p => ∑ j : Fin d, c j * (x p) ^ j.val
  have ev_add : ∀ c₁ c₂ : Fin d → F, ev (c₁ + c₂) = ev c₁ + ev c₂ := by
    intro c₁ c₂; ext p; dsimp only [ev, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => add_mul _ _ _
  have ev_sub : ∀ c₁ c₂ : Fin d → F, ev (c₁ - c₂) = ev c₁ - ev c₂ := by
    intro c₁ c₂; ext p; dsimp only [ev, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
  have ev_surj : Function.Surjective ev := by
    intro y
    by_cases hι : IsEmpty ι
    · exact ⟨fun _ => 0, funext fun p => (hι.false p).elim⟩
    · rw [not_isEmpty_iff] at hι
      have hdpos : 0 < d := lt_of_lt_of_le Fintype.card_pos hcard
      let L : ι → Polynomial F := fun p =>
        ∏ q ∈ Finset.univ.erase p,
          (Polynomial.C ((x p - x q)⁻¹) * (Polynomial.X - Polynomial.C (x q)))
      let poly : Polynomial F := ∑ p : ι, Polynomial.C (y p) * L p
      have hdegL : ∀ p : ι, (L p).degree ≤ ((Fintype.card ι - 1 : ℕ) : WithBot ℕ) := by
        intro p
        calc (L p).degree
            ≤ ∑ q ∈ Finset.univ.erase p,
                (Polynomial.C ((x p - x q)⁻¹) * (Polynomial.X - Polynomial.C (x q))).degree :=
              Polynomial.degree_prod_le _ _
          _ ≤ ∑ _q ∈ Finset.univ.erase p, (1 : WithBot ℕ) := by
              refine Finset.sum_le_sum fun q _ => ?_
              calc (Polynomial.C ((x p - x q)⁻¹) * (Polynomial.X - Polynomial.C (x q))).degree
                  ≤ (Polynomial.C ((x p - x q)⁻¹)).degree +
                      (Polynomial.X - Polynomial.C (x q)).degree := Polynomial.degree_mul_le _ _
                _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le
                    (le_trans (Polynomial.degree_sub_le _ _)
                      (max_le (le_of_eq Polynomial.degree_X)
                        (le_trans Polynomial.degree_C_le (by norm_num))))
                _ = 1 := zero_add 1
          _ = ((Finset.univ.erase p).card : WithBot ℕ) := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ((Fintype.card ι - 1 : ℕ) : WithBot ℕ) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
      have hdegPoly : poly.degree < (d : WithBot ℕ) :=
        calc poly.degree
            ≤ Finset.univ.sup (fun p : ι => (Polynomial.C (y p) * L p).degree) :=
              Polynomial.degree_sum_le _ _
          _ ≤ ((Fintype.card ι - 1 : ℕ) : WithBot ℕ) :=
              Finset.sup_le fun p _ =>
                calc (Polynomial.C (y p) * L p).degree
                    ≤ (Polynomial.C (y p)).degree + (L p).degree := Polynomial.degree_mul_le _ _
                  _ ≤ 0 + ((Fintype.card ι - 1 : ℕ) : WithBot ℕ) :=
                      add_le_add Polynomial.degree_C_le (hdegL p)
                  _ = ((Fintype.card ι - 1 : ℕ) : WithBot ℕ) := zero_add _
          _ < (d : WithBot ℕ) := by exact_mod_cast (by omega : Fintype.card ι - 1 < d)
      have hnatDeg : poly.natDegree < d := by
        by_cases h0 : poly = 0
        · rw [h0, Polynomial.natDegree_zero]; exact hdpos
        · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdegPoly
      refine ⟨fun j => poly.coeff j.val, funext fun p => ?_⟩
      change ∑ j : Fin d, poly.coeff j.val * (x p) ^ j.val = y p
      rw [Fin.sum_univ_eq_sum_range (fun i => poly.coeff i * (x p) ^ i) d,
        ← Polynomial.eval_eq_sum_range' hnatDeg (x p)]
      change (Polynomial.evalRingHom (x p)) (∑ p' : ι, Polynomial.C (y p') * L p') = y p
      rw [map_sum, Finset.sum_eq_single p]
      · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
        have hLp : (L p).eval (x p) = 1 := by
          change (∏ q ∈ Finset.univ.erase p,
            (Polynomial.C ((x p - x q)⁻¹) * (Polynomial.X - Polynomial.C (x q)))).eval (x p) = 1
          rw [Polynomial.eval_prod]
          refine Finset.prod_eq_one fun q hq => ?_
          have hsub_ne : x p - x q ≠ 0 :=
            sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hq).left (hx_inj h.symm))
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            inv_mul_cancel₀ hsub_ne]
        rw [hLp, mul_one]
      · intro p' _ hp'
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
        have hLp' : (L p').eval (x p) = 0 := by
          change (∏ q ∈ Finset.univ.erase p',
            (Polynomial.C ((x p' - x q)⁻¹) * (Polynomial.X - Polynomial.C (x q)))).eval (x p) = 0
          rw [Polynomial.eval_prod]
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hp', Finset.mem_univ p⟩) ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            sub_self, mul_zero]
        rw [hLp', mul_zero]
      · intro hp; exact absurd (Finset.mem_univ p) hp
  have hfiber_eq : ∀ y : ι → F,
      (Finset.univ.filter (fun c : Fin d → F => ev c = y)).card =
      (Finset.univ.filter (fun c : Fin d → F => ev c = target)).card := by
    intro y
    rcases ev_surj y with ⟨c_y, hcy⟩
    rcases ev_surj target with ⟨c_t, hct⟩
    have hshift : ∀ a b c : Fin d → F, ev c = ev a → ev (c + (b - a)) = ev b := by
      intro a b c hc
      rw [ev_add, ev_sub, hc]; ext p; simp only [Pi.add_apply, Pi.sub_apply]; ring
    refine Finset.card_nbij' (fun c => c + (c_t - c_y)) (fun c => c + (c_y - c_t)) ?_ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_coe, Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, hct ▸ hshift c_y c_t c (hcy.symm ▸ hc.right)⟩
    · intro c hc
      rw [Finset.mem_coe, Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, hcy ▸ hshift c_t c_y c (hct.symm ▸ hc.right)⟩
    · intro c _; ext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
    · intro c _; ext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := ev) (s := (Finset.univ : Finset (Fin d → F))) (t := (Finset.univ : Finset (ι → F)))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Finset.sum_congr rfl fun y _ => hfiber_eq y,
    Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ] at hpart
  exact hpart

private theorem poly_eval_subset_card
    {F : Type*} [Field F] {m Q D : ℕ} (e : Fin Q ≃ F)
    (ev_fn : (Fin D → Fin Q) → Fin Q → Fin Q)
    (hev : ∀ P x, e (ev_fn P x) = ∑ j : Fin D, e (P j) * (e x) ^ j.val)
    (colElem : Fin m → Fin Q) (hcol_inj : Function.Injective colElem)
    (T : Finset (Fin m × Fin Q)) (hT : IsValid T) (hcard : T.card ≤ D) :
    Q ^ D = Q ^ T.card *
      (Finset.univ.filter (fun P : Fin D → Fin Q =>
        ∀ a ∈ T, ev_fn P (colElem a.fst) = a.snd)).card := by
  classical
  let _ : Fintype F := Fintype.ofEquiv (Fin Q) e
  have hcardF : Fintype.card F = Q := by rw [Fintype.card_congr e.symm, Fintype.card_fin]
  let x : T → F := fun p => e (colElem p.val.fst)
  have hx_inj : Function.Injective x := fun p q hpq =>
    have hfst : p.val.fst = q.val.fst := hcol_inj (e.injective hpq)
    Subtype.ext (Prod.ext hfst (hT p.val p.property q.val q.property hfst))
  let target : T → F := fun p => e p.val.snd
  have htotal := eval_fiber_card (F := F) (ι := T) D (by rw [Fintype.card_coe]; exact hcard)
    x hx_inj target
  rw [hcardF, Fintype.card_coe] at htotal
  have hcard_match :
      (Finset.univ.filter (fun P : Fin D → Fin Q =>
        ∀ a ∈ T, ev_fn P (colElem a.fst) = a.snd)).card =
      (Finset.univ.filter (fun c : Fin D → F =>
        (fun p : T => ∑ j : Fin D, c j * (x p) ^ j.val) = target)).card := by
    refine Finset.card_nbij' (fun P j => e (P j)) (fun c j => e.symm (c j)) ?_ ?_ ?_ ?_
    · intro P hP
      rw [Finset.mem_coe, Finset.mem_filter] at hP ⊢
      exact ⟨Finset.mem_univ _, funext fun p => by
        have h1 := congrArg e (hP.right p.val p.property); rwa [hev] at h1⟩
    · intro c hc
      rw [Finset.mem_coe, Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, fun a ha => ?_⟩
      have hp := congrFun hc.right ⟨a, ha⟩
      apply e.injective
      rw [hev, Finset.sum_congr rfl fun j _ => by rw [e.apply_symm_apply]]
      exact hp
    · intro P _; ext j; exact congrArg Fin.val (e.symm_apply_apply (P j))
    · intro c _; ext j; exact e.apply_symm_apply (c j)
  rwa [hcard_match]

/-- Exact `d_k`-wise independence of polynomial graphs: for any valid `T` with `|T| ≤ hrD k ℓ`
and `hrCol k ℓ < hrQ k ℓ`, `hrPolyProb k ℓ (fun P => T ⊆ hrGraph k ℓ P) = (hrQ k ℓ ^ |T|)⁻¹`. -/
theorem hrPolyProb_subset_hrGraph {k ℓ : ℕ} (hmq : hrCol k ℓ < hrQ k ℓ)
    (T : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
    (hT : IsValid T) (hcard : T.card ≤ hrD k ℓ) :
    hrPolyProb k ℓ (fun P => T ⊆ hrGraph k ℓ P) = ((hrQ k ℓ : ℝ) ^ T.card)⁻¹ := by
  classical
  have hcol_inj : Function.Injective (hrColElem k ℓ) := by
    intro i j hij
    apply Fin.ext
    have hval := congrArg Fin.val hij
    unfold hrColElem at hval; dsimp only at hval
    rwa [Nat.mod_eq_of_lt (lt_trans i.isLt hmq), Nat.mod_eq_of_lt (lt_trans j.isLt hmq)] at hval
  have htotal := poly_eval_subset_card (hrQEquiv k ℓ) (hrPolyEval k ℓ)
    (hrQEquiv_hrPolyEval k ℓ) (hrColElem k ℓ) hcol_inj T hT hcard
  have hfilt_eq :
      (Finset.univ.filter (fun P : Fin (hrD k ℓ) → Fin (hrQ k ℓ) => T ⊆ hrGraph k ℓ P)) =
      (Finset.univ.filter (fun P : Fin (hrD k ℓ) → Fin (hrQ k ℓ) =>
        ∀ a ∈ T, hrPolyEval k ℓ P (hrColElem k ℓ a.fst) = a.snd)) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact subset_hrGraph_iff k ℓ P T
  rw [← hfilt_eq] at htotal
  unfold hrPolyProb
  trans (((Finset.univ.filter (fun P : Fin (hrD k ℓ) → Fin (hrQ k ℓ) =>
      T ⊆ hrGraph k ℓ P)).card : ℝ) / ((hrQ k ℓ : ℝ) ^ hrD k ℓ))
  · congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases h : T ⊆ hrGraph k ℓ P
    · simp only [h, ↓reduceIte, Nat.cast_one]
    · simp only [h, ↓reduceIte, Nat.cast_zero]
  have htotalR :
      ((hrQ k ℓ : ℝ) ^ hrD k ℓ) =
      ((hrQ k ℓ : ℝ) ^ T.card) *
        ((Finset.univ.filter (fun P : Fin (hrD k ℓ) → Fin (hrQ k ℓ) =>
          T ⊆ hrGraph k ℓ P)).card : ℝ) := by exact_mod_cast htotal
  have hq_pos : (0 : ℝ) < (hrQ k ℓ : ℝ) := Nat.cast_pos.mpr (hrQ_pos k ℓ)
  have hqd_ne : (hrQ k ℓ : ℝ) ^ hrD k ℓ ≠ 0 := by positivity
  have hqt_ne : (hrQ k ℓ : ℝ) ^ T.card ≠ 0 := by positivity
  rw [div_eq_iff hqd_ne, htotalR]
  field_simp [hqt_ne]

end Cslib.Circuits.Monotone.RealWPluck
