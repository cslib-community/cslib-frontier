/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.MutualProximity
public import CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.ListDecoding

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capacity-Regime Round-by-Round Soundness for Bundle-Preserving FRI, STIR, and WHIR

Unconditional algebraic pullback, out-of-domain unique list-collapse, multipoint quotient, degree
correction, and zero-overhead multi-constraint multilinear sumcheck theorems for capacity-regime
Folded Reed–Solomon IOPPs, building directly on
`CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.MutualProximity` and
`CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.ListDecoding`
[BenSassonBentovHoreshRiabzev2018], [BenSassonChiesaSpooner2016],
[BenSassonCarmonIshaiKoppartySaraf2020].

## Main definitions

* `Cslib.Code.Capacity.bundleLift`: `m`-ary polynomial lift
  `∑ c : Fin m, X ^ c.val * (v c).comp (X ^ m)`.
* `Cslib.Code.Capacity.friTreeWeight`: inductive fold-consistency weight `μ^{(r)}` along an
  `r`-round `m`-ary FRI transcript.
* `Cslib.Code.Capacity.mleEval`, `Cslib.Code.Capacity.mleEvalLinear`: multilinear extension
  evaluation functional on univariate polynomials `F[X]`.

## Main results

* `Cslib.Code.Capacity.bundleLift_mem_degreeLT`,
  `Cslib.Code.Capacity.bundleFRI_pullback_weightedAgree`, `Cslib.Code.Capacity.bundleFRI_rbr_step`:
  `m`-ary bundle-preserving FRI degree preservation, exact weight-averaging pullback, and zero-loss
  RBR soundness step.
* `Cslib.Code.Capacity.friTreeWeight_avg_eq_pass_fraction`,
  `Cslib.Code.Capacity.bundleFRI_query_soundness`,
  `Cslib.Code.Capacity.bundleFRI_zeroDrift_sum_lt`,
  `Cslib.Code.Capacity.bundleFRI_quasilinear_sum_lt`: exact query consistency-tree probability
  identity and telescoping zero-drift / quasilinear-drift commit RBR error sums.
* `Cslib.Code.Capacity.stir_ood_unique_collapse_bound`,
  `Cslib.Code.Capacity.stir_quotient_pullback`, `Cslib.Code.Capacity.stir_shift_query_bound`,
  `Cslib.Code.Capacity.stir_degree_correction_pullback`: full 4-stage STIR iteration soundness
  components (capacity list-size OOD collapse, multipoint quotient pullback, shift query bound, and
  degree-correction correlated-agreement pullback).
* `Cslib.Code.Capacity.mleEval_fold_decomp`, `Cslib.Code.Capacity.whir_constraint_badSet_card_le`,
  `Cslib.Code.Capacity.whir_constrained_sumcheck_rbr_step`: WHIR exact multilinear fold
  decomposition and `p`-independent (`|B_con| ≤ |Lfin|`) multi-constraint sumcheck RBR lifting.

## References

* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev,
  *Fast Reed–Solomon Interactive Oracle Proofs of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [E. Ben-Sasson, A. Chiesa, N. Spooner,
  *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
-/

@[expose] public section

namespace Cslib.Code.Capacity

open scoped BigOperators
open Polynomial Finset Cslib.Code Cslib.Code.FoldedRSProximityGaps

/-! ### Section 1: Bundle-Preserving `m`-ary FRI Pullback, RBR Step, and Telescoping Sums -/

section BundleFRI

variable {F : Type*} [Field F]

/-- `m`-ary polynomial lift `v ↦ ∑ c : Fin m, X ^ c * (v c)(X ^ m)`. -/
noncomputable def bundleLift (m : ℕ) (v : Fin m → F[X]) : F[X] :=
  ∑ c : Fin m, X ^ c.val * (v c).comp (X ^ m)

/-- Evaluation of `bundleLift m v` at `x` with `x ^ m = y`. -/
theorem bundleLift_eval {m : ℕ} (v : Fin m → F[X]) {x y : F} (hxy : x ^ m = y) :
    (bundleLift m v).eval x = ∑ c : Fin m, x ^ c.val * (v c).eval y := by
  unfold bundleLift
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_comp, hxy]

/-- `bundleLift m` maps tuples in `(degreeLT F k₁)^m` into `degreeLT F (m * k₁)`. -/
theorem bundleLift_mem_degreeLT {m k₁ : ℕ} (v : Fin m → F[X])
    (hv : ∀ c : Fin m, v c ∈ Polynomial.degreeLT F k₁) :
    bundleLift m v ∈ Polynomial.degreeLT F (m * k₁) := by
  refine Submodule.sum_mem _ fun c _ => Polynomial.mem_degreeLT.2 ?_
  by_cases h0 : v c = 0
  · rw [h0, Polynomial.zero_comp, mul_zero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · have hvc_lt : (v c).natDegree < k₁ :=
      (Polynomial.natDegree_lt_iff_degree_lt h0).2 (Polynomial.mem_degreeLT.1 (hv c))
    have hcomp : ((v c).comp (X ^ m)).natDegree ≤ (v c).natDegree * m := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    have hmul : (X ^ c.val * (v c).comp (X ^ m)).natDegree ≤
        c.val + ((v c).comp (X ^ m)).natDegree := by
      simpa only [Polynomial.natDegree_X_pow] using
        Polynomial.natDegree_mul_le (p := X ^ c.val) (q := (v c).comp (X ^ m))
    have h2 : (v c).natDegree * m + m ≤ m * k₁ := by
      rw [mul_comm m k₁]
      simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right m hvc_lt
    have h3 : c.val < m := c.isLt
    have hlt : (X ^ c.val * (v c).comp (X ^ m)).natDegree < m * k₁ := by omega
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 hlt)

/-- **Exact Weight-Averaging Pullback Identity:**
for arity `m = p + 1`, if `f_c` is the local `m`-ary bundle decomposition of oracle `g` along an
injective sibling map `sib : P₁.D × Fin (p + 1) → P₀.D` with `(γ₀^j * sib u c)^(p+1) = γ₁^j * u`,
then any tuple `v` lifts to `bundleLift (p + 1) v` whose `μ₀`-weight of agreement with `g` is at
least `(p + 1)` times the averaged `μ₁`-weight of `corrAgreeSet P₁ f_c v`. -/
theorem bundleFRI_pullback_weightedAgree [DecidableEq F] {p : ℕ}
    (P₀ P₁ : FRSParams F) (hs : P₀.s = P₁.s)
    (sib : P₁.D → Fin (p + 1) → P₀.D)
    (hsib_inj : Function.Injective (fun q : P₁.D × Fin (p + 1) => sib q.1 q.2))
    (hsib_pow : ∀ (u : P₁.D) (c : Fin (p + 1)) (j : Fin P₁.s),
      (P₀.γ ^ j.val * (sib u c : F)) ^ (p + 1) = P₁.γ ^ j.val * (u : F))
    (g : P₀.D → Fin P₀.s → F) (f_c : Fin (p + 1) → P₁.D → Fin P₁.s → F)
    (hdecomp : ∀ (u : P₁.D) (c : Fin (p + 1)) (j : Fin P₁.s),
      g (sib u c) (j.cast hs.symm) =
        ∑ c' : Fin (p + 1), (P₀.γ ^ j.val * (sib u c : F)) ^ c'.val * f_c c' u j)
    (μ₀ : P₀.D → ℝ) (hμ₀ : ∀ α, 0 ≤ μ₀ α)
    (v : Fin (p + 1) → F[X]) :
    let μ₁ : P₁.D → ℝ := fun u => (∑ c : Fin (p + 1), μ₀ (sib u c)) / ((p + 1 : ℕ) : ℝ)
    ((p + 1 : ℕ) : ℝ) * ∑ u ∈ corrAgreeSet P₁ f_c v, μ₁ u ≤
      ∑ α ∈ frsAgreeSet P₀ g (bundleLift (p + 1) v), μ₀ α := by
  intro μ₁
  have hm_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero p)
  let img : Finset P₀.D := (corrAgreeSet P₁ f_c v ×ˢ (univ : Finset (Fin (p + 1)))).image
    fun q => sib q.1 q.2
  have himg_sub : img ⊆ frsAgreeSet P₀ g (bundleLift (p + 1) v) := by
    intro α hα
    obtain ⟨⟨u, c⟩, huc, rfl⟩ := mem_image.1 hα
    have hu : u ∈ corrAgreeSet P₁ f_c v := (mem_product.1 huc).1
    refine mem_filter.2 ⟨mem_univ _, funext fun j₀ => ?_⟩
    let j₁ : Fin P₁.s := j₀.cast hs
    have hcast : j₁.cast hs.symm = j₀ := by ext; rfl
    have hpow := hsib_pow u c j₁
    have hdec := hdecomp u c j₁
    rw [hcast] at hdec
    dsimp only
    rw [frsEval, show j₀.val = j₁.val from rfl, bundleLift_eval v hpow, hdec]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have hagree := congrFun ((mem_filter.1 hu).2 c') j₁
    simp only [frsEval] at hagree
    rw [hagree]
  have himg_sum : ∑ α ∈ img, μ₀ α =
      ∑ u ∈ corrAgreeSet P₁ f_c v, ∑ c : Fin (p + 1), μ₀ (sib u c) := by
    rw [Finset.sum_image (fun q₁ _ q₂ _ h => hsib_inj h), Finset.sum_product]
  have hmul : ((p + 1 : ℕ) : ℝ) * ∑ u ∈ corrAgreeSet P₁ f_c v, μ₁ u =
      ∑ u ∈ corrAgreeSet P₁ f_c v, ∑ c : Fin (p + 1), μ₀ (sib u c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by
      dsimp only [μ₁]; exact mul_div_cancel₀ _ hm_ne
  rw [hmul, ← himg_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun α _ _ => hμ₀ α

/-- **Zero-Loss Bundle-Preserving FRI RBR Soundness Step:**
whenever `State_i = 0` (`∀ V ∈ degreeLT F ((p + 1) * P₁.k), ∑_{Agree} μ₀ < (p + 1) * τ`) and `z`
lies in the mutual-bijection good set for `(P₁, Φ, f_c, Lfin)` at `t = ⌈τ⌉`, no degree-`< P₁.k`
polynomial `w` achieves weighted agreement `≥ τ` with the folded word
`evalWordFamily P₁ Φ f_c z`. -/
theorem bundleFRI_rbr_step [DecidableEq F] {ℓ p Δ t : ℕ}
    (P₀ P₁ : FRSParams F) (hs : P₀.s = P₁.s)
    (Φ : PolyFamily F ℓ p Δ)
    (sib : P₁.D → Fin (p + 1) → P₀.D)
    (hsib_inj : Function.Injective (fun q : P₁.D × Fin (p + 1) => sib q.1 q.2))
    (hsib_pow : ∀ (u : P₁.D) (c : Fin (p + 1)) (j : Fin P₁.s),
      (P₀.γ ^ j.val * (sib u c : F)) ^ (p + 1) = P₁.γ ^ j.val * (u : F))
    (g : P₀.D → Fin P₀.s → F) (f_c : Fin (p + 1) → P₁.D → Fin P₁.s → F)
    (hdecomp : ∀ (u : P₁.D) (c : Fin (p + 1)) (j : Fin P₁.s),
      g (sib u c) (j.cast hs.symm) =
        ∑ c' : Fin (p + 1), (P₀.γ ^ j.val * (sib u c : F)) ^ c'.val * f_c c' u j)
    (μ₀ : P₀.D → ℝ) (hμ₀_nn : ∀ α, 0 ≤ μ₀ α) (hμ₀_le : ∀ α, μ₀ α ≤ 1)
    {τ : ℝ} (hτ : Nat.ceil τ = t)
    (hstate0 : ∀ V ∈ Polynomial.degreeLT F ((p + 1) * P₁.k),
      ∑ α ∈ frsAgreeSet P₀ g V, μ₀ α < ((p + 1 : ℕ) : ℝ) * τ)
    (z : Fin ℓ → F) (Lfin : Finset (Fin (p + 1) → F[X]))
    (hLdeg : ∀ v ∈ Lfin, ∀ b, v b ∈ Polynomial.degreeLT F P₁.k)
    (hbij : Set.BijOn (fun v => evalPolyTuple Φ v z) (Lfin : Set _)
      (frsList P₁ (evalWordFamily P₁ Φ f_c z) t))
    (hagr : ∀ v ∈ Lfin,
      frsAgreeSet P₁ (evalWordFamily P₁ Φ f_c z) (evalPolyTuple Φ v z) = corrAgreeSet P₁ f_c v) :
    let μ₁ : P₁.D → ℝ := fun u => (∑ c : Fin (p + 1), μ₀ (sib u c)) / ((p + 1 : ℕ) : ℝ)
    ∀ w ∈ Polynomial.degreeLT F P₁.k,
      frsWeightedAgr P₁ μ₁ (evalWordFamily P₁ Φ f_c z) w < τ := by
  intro μ₁ w hw
  by_contra hnot
  push Not at hnot
  have hm_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos p)
  have hμ₁_le : ∀ u : P₁.D, μ₁ u ≤ 1 := fun u => by
    rw [div_le_one hm_pos]
    calc ∑ c : Fin (p + 1), μ₀ (sib u c)
        ≤ ∑ _c : Fin (p + 1), (1 : ℝ) := Finset.sum_le_sum fun _ _ => hμ₀_le _
      _ = ((p + 1 : ℕ) : ℝ) := by simp
  obtain ⟨v, ⟨hvL, _, hv_agr⟩, _⟩ :=
    frs_adaptive_zero_loss_weighted_mca P₁ Φ f_c z Lfin hbij hagr μ₁ hμ₁_le hτ w hw hnot
  have hpull := bundleFRI_pullback_weightedAgree P₀ P₁ hs sib hsib_inj hsib_pow g f_c hdecomp
    μ₀ hμ₀_nn v
  have hVdeg : bundleLift (p + 1) v ∈ Polynomial.degreeLT F ((p + 1) * P₁.k) :=
    bundleLift_mem_degreeLT v (hLdeg v hvL)
  have hlt := hstate0 (bundleLift (p + 1) v) hVdeg
  nlinarith

/-- Inductive fold-consistency weight `μ^{(r)}` on a regular `m`-ary folding tree of depth `r`
with output domain size `K`, where `pass i` checks consistency at coarseness `m ^ i * K`. -/
noncomputable def friTreeWeight (m : ℕ) :
    ∀ (r K : ℕ), (∀ i : Fin r, Fin (m ^ i.val * K) → Bool) → Fin K → ℝ
  | 0, _, _, _ => 1
  | r + 1, K, pass, u =>
    if pass ⟨0, Nat.succ_pos r⟩ (u.cast (by simp)) then
      (∑ c : Fin m, friTreeWeight m r (m * K)
        (fun i x => pass i.succ (x.cast (by rw [Fin.val_succ, pow_succ, mul_assoc])))
        ⟨u.val + c.val * K, by
          have hu := u.isLt; have hc := c.isLt
          have h1 : c.val * K + K ≤ m * K := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right K hc
          omega⟩) / (m : ℝ)
    else 0

/-- Helper: `u + c * K < m * K` for `u < K` and `c < m`. -/
private theorem add_mul_lt_mul {u c K m : ℕ} (hu : u < K) (hc : c < m) : u + c * K < m * K := by
  have h1 : c * K + K ≤ m * K := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right K hc
  omega

/-- Helper: splitting a sum over `Fin (m * K)` into remainder `u : Fin K` and quotient `c : Fin m`.
-/
private theorem sum_fin_mul_split {m K : ℕ} (f : Fin (m * K) → ℝ) :
    ∑ x : Fin (m * K), f x =
      ∑ u : Fin K, ∑ c : Fin m, f ⟨u.val + c.val * K, add_mul_lt_mul u.isLt c.isLt⟩ := by
  let e : Fin K × Fin m ≃ Fin (m * K) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * K, add_mul_lt_mul p.1.isLt p.2.isLt⟩
      invFun := fun x =>
        have hK : 0 < K := Nat.pos_of_ne_zero fun h => by
          subst h; rw [mul_zero] at x; exact Fin.elim0 x
        (⟨x.val % K, Nat.mod_lt x.val hK⟩,
          ⟨x.val / K, Nat.div_lt_of_lt_mul (mul_comm m K ▸ x.isLt)⟩)
      left_inv := fun ⟨u, c⟩ => by
        have hK : 0 < K := Nat.zero_lt_of_lt u.isLt
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
        · dsimp only; rw [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt u.isLt, zero_add]
      right_inv := fun x => Fin.ext (Nat.mod_add_div' x.val K) }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl), Fintype.sum_prod_type]
  rfl

/-- Helper: pointwise conditional-probability identity
`m ^ r * friTreeWeight m r K pass u = #{q < m^r | all checks pass on u + q * K}`. -/
private theorem friTreeWeight_eq_leaf_count (m : ℕ) (hm : 1 ≤ m) :
    ∀ (r K : ℕ) (pass : ∀ i : Fin r, Fin (m ^ i.val * K) → Bool) (u : Fin K),
      (m : ℝ) ^ r * friTreeWeight m r K pass u =
        ∑ q : Fin (m ^ r),
          if ∀ i : Fin r,
            pass i ⟨(u.val + q.val * K) % (m ^ i.val * K),
              Nat.mod_lt _ (Nat.mul_pos (pow_pos hm _) (Nat.zero_lt_of_lt u.isLt))⟩ = true
          then (1 : ℝ) else 0 := by
  intro r; induction r with
  | zero =>
    intro K pass u
    have hsum : (∑ _q : Fin (m ^ 0), (1 : ℝ)) = 1 := by
      rw [Finset.sum_const, card_univ, Fintype.card_fin, pow_zero, one_smul]
    simpa only [friTreeWeight, pow_zero, mul_one, IsEmpty.forall_iff, ite_true] using hsum.symm
  | succ r ih =>
    intro K pass u
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hK_pos : 0 < K := Nat.zero_lt_of_lt u.isLt
    simp only [friTreeWeight]
    by_cases htop : pass ⟨0, Nat.succ_pos r⟩ (u.cast (by simp)) = true
    · rw [ite_eq_left htop, pow_succ, mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hm_ne,
        Finset.mul_sum]
      let pass' : ∀ i : Fin r, Fin (m ^ i.val * (m * K)) → Bool :=
        fun i x => pass i.succ (x.cast (by rw [Fin.val_succ, pow_succ, mul_assoc]))
      have hih : ∀ c : Fin m, (m : ℝ) ^ r * friTreeWeight m r (m * K) pass'
          ⟨u.val + c.val * K, add_mul_lt_mul u.isLt c.isLt⟩ =
          ∑ q' : Fin (m ^ r),
            if ∀ i : Fin r,
              pass' i ⟨(u.val + c.val * K + q'.val * (m * K)) % (m ^ i.val * (m * K)),
                Nat.mod_lt _ (Nat.mul_pos (pow_pos hm _) (Nat.mul_pos hm hK_pos))⟩ = true
            then (1 : ℝ) else 0 := fun c => ih (m * K) pass' _
      rw [Finset.sum_congr rfl fun c _ => hih c]
      let g : Fin (m ^ (r + 1)) → ℝ := fun q =>
        if ∀ i : Fin (r + 1),
          pass i ⟨(u.val + q.val * K) % (m ^ i.val * K),
            Nat.mod_lt _ (Nat.mul_pos (pow_pos hm _) hK_pos)⟩ = true then 1 else 0
      have hsplit : ∑ q : Fin (m ^ (r + 1)), g q =
          ∑ q : Fin (m ^ r * m), g (q.cast (pow_succ m r).symm) := by
        let e : Fin (m ^ r * m) ≃ Fin (m ^ (r + 1)) := finCongr (pow_succ m r).symm
        exact (Fintype.sum_equiv e (fun q => g (e q)) g (fun _ => rfl)).symm
      rw [show (∑ q : Fin (m ^ (r + 1)), _) = ∑ q : Fin (m ^ (r + 1)), g q from rfl, hsplit,
        sum_fin_mul_split]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q' _ => ?_
      dsimp only [g, pass']
      congr 1; apply propext; rw [Fin.forall_fin_succ]
      have h0 : pass 0 ⟨(u.val + (c.val + q'.val * m) * K) % (m ^ (0 : Fin (r + 1)).val * K),
          Nat.mod_lt _ (Nat.mul_pos (pow_pos hm _) hK_pos)⟩ = true := by
        have hmod :
            (u.val + (c.val + q'.val * m) * K) % (m ^ (0 : Fin (r + 1)).val * K) = u.val := by
          rw [Fin.val_zero, pow_zero, one_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
        exact (congrArg (pass 0) (Fin.ext hmod)).trans htop
      refine ⟨fun h => ⟨h0, fun i => ?_⟩, fun ⟨_, h⟩ i => ?_⟩
      · have hi := h i; convert hi using 2
        exact Fin.ext (by
          simp only [Fin.val_cast, Fin.val_succ, pow_succ, mul_assoc]; congr 1; ring)
      · have hi := h i; convert hi using 2
        exact Fin.ext (by
          simp only [Fin.val_cast, Fin.val_succ, pow_succ, mul_assoc]; congr 1; ring)
    · rw [ite_eq_right htop, mul_zero]
      symm; refine Finset.sum_eq_zero fun q _ => ite_eq_right fun hall => htop ?_
      have h0 := hall ⟨0, Nat.succ_pos r⟩
      have hmod : (u.val + q.val * K) % (m ^ 0 * K) = u.val := by
        rw [pow_zero, one_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
      convert h0 using 2
      exact Fin.ext hmod.symm

/-- **Exact FRI Query Consistency-Tree Probability Identity:**
the average of `friTreeWeight m R nR pass` over the `nR` roots equals the exact fraction of leaves
`x : Fin (m ^ R * nR)` whose ancestral path passes all `R` fold-consistency checks. -/
theorem friTreeWeight_avg_eq_pass_fraction (m nR R : ℕ) (hm : 1 ≤ m) (hnR : 1 ≤ nR)
    (pass : ∀ i : Fin R, Fin (m ^ i.val * nR) → Bool) :
    let allPass (x : Fin (m ^ R * nR)) : Prop :=
      ∀ i : Fin R,
        have hi : x.val % (m ^ i.val * nR) < m ^ i.val * nR :=
          Nat.mod_lt _ (Nat.mul_pos (pow_pos hm _) hnR)
        pass i ⟨x.val % (m ^ i.val * nR), hi⟩ = true
    (∑ u : Fin nR, friTreeWeight m R nR pass u) / (nR : ℝ) =
      (∑ x : Fin (m ^ R * nR), if allPass x then (1 : ℝ) else 0) / ((m ^ R * nR : ℕ) : ℝ) := by
  intro allPass
  have hmR_pos : (0 : ℝ) < (m : ℝ) ^ R := by
    have : (0 : ℝ) < m := Nat.cast_pos.2 hm; positivity
  have hnR_pos : (0 : ℝ) < nR := Nat.cast_pos.2 hnR
  have hsum : (m : ℝ) ^ R * ∑ u : Fin nR, friTreeWeight m R nR pass u =
      ∑ x : Fin (m ^ R * nR), if allPass x then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum,
      Finset.sum_congr rfl fun u _ => friTreeWeight_eq_leaf_count m hm R nR pass u,
      sum_fin_mul_split (f := fun x => if allPass x then (1 : ℝ) else 0)]
  rw [Nat.cast_mul, Nat.cast_pow, div_eq_div_iff hnR_pos.ne' (mul_ne_zero hmR_pos.ne' hnR_pos.ne')]
  linear_combination (nR : ℝ) * hsum

/-- **FRI Multi-Query Soundness Bound:**
if the average final consistency weight `(∑ u, μ^{(R)}(u)) / nR` is strictly less than `α`, then
the `q_qry`-query independent acceptance probability is strictly less than `α ^ q_qry`. -/
theorem bundleFRI_query_soundness (m nR R q_qry : ℕ) (hm : 1 ≤ m) (hnR : 1 ≤ nR)
    (hq : 1 ≤ q_qry) (pass : ∀ i : Fin R, Fin (m ^ i.val * nR) → Bool)
    {α : ℝ} (hlt : (∑ u : Fin nR, friTreeWeight m R nR pass u) / (nR : ℝ) < α) :
    let allPass (x : Fin (m ^ R * nR)) : Prop :=
      ∀ i : Fin R,
        have hi : x.val % (m ^ i.val * nR) < m ^ i.val * nR :=
          Nat.mod_lt _ (Nat.mul_pos (pow_pos hm _) hnR)
        pass i ⟨x.val % (m ^ i.val * nR), hi⟩ = true
    ((∑ x : Fin (m ^ R * nR), if allPass x then (1 : ℝ) else 0) /
        ((m ^ R * nR : ℕ) : ℝ)) ^ q_qry < α ^ q_qry := by
  intro allPass
  rw [← friTreeWeight_avg_eq_pass_fraction m nR R hm hnR pass]
  have hnn : (0 : ℝ) ≤ (∑ x : Fin (m ^ R * nR), if allPass x then (1 : ℝ) else 0) /
      ((m ^ R * nR : ℕ) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  rw [← friTreeWeight_avg_eq_pass_fraction m nR R hm hnR pass] at hnn
  exact pow_lt_pow_left₀ hlt hnn (by omega)

/-- Helper: strict geometric sum bound `∑_{i < R} m^{-(i+1)} < (m - 1)⁻¹` for `m ≥ 2`. -/
private theorem sum_inv_pow_lt_inv_sub_one {m : ℕ} (hm : 2 ≤ m) (R : ℕ) :
    ∑ i ∈ Finset.range R, ((m : ℝ) ^ (i + 1))⁻¹ < ((m : ℝ) - 1)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h1 : ∀ t : ℕ, ((m : ℝ) - 1) * ∑ i ∈ Finset.range t, ((m : ℝ) ^ (i + 1))⁻¹ =
      1 - ((m : ℝ) ^ t)⁻¹ := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ, mul_inv]
      field_simp [hm_pos.ne']; ring
  rw [← one_div, lt_div_iff₀ hm_sub, mul_comm, h1 R]
  linarith [show (0 : ℝ) < ((m : ℝ) ^ R)⁻¹ by positivity]

/-- **Telescoping Zero-Drift Commit RBR Sum Bound:**
for folding arity `m ≥ 2`, `R ≥ 1` rounds, `nR, kR ≥ 1`, `n_i = m^{R-i} nR`, `k_i = m^{R-i} kR`,
the sum of per-round zero-drift errors over `i = 0, …, R - 1` is strictly less than
`5 * n₀ * k₀ / (C * Q)` (cancelling `m - 1`). -/
theorem bundleFRI_zeroDrift_sum_lt {m R nR kR : ℕ} (hm : 2 ≤ m) (hR : 1 ≤ R)
    (hnR : 1 ≤ nR) (hkR : 1 ≤ kR) {C Q : ℝ} (hC : 0 < C) (hQ : 0 < Q) :
    let n : ℕ → ℕ := fun i => m ^ (R - i) * nR
    let k : ℕ → ℕ := fun i => m ^ (R - i) * kR
    ∑ i ∈ Finset.range R,
      (((2 * (m - 1) * k (i + 1) +
        m ^ (i + 1) * n (i + 1) * (2 * (m - 1) * k (i + 1) + (m - 1)) : ℕ) : ℝ) / (C * Q)) <
      (5 * (n 0 * k 0 : ℕ) : ℝ) / (C * Q) := by
  intro n k
  have hCQ : 0 < C * Q := mul_pos hC hQ
  have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hterm : ∀ i ∈ Finset.range R,
      ((2 * (m - 1) * k (i + 1) +
        m ^ (i + 1) * n (i + 1) * (2 * (m - 1) * k (i + 1) + (m - 1)) : ℕ) : ℝ) ≤
      (5 * ((m : ℝ) - 1) * ((n 0 * k 0 : ℕ) : ℝ)) / (m : ℝ) ^ (i + 1) := fun i hi => by
    have hiR : i < R := mem_range.1 hi
    have hmn : m ^ (i + 1) * n (i + 1) = n 0 := by
      dsimp only [n]; rw [Nat.sub_zero, ← mul_assoc, ← pow_add,
        show i + 1 + (R - (i + 1)) = R by omega]
    have hmk : m ^ (i + 1) * k (i + 1) = k 0 := by
      dsimp only [k]; rw [Nat.sub_zero, ← mul_assoc, ← pow_add,
        show i + 1 + (R - (i + 1)) = R by omega]
    have h2n : 2 ≤ n 0 := by
      dsimp only [n]; rw [Nat.sub_zero]
      have h1 : 2 ≤ m ^ R := calc 2 ≤ m := hm
        _ = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ R := Nat.pow_le_pow_right (by omega) hR
      exact h1.trans (Nat.le_mul_of_pos_right _ hnR)
    have hk_pos : 1 ≤ k (i + 1) := Nat.mul_pos (pow_pos (by omega) _) hkR
    have hnat : 2 * (m - 1) * k (i + 1) +
        m ^ (i + 1) * n (i + 1) * (2 * (m - 1) * k (i + 1) + (m - 1)) ≤
        5 * (m - 1) * n 0 * k (i + 1) := by
      rw [hmn]
      have h1 : 2 * (m - 1) * k (i + 1) ≤ n 0 * ((m - 1) * k (i + 1)) := by
        have := Nat.mul_le_mul_right ((m - 1) * k (i + 1)) h2n; linarith
      have h2 : m - 1 ≤ (m - 1) * k (i + 1) := Nat.le_mul_of_pos_right _ hk_pos
      have h3 : n 0 * (2 * (m - 1) * k (i + 1) + (m - 1)) ≤ n 0 * (3 * ((m - 1) * k (i + 1))) :=
        Nat.mul_le_mul_left _ (by linarith)
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ (i + 1) := by positivity
    rw [le_div_iff₀ hm_pos]
    have hnatR : ((2 * (m - 1) * k (i + 1) +
        m ^ (i + 1) * n (i + 1) * (2 * (m - 1) * k (i + 1) + (m - 1)) : ℕ) : ℝ) ≤
        5 * ((m - 1 : ℕ) : ℝ) * (n 0 : ℝ) * (k (i + 1) : ℝ) := by exact_mod_cast hnat
    have hmkR : (m : ℝ) ^ (i + 1) * (k (i + 1) : ℝ) = (k 0 : ℝ) := by exact_mod_cast hmk
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hnatR
    calc _ ≤ 5 * ((m : ℝ) - 1) * (n 0 : ℝ) * (k (i + 1) : ℝ) * (m : ℝ) ^ (i + 1) :=
          mul_le_mul_of_nonneg_right hnatR hm_pos.le
      _ = 5 * ((m : ℝ) - 1) * ((n 0 : ℝ) * ((m : ℝ) ^ (i + 1) * (k (i + 1) : ℝ))) := by ring
      _ = 5 * ((m : ℝ) - 1) * ((n 0 * k 0 : ℕ) : ℝ) := by rw [hmkR, ← Nat.cast_mul]
  rw [← Finset.sum_div]
  refine div_lt_div_of_pos_right ?_ hCQ
  have hnk : (0 : ℝ) < (n 0 * k 0 : ℕ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) hnR)
      (Nat.mul_pos (pow_pos (by omega) _) hkR))
  calc ∑ i ∈ Finset.range R,
        ((2 * (m - 1) * k (i + 1) +
          m ^ (i + 1) * n (i + 1) * (2 * (m - 1) * k (i + 1) + (m - 1)) : ℕ) : ℝ)
      ≤ ∑ i ∈ Finset.range R,
          (5 * ((m : ℝ) - 1) * ((n 0 * k 0 : ℕ) : ℝ)) * ((m : ℝ) ^ (i + 1))⁻¹ :=
        Finset.sum_le_sum fun i hi => by simpa only [div_eq_mul_inv] using hterm i hi
    _ = (5 * ((m : ℝ) - 1) * ((n 0 * k 0 : ℕ) : ℝ)) *
          ∑ i ∈ Finset.range R, ((m : ℝ) ^ (i + 1))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ < (5 * ((m : ℝ) - 1) * ((n 0 * k 0 : ℕ) : ℝ)) * ((m : ℝ) - 1)⁻¹ :=
        mul_lt_mul_of_pos_left (sum_inv_pow_lt_inv_sub_one hm R) (by positivity)
    _ = (5 * (n 0 * k 0 : ℕ) : ℝ) := by field_simp [hm_sub.ne']

/-- **Telescoping Quasilinear-Drift Commit RBR Sum Bound:**
for folding arity `m ≥ 2`, `R ≥ 1`, `kR ≥ 1`, `0 < ε < 1`, the sum of per-round quasilinear-drift
errors over `i = 0, …, R - 1` is strictly less than `8 * R * k₀ / (ε * C * Q)`. -/
theorem bundleFRI_quasilinear_sum_lt {m R kR : ℕ} (hm : 2 ≤ m) (hR : 1 ≤ R) (hkR : 1 ≤ kR)
    {ε C Q : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 0 < C) (hQ : 0 < Q) :
    let k : ℕ → ℕ := fun i => m ^ (R - i) * kR
    ∑ i ∈ Finset.range R,
      ((2 * ((m : ℝ) - 1) * (k (i + 1) : ℝ) +
        (2 * ((m : ℝ) - 1) * (k (i + 1) : ℝ) + ((m : ℝ) - 1)) * (2 * (R : ℝ) / ε)) / (C * Q)) <
      (8 * (R : ℝ) * (k 0 : ℝ)) / (ε * C * Q) := by
  intro k
  have hCQ : 0 < C * Q := mul_pos hC hQ
  have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hR_ge1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hterm : ∀ i ∈ Finset.range R,
      2 * ((m : ℝ) - 1) * (k (i + 1) : ℝ) +
        (2 * ((m : ℝ) - 1) * (k (i + 1) : ℝ) + ((m : ℝ) - 1)) * (2 * (R : ℝ) / ε) <
      (8 * (R : ℝ) / ε) * (((m : ℝ) - 1) * (k 0 : ℝ)) * ((m : ℝ) ^ (i + 1))⁻¹ := fun i hi => by
    have hiR : i < R := mem_range.1 hi
    have hk_ge1 : (1 : ℝ) ≤ k (i + 1) := by
      exact_mod_cast (Nat.mul_pos (pow_pos (by omega) _) hkR : 1 ≤ k (i + 1))
    have hmk : (m : ℝ) ^ (i + 1) * (k (i + 1) : ℝ) = (k 0 : ℝ) := by
      have : m ^ (i + 1) * k (i + 1) = k 0 := by
        dsimp only [k]; rw [Nat.sub_zero, ← mul_assoc, ← pow_add,
          show i + 1 + (R - (i + 1)) = R by omega]
      exact_mod_cast this
    have hk_eq : (k (i + 1) : ℝ) = (k 0 : ℝ) * ((m : ℝ) ^ (i + 1))⁻¹ := by
      have hm_pos : (0 : ℝ) < (m : ℝ) ^ (i + 1) := by positivity
      rw [eq_mul_inv_iff_mul_eq₀ hm_pos.ne', mul_comm]; exact hmk
    have h1 : (m : ℝ) - 1 ≤ ((m : ℝ) - 1) * (k (i + 1) : ℝ) :=
      le_mul_of_one_le_right hm_sub.le hk_ge1
    have h2 : (2 : ℝ) < 2 * (R : ℝ) / ε := by rw [lt_div_iff₀ hε0]; nlinarith
    have hpos_mk : 0 < ((m : ℝ) - 1) * (k (i + 1) : ℝ) := by positivity
    have hstep1 : (2 * ((m : ℝ) - 1) * (k (i + 1) : ℝ) + ((m : ℝ) - 1)) * (2 * (R : ℝ) / ε) ≤
        (3 * (((m : ℝ) - 1) * (k (i + 1) : ℝ))) * (2 * (R : ℝ) / ε) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hstep2 : 2 * (((m : ℝ) - 1) * (k (i + 1) : ℝ)) <
        (2 * (R : ℝ) / ε) * (((m : ℝ) - 1) * (k (i + 1) : ℝ)) :=
      mul_lt_mul_of_pos_right h2 hpos_mk
    have hident : 3 * (((m : ℝ) - 1) * (k (i + 1) : ℝ)) * (2 * (R : ℝ) / ε) +
        (2 * (R : ℝ) / ε) * (((m : ℝ) - 1) * (k (i + 1) : ℝ)) =
        (8 * (R : ℝ) / ε) * (((m : ℝ) - 1) * (k (i + 1) : ℝ)) := by ring
    have h3 : 2 * ((m : ℝ) - 1) * (k (i + 1) : ℝ) +
        (2 * ((m : ℝ) - 1) * (k (i + 1) : ℝ) + ((m : ℝ) - 1)) * (2 * (R : ℝ) / ε) <
        (8 * (R : ℝ) / ε) * (((m : ℝ) - 1) * (k (i + 1) : ℝ)) := by linarith
    calc _ < (8 * (R : ℝ) / ε) * (((m : ℝ) - 1) * ((k 0 : ℝ) * ((m : ℝ) ^ (i + 1))⁻¹)) := by
          rwa [← hk_eq]
      _ = (8 * (R : ℝ) / ε) * (((m : ℝ) - 1) * (k 0 : ℝ)) * ((m : ℝ) ^ (i + 1))⁻¹ := by ring
  rw [← Finset.sum_div, show (8 * (R : ℝ) * (k 0 : ℝ)) / (ε * C * Q) =
    ((8 * (R : ℝ) * (k 0 : ℝ)) / ε) / (C * Q) by ring]
  refine div_lt_div_of_pos_right ?_ hCQ
  have hne : (Finset.range R).Nonempty := ⟨0, mem_range.2 hR⟩
  calc ∑ i ∈ Finset.range R, _
      < ∑ i ∈ Finset.range R,
          ((8 * (R : ℝ) / ε) * (((m : ℝ) - 1) * (k 0 : ℝ))) * ((m : ℝ) ^ (i + 1))⁻¹ :=
        Finset.sum_lt_sum_of_nonempty hne hterm
    _ = ((8 * (R : ℝ) / ε) * (((m : ℝ) - 1) * (k 0 : ℝ))) *
          ∑ i ∈ Finset.range R, ((m : ℝ) ^ (i + 1))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ ((8 * (R : ℝ) / ε) * (((m : ℝ) - 1) * (k 0 : ℝ))) * ((m : ℝ) - 1)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_inv_pow_lt_inv_sub_one hm R).le (by
          have hk0 : (0 : ℝ) ≤ k 0 := Nat.cast_nonneg _
          positivity)
    _ = (8 * (R : ℝ) * (k 0 : ℝ)) / ε := by field_simp [hm_sub.ne']

end BundleFRI

/-! ### Section 2: STIR 4-Stage Iteration (OOD Collapse, Quotient, Shift, Degree Correction) -/

section STIRIteration

variable {F : Type*} [Field F]

/-- **STIR Capacity-Regime OOD Unique List-Collapse Bound:**
combining our `O(1/ε²)` Folded-RS list-size bound (`card_weightedList_foldedRS_le`) with
`frs_ood_unique_collapse` bounds the number of out-of-domain collision points `ζ ∈ U` by
`C(1 + ⌊4/ε²⌋, 2) * (k - 1)` unconditionally for all `s` above the Guruswami–Wang threshold. -/
theorem stir_ood_unique_collapse_bound [DecidableEq F] (P : FRSParams F)
    (g : P.D → Fin P.s → F) {ε : ℝ} (hksn : P.k < P.s * P.D.card) (hε0 : 0 < ε)
    (hρε : (P.k : ℝ) / ((P.s : ℝ) * P.D.card) + ε < 1)
    (hs : ⌈2 * ((⌈2 / ε⌉₊ - 1 : ℕ) : ℝ) / ε⌉₊ + (⌈2 / ε⌉₊ - 1) ≤ P.s)
    (Lcw : Finset F[X])
    (hLcw : ∀ f ∈ Lcw, f ∈ Polynomial.degreeLT F P.k ∧
      ((P.k : ℝ) / ((P.s : ℝ) * P.D.card) + ε) * (P.D.card : ℝ) ≤
        ((frsAgreeSet P g f).card : ℝ))
    (U : Finset F) :
    (U.filter fun ζ => ∃ f ∈ Lcw, ∃ h ∈ Lcw, f ≠ h ∧ f.eval ζ = h.eval ζ).card ≤
      (1 + ⌊4 / ε ^ 2⌋₊).choose 2 * (P.k - 1) := by
  let gSub : {f : F[X] // f ∈ Lcw} → Polynomial.degreeLT F P.k :=
    fun f => ⟨f.val, (hLcw f.val f.property).1⟩
  let Lsub : Finset (Polynomial.degreeLT F P.k) := Lcw.attach.image gSub
  have hgSub_inj : Function.Injective gSub := fun a b h =>
    Subtype.ext (congrArg (fun x : Polynomial.degreeLT F P.k => x.val) h)
  have hcard_eq : Lsub.card = Lcw.card := by
    dsimp only [Lsub]
    rw [Finset.card_image_of_injective _ hgSub_inj, Finset.card_attach]
  have hLcard : Lcw.card ≤ 1 + ⌊4 / ε ^ 2⌋₊ := by
    rw [← hcard_eq]
    refine card_weightedList_foldedRS_le P hksn hε0 hρε hs g
      (fun _ => zero_le_one) (fun _ => le_rfl) Lsub fun f hf => ?_
    obtain ⟨⟨fp, hfp⟩, _, rfl⟩ := mem_image.1 hf
    have hagr := (hLcw fp hfp).2
    have hsum : weightedAgree (fun _ => (1 : ℝ)) (frsEncode P (gSub ⟨fp, hfp⟩)) g =
        ((frsAgreeSet P g fp).card : ℝ) / (P.D.card : ℝ) := by
      unfold weightedAgree frsAgreeSet
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_coe]
      congr 2
    rw [hsum, le_div_iff₀ (Nat.cast_pos.2 P.hD.card_pos)]
    exact hagr
  have hcoll := frs_ood_unique_collapse Lcw (fun f hf => (hLcw f hf).1) U
  exact hcoll.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hLcard))

/-- **STIR Multipoint Quotient Pullback:**
if `S_chk` is disjoint from the folded evaluation points of `P₁`, `I` has degree `< |S_chk|`,
`Z = ∏_{a ∈ S_chk} (X - a)`, and `q(x) = (g(x) - I(x)) / Z(x)` is the virtual quotient oracle, then
every `q_f ∈ degreeLT F (P₁.k - |S_chk|)` lifts to `f := Z * q_f + I ∈ degreeLT F P₁.k` agreeing
with `I` on `S_chk` and having exact agreement set `frsAgreeSet P₁ g f = frsAgreeSet P₁ q q_f`. -/
theorem stir_quotient_pullback [DecidableEq F] (P₁ : FRSParams F) (S_chk : Finset F)
    (hc : S_chk.card ≤ P₁.k)
    (hdisj : ∀ (α : P₁.D) (j : Fin P₁.s), P₁.γ ^ j.val * (α : F) ∉ S_chk)
    (I : F[X]) (hIdeg : I ∈ Polynomial.degreeLT F S_chk.card)
    (g : P₁.D → Fin P₁.s → F)
    (q_f : F[X]) (hqf : q_f ∈ Polynomial.degreeLT F (P₁.k - S_chk.card)) :
    let Z : F[X] := ∏ a ∈ S_chk, (X - C a)
    let q : P₁.D → Fin P₁.s → F := fun α j =>
      (g α j - I.eval (P₁.γ ^ j.val * (α : F))) / Z.eval (P₁.γ ^ j.val * (α : F))
    let f : F[X] := Z * q_f + I
    f ∈ Polynomial.degreeLT F P₁.k ∧
    (∀ a ∈ S_chk, f.eval a = I.eval a) ∧
    frsAgreeSet P₁ g f = frsAgreeSet P₁ q q_f := by
  intro Z q f
  have hZdeg : Z.natDegree = S_chk.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a]; simp
  have hZ_ne : ∀ (α : P₁.D) (j : Fin P₁.s), Z.eval (P₁.γ ^ j.val * (α : F)) ≠ 0 := fun α j => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun a ha => by
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.2 fun heq => hdisj α j (heq ▸ ha)
  refine ⟨?_, ?_, ?_⟩
  · refine (Polynomial.degreeLT F P₁.k).add_mem ?_ (Polynomial.mem_degreeLT.2
      ((Polynomial.mem_degreeLT.1 hIdeg).trans_le (by exact_mod_cast hc)))
    refine Polynomial.mem_degreeLT.2 ?_
    by_cases h0 : q_f = 0
    · rw [h0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hlt : q_f.natDegree < P₁.k - S_chk.card :=
        (Polynomial.natDegree_lt_iff_degree_lt h0).2 (Polynomial.mem_degreeLT.1 hqf)
      have hmul : (Z * q_f).natDegree ≤ Z.natDegree + q_f.natDegree := Polynomial.natDegree_mul_le
      rw [hZdeg] at hmul
      have hlt' : (Z * q_f).natDegree < P₁.k := by omega
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 hlt')
  · intro a ha
    have hZa : Z.eval a = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero ha (by simp)
    simp [f, hZa]
  · ext α
    simp only [frsAgreeSet, mem_filter, mem_univ, true_and]
    constructor <;> intro h <;> funext j
    · have hj := congrFun h j
      simp only [frsEval, f, Polynomial.eval_add, Polynomial.eval_mul] at hj
      dsimp only [q, frsEval]
      rw [eq_div_iff (hZ_ne α j), ← hj]; ring
    · have hj := congrFun h j
      simp only [frsEval, q] at hj
      rw [eq_div_iff (hZ_ne α j)] at hj
      simp only [frsEval, f, Polynomial.eval_add, Polynomial.eval_mul]
      linear_combination hj

/-- **STIR Shift Query Soundness Bound:**
if a unique candidate `f*` agrees with `u_λ` on strictly fewer than `α * |D'₀|` blocks, then
strictly fewer than `(α * |D'₀|)^τ` query tuples `i : Fin τ → D'₀` pass all `τ` shift checks. -/
theorem stir_shift_query_bound [DecidableEq F] (P : FRSParams F) (u_lam : P.D → Fin P.s → F)
    (f_star : F[X]) {α : ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
    (hfar : ((frsAgreeSet P u_lam f_star).card : ℝ) < α * (P.D.card : ℝ)) :
    (#{i : Fin τ → P.D | ∀ a : Fin τ, i a ∈ frsAgreeSet P u_lam f_star} : ℝ) <
      (α * (P.D.card : ℝ)) ^ τ := by
  have hcard : #{i : Fin τ → P.D | ∀ a : Fin τ, i a ∈ frsAgreeSet P u_lam f_star} =
      (frsAgreeSet P u_lam f_star).card ^ τ := by
    have heq : (univ.filter fun i : Fin τ → P.D => ∀ a : Fin τ, i a ∈ frsAgreeSet P u_lam f_star) =
        Fintype.piFinset fun _ : Fin τ => frsAgreeSet P u_lam f_star := by
      ext i; simp [Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset]; simp
  rw [hcard, Nat.cast_pow]
  exact pow_lt_pow_left₀ hfar (Nat.cast_nonneg _) (by omega)

/-- **STIR Degree-Correction Correlated-Agreement Pullback:**
if the shifted quotient family `j ↦ X^j * q` (`0 ≤ j ≤ c`) has correlated agreement with polynomials
`v : Fin (c + 1) → degreeLT F P₁.k` on a bundle set `T ⊆ P₁.D` with `P₁.k + 1 ≤ P₁.s * T.card`,
then `v (j + 1) = X * v j` identically for every `j < c`, hence `v c = X^c * v 0` and
`v 0 ∈ degreeLT F (P₁.k - c)`. -/
theorem stir_degree_correction_pullback (P₁ : FRSParams F) {c : ℕ} (hc : c ≤ P₁.k)
    (q : P₁.D → Fin P₁.s → F) (v : Fin (c + 1) → F[X])
    (hvdeg : ∀ j : Fin (c + 1), v j ∈ Polynomial.degreeLT F P₁.k)
    (T : Finset P₁.D) (hTcard : P₁.k + 1 ≤ P₁.s * T.card)
    (hagree : ∀ α ∈ T, ∀ (j : Fin (c + 1)) (l : Fin P₁.s),
      (v j).eval (P₁.γ ^ l.val * (α : F)) = (P₁.γ ^ l.val * (α : F)) ^ j.val * q α l) :
    (∀ j : Fin c, v j.succ = X * v j.castSucc) ∧
    v (Fin.last c) = X ^ c * v 0 ∧
    v 0 ∈ Polynomial.degreeLT F (P₁.k - c) := by
  classical
  have hstep : ∀ j : Fin c, v j.succ = X * v j.castSucc := fun j => by
    by_contra hne
    have hdiff_ne : X * v j.castSucc - v j.succ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hdeg_le : (X * v j.castSucc - v j.succ).natDegree ≤ P₁.k := by
      have h1 : (X * v j.castSucc).natDegree ≤ P₁.k := by
        by_cases h0 : v j.castSucc = 0
        · simp [h0]
        · have hlt := (Polynomial.natDegree_lt_iff_degree_lt h0).2
            (Polynomial.mem_degreeLT.1 (hvdeg j.castSucc))
          have hmul : (X * v j.castSucc).natDegree ≤
              (X : F[X]).natDegree + (v j.castSucc).natDegree := Polynomial.natDegree_mul_le
          rw [Polynomial.natDegree_X] at hmul; omega
      have h2 : (v j.succ).natDegree ≤ P₁.k := by
        by_cases h0 : v j.succ = 0
        · simp [h0]
        · exact ((Polynomial.natDegree_lt_iff_degree_lt h0).2
            (Polynomial.mem_degreeLT.1 (hvdeg j.succ))).le
      exact (Polynomial.natDegree_sub_le_of_le h1 h2).trans_eq (max_self _)
    let pts : Finset F := (T ×ˢ (univ : Finset (Fin P₁.s))).image
      fun p => P₁.γ ^ p.2.val * (p.1 : F)
    have hpts_card : pts.card = P₁.s * T.card := by
      rw [Finset.card_image_of_injective _ P₁.horb, Finset.card_product, card_univ,
        Fintype.card_fin, mul_comm]
    have hsub : pts ⊆ (X * v j.castSucc - v j.succ).roots.toFinset := fun y hy => by
      obtain ⟨⟨α, l⟩, hαl, rfl⟩ := mem_image.1 hy
      have hαT : α ∈ T := (mem_product.1 hαl).1
      refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hdiff_ne).2 ?_)
      dsimp only
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        hagree α hαT j.castSucc l, hagree α hαT j.succ l, Fin.val_castSucc, Fin.val_succ,
        pow_succ']
      ring
    have hle : pts.card ≤ (X * v j.castSucc - v j.succ).natDegree :=
      (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    omega
  have hpow : ∀ r (hr : r ≤ c), v ⟨r, by omega⟩ = X ^ r * v 0 := fun r => by
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 : v ⟨r + 1, by omega⟩ = X * v ⟨r, by omega⟩ := hstep ⟨r, by omega⟩
      rw [h1, ih (by omega), pow_succ', mul_assoc]
  have hlast : v (Fin.last c) = X ^ c * v 0 := hpow c le_rfl
  refine ⟨hstep, hlast, Polynomial.mem_degreeLT.2 ?_⟩
  by_cases h0 : v 0 = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · have hXc_ne : (X ^ c : F[X]) ≠ 0 := pow_ne_zero c Polynomial.X_ne_zero
    have hlast_ne : v (Fin.last c) ≠ 0 := hlast ▸ mul_ne_zero hXc_ne h0
    have hlt := (Polynomial.natDegree_lt_iff_degree_lt hlast_ne).2
      (Polynomial.mem_degreeLT.1 (hvdeg (Fin.last c)))
    rw [hlast, Polynomial.natDegree_mul hXc_ne h0, Polynomial.natDegree_X_pow] at hlt
    have hlt0 : (v 0).natDegree < P₁.k - c := by omega
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 hlt0)

end STIRIteration

/-! ### Section 3: WHIR Constrained Multilinear Sumcheck-Folded IOPP -/

section WHIRSumcheck

variable {F : Type*} [Field F]

/-- Multilinear extension evaluation functional on `F[X]` at `w : Fin d → F`:
`MLE_f(w) = ∑_{b ∈ {0,1}^d} f_{∑_j b_j 2^j} ∏_j ((1 - b_j)(1 - w_j) + b_j w_j)`. -/
def mleEval (d : ℕ) (f : F[X]) (w : Fin d → F) : F :=
  ∑ b : Fin d → Bool,
    f.coeff (∑ j : Fin d, if b j then 2 ^ j.val else 0) *
      ∏ j : Fin d, if b j then w j else 1 - w j

/-- Bundled `F`-linear map `f ↦ mleEval d f w`. -/
def mleEvalLinear (d : ℕ) (w : Fin d → F) : F[X] →ₗ[F] F where
  toFun f := mleEval d f w
  map_add' f g := by
    simp only [mleEval, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [mleEval, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, RingHom.id_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Helper: even and odd coefficients of `f₀(X^2) + X * f₁(X^2)`. -/
private theorem coeff_even_odd_decomp (f₀ f₁ : F[X]) (e : ℕ) :
    (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)).coeff (2 * e) = f₀.coeff e ∧
    (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)).coeff (2 * e + 1) = f₁.coeff e := by
  have hcomp_even : ∀ (g : F[X]) (n : ℕ), (g.comp (X ^ 2)).coeff (2 * n) = g.coeff n := by
    intro g n
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single n (fun m _ hne => by rw [ite_eq_right (by omega), mul_zero])
      (fun h => by simp [Polynomial.notMem_support_iff.1 h])]
    simp
  have hcomp_odd : ∀ (g : F[X]) (n : ℕ), (g.comp (X ^ 2)).coeff (2 * n + 1) = 0 := by
    intro g n
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
    rw [ite_eq_right (by omega), mul_zero]
  constructor
  · rw [Polynomial.coeff_add, hcomp_even]
    cases e with
    | zero => simp
    | succ e' =>
      rw [show 2 * (e' + 1) = (2 * e' + 1) + 1 by omega, Polynomial.coeff_X_mul, hcomp_odd,
        add_zero]
  · rw [Polynomial.coeff_add, hcomp_odd, zero_add, Polynomial.coeff_X_mul, hcomp_even]

/-- **WHIR Exact Multilinear Sumcheck Fold Decomposition:**
for any `d`, `f₀ f₁ : F[X]`, and `w : Fin (d + 1) → F`,
`MLE_{f₀(X^2) + X f₁(X^2)}(w₀, w') = (1 - w₀) MLE_{f₀}(w') + w₀ MLE_{f₁}(w')`. -/
theorem mleEval_fold_decomp (d : ℕ) (f₀ f₁ : F[X]) (w : Fin (d + 1) → F) :
    mleEval (d + 1) (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)) w =
      (1 - w 0) * mleEval d f₀ (w ∘ Fin.succ) + w 0 * mleEval d f₁ (w ∘ Fin.succ) := by
  let e : (Bool × (Fin d → Bool)) ≃ (Fin (d + 1) → Bool) :=
    { toFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
      invFun := fun b => (b 0, b ∘ Fin.succ)
      left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
      right_inv := fun b => funext fun i => Fin.cases rfl (fun _ => rfl) i }
  unfold mleEval
  rw [← Fintype.sum_equiv e (fun p =>
      (f₀.comp (X ^ 2) + X * f₁.comp (X ^ 2)).coeff
        (∑ j : Fin (d + 1), if e p j then 2 ^ j.val else 0) *
        ∏ j : Fin (d + 1), if e p j then w j else 1 - w j) _ (fun _ => rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  have hidx : ∀ (b0 : Bool) (b' : Fin d → Bool),
      (∑ j : Fin (d + 1), if Fin.cons (α := fun _ => Bool) b0 b' j then 2 ^ j.val else 0) =
        2 * (∑ j : Fin d, if b' j then 2 ^ j.val else 0) + (if b0 then 1 else 0) := by
    intro b0 b'
    rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero, add_comm]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      simp only [Fin.cons_succ, Fin.val_succ, pow_succ']; split_ifs <;> ring
  have hprod : ∀ (b0 : Bool) (b' : Fin d → Bool),
      (∏ j : Fin (d + 1), if Fin.cons (α := fun _ => Bool) b0 b' j then w j else 1 - w j) =
        (if b0 then w 0 else 1 - w 0) *
          ∏ j : Fin d, if b' j then (w ∘ Fin.succ) j else 1 - (w ∘ Fin.succ) j := by
    intro b0 b'
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp [Fin.cons_succ]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => by
      simp only [e, Equiv.coe_fn_mk]
      rw [hidx false b', hprod false b', ite_eq_right Bool.false_ne_true, add_zero,
        ite_eq_right Bool.false_ne_true, (coeff_even_odd_decomp f₀ f₁ _).1]
      ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => by
      simp only [e, Equiv.coe_fn_mk]
      rw [hidx true b', hprod true b', ite_eq_left rfl, ite_eq_left rfl,
        (coeff_even_odd_decomp f₀ f₁ _).2]
      ring

/-- **Zero-Overhead Multi-Constraint Bad-Set Bound (independent of `p`):**
for ANY number `p ≥ 1` of linear constraints `(Λ_t, a_{t,0}, a_{t,1})` and any finite canonical list
`Lfin` of polynomial pairs `(g₀, g₁)`, the number of folding challenges `z ∈ U` on which SOME
constraint-violating pair `g ∈ Lfin` accidentally satisfies ALL `p` folded constraints
`Λ_t(g₀ + z g₁) = a_{t,0} + z a_{t,1}` is at most `Lfin.card` — completely independent of `p`. -/
theorem whir_constraint_badSet_card_le [DecidableEq F] {p : ℕ}
    (Λ : Fin p → (F[X] →ₗ[F] F)) (a₀ a₁ : Fin p → F)
    (Lfin : Finset (Fin 2 → F[X])) (U : Finset F) :
    (U.filter fun z => ∃ g ∈ Lfin,
      (∃ t : Fin p, Λ t (g 0) ≠ a₀ t ∨ Λ t (g 1) ≠ a₁ t) ∧
      (∀ t : Fin p, Λ t (g 0 + C z * g 1) = a₀ t + z * a₁ t)).card ≤
      Lfin.card := by
  classical
  let BadOf : (Fin 2 → F[X]) → Finset F := fun g =>
    U.filter fun z =>
      (∃ t : Fin p, Λ t (g 0) ≠ a₀ t ∨ Λ t (g 1) ≠ a₁ t) ∧
      (∀ t : Fin p, Λ t (g 0 + C z * g 1) = a₀ t + z * a₁ t)
  have hsub : (U.filter fun z => ∃ g ∈ Lfin,
        (∃ t : Fin p, Λ t (g 0) ≠ a₀ t ∨ Λ t (g 1) ≠ a₁ t) ∧
        (∀ t : Fin p, Λ t (g 0 + C z * g 1) = a₀ t + z * a₁ t)) ⊆
      Lfin.biUnion BadOf := fun z hz => by
    obtain ⟨hzU, g, hgL, hfail, hhold⟩ := mem_filter.1 hz
    exact mem_biUnion.2 ⟨g, hgL, mem_filter.2 ⟨hzU, hfail, hhold⟩⟩
  have hle1 : ∀ g ∈ Lfin, (BadOf g).card ≤ 1 := fun g _ =>
    Finset.card_le_one.2 fun z₁ hz₁ z₂ hz₂ => by
      obtain ⟨_, ⟨t, ht⟩, h1⟩ := mem_filter.1 hz₁
      obtain ⟨_, _, h2⟩ := mem_filter.1 hz₂
      have heq1 := h1 t; have heq2 := h2 t
      rw [map_add, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at heq1 heq2
      have hlin : (z₁ - z₂) * (Λ t (g 1) - a₁ t) = 0 := by linear_combination heq1 - heq2
      rcases mul_eq_zero.1 hlin with hzz | h1eq
      · exact sub_eq_zero.1 hzz
      · have h1' : Λ t (g 1) = a₁ t := sub_eq_zero.1 h1eq
        have h0' : Λ t (g 0) = a₀ t := by linear_combination heq1 - z₁ * h1'
        exact absurd ⟨h0', h1'⟩ (not_and_or.2 ht)
  calc _ ≤ (Lfin.biUnion BadOf).card := Finset.card_le_card hsub
    _ ≤ ∑ g ∈ Lfin, (BadOf g).card := Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ Lfin, 1 := Finset.sum_le_sum hle1
    _ = Lfin.card := by simp

/-- **WHIR Constrained Multi-Sumcheck RBR Soundness Step:**
combining `bundleFRI_pullback_weightedAgree`, `frs_adaptive_zero_loss_weighted_mca`,
`mleEval_fold_decomp`, and `whir_constraint_badSet_card_le`: if all `p` round sumcheck checks pass
(`(1 - w_t 0) * a₀ t + w_t 0 * a₁ t = σ t`), no constrained codeword `V ∈ degreeLT F (2 * P₁.k)`
with `∀ t, mleEval (d + 1) V (w_t) = σ t` achieves `μ₀`-agreement `≥ 2 * τ`, and `z` avoids both
the mutual-bijection bad set and the `≤ |Lfin|` constraint-bad set, then NO `f ∈ degreeLT F P₁.k`
satisfying all `p` folded constraints `mleEval d f (w_t ∘ succ) = a₀ t + z * a₁ t` can achieve
`μ₁`-agreement `≥ τ` with the folded word. -/
theorem whir_constrained_sumcheck_rbr_step [DecidableEq F] {p d t : ℕ}
    (P₀ P₁ : FRSParams F) (hs : P₀.s = P₁.s)
    (Φ : PolyFamily F 1 1 1)
    (hΦ : ∀ (z : F) (v : Fin 2 → F[X]), evalPolyTuple Φ v (fun _ => z) = v 0 + C z * v 1)
    (sib : P₁.D → Fin 2 → P₀.D)
    (hsib_inj : Function.Injective (fun q : P₁.D × Fin 2 => sib q.1 q.2))
    (hsib_pow : ∀ (u : P₁.D) (c : Fin 2) (j : Fin P₁.s),
      (P₀.γ ^ j.val * (sib u c : F)) ^ 2 = P₁.γ ^ j.val * (u : F))
    (g : P₀.D → Fin P₀.s → F) (f_c : Fin 2 → P₁.D → Fin P₁.s → F)
    (hdecomp : ∀ (u : P₁.D) (c : Fin 2) (j : Fin P₁.s),
      g (sib u c) (j.cast hs.symm) =
        ∑ c' : Fin 2, (P₀.γ ^ j.val * (sib u c : F)) ^ c'.val * f_c c' u j)
    (μ₀ : P₀.D → ℝ) (hμ₀_nn : ∀ α, 0 ≤ μ₀ α) (hμ₀_le : ∀ α, μ₀ α ≤ 1)
    {τ : ℝ} (hτ : Nat.ceil τ = t)
    (wPt : Fin p → Fin (d + 1) → F) (a₀ a₁ σ : Fin p → F)
    (hsumchk : ∀ i : Fin p, (1 - wPt i 0) * a₀ i + wPt i 0 * a₁ i = σ i)
    (hstate0 : ∀ V ∈ Polynomial.degreeLT F (2 * P₁.k),
      (∀ i : Fin p, mleEval (d + 1) V (wPt i) = σ i) →
      ∑ α ∈ frsAgreeSet P₀ g V, μ₀ α < 2 * τ)
    (z : F) (Lfin : Finset (Fin 2 → F[X]))
    (hLdeg : ∀ v ∈ Lfin, ∀ b, v b ∈ Polynomial.degreeLT F P₁.k)
    (hbij : Set.BijOn (fun v => evalPolyTuple Φ v (fun _ => z)) (Lfin : Set _)
      (frsList P₁ (evalWordFamily P₁ Φ f_c (fun _ => z)) t))
    (hagr : ∀ v ∈ Lfin,
      frsAgreeSet P₁ (evalWordFamily P₁ Φ f_c (fun _ => z)) (evalPolyTuple Φ v (fun _ => z)) =
        corrAgreeSet P₁ f_c v)
    (hz_con : ¬∃ v ∈ Lfin,
      (∃ i : Fin p, mleEval d (v 0) (wPt i ∘ Fin.succ) ≠ a₀ i ∨
        mleEval d (v 1) (wPt i ∘ Fin.succ) ≠ a₁ i) ∧
      (∀ i : Fin p, mleEval d (v 0 + C z * v 1) (wPt i ∘ Fin.succ) = a₀ i + z * a₁ i)) :
    let μ₁ : P₁.D → ℝ := fun u => (∑ c : Fin 2, μ₀ (sib u c)) / 2
    ∀ f ∈ Polynomial.degreeLT F P₁.k,
      (∀ i : Fin p, mleEval d f (wPt i ∘ Fin.succ) = a₀ i + z * a₁ i) →
      frsWeightedAgr P₁ μ₁ (evalWordFamily P₁ Φ f_c (fun _ => z)) f < τ := by
  intro μ₁ f hf hcon
  by_contra hnot; push Not at hnot
  have hμ₁_le : ∀ u : P₁.D, μ₁ u ≤ 1 := fun u => by
    dsimp only [μ₁]
    have hsum : ∑ c : Fin 2, μ₀ (sib u c) ≤ 2 := by
      calc ∑ c : Fin 2, μ₀ (sib u c)
          ≤ ∑ _c : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun _ _ => hμ₀_le _
        _ = 2 := by norm_num
    linarith
  obtain ⟨v, ⟨hvL, hvf, hv_agr⟩, _⟩ :=
    frs_adaptive_zero_loss_weighted_mca P₁ Φ f_c (fun _ => z) Lfin hbij hagr μ₁ hμ₁_le hτ f hf hnot
  rw [hΦ z v] at hvf
  have hvc : ∀ i : Fin p, mleEval d (v 0) (wPt i ∘ Fin.succ) = a₀ i ∧
      mleEval d (v 1) (wPt i ∘ Fin.succ) = a₁ i := by
    by_contra hfail; push Not at hfail; obtain ⟨i, hi⟩ := hfail
    have hor : mleEval d (v 0) (wPt i ∘ Fin.succ) ≠ a₀ i ∨
        mleEval d (v 1) (wPt i ∘ Fin.succ) ≠ a₁ i := by
      by_cases h0 : mleEval d (v 0) (wPt i ∘ Fin.succ) = a₀ i
      · exact Or.inr (hi h0)
      · exact Or.inl h0
    exact hz_con ⟨v, hvL, ⟨i, hor⟩, fun j => hvf.symm ▸ hcon j⟩
  let V : F[X] := bundleLift 2 v
  have hV_eq : V = (v 0).comp (X ^ 2) + X * (v 1).comp (X ^ 2) := by
    simp [V, bundleLift, Fin.sum_univ_two]
  have hV_deg : V ∈ Polynomial.degreeLT F (2 * P₁.k) := bundleLift_mem_degreeLT v (hLdeg v hvL)
  have hV_con : ∀ i : Fin p, mleEval (d + 1) V (wPt i) = σ i := fun i => by
    rw [hV_eq, mleEval_fold_decomp, (hvc i).1, (hvc i).2, hsumchk i]
  have hpull := bundleFRI_pullback_weightedAgree (p := 1) P₀ P₁ hs sib hsib_inj hsib_pow
    g f_c hdecomp μ₀ hμ₀_nn v
  have hlt := hstate0 V hV_deg hV_con
  have h2 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
  dsimp only at hpull; rw [h2] at hpull
  linarith

end WHIRSumcheck

end Cslib.Code.Capacity
