/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig.Defs
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Internal Slice-Resampling and Averaging Helpers for Salted VES

Internal proof-support module (not re-exported by
`CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEncSig`) providing finite-average commutation
lemmas, salt-slice resampling for `BitFixingOracle`, and `sliceAgree` counting lemmas.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEncSig.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Finite Averaging and Probability Helpers -/

/-- Uniform average of a constant over a nonempty finite type. -/
public theorem avg_const_eq (α : Type) [Fintype α] [Nonempty α] (c : ℝ) :
    (Fintype.card α : ℝ)⁻¹ * ∑ _ : α, c = c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Commute an expectation over `mu : PMF Omega` with a uniform average over `alpha`. -/
public theorem sum_toReal_mul_avg_comm {Ω : Type} [Fintype Ω] (μ : PMF Ω)
    (α : Type) [Fintype α] (f : Ω → α → ℝ) :
    ∑ ω : Ω, (μ ω).toReal * ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, f ω x) =
      (Fintype.card α : ℝ)⁻¹ * ∑ x : α, ∑ ω : Ω, (μ ω).toReal * f ω x := by
  simp_rw [mul_left_comm _ (Fintype.card α : ℝ)⁻¹, ← Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A `PMF`-weighted average of values bounded by `1` is at most `1`. -/
public theorem sum_toReal_le_one {Ω : Type} [Fintype Ω] (μ : PMF Ω) (f : Ω → ℝ)
    (hf : ∀ ω, f ω ≤ 1) :
    ∑ ω : Ω, (μ ω).toReal * f ω ≤ 1 :=
  (Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (hf ω) ENNReal.toReal_nonneg).trans_eq
    (by simp [Probability.PMF.sum_toReal])

/-- Probability of any `ProbComp Bool` is at most `1`. -/
public theorem prob_le_one (p : ProbComp Bool) : Pr[p] ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)

/-- Expand `Pr[(PMF.uniformOfFintype alpha).bind f]` as a uniform average over `alpha`. -/
public theorem prob_uniformOfFintype_bind {α : Type} [Fintype α] [Nonempty α] (f : α → PMF Bool) :
    Pr[(PMF.uniformOfFintype α).bind f] = (Fintype.card α : ℝ)⁻¹ * ∑ x : α, Pr[f x] := by
  rw [Probability.PMF.bind_apply_toReal,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]

/-- Unfold returning a pure value inside `ProbOracleComp.runState`. -/
public theorem runState_pure_run {D R σ α : Type} (v : α)
    (h : D → StateT σ ProbComp R) (s : σ) :
    (ProbOracleComp.runState (PFunctor.FreeM.pure v) h).run s = pure (v, s) := rfl

/-- Unfold a coin-flip query (`Sum.inl d`) inside `ProbOracleComp.runState`. -/
public theorem runState_liftBind_inl {D R σ α : Type} (d : ℕ)
    (cont : Fin (d + 1) → ProbOracleComp (fun _ : D => R) α)
    (h : D → StateT σ ProbComp R) (s : σ) :
    (ProbOracleComp.runState (PFunctor.FreeM.liftBind (Sum.inl d) cont) h).run s =
      ProbComp.unifFin d >>= fun c => (ProbOracleComp.runState (cont c) h).run s := by
  change (ProbOracleComp.runState (OracleComp.query (Sum.inl d) >>= cont) h).run s = _
  simp only [runState_bind, StateT.run_bind]
  rfl

/-- Unfold an external oracle query (`Sum.inr q`) inside `ProbOracleComp.runState`. -/
public theorem runState_liftBind_inr {D R σ α : Type} (q : D)
    (cont : R → ProbOracleComp (fun _ : D => R) α)
    (h : D → StateT σ ProbComp R) (s : σ) :
    (ProbOracleComp.runState (PFunctor.FreeM.liftBind (Sum.inr q) cont) h).run s =
      (h q).run s >>= fun ⟨r, s'⟩ => (ProbOracleComp.runState (cont r) h).run s' := by
  change (ProbOracleComp.runState (ProbOracleComp.query q >>= cont) h).run s = _
  rw [runState_bind, runState_query, StateT.run_bind]

/-- Unfold a coin-flip query (`Sum.inl d`) inside `Pr[(runState ...).run s >>= g]`. -/
public theorem prob_runState_inl {D R σ α : Type} (d : ℕ)
    (cont : Fin (d + 1) → ProbOracleComp (fun _ : D => R) α)
    (h : D → StateT σ ProbComp R) (s : σ) (g : α × σ → Bool) :
    Pr[(ProbOracleComp.runState (PFunctor.FreeM.liftBind (Sum.inl d) cont) h).run s >>=
        fun vs => pure (g vs)] =
      ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1),
        Pr[(ProbOracleComp.runState (cont c) h).run s >>= fun vs => pure (g vs)] := by
  rw [runState_liftBind_inl, bind_assoc, ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

/-- Commute an indicator-gated sum with an inner scaled sum. -/
public theorem sum_ite_mul_sum_comm {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : ι → Prop) [DecidablePred P] (c : ℝ) (f : ι → κ → ℝ) :
    ∑ r : ι, (if P r then c * ∑ x : κ, f r x else 0) =
      c * ∑ x : κ, ∑ r : ι, (if P r then f r x else 0) := by
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : P r <;> simp [hr]

/-- Pointwise union bound for Boolean predicates evaluated after a `ProbComp` bind. -/
public theorem prob_bind_le_add_of_imp {α : Type} (m : ProbComp α) (p q₁ q₂ : α → Bool)
    (himp : ∀ z, p z = true → q₁ z = true ∨ q₂ z = true) :
    Pr[m >>= fun z => pure (p z)] ≤
      Pr[m >>= fun z => pure (q₁ z)] + Pr[m >>= fun z => pure (q₂ z)] := by
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
  rw [← tsum_add]
  refine tsum_le_tsum fun z => ?_
  by_cases hp : p z = true
  · rcases himp z hp with h1 | h2
    · simp [hp, h1]
    · simp [hp, h2]
  · simp [Bool.eq_false_iff.mpr hp]

/-- Equality of post-composed Boolean probabilities from a pushforward equality of `ProbComp.eval`.
-/
public theorem prob_bind_eq_of_eval_map {α β : Type} (m₁ : ProbComp α) (m₂ : ProbComp β)
    (g : α → β) (hmap : (ProbComp.eval m₁).map g = ProbComp.eval m₂) (f : β → Bool) :
    Pr[m₁ >>= fun x => pure (f (g x))] = Pr[m₂ >>= fun y => pure (f y)] := by
  have h := congrArg (fun μ : PMF β => (μ.bind fun y => PMF.pure (f y)) true |>.toReal) hmap
  simpa only [PMF.bind_map, Function.comp_def, ProbComp.eval_bind, ProbComp.eval_pure] using h

/-! ### Salt-Slice Resampling -/

/-- Replace the `a`-salt slice of a salted oracle `H : Salt x X -> R` with `f : X -> R`. -/
@[expose] public def plantSlice {Salt X R : Type} [DecidableEq Salt] (a : Salt)
    (H : Salt × X → R) (f : X → R) : Salt × X → R :=
  fun (a', x) => if a' = a then f x else H (a', x)

private theorem extend_eq_plantSlice {Salt X R : Type} [DecidableEq Salt]
    (a : Salt) (H : Salt × X → R) (f : X → R) :
    Function.extend (fun x : X => (a, x)) f H = plantSlice a H f := by
  funext ⟨a', x'⟩
  by_cases h : a' = a
  · subst h
    have hinj : Function.Injective (fun x : X => (a', x)) := fun _ _ hx => by simpa using hx
    simp [plantSlice, hinj.extend_apply]
  · have hnot : ¬ ∃ x : X, (a, x) = (a', x') := by
      rintro ⟨_, hx⟩
      cases hx
      exact h rfl
    simp [plantSlice, h, Function.extend_apply' _ _ _ hnot]

/-- Resampling an unfixed salt slice `a` with an independent uniform function preserves `O.toPMF`.
-/
public theorem toPMF_bind_plantSlice {Salt X R : Type}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × X) R P) (a : Salt)
    (hfree : ∀ x : X, (a, x) ∉ O.fixed) :
    (O.toPMF.bind fun H => (uniformOracle X R).map fun f => plantSlice a H f) = O.toPMF := by
  simpa only [PMF.map, Function.comp_def, extend_eq_plantSlice, PMF.bind_pure] using
    O.toPMF_bind_bind_extend (e := fun x : X => (a, x))
      (fun _ _ h => by simpa using h) hfree PMF.pure

/-- Expectation rewrite inserting a fresh uniform slice `r : X -> R` at an unfixed salt `a`. -/
public theorem sum_toReal_plantSlice_eq {Salt X R : Type}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × X) R P) (a : Salt)
    (hfree : ∀ x : X, (a, x) ∉ O.fixed) (f : (Salt × X → R) → ℝ) :
    ∑ H : Salt × X → R, (O.toPMF H).toReal * f H =
      ∑ H0 : Salt × X → R, (O.toPMF H0).toReal *
        ((Fintype.card (X → R) : ℝ)⁻¹ * ∑ r : X → R, f (plantSlice a H0 r)) := by
  have hp := congrArg (fun μ : PMF (Salt × X → R) =>
    ∑ H : Salt × X → R, (μ H).toReal * f H) (toPMF_bind_plantSlice O a hfree)
  rw [Probability.PMF.sum_bind_mul] at hp
  simp_rw [Probability.PMF.sum_map_mul, uniformOracle,
    Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum] at hp
  exact hp.symm

/-! ### Cylinder Agreement and Counting on a Uniform Slice -/

/-- Agreement of slice function `r` with `r0` on all coordinates in `seen`. -/
@[expose] public def sliceAgree {X G₀ : Type} (seen : List X) (r₀ r : X → G₀) : Prop :=
  ∀ x ∈ seen, r x = r₀ x

/-- Decidability of `sliceAgree`. -/
public instance instDecidableSliceAgree {X G₀ : Type} [DecidableEq G₀]
    (seen : List X) (r₀ r : X → G₀) : Decidable (sliceAgree seen r₀ r) :=
  inferInstanceAs (Decidable (∀ x ∈ seen, r x = r₀ x))

/-- Extending `seen` by `x` preserves `sliceAgree` when updating `r0` at `x` to `r x`. -/
public theorem sliceAgree_cons {X G₀ : Type} [DecidableEq X] {seen : List X}
    {r₀ r : X → G₀} {x : X} (h : sliceAgree seen r₀ r) :
    sliceAgree (x :: seen) (Function.update r₀ x (r x)) r := by
  intro x' hx'
  rcases List.mem_cons.mp hx' with rfl | hmem
  · simp
  · by_cases heq : x' = x
    · subst heq
      simp
    · simp [heq, h x' hmem]

/-- Updating `r` at an unseen coordinate `x` does not change `sliceAgree seen r0`. -/
public theorem sliceAgree_update_of_not_mem {X G₀ : Type} [DecidableEq X] {seen : List X}
    {r₀ r : X → G₀} {x : X} {y : G₀} (hx : x ∉ seen) :
    sliceAgree seen r₀ (Function.update r x y) ↔ sliceAgree seen r₀ r := by
  refine forall₂_congr fun x' hx' => ?_
  have hne : x' ≠ x := fun h => hx (h ▸ hx')
  simp [hne]

/-- On the `sliceAgree seen r0` fiber, evaluating `r x` for `x in seen` equals `r0 x`. -/
public theorem sum_sliceAgree_congr {X G₀ : Type} [Fintype X] [DecidableEq X]
    [Fintype G₀] [DecidableEq G₀] {seen : List X} {r₀ : X → G₀} {x : X} (hx : x ∈ seen)
    (F : (X → G₀) → G₀ → ℝ) :
    ∑ r : X → G₀, (if sliceAgree seen r₀ r then F r (r x) else 0) =
      ∑ r : X → G₀, (if sliceAgree seen r₀ r then F r (r₀ x) else 0) :=
  Finset.sum_congr rfl fun r _ => by
    by_cases hr : sliceAgree seen r₀ r
    · simp only [hr, ↓reduceIte, hr x hx]
    · simp only [hr, ↓reduceIte]

/-- Partition a sum over `sliceAgree seen r0` by the value `w = r x` at a fresh coordinate `x`. -/
public theorem sum_partition_fresh {X G₀ : Type} [Fintype X] [DecidableEq X]
    [Fintype G₀] [DecidableEq G₀]
    {seen : List X} {r₀ : X → G₀} {x : X} (hmem : x ∉ seen) (f : (X → G₀) → G₀ → ℝ) :
    ∑ r : X → G₀, (if sliceAgree seen r₀ r then f r (r x) else 0) =
      ∑ w : G₀, ∑ r : X → G₀,
        (if sliceAgree (x :: seen) (Function.update r₀ x w) r then f r w else 0) := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : sliceAgree seen r₀ r
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single (r x)]
    · simp [sliceAgree_cons hr]
    · intro w _ hw
      have hnot : ¬ sliceAgree (x :: seen) (Function.update r₀ x w) r := fun ha =>
        hw (by simpa using (ha x (List.mem_cons_self ..)).symm)
      simp [hnot]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · simp only [hr, ↓reduceIte]
    refine (Finset.sum_eq_zero fun w _ => ?_).symm
    have hnot : ¬ sliceAgree (x :: seen) (Function.update r₀ x w) r := fun ha =>
      hr fun x' hx' => by
        have hne : x' ≠ x := fun h => hmem (h ▸ hx')
        simpa [hne] using ha x' (List.mem_cons_of_mem x hx')
    simp [hnot]

/-- Conditioning on `r x = target` for `x not_in seen` cuts the `sliceAgree` fiber by `|G0|`. -/
public theorem card_sliceAgree_eq {X G₀ : Type} [Fintype X] [DecidableEq X]
    [Fintype G₀] [Nonempty G₀] [DecidableEq G₀]
    (seen : List X) (r₀ : X → G₀) {x : X} (hx : x ∉ seen) (target : G₀) :
    ((Finset.univ.filter fun r : X → G₀ => sliceAgree seen r₀ r ∧ r x = target).card : ℝ) =
      (Fintype.card G₀ : ℝ)⁻¹ *
        ((Finset.univ.filter fun r : X → G₀ => sliceAgree seen r₀ r).card : ℝ) := by
  classical
  have hG : (0 : ℝ) < Fintype.card G₀ := Nat.cast_pos.mpr Fintype.card_pos
  have heq (w : G₀) :
      (Finset.univ.filter fun r : X → G₀ => sliceAgree seen r₀ r ∧ r x = w).card =
        (Finset.univ.filter fun r : X → G₀ => sliceAgree seen r₀ r ∧ r x = target).card := by
    refine Finset.card_bij (fun r _ => Function.update r x target) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨(sliceAgree_update_of_not_mem hx).mpr hr.1, by simp⟩
    · intro r₁ hr₁ r₂ hr₂ he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      funext x'
      by_cases hx' : x' = x
      · subst hx'
        rw [hr₁.2, hr₂.2]
      · simpa [hx'] using congrFun he x'
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨Function.update r x w, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(sliceAgree_update_of_not_mem hx).mpr hr.1, by simp⟩
      · funext x'
        by_cases hx' : x' = x
        · subst hx'
          simp [hr.2]
        · simp [hx']
  have hsum : ∑ w : G₀,
      (Finset.univ.filter fun r : X → G₀ => sliceAgree seen r₀ r ∧ r x = w).card =
      (Finset.univ.filter fun r : X → G₀ => sliceAgree seen r₀ r).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : sliceAgree seen r₀ r <;> simp [hr]
  simp_rw [heq] at hsum
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hsumR : (Fintype.card G₀ : ℝ) *
      ((Finset.univ.filter fun r : X → G₀ => sliceAgree seen r₀ r ∧ r x = target).card : ℝ) =
      ((Finset.univ.filter fun r : X → G₀ => sliceAgree seen r₀ r).card : ℝ) := by
    exact_mod_cast hsum
  rw [← hsumR, inv_mul_cancel_left₀ hG.ne']

end Cslib.Crypto.AIROM.SaltedVerifiableEncSig.Internal
