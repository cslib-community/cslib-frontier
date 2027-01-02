/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp

/-!
# Uniform Slice Decomposition Helpers for `SaltedPolyAEAD`

Internal probability lemmas splitting a uniform per-key slice
`PolyAEADInput N -> PolyAEADOut Msg HK Tag` into independent uniform `(fPad, fKey, fMask)` tables,
re-sampling a single coordinate of a uniform table, conditioning on finite and product cylinder
events, and evaluating fresh-nonce one-time-pad shifts.
-/

namespace Cslib.Crypto.AIROM.SaltedPolyAEAD

open Cslib.Probability
open scoped Probability

private def sliceSplitEquiv (N Msg HK Tag : Type) :
    (PolyAEADInput N → PolyAEADOut Msg HK Tag) ≃
      ((N → Msg) × (N → HK) × (N → Tag)) ×
        ((N → HK × Tag) × (N → Msg × Tag) × (N → Msg × HK)) where
  toFun f :=
    ((fun iv => (f (.pad, iv)).pad,
      fun iv => (f (.authKey, iv)).authKey,
      fun iv => (f (.tagMask, iv)).tagMask),
     (fun iv => ((f (.pad, iv)).authKey, (f (.pad, iv)).tagMask),
      fun iv => ((f (.authKey, iv)).pad, (f (.authKey, iv)).tagMask),
      fun iv => ((f (.tagMask, iv)).pad, (f (.tagMask, iv)).authKey)))
  invFun p q :=
    let ⟨kept, drop⟩ := p
    let ⟨fPad, fKey, fMask⟩ := kept
    let ⟨dPad, dKey, dMask⟩ := drop
    let ⟨role, iv⟩ := q
    match role with
    | .pad =>
      let ⟨rk, t⟩ := dPad iv
      ⟨fPad iv, rk, t⟩
    | .authKey =>
      let ⟨m, t⟩ := dKey iv
      ⟨m, fKey iv, t⟩
    | .tagMask =>
      let ⟨m, rk⟩ := dMask iv
      ⟨m, rk, fMask iv⟩
  left_inv f := funext fun ⟨role, iv⟩ => by
    cases role
    · rfl
    · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨⟨fPad, fKey, fMask⟩, ⟨dPad, dKey, dMask⟩⟩
    rfl

/-- Marginalize a uniform slice `PolyAEADInput N -> PolyAEADOut Msg HK Tag` onto the three
role-separated uniform tables `(fPad, fKey, fMask)`. -/
public theorem sum_uniformOracle_polyAEADInput_eq {N Msg HK Tag : Type}
    [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (φ : (N → Msg) → (N → HK) → (N → Tag) → ℝ) :
    ∑ f : PolyAEADInput N → PolyAEADOut Msg HK Tag,
      (uniformOracle (PolyAEADInput N) (PolyAEADOut Msg HK Tag) f).toReal *
        φ (fun iv => (f (.pad, iv)).pad)
          (fun iv => (f (.authKey, iv)).authKey)
          (fun iv => (f (.tagMask, iv)).tagMask) =
      ∑ fPad : N → Msg, (uniformOracle N Msg fPad).toReal *
        ∑ fKey : N → HK, (uniformOracle N HK fKey).toReal *
          ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal * φ fPad fKey fMask := by
  classical
  let e := sliceSplitEquiv N Msg HK Tag
  let Kept := (N → Msg) × (N → HK) × (N → Tag)
  let Drop := (N → HK × Tag) × (N → Msg × Tag) × (N → Msg × HK)
  have hcard : (Fintype.card (PolyAEADInput N → PolyAEADOut Msg HK Tag) : ℝ) =
      (Fintype.card Kept : ℝ) * (Fintype.card Drop : ℝ) := by
    exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_prod Kept Drop)
  have hdrop : (Fintype.card Drop : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hinner (kept : Kept) :
      ∑ d : Drop,
        (uniformOracle (PolyAEADInput N) (PolyAEADOut Msg HK Tag) (e.symm (kept, d))).toReal *
          (let ⟨fPad, fKey, fMask⟩ := kept
           φ fPad fKey fMask) =
        (Fintype.card Kept : ℝ)⁻¹ *
          (let ⟨fPad, fKey, fMask⟩ := kept
           φ fPad fKey fMask) := by
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, hcard, mul_inv,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hdrop]
  have hrew : ∑ kept : Kept, ∑ d : Drop,
      (uniformOracle (PolyAEADInput N) (PolyAEADOut Msg HK Tag) (e.symm (kept, d))).toReal *
        φ (fun iv => (e.symm (kept, d) (.pad, iv)).pad)
          (fun iv => (e.symm (kept, d) (.authKey, iv)).authKey)
          (fun iv => (e.symm (kept, d) (.tagMask, iv)).tagMask) =
      ∑ kept : Kept, (Fintype.card Kept : ℝ)⁻¹ *
        (let ⟨fPad, fKey, fMask⟩ := kept
         φ fPad fKey fMask) := by
    refine Finset.sum_congr rfl fun kept _ => ?_
    rcases kept with ⟨fPad, fKey, fMask⟩
    simpa [e, sliceSplitEquiv] using hinner (fPad, fKey, fMask)
  rw [hrew]
  dsimp only [Kept]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun fPad _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun fKey _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun fMask _ => ?_
  simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal,
    Fintype.card_prod, Nat.cast_mul, mul_inv]
  ring

/-- Averaging a function of a uniform table `N -> alpha` is unchanged by re-sampling `x`. -/
public theorem sum_uniform_update_eq {N α : Type}
    [Fintype N] [DecidableEq N] [Fintype α] [Nonempty α]
    (x : N) (φ : (N → α) → ℝ) :
    ∑ f : N → α, φ f =
      (Fintype.card α : ℝ)⁻¹ * ∑ f : N → α, ∑ y : α, φ (Function.update f x y) := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let e : (N → α) × α ≃ (N → α) × α :=
    { toFun := fun p =>
        let ⟨f, y⟩ := p
        (Function.update f x y, f x)
      invFun := fun p =>
        let ⟨f, y⟩ := p
        (Function.update f x y, f x)
      left_inv := fun ⟨f, y⟩ => Prod.ext (by
        funext z
        by_cases h : z = x
        · simp [h]
        · simp [h]) (by simp)
      right_inv := fun ⟨f, y⟩ => Prod.ext (by
        funext z
        by_cases h : z = x
        · simp [h]
        · simp [h]) (by simp) }
  have hsum : ∑ f : N → α, ∑ y : α, φ (Function.update f x y) =
      ∑ f : N → α, ∑ _y : α, φ f := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ fun ⟨_, _⟩ => rfl
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hα]

/-- Partition a uniform-table cylinder sum on `J` over the value taken at a fresh coordinate
`iv not in J`. -/
public theorem sum_uniform_cylinder_split {N α : Type}
    [Fintype N] [DecidableEq N] [Fintype α] [Nonempty α] [DecidableEq α]
    (J : Finset N) (z : N → α) {iv : N} (hiv : iv ∉ J) (φ : (N → α) → ℝ) :
    ∑ f : N → α, (uniformOracle N α f).toReal * (if ∀ x ∈ J, f x = z x then φ f else 0) =
      ∑ u : α, ∑ f : N → α, (uniformOracle N α f).toReal *
        (if ∀ x ∈ insert iv J, f x = Function.update z iv u x then φ f else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases hJ : ∀ x ∈ J, f x = z x
  · rw [ite_eq_left hJ, Finset.sum_eq_single (f iv)]
    · rw [ite_eq_left fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hxJ
        · simp
        · simp [show x ≠ iv from fun h => hiv (h ▸ hxJ), hJ x hxJ]]
    · intro u _ hne
      exact ite_eq_right fun hall => hne (by
        simpa using (hall iv (Finset.mem_insert_self _ _)).symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hJ, Finset.sum_eq_zero]
    intro u _
    refine ite_eq_right fun hall => hJ fun x hx => ?_
    have := hall x (Finset.mem_insert_of_mem hx)
    simpa [show x ≠ iv from fun h => hiv (h ▸ hx)] using this

/-- Evaluate a uniform-table cylinder expectation of a constant `c`. -/
public theorem sum_uniform_cylinder_const {N α : Type}
    [Fintype N] [DecidableEq N] [Fintype α] [Nonempty α] [DecidableEq α]
    (J : Finset N) (z : N → α) (c : ℝ) :
    ∑ f : N → α, (uniformOracle N α f).toReal * (if ∀ x ∈ J, f x = z x then c else 0) =
      (1 / (Fintype.card α : ℝ) ^ J.card) * c := by
  have hp := uniformOracle_cylinder_toReal (D := N) (R := α) J z
  rw [Probability.PMF.toOuterMeasure_apply_toReal] at hp
  have h1 : ∑ f : N → α,
      (uniformOracle N α f).toReal * (if ∀ x ∈ J, f x = z x then (1 : ℝ) else 0) =
      1 / (Fintype.card α : ℝ) ^ J.card := by
    rw [← hp]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : ∀ x ∈ J, f x = z x
    · simp
    · simp [h]
  rw [← h1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun f _ => by
    split_ifs
    · ring
    · ring

private theorem prob_query_bind_unif (d : ℕ) (next : Fin (d + 1) → ProbComp Bool) :
    Pr[OracleComp.query d >>= next] =
      ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ u : Fin (d + 1), Pr[next u] := by
  change Pr[ProbComp.unifFin d >>= next] = _
  rw [ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

/-- Commute a finite weighted sum past a private `ProbComp` bind when each pure outcome preserves
a scaled `ProbComp` probability. -/
public theorem sum_mul_prob_bind_eq {X α : Type} [Fintype X]
    (w : X → ℝ) (p : ProbComp α) (g : α → X → ProbComp Bool) (h : α → ProbComp Bool)
    {c : ℝ} (hpt : ∀ v, ∑ x : X, w x * Pr[g v x] = c * Pr[h v]) :
    ∑ x : X, w x * Pr[p >>= fun v => g v x] = c * Pr[p >>= h] := by
  induction p using OracleComp.induction with
  | pure v => exact hpt v
  | query_bind d cont ih =>
    have hba1 (x : X) :
        (PFunctor.FreeM.bind (OracleComp.query d) cont >>= fun v => g v x) =
          OracleComp.query d >>= fun u => cont u >>= fun v => g v x :=
      bind_assoc (m := ProbComp) _ _ _
    have hba2 : (PFunctor.FreeM.bind (OracleComp.query d) cont >>= h) =
        OracleComp.query d >>= fun u => cont u >>= h :=
      bind_assoc (m := ProbComp) _ _ _
    simp_rw [hba1, hba2, prob_query_bind_unif, mul_left_comm (w _), ← Finset.mul_sum]
    have hcomm : (∑ i : X, w i * ∑ u : Fin (d + 1), Pr[cont u >>= fun v => g v i]) =
        ∑ u : Fin (d + 1), ∑ i : X, w i * Pr[cont u >>= fun v => g v i] :=
      (Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..).trans Finset.sum_comm
    rw [hcomm]
    simp_rw [ih, ← Finset.mul_sum, mul_left_comm c]

/-- Preserve a nonnegatively weighted finite-sum upper bound past a private `ProbComp` bind. -/
public theorem sum_mul_prob_bind_le {X α : Type} [Fintype X]
    (w : X → ℝ) (p : ProbComp α) (g : α → X → ProbComp Bool)
    {Bnd : ℝ} (hpt : ∀ v, ∑ x : X, w x * Pr[g v x] ≤ Bnd) :
    ∑ x : X, w x * Pr[p >>= fun v => g v x] ≤ Bnd := by
  induction p using OracleComp.induction with
  | pure v => exact hpt v
  | query_bind d cont ih =>
    have hba (x : X) :
        (PFunctor.FreeM.bind (OracleComp.query d) cont >>= fun v => g v x) =
          OracleComp.query d >>= fun u => cont u >>= fun v => g v x :=
      bind_assoc (m := ProbComp) _ _ _
    simp_rw [hba, prob_query_bind_unif, mul_left_comm (w _), ← Finset.mul_sum]
    have hcomm : (∑ i : X, w i * ∑ u : Fin (d + 1), Pr[cont u >>= fun v => g v i]) =
        ∑ u : Fin (d + 1), ∑ i : X, w i * Pr[cont u >>= fun v => g v i] :=
      (Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..).trans Finset.sum_comm
    rw [hcomm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ih u)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]

/-- Product-table expectation conditioned on both `fPad` and `fMask` agreeing with `(zP, zT)` on
the cylinder `J`. -/
public noncomputable def cpaCylAvg {N Msg Tag : Type} [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (J : Finset N) (zP : N → Msg) (zT : N → Tag)
    (φ : (N → Msg) → (N → Tag) → ℝ) : ℝ :=
  open scoped Classical in
  ∑ fPad : N → Msg, (uniformOracle N Msg fPad).toReal *
    (if ∀ x ∈ J, fPad x = zP x then
      ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal *
        (if ∀ x ∈ J, fMask x = zT x then φ fPad fMask else 0)
    else 0)

private noncomputable def cpaCylWeight {N Msg Tag : Type} [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (J : Finset N) (zP : N → Msg) (zT : N → Tag) (pm : (N → Msg) × (N → Tag)) : ℝ :=
  open scoped Classical in
  (uniformOracle N Msg pm.1).toReal * (uniformOracle N Tag pm.2).toReal *
    (if (∀ x ∈ J, pm.1 x = zP x) ∧ (∀ x ∈ J, pm.2 x = zT x) then 1 else 0)

private theorem cpaCylAvg_eq_sum_weight {N Msg Tag : Type} [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (J : Finset N) (zP : N → Msg) (zT : N → Tag) (φ : (N → Msg) → (N → Tag) → ℝ) :
    cpaCylAvg J zP zT φ =
      ∑ pm : (N → Msg) × (N → Tag), cpaCylWeight J zP zT pm * φ pm.1 pm.2 := by
  classical
  rw [Fintype.sum_prod_type]
  unfold cpaCylAvg
  refine Finset.sum_congr rfl fun fPad _ => ?_
  by_cases hP : ∀ x ∈ J, fPad x = zP x
  · rw [ite_eq_left hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun fMask _ => ?_
    by_cases hM : ∀ x ∈ J, fMask x = zT x
    · dsimp only [cpaCylWeight]
      rw [ite_eq_left hM, ite_eq_left ⟨hP, hM⟩]
      simp [mul_assoc]
    · dsimp only [cpaCylWeight]
      rw [ite_eq_right hM, ite_eq_right fun h => hM h.2]
      simp
  · rw [ite_eq_right hP, mul_zero]
    exact (Finset.sum_eq_zero fun fMask _ => by
      dsimp only [cpaCylWeight]
      rw [ite_eq_right fun h => hP h.1]
      simp).symm

/-- Evaluate `cpaCylAvg` on a constant function `fun _ _ => c`. -/
public theorem cpaCylAvg_const {N Msg Tag : Type} [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (J : Finset N) (zP : N → Msg) (zT : N → Tag) (c : ℝ) :
    cpaCylAvg J zP zT (fun _ _ => c) =
      (1 / (Fintype.card Msg : ℝ) ^ J.card) * (1 / (Fintype.card Tag : ℝ) ^ J.card) * c := by
  classical
  unfold cpaCylAvg
  simp_rw [sum_uniform_cylinder_const J zT _, sum_uniform_cylinder_const J zP _, mul_assoc]

/-- Unfold `cpaCylAvg` on the empty cylinder `∅`. -/
public theorem cpaCylAvg_empty {N Msg Tag : Type} [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (zP : N → Msg) (zT : N → Tag) (φ : (N → Msg) → (N → Tag) → ℝ) :
    cpaCylAvg ∅ zP zT φ =
      ∑ fPad : N → Msg, (uniformOracle N Msg fPad).toReal *
        ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal * φ fPad fMask := by
  simp [cpaCylAvg]

/-- Commute `cpaCylAvg` past a private `ProbComp` bind. -/
public theorem cpaCylAvg_sample_eq {N Msg Tag α : Type} [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (J : Finset N) (zP : N → Msg) (zT : N → Tag) (p : ProbComp α)
    (g : α → (N → Msg) → (N → Tag) → ProbComp Bool) (h : α → ProbComp Bool) {c : ℝ}
    (hpt : ∀ v, cpaCylAvg J zP zT (fun fPad fMask => Pr[g v fPad fMask]) = c * Pr[h v]) :
    cpaCylAvg J zP zT (fun fPad fMask => Pr[p >>= fun v => g v fPad fMask]) = c * Pr[p >>= h] := by
  simp_rw [cpaCylAvg_eq_sum_weight] at hpt ⊢
  exact sum_mul_prob_bind_eq (cpaCylWeight J zP zT) p (fun v pm => g v pm.1 pm.2) h hpt

private theorem cpaCylAvg_split_fresh {N Msg Tag : Type} [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype Tag] [Nonempty Tag]
    (J : Finset N) (zP : N → Msg) (zT : N → Tag) {iv : N} (hiv : iv ∉ J)
    (φ : Msg → Tag → (N → Msg) → (N → Tag) → ℝ) :
    cpaCylAvg J zP zT (fun fPad fMask => φ (fPad iv) (fMask iv) fPad fMask) =
      ∑ uP : Msg, ∑ uT : Tag,
        cpaCylAvg (insert iv J) (Function.update zP iv uP) (Function.update zT iv uT)
          (φ uP uT) := by
  classical
  unfold cpaCylAvg
  rw [sum_uniform_cylinder_split J zP hiv]
  refine Finset.sum_congr rfl fun uP _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun fPad _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases hP : ∀ x ∈ insert iv J, fPad x = Function.update zP iv uP x
  · have hfiv : fPad iv = uP := by simpa using hP iv (Finset.mem_insert_self _ _)
    rw [ite_eq_left hP, sum_uniform_cylinder_split J zT hiv]
    refine Finset.sum_congr rfl fun uT _ => ?_
    rw [ite_eq_left hP]
    refine Finset.sum_congr rfl fun fMask _ => ?_
    by_cases hTm : ∀ x ∈ insert iv J, fMask x = Function.update zT iv uT x
    · have hmiv : fMask iv = uT := by simpa using hTm iv (Finset.mem_insert_self _ _)
      dsimp only
      rw [ite_eq_left hTm, ite_eq_left hTm, hfiv, hmiv]
    · rw [ite_eq_right hTm, ite_eq_right hTm]
  · rw [ite_eq_right hP]
    symm
    exact Finset.sum_eq_zero fun uT _ => ite_eq_right hP

/-- Split a product-table cylinder `cpaCylAvg` at a fresh coordinate `iv not in J`, shift the
one-time-pad body `m + fPad iv` and tag `s c + fMask iv` via additive group bijections, and
recombine into uniform draws over `Msg` and `Tag`. -/
public theorem cpaCylAvg_fresh_shift_eq {N Msg Tag : Type}
    [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [AddCommGroup Msg]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    (J : Finset N) (zP : N → Msg) (zT : N → Tag) {iv : N} (hiv : iv ∉ J)
    (m : Msg) (s : Msg → Tag)
    (F : Msg → Tag → (N → Msg) → (N → Tag) → ProbComp Bool)
    (G : Msg → Tag → ProbComp Bool)
    (hsplit : ∀ uP uT,
      cpaCylAvg (insert iv J) (Function.update zP iv uP) (Function.update zT iv uT)
        (fun fPad fMask => Pr[F (m + uP) (s (m + uP) + uT) fPad fMask]) =
        (1 / (Fintype.card Msg : ℝ) ^ (insert iv J).card) *
          (1 / (Fintype.card Tag : ℝ) ^ (insert iv J).card) *
          Pr[G (m + uP) (s (m + uP) + uT)]) :
    cpaCylAvg J zP zT (fun fPad fMask =>
      let c := m + fPad iv
      Pr[F c (s c + fMask iv) fPad fMask]) =
      (1 / (Fintype.card Msg : ℝ) ^ J.card) * (1 / (Fintype.card Tag : ℝ) ^ J.card) *
        Pr[ProbComp.uniform Msg >>= fun c => ProbComp.uniform Tag >>= fun t => G c t] := by
  have hM : (Fintype.card Msg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT : (Fintype.card Tag : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cpaCylAvg_split_fresh J zP zT hiv
    (fun uP uT fPad fMask => Pr[F (m + uP) (s (m + uP) + uT) fPad fMask])]
  simp_rw [hsplit, Finset.card_insert_of_notMem hiv, pow_succ, ← Finset.mul_sum]
  have hshiftT (uP : Msg) :
      ∑ uT : Tag, Pr[G (m + uP) (s (m + uP) + uT)] = ∑ t : Tag, Pr[G (m + uP) t] :=
    Equiv.sum_comp (Equiv.addLeft (s (m + uP))) (fun t => Pr[G (m + uP) t])
  have hshiftM :
      ∑ uP : Msg, ∑ uT : Tag, Pr[G (m + uP) (s (m + uP) + uT)] =
        ∑ c : Msg, ∑ t : Tag, Pr[G c t] := by
    simp_rw [hshiftT]
    exact Equiv.sum_comp (Equiv.addLeft m) (fun c => ∑ t : Tag, Pr[G c t])
  rw [hshiftM]
  simp_rw [ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, ← Finset.mul_sum]
  field_simp [hM, hT]

end Cslib.Crypto.AIROM.SaltedPolyAEAD
