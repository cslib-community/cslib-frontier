/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Communication.NIH.Protocol
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.JensenShannon
public import CslibFrontier.Probability.Product
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product-input transcript Hellinger inequality for NIH protocols

This module proves a structural-induction product-input transcript inequality in squared Hellinger
and Jensen–Shannon divergence for deterministic multiparty number-in-hand (NIH) protocols
(`Cslib.Communication.ViewProtocol` under `NIH.view`), a key tool for multi-party `AND` and
disjointness information-cost lower bounds (following the Hellinger cut-and-paste / direct-sum
framework of Bar-Yossef, Jayram, Kumar, and Sivakumar, 2004, and Jayram, 2009):

* `sq_hellingerSq_div_forty_le_sum_hellingerSq`,
  `sq_hellingerSq_div_eighty_le_sum_jensenShannon`: toggling all `k` players simultaneously forces
  the sum of single-coordinate transcript divergences to be at least `(hellingerSq μ₀ μ₁)² / 40`
  (and `/ 80` for Jensen–Shannon divergence, via
  `Cslib.Probability.PMF.half_hellingerSq_le_jensenShannon`). Neither theorem assumes a specific
  correctness predicate for `AND` or derives a communication-cost bound directly.
-/

public section

namespace Cslib.Communication.NIH

open Cslib Cslib.Probability Cslib.Probability.PMF Finset
open scoped ENNReal

section MultiPartyHellinger

variable {k : ℕ} {X : Fin k → Type*} [∀ j, Finite (X j)] {Z : Type*}

/-- Leaf distribution of an NIH protocol `p` when players hold independent inputs drawn from
`ν : ∀ j, PMF (X j)`. -/
noncomputable def leafDist (p : ViewProtocol X Z) (ν : ∀ j, PMF (X j)) :
    PMF (Fin p.leafCount) :=
  (Cslib.Probability.PMF.pi ν).map (p.leaf view)

theorem leafDist_eq (p : ViewProtocol X Z) (ν : ∀ j, PMF (X j)) :
    leafDist p ν = (Cslib.Probability.PMF.pi ν).map (p.leaf view) := by
  rw [leafDist]

/-- Conditioning a finite PMF `μ` on a Boolean event `send a = b` (returning `μ` when the event
has zero probability). -/
private noncomputable def condBool {α : Type*} (μ : PMF α) (send : α → Bool) (b : Bool) : PMF α :=
  conditionalSnd (μ.map fun a ↦ (send a, a)) b

/-- Branch probability `Pr_{a ~ μ}[send a = b]` as a nonnegative real. -/
private noncomputable def branchProb {α : Type*} (μ : PMF α) (send : α → Bool) (b : Bool) : ℝ :=
  ((μ.map send) b).toReal

private theorem branchProb_nonneg {α : Type*} (μ : PMF α) (send : α → Bool) (b : Bool) :
    0 ≤ branchProb μ send b :=
  ENNReal.toReal_nonneg

private theorem branchProb_false_add_true {α : Type*} (μ : PMF α) (send : α → Bool) :
    branchProb μ send false + branchProb μ send true = 1 := by
  have hsum := sum_toReal (μ.map send)
  simpa [branchProb, Fintype.sum_bool, add_comm] using hsum

/-- Product `∏ j, w j` of a weight vector (`P₀ = ∏ w₀`, `P₁ = ∏ w₁` at a node). -/
private def prodW (w : Fin k → ℝ) : ℝ := ∏ j : Fin k, w j

private theorem prodW_nonneg {w : Fin k → ℝ} (hw : ∀ j, 0 ≤ w j) : 0 ≤ prodW w :=
  Finset.prod_nonneg fun j _ ↦ hw j

/-- Replacing one weight factors it out of the product. -/
private theorem prodW_update (w : Fin k → ℝ) (r : Fin k) (x : ℝ) :
    prodW (Function.update w r x) = x * ∏ j ∈ univ.erase r, w j := by
  classical
  rw [prodW, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r), Function.update_self]
  exact congrArg _ <| Finset.prod_congr rfl fun j hj ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _

private theorem prodW_eq_mul_erase (w : Fin k → ℝ) (r : Fin k) :
    prodW w = w r * ∏ j ∈ univ.erase r, w j := by
  rw [← prodW_update, Function.update_eq_self]

/-- Conditioning on `send (x s) = b` in a product distribution `pi ν` only modifies player `s`'s
marginal `ν s` to `condBool (ν s) send b`. -/
private theorem pi_apply_eq_branch_mul_cond (ν : ∀ j, PMF (X j)) (s : Fin k)
    (send : X s → Bool) (b : Bool) (x : ∀ j, X j) :
    (if send (x s) = b then (Cslib.Probability.PMF.pi ν x).toReal else 0) =
      branchProb (ν s) send b *
        (Cslib.Probability.PMF.pi (Function.update ν s (condBool (ν s) send b)) x).toReal := by
  classical
  have hcond : (if send (x s) = b then (ν s (x s)).toReal else 0) =
      branchProb (ν s) send b * (condBool (ν s) send b (x s)).toReal := by
    have h := marginal_mul_conditionalSnd ((ν s).map fun a ↦ (send a, a)) b (x s)
    rw [map_fst_map_prodMk, PMF.map_apply (fun a ↦ (send a, a)),
      tsum_eq_single (x s) fun a ha ↦ by simp [Ne.symm ha]] at h
    rw [branchProb, condBool, ← ENNReal.toReal_mul, h]
    split_ifs <;> simp_all
  have hpi (ν' : ∀ j, PMF (X j)) :
      (Cslib.Probability.PMF.pi ν' x).toReal = prodW fun j ↦ (ν' j (x j)).toReal := by
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, prodW]
  rw [hpi, hpi, funext (Function.apply_update (fun j (μ : PMF (X j)) ↦ (μ (x j)).toReal) ν s _),
    prodW_update, prodW_eq_mul_erase _ s, ← ite_zero_mul, hcond, mul_assoc]

private theorem leafDist_speak_branch (s : Fin k) (send : X s → Bool)
    (p₀ p₁ : ViewProtocol X Z) (ν : ∀ j, PMF (X j))
    (b : Bool) (pb : ViewProtocol X Z)
    (inj : Fin pb.leafCount → Fin (p₀.leafCount + p₁.leafCount))
    (hinj : ∀ (x : ∀ j, X j) (ℓ : Fin pb.leafCount),
      inj ℓ = ViewProtocol.leaf view (.speak s send p₀ p₁) x ↔
        send (x s) = b ∧ pb.leaf view x = ℓ)
    (ℓ : Fin pb.leafCount) :
    (leafDist (.speak s send p₀ p₁) ν (inj ℓ)).toReal =
      branchProb (ν s) send b *
        (leafDist pb (Function.update ν s (condBool (ν s) send b)) ℓ).toReal := by
  have : ∀ j, Fintype (X j) := fun j ↦ Fintype.ofFinite (X j)
  refine (map_apply_toReal _ _ _).trans ?_
  rw [leafDist, map_apply_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with h hl hl
  · rw [← pi_apply_eq_branch_mul_cond, ite_eq_left ((hinj x ℓ).1 h).1]
  · exact absurd ((hinj x ℓ).1 h).2.symm hl
  · rw [← pi_apply_eq_branch_mul_cond, ite_eq_right fun hs ↦ h ((hinj x ℓ).2 ⟨hs, hl.symm⟩)]
  · rw [mul_zero]

/-- Leaf mass at a `speak` node splits cleanly across the left (`castAdd`) and right (`natAdd`)
children by weighting with `branchProb (ν s) send false / true`. -/
private theorem leafDist_speak_castAdd (s : Fin k) (send : X s → Bool)
    (p₀ p₁ : ViewProtocol X Z) (ν : ∀ j, PMF (X j)) (ℓ : Fin p₀.leafCount) :
    (leafDist (.speak s send p₀ p₁) ν
        (Fin.castAdd p₁.leafCount ℓ)).toReal =
      branchProb (ν s) send false *
        (leafDist p₀ (Function.update ν s (condBool (ν s) send false)) ℓ).toReal :=
  leafDist_speak_branch s send p₀ p₁ ν false p₀ (Fin.castAdd p₁.leafCount) (fun x ℓ ↦ by
    rw [ViewProtocol.leaf_speak, view_apply]
    cases send (x s) <;> simp [Fin.castAdd_ne_natAdd, eq_comm]) ℓ

private theorem leafDist_speak_natAdd (s : Fin k) (send : X s → Bool)
    (p₀ p₁ : ViewProtocol X Z) (ν : ∀ j, PMF (X j)) (ℓ : Fin p₁.leafCount) :
    (leafDist (.speak s send p₀ p₁) ν
        (Fin.natAdd p₀.leafCount ℓ)).toReal =
      branchProb (ν s) send true *
        (leafDist p₁ (Function.update ν s (condBool (ν s) send true)) ℓ).toReal :=
  leafDist_speak_branch s send p₀ p₁ ν true p₁ (Fin.natAdd p₀.leafCount) (fun x ℓ ↦ by
    rw [ViewProtocol.leaf_speak, view_apply]
    cases send (x s) <;> simp [(Fin.castAdd_ne_natAdd _ _).symm, eq_comm]) ℓ

/-- Marginals on branch `b` of a `speak s send` node: player `s`'s marginal is conditioned on
sending `b`. -/
private noncomputable def childν (s : Fin k) (send : X s → Bool) (ν : ∀ j, PMF (X j))
    (b : Bool) : ∀ j, PMF (X j) :=
  Function.update ν s (condBool (ν s) send b)

omit [∀ j, Finite (X j)] in
/-- Passing to a branch commutes with swapping in player `r`'s alternative marginal. -/
private theorem childν_update (s : Fin k) (send : X s → Bool) (ν₀ ν₁ : ∀ j, PMF (X j))
    (b : Bool) (r : Fin k) :
    Function.update (childν s send ν₀ b) r (childν s send ν₁ b r) =
      childν s send (Function.update ν₀ r (ν₁ r)) b := by
  rcases eq_or_ne r s with rfl | h
  · simp only [childν, Function.update_idem, Function.update_self]
  · simp only [childν, Function.update_of_ne h, Function.update_of_ne h.symm,
      Function.update_comm h.symm]

/-- One-bit Bhattacharyya gap `1 - ∑_b √(Pr_μ[send = b] Pr_ν[send = b])` of a message `send`. -/
private noncomputable def bitGap {α : Type*} (μ ν : PMF α) (send : α → Bool) : ℝ :=
  1 - Real.sqrt (branchProb μ send false * branchProb ν send false) -
    Real.sqrt (branchProb μ send true * branchProb ν send true)

private theorem bitGap_self {α : Type*} (μ : PMF α) (send : α → Bool) : bitGap μ μ send = 0 := by
  rw [bitGap, Real.sqrt_mul_self (branchProb_nonneg _ _ _),
    Real.sqrt_mul_self (branchProb_nonneg _ _ _), ← branchProb_false_add_true μ send]
  ring

private theorem bitGap_nonneg {α : Type*} (μ ν : PMF α) (send : α → Bool) :
    0 ≤ bitGap μ ν send := by
  unfold bitGap
  linarith [sqrt_mul_le_add_div_two (branchProb_nonneg μ send false)
      (branchProb_nonneg ν send false),
    sqrt_mul_le_add_div_two (branchProb_nonneg μ send true) (branchProb_nonneg ν send true),
    branchProb_false_add_true μ send, branchProb_false_add_true ν send]

private theorem sqrt_mul_mul_mul {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (x y : ℝ) :
    Real.sqrt (P * x * (Q * y)) = Real.sqrt (P * Q) * Real.sqrt (x * y) := by
  rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg hP hQ)]

/-- Bhattacharyya coefficient of `leafDist` splits across the two children of a `speak` node. -/
private theorem bhattacharyya_leafDist_speak (s : Fin k) (send : X s → Bool)
    (p₀ p₁ : ViewProtocol X Z) (μ ν : ∀ j, PMF (X j)) :
    bhattacharyya (leafDist (.speak s send p₀ p₁) μ)
        (leafDist (.speak s send p₀ p₁) ν) =
      Real.sqrt (branchProb (μ s) send false * branchProb (ν s) send false) *
        bhattacharyya (leafDist p₀ (childν s send μ false)) (leafDist p₀ (childν s send ν false)) +
      Real.sqrt (branchProb (μ s) send true * branchProb (ν s) send true) *
        bhattacharyya (leafDist p₁ (childν s send μ true))
          (leafDist p₁ (childν s send ν true)) := by
  rw [bhattacharyya_eq_sum, bhattacharyya_eq_sum, bhattacharyya_eq_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine (Fin.sum_univ_add _).trans (congrArg₂ (· + ·) ?_ ?_) <;>
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  · rw [leafDist_speak_castAdd, leafDist_speak_castAdd]
    exact sqrt_mul_mul_mul (branchProb_nonneg _ _ _) (branchProb_nonneg _ _ _) _ _
  · rw [leafDist_speak_natAdd, leafDist_speak_natAdd]
    exact sqrt_mul_mul_mul (branchProb_nonneg _ _ _) (branchProb_nonneg _ _ _) _ _

/-- One `speak` step of a weighted Bhattacharyya gap: the root gap splits into the one-bit gap of
the speaker's message plus the two children's weighted gaps. -/
private theorem sqrt_mul_one_sub_bhattacharyya_speak (s : Fin k) (send : X s → Bool)
    (p₀ p₁ : ViewProtocol X Z) (μ ν : ∀ j, PMF (X j)) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    Real.sqrt (P * Q) *
        (1 - bhattacharyya (leafDist (.speak s send p₀ p₁) μ) (leafDist (.speak s send p₀ p₁) ν)) =
      Real.sqrt (P * Q) * bitGap (μ s) (ν s) send +
        Real.sqrt (P * branchProb (μ s) send false * (Q * branchProb (ν s) send false)) *
          (1 - bhattacharyya (leafDist p₀ (childν s send μ false))
            (leafDist p₀ (childν s send ν false))) +
        Real.sqrt (P * branchProb (μ s) send true * (Q * branchProb (ν s) send true)) *
          (1 - bhattacharyya (leafDist p₁ (childν s send μ true))
            (leafDist p₁ (childν s send ν true))) := by
  rw [bhattacharyya_leafDist_speak, bitGap, sqrt_mul_mul_mul hP hQ, sqrt_mul_mul_mul hP hQ]
  ring

/-- `P_r = w₁ r * ∏_{j ≠ r} w₀`: the product of `w₀` with coordinate `r` taken from `w₁`. -/
private def prodAt (w₀ w₁ : Fin k → ℝ) (r : Fin k) : ℝ :=
  prodW (Function.update w₀ r (w₁ r))

private theorem prodAt_nonneg {w₀ w₁ : Fin k → ℝ} (h₀ : ∀ j, 0 ≤ w₀ j) (h₁ : ∀ j, 0 ≤ w₁ j)
    (r : Fin k) : 0 ≤ prodAt w₀ w₁ r :=
  prodW_nonneg ((Function.forall_update_iff _ fun _ x ↦ 0 ≤ x).2 ⟨h₁ r, fun j _ ↦ h₀ j⟩)

/-- Weights on branch `b` of a `speak s send` node: player `s`'s weight is multiplied by the
probability `branchProb (ν s) send b` that its message is `b`. -/
private noncomputable def childW (s : Fin k) (send : X s → Bool) (w : Fin k → ℝ)
    (ν : ∀ j, PMF (X j)) (b : Bool) : Fin k → ℝ :=
  Function.update w s (w s * branchProb (ν s) send b)

omit [∀ j, Finite (X j)] in
private theorem childW_nonneg (s : Fin k) (send : X s → Bool) {w : Fin k → ℝ}
    (hw : ∀ j, 0 ≤ w j) (ν : ∀ j, PMF (X j)) (b : Bool) : ∀ j, 0 ≤ childW s send w ν b j :=
  (Function.forall_update_iff _ fun _ x ↦ 0 ≤ x).2
    ⟨mul_nonneg (hw s) (branchProb_nonneg _ _ _), fun j _ ↦ hw j⟩

omit [∀ j, Finite (X j)] in
private theorem prodW_childW (s : Fin k) (send : X s → Bool) (w : Fin k → ℝ)
    (ν : ∀ j, PMF (X j)) (b : Bool) :
    prodW (childW s send w ν b) = prodW w * branchProb (ν s) send b := by
  rw [childW, prodW_update, prodW_eq_mul_erase w s]; ring

omit [∀ j, Finite (X j)] in
/-- Passing to a branch commutes with swapping in player `r`'s alternative weight. -/
private theorem prodAt_childW (s : Fin k) (send : X s → Bool) (w₀ w₁ : Fin k → ℝ)
    (ν₀ ν₁ : ∀ j, PMF (X j)) (b : Bool) (r : Fin k) :
    prodAt (childW s send w₀ ν₀ b) (childW s send w₁ ν₁ b) r =
      prodAt w₀ w₁ r * branchProb (Function.update ν₀ r (ν₁ r) s) send b := by
  rw [prodAt, prodAt, ← prodW_childW s send _ (Function.update ν₀ r (ν₁ r))]
  rcases eq_or_ne r s with rfl | h
  · simp only [childW, Function.update_idem, Function.update_self]
  · simp only [childW, Function.update_of_ne h, Function.update_of_ne h.symm,
      Function.update_comm h.symm]

/-- Node-level Hellinger term `(x + y) / 2 - √(x y)`. -/
private noncomputable def nodeTerm (x y : ℝ) : ℝ := (x + y) / 2 - Real.sqrt (x * y)

private theorem nodeTerm_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ nodeTerm x y :=
  sub_nonneg.2 (sqrt_mul_le_add_div_two hx hy)

private theorem div_eight_le_nodeTerm {x y : ℝ} (hy : 0 ≤ y) (h : 4 * y ≤ x) :
    x / 8 ≤ nodeTerm x y := by
  have hx : 0 ≤ x := by linarith
  have h2 : 2 * Real.sqrt y ≤ Real.sqrt x :=
    (Real.le_sqrt (by positivity) hx).2 (by rw [mul_pow, Real.sq_sqrt hy]; linarith)
  rw [nodeTerm, Real.sqrt_mul hx]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg y]

/-- Splitting both arguments of `nodeTerm` along the two branches of a message adds the weighted
one-bit gap. -/
private theorem nodeTerm_branch {α : Type*} (μ ν : PMF α) (send : α → Bool) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    nodeTerm (P * branchProb μ send false) (Q * branchProb ν send false) +
        nodeTerm (P * branchProb μ send true) (Q * branchProb ν send true) =
      nodeTerm P Q + Real.sqrt (P * Q) * bitGap μ ν send := by
  rw [nodeTerm, nodeTerm, nodeTerm, bitGap, sqrt_mul_mul_mul hP hQ, sqrt_mul_mul_mul hP hQ]
  linear_combination (P / 2) * branchProb_false_add_true μ send +
    (Q / 2) * branchProb_false_add_true ν send

/-- Node-level Hellinger accumulation `∑ r, ((P₀ + P_r) / 2 - √(P₀ P_r))`. -/
private noncomputable def nodeH (w₀ w₁ : Fin k → ℝ) : ℝ :=
  ∑ r : Fin k, nodeTerm (prodW w₀) (prodAt w₀ w₁ r)

/-- Subtree Hellinger accumulation `∑ r, √(P₀ P_r) * h²(μ_{e₀}, μ_{e_r})`. -/
private noncomputable def treeH (p : ViewProtocol X Z) (w₀ w₁ : Fin k → ℝ)
    (ν₀ ν₁ : ∀ j, PMF (X j)) : ℝ :=
  ∑ r : Fin k, Real.sqrt (prodW w₀ * prodAt w₀ w₁ r) *
    (1 - bhattacharyya (leafDist p ν₀) (leafDist p (Function.update ν₀ r (ν₁ r))))

private theorem nodeH_nonneg {w₀ w₁ : Fin k → ℝ} (h₀ : ∀ j, 0 ≤ w₀ j) (h₁ : ∀ j, 0 ≤ w₁ j) :
    0 ≤ nodeH w₀ w₁ :=
  Finset.sum_nonneg fun r _ ↦ nodeTerm_nonneg (prodW_nonneg h₀) (prodAt_nonneg h₀ h₁ r)

private theorem treeH_nonneg (p : ViewProtocol X Z) (w₀ w₁ : Fin k → ℝ)
    (ν₀ ν₁ : ∀ j, PMF (X j)) :
    0 ≤ treeH p w₀ w₁ ν₀ ν₁ :=
  Finset.sum_nonneg fun _r _ ↦
    mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (bhattacharyya_le_one _ _))

omit [∀ j, Finite (X j)] in
/-- Swapping in player `r`'s alternative marginal changes the speaker's message law only for
`r = s`. -/
private theorem sum_sqrt_mul_bitGap (s : Fin k) (send : X s → Bool) (w₀ w₁ : Fin k → ℝ)
    (ν₀ ν₁ : ∀ j, PMF (X j)) :
    ∑ r : Fin k, Real.sqrt (prodW w₀ * prodAt w₀ w₁ r) *
        bitGap (ν₀ s) (Function.update ν₀ r (ν₁ r) s) send =
      Real.sqrt (prodW w₀ * prodAt w₀ w₁ s) * bitGap (ν₀ s) (ν₁ s) send := by
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun r _ hr ↦ by
    rw [Function.update_of_ne hr.symm, bitGap_self, mul_zero], Function.update_self]

omit [∀ j, Finite (X j)] in
private theorem nodeH_childW (s : Fin k) (send : X s → Bool) {w₀ w₁ : Fin k → ℝ}
    (h₀ : ∀ j, 0 ≤ w₀ j) (h₁ : ∀ j, 0 ≤ w₁ j) (ν₀ ν₁ : ∀ j, PMF (X j)) :
    nodeH (childW s send w₀ ν₀ false) (childW s send w₁ ν₁ false) +
        nodeH (childW s send w₀ ν₀ true) (childW s send w₁ ν₁ true) =
      nodeH w₀ w₁ + Real.sqrt (prodW w₀ * prodAt w₀ w₁ s) * bitGap (ν₀ s) (ν₁ s) send := by
  unfold nodeH
  rw [← Finset.sum_add_distrib, ← sum_sqrt_mul_bitGap s send w₀ w₁ ν₀ ν₁,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [prodW_childW, prodAt_childW]
  exact nodeTerm_branch _ _ _ (prodW_nonneg h₀) (prodAt_nonneg h₀ h₁ r)

private theorem treeH_speak (s : Fin k) (send : X s → Bool) (p₀ p₁ : ViewProtocol X Z)
    {w₀ w₁ : Fin k → ℝ} (h₀ : ∀ j, 0 ≤ w₀ j) (h₁ : ∀ j, 0 ≤ w₁ j) (ν₀ ν₁ : ∀ j, PMF (X j)) :
    treeH (.speak s send p₀ p₁) w₀ w₁ ν₀ ν₁ =
      Real.sqrt (prodW w₀ * prodAt w₀ w₁ s) * bitGap (ν₀ s) (ν₁ s) send +
        treeH p₀ (childW s send w₀ ν₀ false) (childW s send w₁ ν₁ false)
          (childν s send ν₀ false) (childν s send ν₁ false) +
        treeH p₁ (childW s send w₀ ν₀ true) (childW s send w₁ ν₁ true)
          (childν s send ν₀ true) (childν s send ν₁ true) := by
  unfold treeH
  rw [← sum_sqrt_mul_bitGap s send w₀ w₁ ν₀ ν₁, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [prodW_childW, prodAt_childW, childν_update]
  exact sqrt_mul_one_sub_bhattacharyya_speak s send p₀ p₁ _ _ (prodW_nonneg h₀)
    (prodAt_nonneg h₀ h₁ r)
/-- Key inductive stopping-time inequality on any NIH protocol tree `p` with nonnegative party
weights `w₀, w₁` and threshold `M ≥ 1`:
`√(P₀ P₁) · h²(μ_0, μ_1) ≤ P₁ / M + 8 M · nodeH(w₀, w₁) + 10 M · treeH(p, w₀, w₁, ν₀, ν₁)`. -/
private theorem stopping_hellinger_aux (M : ℝ) (hM : 1 ≤ M) :
    ∀ (p : ViewProtocol X Z) (w₀ w₁ : Fin k → ℝ) (_h₀ : ∀ j, 0 ≤ w₀ j) (_h₁ : ∀ j, 0 ≤ w₁ j)
      (ν₀ ν₁ : ∀ j, PMF (X j)),
      Real.sqrt (prodW w₀ * prodW w₁) *
          (1 - bhattacharyya (leafDist p ν₀) (leafDist p ν₁)) ≤
        prodW w₁ / M + 8 * M * nodeH w₀ w₁ + 10 * M * treeH p w₀ w₁ ν₀ ν₁
  | .output z, w₀, w₁, h₀, h₁, ν₀, ν₁ => by
    have hleaf (ν : ∀ j, PMF (X j)) :
        leafDist (.output z : ViewProtocol X Z) ν = PMF.pure ⟨0, Nat.one_pos⟩ := by
      rw [leafDist, show ViewProtocol.leaf view (.output z : ViewProtocol X Z) =
          fun _ ↦ ⟨0, Nat.one_pos⟩ from funext (ViewProtocol.leaf_output view z)]
      exact PMF.map_const _ _
    rw [hleaf, hleaf, bhattacharyya_self, sub_self, mul_zero]
    have := prodW_nonneg h₁
    have := nodeH_nonneg h₀ h₁
    have := treeH_nonneg (.output z) w₀ w₁ ν₀ ν₁
    positivity
  | .speak s send (p₀ : ViewProtocol X Z) (p₁ : ViewProtocol X Z), w₀, w₁, h₀, h₁, ν₀, ν₁ => by
    have hP₀ := prodW_nonneg h₀
    have hP₁ := prodW_nonneg h₁
    have hdiv : 0 ≤ prodW w₁ / M := by positivity
    have hMnode := mul_nonneg (zero_le_one.trans hM) (nodeH_nonneg h₀ h₁)
    have hMtree := mul_nonneg (zero_le_one.trans hM)
      (treeH_nonneg (.speak s send p₀ p₁) w₀ w₁ ν₀ ν₁)
    -- In the stopped cases the gap is bounded by `√(P₀ P₁)` alone.
    have hgap : Real.sqrt (prodW w₀ * prodW w₁) * (1 - bhattacharyya
        (leafDist (.speak s send p₀ p₁) ν₀) (leafDist (.speak s send p₀ p₁) ν₁)) ≤
          Real.sqrt (prodW w₀ * prodW w₁) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) (sub_le_self _ (bhattacharyya_nonneg _ _))
    -- Stopping case 1: `M^2 * P₀ ≤ P₁` (this includes `P₀ = 0`).
    by_cases hS1 : M ^ 2 * prodW w₀ ≤ prodW w₁
    · have hsq : Real.sqrt (prodW w₀ * prodW w₁) ≤ prodW w₁ / M :=
        Real.sqrt_le_iff.2 ⟨hdiv, by rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith⟩
      linarith
    push Not at hS1
    -- Stopping case 2: `∃ r, 4 * w₁ r ≤ w₀ r`, so `P₀ / 8 ≤ nodeH`.
    by_cases hS2 : ∃ r : Fin k, 4 * w₁ r ≤ w₀ r
    · obtain ⟨r, hr⟩ := hS2
      have hQr : 4 * prodAt w₀ w₁ r ≤ prodW w₀ := by
        rw [prodAt, prodW_update, prodW_eq_mul_erase w₀ r, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hr (Finset.prod_nonneg fun j _ ↦ h₀ j)
      have hnode_ge : prodW w₀ / 8 ≤ nodeH w₀ w₁ :=
        (div_eight_le_nodeTerm (prodAt_nonneg h₀ h₁ r) hQr).trans <|
          Finset.single_le_sum (f := fun r ↦ nodeTerm (prodW w₀) (prodAt w₀ w₁ r))
            (fun j _ ↦ nodeTerm_nonneg hP₀ (prodAt_nonneg h₀ h₁ j)) (Finset.mem_univ r)
      have hsq : Real.sqrt (prodW w₀ * prodW w₁) ≤ M * prodW w₀ :=
        Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      linarith [mul_le_mul_of_nonneg_left hnode_ge (zero_le_one.trans hM)]
    -- Non-stopped internal node: recurse on both children `p₀` and `p₁`.
    push Not at hS2
    have hQs : prodW w₀ < 4 * prodAt w₀ w₁ s := by
      have hpos : 0 < prodW w₀ := by nlinarith [sq_nonneg M]
      rw [prodW_eq_mul_erase w₀ s] at hpos ⊢
      rw [prodAt, prodW_update, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (hS2 s) (pos_of_mul_pos_right hpos (h₀ s))
    -- One-step comparison: `√(P₀ P₁) ≤ 2 M * √(P₀ P_s)` since neither stopping rule fired.
    have hcoeff : Real.sqrt (prodW w₀ * prodW w₁) ≤
        2 * M * Real.sqrt (prodW w₀ * prodAt w₀ w₁ s) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hP₀ (prodAt_nonneg h₀ h₁ s))]
        nlinarith [mul_le_mul_of_nonneg_left hS1.le hP₀,
          mul_le_mul_of_nonneg_left hQs.le (by positivity : 0 ≤ M ^ 2 * prodW w₀)]⟩
    have ih₀ := stopping_hellinger_aux M hM p₀ _ _ (childW_nonneg s send h₀ ν₀ false)
      (childW_nonneg s send h₁ ν₁ false) (childν s send ν₀ false) (childν s send ν₁ false)
    have ih₁ := stopping_hellinger_aux M hM p₁ _ _ (childW_nonneg s send h₀ ν₀ true)
      (childW_nonneg s send h₁ ν₁ true) (childν s send ν₀ true) (childν s send ν₁ true)
    simp only [prodW_childW] at ih₀ ih₁
    -- The root gap is `√(P₀ P₁) · bitGap` plus the children's gaps; passing to the children adds
    -- `Δ = √(P₀ P_s) · bitGap` to `nodeH` and removes it from `treeH`, and `2 M + 8 M ≤ 10 M`.
    rw [sqrt_mul_one_sub_bhattacharyya_speak s send p₀ p₁ ν₀ ν₁ hP₀ hP₁]
    linear_combination ih₀ + ih₁ + mul_le_mul_of_nonneg_right hcoeff (bitGap_nonneg _ _ send) +
      8 * M * nodeH_childW s send h₀ h₁ ν₀ ν₁ - 10 * M * treeH_speak s send p₀ p₁ h₀ h₁ ν₀ ν₁ +
      (prodW w₁ / M) * branchProb_false_add_true (ν₁ s) send

/-- **Stopping-time Hellinger bound (parameterized form)**: for any `M ≥ 1` and any deterministic
`k`-party NIH protocol `p` with independent input distributions `ν₀, ν₁`,
`hellingerSq μ_0 μ_1 ≤ 1 / M + 10 * M * ∑ j, hellingerSq μ_0 μ_j`. -/
theorem hellingerSq_all_le_inv_add_sum (p : ViewProtocol X Z) (ν₀ ν₁ : ∀ j : Fin k, PMF (X j))
    {M : ℝ} (hM : 1 ≤ M) :
    hellingerSq (leafDist p ν₀) (leafDist p ν₁) ≤
      1 / M + 10 * M * ∑ j : Fin k, hellingerSq (leafDist p ν₀)
        (leafDist p (Function.update ν₀ j (ν₁ j))) := by
  have h := stopping_hellinger_aux M hM p (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) ν₀ ν₁
  have hP0 : prodW (fun _ : Fin k ↦ (1 : ℝ)) = 1 := by simp [prodW]
  have hPat (r : Fin k) : prodAt (fun _ : Fin k ↦ (1 : ℝ)) (fun _ ↦ 1) r = 1 := by
    simp [prodAt, prodW]
  have hnode : nodeH (fun _ : Fin k ↦ (1 : ℝ)) (fun _ ↦ 1) = 0 := by
    simp [nodeH, nodeTerm, hP0, hPat]
  have htree : treeH p (fun _ : Fin k ↦ 1) (fun _ ↦ 1) ν₀ ν₁ =
      ∑ r : Fin k, hellingerSq (leafDist p ν₀) (leafDist p (Function.update ν₀ r (ν₁ r))) := by
    simp [treeH, hP0, hPat, hellingerSq_eq_one_sub_bhattacharyya]
  simpa [hP0, hnode, htree, hellingerSq_eq_one_sub_bhattacharyya] using h

/-- **Product-input transcript Hellinger inequality** (a tool for multi-party `AND` lower
bounds): for any deterministic `k`-party NIH protocol `p` and two families of product marginals
`ν₀, ν₁`, `(hellingerSq μ_0 μ_1)^2 / 40 ≤ ∑ j, hellingerSq μ_0 μ_j`. -/
theorem sq_hellingerSq_div_forty_le_sum_hellingerSq (p : ViewProtocol X Z)
    (ν₀ ν₁ : ∀ j : Fin k, PMF (X j)) :
    hellingerSq (leafDist p ν₀) (leafDist p ν₁) ^ 2 / 40 ≤
      ∑ j : Fin k, hellingerSq (leafDist p ν₀) (leafDist p (Function.update ν₀ j (ν₁ j))) := by
  set h := hellingerSq (leafDist p ν₀) (leafDist p ν₁)
  set S := ∑ j : Fin k, hellingerSq (leafDist p ν₀) (leafDist p (Function.update ν₀ j (ν₁ j)))
  have hh0 : 0 ≤ h := hellingerSq_nonneg _ _
  have hh1 : h ≤ 1 := hellingerSq_le_one _ _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ hellingerSq_nonneg _ _
  rcases eq_or_lt_of_le hh0 with h0 | hpos
  · rw [← h0]; simpa using hS0
  have hM : 1 ≤ 2 / h := by
    rw [le_div_iff₀ hpos]; linarith
  have hbound := hellingerSq_all_le_inv_add_sum p ν₀ ν₁ hM
  have hinv : 1 / (2 / h) = h / 2 := by field_simp [hpos.ne']
  rw [hinv] at hbound
  have hhalf : h / 2 ≤ 10 * (2 / h) * S := by linarith
  have hmul := mul_le_mul_of_nonneg_left hhalf hpos.le
  have hlhs : h * (h / 2) = h ^ 2 / 2 := by ring
  have hrhs : h * (10 * (2 / h) * S) = 20 * S := by field_simp [hpos.ne']; ring
  linarith

/-- **Product-input transcript Jensen–Shannon inequality** (a tool for multi-party `AND` lower
bounds): combining `sq_hellingerSq_div_forty_le_sum_hellingerSq` with
`half_hellingerSq_le_jensenShannon` gives
`(hellingerSq μ_0 μ_1)^2 / 80 ≤ ∑ j, jensenShannon μ_0 μ_j`. -/
theorem sq_hellingerSq_div_eighty_le_sum_jensenShannon (p : ViewProtocol X Z)
    (ν₀ ν₁ : ∀ j : Fin k, PMF (X j)) :
    hellingerSq (leafDist p ν₀) (leafDist p ν₁) ^ 2 / 80 ≤
      ∑ j : Fin k, jensenShannon (leafDist p ν₀) (leafDist p (Function.update ν₀ j (ν₁ j))) := by
  have h1 := sq_hellingerSq_div_forty_le_sum_hellingerSq p ν₀ ν₁
  have h2 : (∑ j : Fin k, hellingerSq (leafDist p ν₀)
        (leafDist p (Function.update ν₀ j (ν₁ j)))) / 2 ≤
      ∑ j : Fin k, jensenShannon (leafDist p ν₀) (leafDist p (Function.update ν₀ j (ν₁ j))) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j _ ↦ half_hellingerSq_le_jensenShannon _ _
  linarith

end MultiPartyHellinger


end Cslib.Communication.NIH
