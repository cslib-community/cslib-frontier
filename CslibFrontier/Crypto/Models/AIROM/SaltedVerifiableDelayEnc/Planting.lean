/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.RunProb
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Sequential Chain-Planting and Lazy-Unlocking Engine for Salted Verifiable Delay Encryption

Unconditional pre-depth-`d` oracle decoupling on any unfixed salt slice `a` of a `BitFixingOracle`
`O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P`:

1. `plantChain H a x y` overwrites the `d + 1` pairwise-distinct chain half-coordinates
   `(a, Sum.inl (i, x i.castSucc)).1 := x i.succ` (`i : Fin d`) and
   `(a, Sum.inr (x last)).2 := y` without requiring injectivity of `x` (no collision term).
   For any unfixed salt `a`, `sum_toReal_plantChain_eq` gives the exact marginal law over
   `O.toPMF`.
2. `realStep` and `stubNoYStep` are stateful oracle handlers tracking the unlocked prefix length
   `u : Nat`, coupled via `OracleComp.withLatch` and `chainBad` using
   `ProbOracleComp.identicalUntilBad_withLatch`.
3. `stubBadProb_le` proves by induction on `IsQueryBounded T` (with `u + T <= d`) that the
   probability of latching `chainBad` (querying any step `i > u` with `x = x_i`, or querying
   `Sum.inr x_d` with `u < d`) is at most `T / |X|` (with no factor of `d` and no collision term).
4. `prob_stubNoY_eq_last_le` proves that for `T < d`, any `T`-query program recovers `x_d` under
   `stubNoYStep` with exact probability at most `1 / |X|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.plantChain`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.plantChain_apply_of_ne_salt`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.sum_toReal_plantChain_eq`.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.stubNoYStep`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.abs_plantChain_sub_stubNoY_le`.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.prob_plantChain_eq_last_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc

open Cslib.Probability Cslib.ProbOracleComp Cslib.OracleComp
open scoped NNReal Probability

section ChainPlanting

variable {Salt X : Type} {mLen d : ℕ}

/-- Full chain vector `x : Fin (d + 1) -> X` produced from seed `x0` and step outputs `tail`. -/
@[expose] public def chainVec (x0 : X) (tail : Fin d → X) : Fin (d + 1) → X :=
  Fin.cons x0 tail

/-- Step-output vector extracted from `vdeChain H a x0`. -/
@[expose] public def chainTail (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) :
    Fin d → X :=
  fun i => vdeChain H a x0 (i.val + 1) i.isLt

/-- `chainVec x0 (chainTail H a x0)` agrees with `vdeEvalProof H a x0`. -/
public theorem chainVec_chainTail (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) :
    chainVec x0 (chainTail H a x0) = vdeEvalProof H a x0 := by
  funext i
  refine Fin.cases rfl (fun j => rfl) i

/-- Overwrite the `d + 1` pairwise-distinct chain half-coordinates on salt `a`: set
`(a, Sum.inl (i, x i.castSucc)).1 := x i.succ` for each `i : Fin d`, and
`(a, Sum.inr (x last)).2 := y`, preserving all complementary half-coordinates and all other salts.
-/
@[expose] public def plantChain [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x : Fin (d + 1) → X) (y : BitString mLen) :
    VdeDomain Salt X d → VdeRange X mLen
  | (a', Sum.inl (i, xi)) =>
    if a' = a ∧ xi = x i.castSucc then (x i.succ, (H (a', Sum.inl (i, xi))).2)
    else H (a', Sum.inl (i, xi))
  | (a', Sum.inr xd) =>
    if a' = a ∧ xd = x ⟨d, Nat.lt_succ_self d⟩ then ((H (a', Sum.inr xd)).1, y)
    else H (a', Sum.inr xd)

/-- `plantChain` leaves every coordinate outside salt `a` untouched. -/
public theorem plantChain_apply_of_ne_salt [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x : Fin (d + 1) → X) (y : BitString mLen)
    {q : VdeDomain Salt X d} (hq : q.1 ≠ a) :
    plantChain H a x y q = H q := by
  rcases q with ⟨a', body⟩
  cases body with
  | inl p =>
    rcases p with ⟨i, xi⟩
    simp [plantChain, hq]
  | inr xd =>
    simp [plantChain, hq]

private theorem vdeH1_plantChain_eq [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x : Fin (d + 1) → X) (y : BitString mLen) (i : Fin d) :
    vdeH1 (plantChain H a x y) a i (x i.castSucc) = x i.succ := by
  simp [vdeH1, plantChain]

private theorem vdeH2_plantChain_eq [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x : Fin (d + 1) → X) (y : BitString mLen) :
    vdeH2 (plantChain H a x y) a (x ⟨d, Nat.lt_succ_self d⟩) = y := by
  simp [vdeH2, plantChain]

private def agreesOnChain (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x : Fin (d + 1) → X) (y : BitString mLen) : Prop :=
  (∀ i : Fin d, vdeH1 H a i (x i.castSucc) = x i.succ) ∧
    vdeH2 H a (x ⟨d, Nat.lt_succ_self d⟩) = y

private theorem agreesOnChain_plantChain [DecidableEq Salt] [DecidableEq X]
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x : Fin (d + 1) → X) (y : BitString mLen) :
    agreesOnChain (plantChain H a x y) a x y :=
  ⟨vdeH1_plantChain_eq H a x y, vdeH2_plantChain_eq H a x y⟩

private theorem agreesOnChain_iff_eq
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt)
    (x0 : X) (tail : Fin d → X) (y : BitString mLen) :
    agreesOnChain H a (chainVec x0 tail) y ↔
      chainTail H a x0 = tail ∧ vdeH2 H a (chainVec x0 tail ⟨d, Nat.lt_succ_self d⟩) = y := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun i => ?_, h2⟩
    have hstep : ∀ (k : ℕ) (hk : k ≤ d),
        vdeChain H a x0 k hk = chainVec x0 tail ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [vdeChain, ih (Nat.le_of_succ_le hk)]
        exact h1 ⟨k, hk⟩
    exact hstep (i.val + 1) i.isLt
  · rintro ⟨ht, hy⟩
    refine ⟨fun i => ?_, hy⟩
    have hch : ∀ (k : ℕ) (hk : k ≤ d),
        vdeChain H a x0 k hk = chainVec x0 tail ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k hk
      cases k with
      | zero => rfl
      | succ k => exact congrFun ht ⟨k, hk⟩
    change vdeH1 H a i (chainVec x0 tail ⟨i.val, Nat.lt_succ_of_le (Nat.le_of_lt i.isLt)⟩) =
      chainVec x0 tail ⟨i.val + 1, Nat.lt_succ_of_le i.isLt⟩
    rw [← hch i.val (Nat.le_of_lt i.isLt)]
    exact hch (i.val + 1) i.isLt

private def plantChainInv [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (x : Fin (d + 1) → X)
    (H : VdeDomain Salt X d → VdeRange X mLen)
    (data : (Fin d → X) × BitString mLen) :
    VdeDomain Salt X d → VdeRange X mLen
  | (a', Sum.inl (i, xi)) =>
    if a' = a ∧ xi = x i.castSucc then (data.1 i, (H (a', Sum.inl (i, xi))).2)
    else H (a', Sum.inl (i, xi))
  | (a', Sum.inr xd) =>
    if a' = a ∧ xd = x ⟨d, Nat.lt_succ_self d⟩ then ((H (a', Sum.inr xd)).1, data.2)
    else H (a', Sum.inr xd)

private theorem card_fiber_plantChain [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] (a : Salt) (x : Fin (d + 1) → X) (y : BitString mLen)
    (H : VdeDomain Salt X d → VdeRange X mLen) (hH : agreesOnChain H a x y) :
    (Finset.univ.filter fun H' : VdeDomain Salt X d → VdeRange X mLen =>
      plantChain H' a x y = H).card =
      Fintype.card X ^ d * Fintype.card (BitString mLen) := by
  classical
  let e : {H' : VdeDomain Salt X d → VdeRange X mLen // plantChain H' a x y = H} ≃
      ((Fin d → X) × BitString mLen) :=
    { toFun := fun H' => (fun i => vdeH1 H'.val a i (x i.castSucc),
        vdeH2 H'.val a (x ⟨d, Nat.lt_succ_self d⟩))
      invFun := fun data => ⟨plantChainInv a x H data, funext fun q => by
        rcases q with ⟨a', body⟩
        cases body with
        | inl p =>
          rcases p with ⟨i, xi⟩
          by_cases h : a' = a ∧ xi = x i.castSucc
          · rcases h with ⟨rfl, rfl⟩
            simp only [plantChain, plantChainInv, and_self, ↓reduceIte]
            exact Prod.ext (hH.1 i).symm rfl
          · simp [plantChain, plantChainInv, h]
        | inr xd =>
          by_cases h : a' = a ∧ xd = x ⟨d, Nat.lt_succ_self d⟩
          · rcases h with ⟨rfl, rfl⟩
            simp only [plantChain, plantChainInv, and_self, ↓reduceIte]
            exact Prod.ext rfl hH.2.symm
          · simp [plantChain, plantChainInv, h]⟩
      left_inv := fun ⟨H', hH'⟩ => Subtype.ext <| funext fun q => by
        have hq := congrFun hH' q
        rcases q with ⟨a', body⟩
        cases body with
        | inl p =>
          rcases p with ⟨i, xi⟩
          by_cases h : a' = a ∧ xi = x i.castSucc
          · rcases h with ⟨rfl, rfl⟩
            have h2 : (H (a', Sum.inl (i, x i.castSucc))).2 =
                (H' (a', Sum.inl (i, x i.castSucc))).2 := by
              rw [← hq]; simp [plantChain]
            exact Prod.ext (by simp [vdeH1, plantChainInv]) (by simp [plantChainInv, h2])
          · simp only [plantChainInv, h, ↓reduceIte]
            simpa [plantChain, h] using hq.symm
        | inr xd =>
          by_cases h : a' = a ∧ xd = x ⟨d, Nat.lt_succ_self d⟩
          · rcases h with ⟨rfl, rfl⟩
            have h1 : (H (a', Sum.inr (x ⟨d, Nat.lt_succ_self d⟩))).1 =
                (H' (a', Sum.inr (x ⟨d, Nat.lt_succ_self d⟩))).1 := by
              rw [← hq]; simp [plantChain]
            exact Prod.ext (by simp [plantChainInv, h1]) (by simp [vdeH2, plantChainInv])
          · simp only [plantChainInv, h, ↓reduceIte]
            simpa [plantChain, h] using hq.symm
      right_inv := fun ⟨g, b⟩ => Prod.ext (funext fun i => by simp [vdeH1, plantChainInv])
        (by simp [vdeH2, plantChainInv]) }
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr ((Equiv.subtypeEquivRight fun _ => by simp).trans e)).trans (by simp)

private theorem toPMF_plantChain_eq [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P) {a : Salt}
    (hfree : ∀ q ∈ O.fixed, q.1 ≠ a) (H : VdeDomain Salt X d → VdeRange X mLen)
    (x : Fin (d + 1) → X) (y : BitString mLen) :
    O.toPMF (plantChain H a x y) = O.toPMF H := by
  have heq : ∀ q ∈ O.fixed, plantChain H a x y q = H q := fun q hq =>
    plantChain_apply_of_ne_salt H a x y (hfree q hq)
  rw [O.toPMF_eq_pi]
  simp only [PMF.pi_apply]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases hq : q ∈ O.fixed
  · simp [hq, heq q hq]
  · simp [hq, PMF.uniformOfFintype_apply]

/-- Exact marginal law for `plantChain` on any salt slice `a` untouched by `O.fixed`: averaging
`psi (vdeEvalProof H a x0) (vdeH2 H a (vdeChain H a x0 d le_rfl)) H` over `H ~ O.toPMF` equals
averaging `psi (chainVec x0 tail) y (plantChain H a (chainVec x0 tail) y)` over uniform
`(tail, y)` and `H ~ O.toPMF`. -/
public theorem sum_toReal_plantChain_eq [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (VdeDomain Salt X d) (VdeRange X mLen) P) {a : Salt}
    (hfree : ∀ q ∈ O.fixed, q.1 ≠ a) (x0 : X)
    (ψ : (Fin (d + 1) → X) → BitString mLen → (VdeDomain Salt X d → VdeRange X mLen) → ℝ) :
    ∑ H, (O.toPMF H).toReal *
        ψ (vdeEvalProof H a x0) (vdeH2 H a (vdeChain H a x0 d le_rfl)) H =
      (Fintype.card X ^ d * Fintype.card (BitString mLen) : ℝ)⁻¹ *
        ∑ tail : Fin d → X, ∑ y : BitString mLen,
          ∑ H, (O.toPMF H).toReal *
            ψ (chainVec x0 tail) y (plantChain H a (chainVec x0 tail) y) := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card X ^ d * Fintype.card (BitString mLen) : ℝ) := by
    have hX : 0 < Fintype.card X := Fintype.card_pos
    have hB : 0 < Fintype.card (BitString mLen) := Fintype.card_pos
    positivity
  have hslice : ∀ (tail : Fin d → X) (y : BitString mLen),
      ∑ H', (O.toPMF H').toReal *
          ψ (chainVec x0 tail) y (plantChain H' a (chainVec x0 tail) y) =
        (Fintype.card X ^ d * Fintype.card (BitString mLen) : ℝ) *
          ∑ H ∈ Finset.univ.filter fun H => agreesOnChain H a (chainVec x0 tail) y,
            (O.toPMF H).toReal * ψ (chainVec x0 tail) y H := by
    intro tail y
    let ag := Finset.univ.filter fun H : VdeDomain Salt X d → VdeRange X mLen =>
      agreesOnChain H a (chainVec x0 tail) y
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := ag)
      (g := fun H' => plantChain H' a (chainVec x0 tail) y)
      (fun H' _ => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, agreesOnChain_plantChain H' a (chainVec x0 tail) y⟩),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH => ?_
    have hterm : ∀ H' ∈ Finset.univ.filter (fun H' =>
        plantChain H' a (chainVec x0 tail) y = H),
        (O.toPMF H').toReal * ψ (chainVec x0 tail) y (plantChain H' a (chainVec x0 tail) y) =
        (O.toPMF H).toReal * ψ (chainVec x0 tail) y H := fun H' hH' => by
      have heq := (Finset.mem_filter.mp hH').2
      rw [← toPMF_plantChain_eq O hfree H' (chainVec x0 tail) y, heq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_fiber_plantChain a (chainVec x0 tail) y H (Finset.mem_filter.mp hH).2]
    push_cast
    rfl
  simp_rw [hslice, ← Finset.mul_sum, inv_mul_cancel_left₀ hpos.ne']
  rw [← Fintype.sum_prod_type']
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun H : VdeDomain Salt X d → VdeRange X mLen =>
      (chainTail H a x0, vdeH2 H a (vdeChain H a x0 d le_rfl)))
    (fun _ _ => Finset.mem_univ _)
    (fun H => (O.toPMF H).toReal *
      ψ (vdeEvalProof H a x0) (vdeH2 H a (vdeChain H a x0 d le_rfl)) H)).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun ⟨tail, y⟩ _ => ?_
  have hset : Finset.univ.filter (fun H => agreesOnChain H a (chainVec x0 tail) y) =
      Finset.univ.filter (fun H : VdeDomain Salt X d → VdeRange X mLen =>
        (chainTail H a x0, vdeH2 H a (vdeChain H a x0 d le_rfl)) = (tail, y)) := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, agreesOnChain_iff_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨ht, hy⟩
      have hvec : chainVec x0 tail ⟨d, Nat.lt_succ_self d⟩ = vdeChain H a x0 d le_rfl := by
        rw [← ht, chainVec_chainTail]; rfl
      exact ⟨ht, hvec ▸ hy⟩
    · rintro ⟨ht, hy⟩
      have hvec : chainVec x0 tail ⟨d, Nat.lt_succ_self d⟩ = vdeChain H a x0 d le_rfl := by
        rw [← ht, chainVec_chainTail]; rfl
      exact ⟨ht, hvec.symm ▸ hy⟩
  rw [hset]
  refine Finset.sum_congr rfl fun H hH => ?_
  have ⟨ht, hy⟩ := Prod.mk.inj (Finset.mem_filter.mp hH).2
  rw [← chainVec_chainTail H a x0, ht, hy]

end ChainPlanting


/-! ### Prefix-Fixed Tail Averaging Helpers -/

section TailAvg

variable {X : Type} {d : ℕ}

/-- Splice a chain tail taking indices `< u` from `pref` and indices `>= u` from `rest`. -/
@[expose] public def mergeTail (u : ℕ) (pref rest : Fin d → X) : Fin d → X :=
  fun j => if j.val < u then pref j else rest j

public theorem mergeTail_zero (pref rest : Fin d → X) : mergeTail 0 pref rest = rest := by
  funext j
  simp [mergeTail]

public theorem mergeTail_lt {u : ℕ} {pref rest : Fin d → X} {j : Fin d} (hj : j.val < u) :
    mergeTail u pref rest j = pref j := by
  simp [mergeTail, hj]

public theorem mergeTail_succ_update {u : ℕ} (hu : u < d) (pref rest : Fin d → X) :
    mergeTail (u + 1) (Function.update pref ⟨u, hu⟩ (rest ⟨u, hu⟩)) rest =
      mergeTail u pref rest := by
  funext j
  by_cases hj : j.val < u
  · have hne : j ≠ ⟨u, hu⟩ := fun h => by
      have := congrArg Fin.val h
      simp only at this
      omega
    simp [mergeTail, hj, Nat.lt_succ_of_lt hj, Function.update_of_ne hne]
  · by_cases heq : j.val = u
    · have hj' : j = ⟨u, hu⟩ := Fin.ext heq
      subst hj'
      simp [mergeTail]
    · have hnot : ¬ j.val < u + 1 := by omega
      simp [mergeTail, hj, hnot]

public theorem chainVec_castSucc_eq_of_le (x0 : X) (u : ℕ) (pref rest : Fin d → X)
    {i : Fin d} (hi : i.val ≤ u) :
    chainVec x0 (mergeTail u pref rest) i.castSucc =
      chainVec x0 pref i.castSucc := by
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero => rfl
  | succ k =>
    change mergeTail u pref rest ⟨k, by omega⟩ = pref ⟨k, by omega⟩
    exact mergeTail_lt (by dsimp only at hi ⊢; omega)

public theorem chainVec_castSucc_eq_rest_of_gt (x0 : X) (u : ℕ) (pref rest : Fin d → X)
    {i : Fin d} (hi : u < i.val) :
    chainVec x0 (mergeTail u pref rest) i.castSucc =
      rest ⟨i.val - 1, by omega⟩ := by
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero => dsimp only at hi; omega
  | succ k =>
    change mergeTail u pref rest ⟨k, by omega⟩ = rest ⟨k, by omega⟩
    simp [mergeTail, show ¬ k < u by dsimp only at hi; omega]

public theorem chainVec_last_eq_rest_of_lt (x0 : X) (u : ℕ) (pref rest : Fin d → X)
    (hu : u < d) :
    chainVec x0 (mergeTail u pref rest) ⟨d, Nat.lt_succ_self d⟩ =
      rest ⟨d - 1, by omega⟩ := by
  cases d with
  | zero => omega
  | succ k =>
    change mergeTail u pref rest ⟨k, by omega⟩ = rest ⟨k, by omega⟩
    simp [mergeTail, show ¬ k < u by omega]

public theorem sum_pi_eq_avg_update [Fintype X] [Nonempty X]
    (idx : Fin d) (f : (Fin d → X) → ℝ) :
    (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest : Fin d → X, f rest =
      (Fintype.card X : ℝ)⁻¹ * ∑ r : X,
        (Fintype.card (Fin d → X) : ℝ)⁻¹ * ∑ rest : Fin d → X, f (Function.update rest idx r) := by
  classical
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hbij : ∀ r : X, ∑ rest : Fin d → X, f (Function.update rest idx r) =
      (Fintype.card X : ℝ) * ∑ g ∈ Finset.univ.filter fun g : Fin d → X => g idx = r, f g := by
    intro r
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.filter fun g : Fin d → X => g idx = r)
      (g := fun rest => Function.update rest idx r)
      (fun rest _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self ..⟩),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hcard : (Finset.univ.filter fun rest : Fin d → X => Function.update rest idx r = g).card =
        Fintype.card X := by
      let e : {rest : Fin d → X // Function.update rest idx r = g} ≃ X :=
        { toFun := fun rest => rest.val idx
          invFun := fun v => ⟨Function.update g idx v, by
            rw [Function.update_idem,
              Function.update_eq_self_iff.mpr (Finset.mem_filter.mp hg).2.symm]⟩
          left_inv := fun ⟨rest, hr⟩ => Subtype.ext <| funext fun j => by
            by_cases hj : j = idx
            · subst hj; simp
            · simpa [hj] using (congrFun hr j).symm
          right_inv := fun v => Function.update_self .. }
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ((Equiv.subtypeEquivRight fun _ => by simp).trans e)
    rw [Finset.sum_congr rfl fun rest hr => by rw [(Finset.mem_filter.mp hr).2],
      Finset.sum_const, nsmul_eq_mul, hcard]
  simp_rw [hbij, mul_left_comm (Fintype.card (Fin d → X) : ℝ)⁻¹ (Fintype.card X : ℝ),
    ← Finset.mul_sum, inv_mul_cancel_left₀ hX.ne']
  congr 1
  exact (Finset.sum_fiberwise_of_maps_to (g := fun g : Fin d → X => g idx)
    (fun _ _ => Finset.mem_univ _) f).symm

public theorem avg_eq_coord_eq [Fintype X] [Nonempty X] [DecidableEq X]
    (idx : Fin d) (target : X) :
    (Fintype.card (Fin d → X) : ℝ)⁻¹ *
        ∑ rest : Fin d → X, (if target = rest idx then (1 : ℝ) else 0) =
      (Fintype.card X : ℝ)⁻¹ := by
  have hD : (0 : ℝ) < Fintype.card (Fin d → X) := by
    have : 0 < Fintype.card (Fin d → X) := Fintype.card_pos
    exact_mod_cast this
  rw [sum_pi_eq_avg_update idx]
  simp only [Function.update_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hD.ne', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]

end TailAvg

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
