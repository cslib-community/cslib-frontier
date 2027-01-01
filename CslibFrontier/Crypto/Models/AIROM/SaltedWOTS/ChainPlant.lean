/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Defs
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chain-Planting Coupling for Salted WOTS

Establishes the exact bijection coupling a real `P`-bit-fixing random oracle `H ← O.toPMF` plus
independent secret keys `sk : Fin L → X` to a total planted oracle `plantAll H₀ a k` over an i.i.d.
uniform table `k : Fin L × Fin w → X`, incurring bad-event mass at most `P / (|Salt| * |X|)` for
`badFix` and `P / (|Salt| * |X|)` for `badVal`.
-/

namespace Cslib.Crypto.AIROM.SaltedWOTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Uniform Table Splitting and Single-Coordinate Hitting -/

/-- Patch a table `k_hi` with values `k_lo` on the subset `S`. -/
@[expose] public def patchTable {α R : Type} [DecidableEq α] (S : Finset α)
    (k_hi : {u : α // u ∉ S} → R) (k_lo : {u : α // u ∈ S} → R) : α → R :=
  fun u => if h : u ∈ S then k_lo ⟨u, h⟩ else k_hi ⟨u, h⟩

/-- Public key extracted from the top layer `r = w - 1` of a table `k : Fin L × Fin w → X`. -/
@[expose] public noncomputable def tablePk {X : Type} {L w : ℕ} [Nonempty X]
    (k : Fin L × Fin w → X) : Fin L → X :=
  fun i => if h0 : 0 < w then k (i, ⟨w - 1, by omega⟩) else Classical.arbitrary X

/-- Subset of table indices strictly below a cutoff `cut : Fin L → ℕ`. -/
@[expose] public def belowSet {L w : ℕ} (cut : Fin L → ℕ) : Finset (Fin L × Fin w) :=
  Finset.univ.filter fun p => p.2.val < cut p.1

/-- Exact expectation of `f` under a uniform table `α → R`, split along a finset `S`. -/
public theorem sum_uniform_split {α R : Type} [Fintype α] [DecidableEq α]
    [Fintype R] [Nonempty R] (S : Finset α) (f : (α → R) → ℝ) :
    ∑ k : α → R, (uniformOracle α R k).toReal * f k =
      ∑ k_hi : {u : α // u ∉ S} → R, (uniformOracle {u : α // u ∉ S} R k_hi).toReal *
        ∑ k_lo : {u : α // u ∈ S} → R, (uniformOracle {u : α // u ∈ S} R k_lo).toReal *
          f (patchTable S k_hi k_lo) := by
  let e : ({u : α // u ∉ S} → R) × ({u : α // u ∈ S} → R) ≃ (α → R) :=
    { toFun := fun (hi, lo) => patchTable S hi lo
      invFun := fun k => (fun u => k u.val, fun u => k u.val)
      left_inv := fun (hi, lo) => Prod.ext
        (funext fun u => by simp [patchTable, u.property])
        (funext fun u => by simp [patchTable, u.property])
      right_inv := fun k => funext fun u => by by_cases h : u ∈ S <;> simp [patchTable, h] }
  have hcardN : Fintype.card (α → R) =
      Fintype.card ({u : α // u ∉ S} → R) * Fintype.card ({u : α // u ∈ S} → R) :=
    (Fintype.card_congr e).symm.trans (Fintype.card_prod _ _)
  have hcard : (Fintype.card (α → R) : ℝ) =
      (Fintype.card ({u : α // u ∉ S} → R) : ℝ) * (Fintype.card ({u : α // u ∈ S} → R) : ℝ) := by
    exact_mod_cast hcardN
  simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal]
  rw [← Fintype.sum_equiv e (fun p => (Fintype.card (α → R) : ℝ)⁻¹ * f (e p))
    (fun k => (Fintype.card (α → R) : ℝ)⁻¹ * f k) (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k_hi _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k_lo _ => ?_
  rw [hcard, mul_inv, mul_assoc]
  rfl

/-- Under a uniform table `β → R`, a single coordinate `u` equals `x` with exact probability
`1 / |R|`. -/
public theorem avg_uniform_coord_eq {β R : Type} [Fintype β] [DecidableEq β]
    [Fintype R] [Nonempty R] [DecidableEq R] (u : β) (x : R) :
    ∑ k : β → R, (uniformOracle β R k).toReal * (if k u = x then (1 : ℝ) else 0) =
      1 / (Fintype.card R : ℝ) := by
  rw [sum_uniform_split ({u} : Finset β)]
  have hinner (k_hi : {v : β // v ∉ ({u} : Finset β)} → R) :
      ∑ k_lo : {v : β // v ∈ ({u} : Finset β)} → R,
        (uniformOracle {v : β // v ∈ ({u} : Finset β)} R k_lo).toReal *
          (if patchTable {u} k_hi k_lo u = x then (1 : ℝ) else 0) =
        1 / (Fintype.card R : ℝ) := by
    let e1 : {v : β // v ∈ ({u} : Finset β)} ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ => ⟨u, Finset.mem_singleton_self u⟩,
        left_inv := fun ⟨_, hv⟩ => Subtype.ext (Finset.mem_singleton.mp hv).symm,
        right_inv := fun _ => rfl }
    let e2 : ({v : β // v ∈ ({u} : Finset β)} → R) ≃ R :=
      (Equiv.arrowCongr e1 (Equiv.refl R)).trans (Equiv.funUnique Unit R)
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal]
    rw [Fintype.card_congr e2, ← Finset.mul_sum]
    have hsum : ∑ k_lo : {v : β // v ∈ ({u} : Finset β)} → R,
        (if patchTable {u} k_hi k_lo u = x then (1 : ℝ) else 0) = 1 := by
      rw [← Fintype.sum_equiv e2.symm (fun r => if r = x then (1 : ℝ) else 0)
        (fun k_lo => if patchTable {u} k_hi k_lo u = x then (1 : ℝ) else 0)
        (fun r => by simp [patchTable, e2, e1])]
      simp
    rw [hsum, mul_one, one_div]
  simp_rw [hinner, ← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle _ R), one_mul]

/-! ### Total and Partial Planted Chain Oracles -/

/-- Total planted chain oracle: at `(a, i, r, k (i, r))` with `r.val + 1 < w`, returns
`k (i, r + 1)`; everywhere else returns `H₀`. -/
@[expose] public def plantAll {Salt X : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (H₀ : WotsDom Salt X L w → X) (a : Salt) (k : Fin L × Fin w → X) :
    WotsDom Salt X L w → X :=
  fun (a', i', r', x') =>
    if h : a' = a ∧ r'.val + 1 < w ∧ x' = k (i', r') then
      k (i', ⟨r'.val + 1, h.2.1⟩)
    else H₀ (a', i', r', x')

/-- Partial planted chain oracle: plants only steps `cut i' ≤ r'.val` with `r'.val + 1 < w`,
matching `H₀` everywhere strictly below `cut`. -/
@[expose] public def plantCut {Salt X : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (H₀ : WotsDom Salt X L w → X) (a : Salt) (k : Fin L × Fin w → X) (cut : Fin L → ℕ) :
    WotsDom Salt X L w → X :=
  fun (a', i', r', x') =>
    if h : a' = a ∧ cut i' ≤ r'.val ∧ r'.val + 1 < w ∧ x' = k (i', r') then
      k (i', ⟨r'.val + 1, h.2.2.1⟩)
    else H₀ (a', i', r', x')

/-- Bad event: some planted chain input `(a, i, r, k (i, r))` with `r.val + 1 < w` hits
`O.fixed`. -/
@[expose] public def badFix {Salt X : Type} {L w P : ℕ}
    (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt) (k : Fin L × Fin w → X) : Prop :=
  ∃ (i : Fin L) (r : Fin w), r.val + 1 < w ∧ (a, i, r, k (i, r)) ∈ O.fixed

/-- Bad event: some fixed oracle output `O.vals (a, i, r, x)` with `r.val + 1 < w` equals
`k (i, r + 1)`. -/
@[expose] public def badVal {Salt X : Type} {L w P : ℕ}
    (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt) (k : Fin L × Fin w → X) : Prop :=
  ∃ u ∈ O.fixed,
    let (a', i', r', _) := u
    ∃ h : a' = a ∧ r'.val + 1 < w, O.vals u = k (i', ⟨r'.val + 1, h.2⟩)

/-- `badFix` is decidable. -/
public instance instDecidableBadFix {Salt X : Type} {L w P : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt) (k : Fin L × Fin w → X) :
    Decidable (badFix O a k) := by
  unfold badFix
  infer_instance

/-- `badVal` is decidable. -/
public instance instDecidableBadVal {Salt X : Type} {L w P : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt) (k : Fin L × Fin w → X) :
    Decidable (badVal O a k) := by
  unfold badVal
  infer_instance

/-- When `¬ badVal O a k`, no fixed point in `O.fixed` on salt `a` outputs `k (i, r + 1)`. -/
public theorem not_badVal_ne {Salt X : Type} {L w P : ℕ}
    {O : BitFixingOracle (WotsDom Salt X L w) X P} {a a' : Salt} {i' : Fin L} {r' : Fin w} {x' : X}
    {k : Fin L × Fin w → X}
    (hnb : ¬ badVal O a k) (hu : (a', i', r', x') ∈ O.fixed)
    (ha : a' = a) (hr : r'.val + 1 < w) :
    O.vals (a', i', r', x') ≠ k (i', ⟨r'.val + 1, hr⟩) := fun heq =>
  hnb ⟨(a', i', r', x'), hu, ⟨ha, hr⟩, heq⟩

private theorem avg_salt_union_bad_le {Salt X : Type} {L w P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X]
    (O : BitFixingOracle (WotsDom Salt X L w) X P)
    (pred : WotsDom Salt X L w → (Fin L × Fin w → X) → Prop)
    [∀ u k, Decidable (pred u k)]
    (hpt : ∀ u : WotsDom Salt X L w,
      ∑ k : Fin L × Fin w → X, (uniformOracle (Fin L × Fin w) X k).toReal *
        (if pred u k then (1 : ℝ) else 0) ≤ 1 / (Fintype.card X : ℝ)) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
      ∑ k : Fin L × Fin w → X, (uniformOracle (Fin L × Fin w) X k).toReal *
        (if ∃ u ∈ O.fixed, u.1 = a ∧ pred u k then (1 : ℝ) else 0) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) := by
  have hinner (a : Salt) :
      ∑ k : Fin L × Fin w → X, (uniformOracle (Fin L × Fin w) X k).toReal *
        (if ∃ u ∈ O.fixed, u.1 = a ∧ pred u k then (1 : ℝ) else 0) ≤
        ((O.fixed.filter fun u => u.1 = a).card : ℝ) / (Fintype.card X : ℝ) := by
    have hle_sum (k : Fin L × Fin w → X) :
        (if ∃ u ∈ O.fixed, u.1 = a ∧ pred u k then (1 : ℝ) else 0) ≤
          ∑ u ∈ O.fixed.filter (fun u => u.1 = a), if pred u k then (1 : ℝ) else 0 := by
      by_cases h : ∃ u ∈ O.fixed, u.1 = a ∧ pred u k
      · obtain ⟨u, hu, hua, hp⟩ := h
        rw [ite_eq_left ⟨u, hu, hua, hp⟩]
        exact (ite_eq_left hp).symm.trans_le
          (Finset.single_le_sum (f := fun v => if pred v k then (1 : ℝ) else 0)
            (fun _ _ => by positivity) (Finset.mem_filter.mpr ⟨hu, hua⟩))
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun _ _ => by positivity
    calc _ ≤ ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal *
              ∑ u ∈ O.fixed.filter (fun u => u.1 = a), if pred u k then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hle_sum k) ENNReal.toReal_nonneg
      _ = ∑ u ∈ O.fixed.filter (fun u => u.1 = a),
            ∑ k, (uniformOracle (Fin L × Fin w) X k).toReal * (if pred u k then 1 else 0) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
      _ ≤ ∑ _u ∈ O.fixed.filter (fun u => u.1 = a), 1 / (Fintype.card X : ℝ) :=
            Finset.sum_le_sum fun u _ => hpt u
      _ = ((O.fixed.filter fun u => u.1 = a).card : ℝ) / (Fintype.card X : ℝ) := by
            simp [div_eq_mul_inv]
  have hcard : ∑ a : Salt, (O.fixed.filter fun u => u.1 = a).card ≤ P := by
    rw [← Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _]
    exact O.card_le
  calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ *
            ∑ a : Salt, ((O.fixed.filter fun u => u.1 = a).card : ℝ) / (Fintype.card X : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hinner a) (by positivity)
    _ = ((∑ a : Salt, (O.fixed.filter fun u => u.1 = a).card : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) := by
          rw [← Finset.sum_div, inv_mul_eq_div, div_div, Nat.cast_sum,
            mul_comm (Fintype.card X : ℝ)]
    _ ≤ (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) := by gcongr

/-- Averaged over uniform salt `a` and table `k`, `badFix O a k` has probability at most
`P / (|Salt| * |X|)`. -/
public theorem avg_badFix_le {Salt X : Type} {L w P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (WotsDom Salt X L w) X P) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
      ∑ k : Fin L × Fin w → X, (uniformOracle (Fin L × Fin w) X k).toReal *
        (if badFix O a k then (1 : ℝ) else 0) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) := by
  let pred : WotsDom Salt X L w → (Fin L × Fin w → X) → Prop :=
    fun u k => u.2.2.1.val + 1 < w ∧ k (u.2.1, u.2.2.1) = u.2.2.2
  have hiff (a : Salt) (k : Fin L × Fin w → X) :
      badFix O a k ↔ ∃ u ∈ O.fixed, u.1 = a ∧ pred u k :=
    ⟨fun ⟨i, r, hr, hm⟩ => ⟨(a, i, r, k (i, r)), hm, rfl, hr, rfl⟩,
     fun ⟨⟨_, i', r', _⟩, hm, ha, hr, hx⟩ => by
       subst ha
       exact ⟨i', r', hr, hx ▸ hm⟩⟩
  simp_rw [hiff]
  refine avg_salt_union_bad_le O pred fun u => ?_
  by_cases hr : u.2.2.1.val + 1 < w
  · have heq (k : Fin L × Fin w → X) : pred u k ↔ k (u.2.1, u.2.2.1) = u.2.2.2 :=
      ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩
    simp_rw [heq]
    exact (avg_uniform_coord_eq (u.2.1, u.2.2.1) u.2.2.2).le
  · simp only [pred, hr, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    positivity

/-- Averaged over uniform salt `a` and table `k`, `badVal O a k` has probability at most
`P / (|Salt| * |X|)`. -/
public theorem avg_badVal_le {Salt X : Type} {L w P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (O : BitFixingOracle (WotsDom Salt X L w) X P) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
      ∑ k : Fin L × Fin w → X, (uniformOracle (Fin L × Fin w) X k).toReal *
        (if badVal O a k then (1 : ℝ) else 0) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) := by
  let pred : WotsDom Salt X L w → (Fin L × Fin w → X) → Prop :=
    fun u k => ∃ hr : u.2.2.1.val + 1 < w, k (u.2.1, ⟨u.2.2.1.val + 1, hr⟩) = O.vals u
  have hiff (a : Salt) (k : Fin L × Fin w → X) :
      badVal O a k ↔ ∃ u ∈ O.fixed, u.1 = a ∧ pred u k :=
    ⟨fun ⟨⟨a', i', r', x'⟩, hu, h, heq⟩ => ⟨(a', i', r', x'), hu, h.1, h.2, heq.symm⟩,
     fun ⟨⟨a', i', r', x'⟩, hu, ha, hr, heq⟩ => ⟨(a', i', r', x'), hu, ⟨ha, hr⟩, heq.symm⟩⟩
  simp_rw [hiff]
  refine avg_salt_union_bad_le O pred fun u => ?_
  by_cases hr : u.2.2.1.val + 1 < w
  · have heq (k : Fin L × Fin w → X) : pred u k ↔ k (u.2.1, ⟨u.2.2.1.val + 1, hr⟩) = O.vals u :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨hr, h⟩⟩
    simp_rw [heq]
    exact (avg_uniform_coord_eq ((u.2.1, ⟨u.2.2.1.val + 1, hr⟩) : Fin L × Fin w) (O.vals u)).le
  · have hno (k : Fin L × Fin w → X) : ¬ pred u k := fun ⟨h, _⟩ => hr h
    simp only [hno, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    positivity

/-! ### Exact Bijection Coupling to `plantAll` -/

section ChainCoupling

variable {Salt X : Type} {L w P : ℕ}
  [DecidableEq Salt] [DecidableEq X]

private def realValNat (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (H₀ : WotsDom Salt X L w → X) (k : Fin L × Fin w → X) (i : Fin L) :
    (r : ℕ) → r < w → X
  | 0, h => k (i, ⟨0, h⟩)
  | r + 1, h =>
    let prev := realValNat O a H₀ k i r (by omega)
    if (a, i, ⟨r, by omega⟩, prev) ∈ O.fixed then H₀ (a, i, ⟨r, by omega⟩, prev)
    else k (i, ⟨r + 1, h⟩)

private def realVal (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (H₀ : WotsDom Salt X L w → X) (k : Fin L × Fin w → X) : Fin L × Fin w → X :=
  fun (i, r) => realValNat O a H₀ k i r.val r.isLt

private def realOracle (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (H₀ : WotsDom Salt X L w → X) (k : Fin L × Fin w → X) : WotsDom Salt X L w → X :=
  fun (a', i', r', x') =>
    if h : a' = a ∧ r'.val + 1 < w ∧ (a', i', r', x') ∉ O.fixed ∧
        x' = realVal O a H₀ k (i', r') then
      k (i', ⟨r'.val + 1, h.2.1⟩)
    else H₀ (a', i', r', x')

private def chainOrTable (H : WotsDom Salt X L w → X) (a : Salt) (k : Fin L × Fin w → X) :
    Fin L × Fin w → X :=
  fun (i, r) =>
    if h0 : 0 < w then wotsChain H a i 0 r.val (k (i, ⟨0, h0⟩)) else k (i, r)

private def swapAux (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (H : WotsDom Salt X L w → X) (y k : Fin L × Fin w → X) : Fin L × Fin w → X :=
  fun (i, r) =>
    match r.val, r.isLt with
    | 0, _ => k (i, r)
    | r' + 1, hr =>
      let q : WotsDom Salt X L w := (a, i, ⟨r', by omega⟩, y (i, ⟨r', by omega⟩))
      if q ∈ O.fixed then k (i, r) else H q

private theorem realValNat_eq_chain (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (H₀ : WotsDom Salt X L w → X) (k : Fin L × Fin w → X) (i : Fin L) (r : ℕ) (hr : r < w) :
    realValNat O a H₀ k i r hr =
      wotsChain (realOracle O a H₀ k) a i 0 r
        (k (i, ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le r) hr⟩)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [realValNat, wotsChain, dite_eq_left (by omega : 0 + r < w)]
    have hprev := ih (by omega)
    simp only [Nat.zero_add]
    rw [← hprev]
    have hval : realVal O a H₀ k (i, ⟨r, by omega⟩) = realValNat O a H₀ k i r (by omega) := rfl
    by_cases hmem : (a, i, ⟨r, by omega⟩, realValNat O a H₀ k i r (by omega)) ∈ O.fixed
    · simp [realOracle, hmem]
    · simp [realOracle, hmem, hval, hr]

private theorem realVal_eq_k_of_not_badFix (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (H₀ : WotsDom Salt X L w → X) {k : Fin L × Fin w → X} (hnb : ¬ badFix O a k) :
    realVal O a H₀ k = k := by
  funext ⟨i, ⟨rv, hr⟩⟩
  change realValNat O a H₀ k i rv hr = k (i, ⟨rv, hr⟩)
  induction rv with
  | zero => rfl
  | succ r ih =>
    rw [realValNat, ih (by omega)]
    have hnot : (a, i, ⟨r, by omega⟩, k (i, ⟨r, by omega⟩)) ∉ O.fixed := fun hmem =>
      hnb ⟨i, ⟨r, by omega⟩, hr, hmem⟩
    simp [hnot]

private theorem realOracle_eq_plantAll_of_not_badFix
    (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (H₀ : WotsDom Salt X L w → X) {k : Fin L × Fin w → X} (hnb : ¬ badFix O a k) :
    realOracle O a H₀ k = plantAll H₀ a k := by
  funext ⟨a', i', r', x'⟩
  have hrv := realVal_eq_k_of_not_badFix O a H₀ hnb
  simp only [realOracle, plantAll, hrv]
  by_cases h : a' = a ∧ r'.val + 1 < w ∧ x' = k (i', r')
  · obtain ⟨rfl, hr, rfl⟩ := h
    have hnot : (a', i', r', k (i', r')) ∉ O.fixed := fun hm => hnb ⟨i', r', hr, hm⟩
    simp [hr, hnot]
  · have h' : ¬ (a' = a ∧ r'.val + 1 < w ∧ (a', i', r', x') ∉ O.fixed ∧ x' = k (i', r')) :=
      fun ⟨h1, h2, _, h4⟩ => h ⟨h1, h2, h4⟩
    simp [h, h']

private theorem chainOrTable_realOracle (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (H₀ : WotsDom Salt X L w → X) (k : Fin L × Fin w → X) :
    chainOrTable (realOracle O a H₀ k) a (swapAux O a H₀ (realVal O a H₀ k) k) =
      realVal O a H₀ k := by
  funext ⟨i, r⟩
  have h0 : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  simp only [chainOrTable, dite_eq_left h0, swapAux]
  exact (realValNat_eq_chain O a H₀ k i r.val r.isLt).symm

private theorem swapAux_inv (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (H₁ H₂ : WotsDom Salt X L w → X) (y k : Fin L × Fin w → X)
    (hswap : ∀ (i : Fin L) (r : Fin w) (hr : r.val + 1 < w),
      (a, i, r, y (i, r)) ∉ O.fixed →
      H₂ (a, i, r, y (i, r)) = k (i, ⟨r.val + 1, hr⟩)) :
    swapAux O a H₂ y (swapAux O a H₁ y k) = k := by
  funext ⟨i, ⟨rv, hrv⟩⟩
  cases rv with
  | zero => simp [swapAux]
  | succ r' =>
    have hr_lt : r' < w := by omega
    by_cases hmem : (a, i, ⟨r', hr_lt⟩, y (i, ⟨r', hr_lt⟩)) ∈ O.fixed
    · simp [swapAux, hmem]
    · simp only [swapAux, hmem, ↓reduceIte]
      exact hswap i ⟨r', hr_lt⟩ hrv hmem

private def swapOracle (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (H : WotsDom Salt X L w → X) (y k : Fin L × Fin w → X) : WotsDom Salt X L w → X :=
  fun (a', i', r', x') =>
    if h : a' = a ∧ r'.val + 1 < w ∧ (a', i', r', x') ∉ O.fixed ∧ x' = y (i', r') then
      k (i', ⟨r'.val + 1, h.2.1⟩)
    else H (a', i', r', x')

private theorem realVal_swapOracle (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (H : WotsDom Salt X L w → X) (k : Fin L × Fin w → X) :
    realVal O a (swapOracle O a H (chainOrTable H a k) k)
      (swapAux O a H (chainOrTable H a k) k) = chainOrTable H a k := by
  funext ⟨i, ⟨rv, hr⟩⟩
  change realValNat O a _ _ i rv hr = chainOrTable H a k (i, ⟨rv, hr⟩)
  induction rv with
  | zero => simp [realValNat, swapAux, chainOrTable, show 0 < w by omega]
  | succ r ih =>
    rw [realValNat, ih (by omega)]
    have hys : chainOrTable H a k (i, ⟨r + 1, hr⟩) =
        H (a, i, ⟨r, by omega⟩, chainOrTable H a k (i, ⟨r, by omega⟩)) := by
      simp [chainOrTable, show 0 < w by omega, wotsChain, show r < w by omega]
    by_cases hmem : (a, i, ⟨r, by omega⟩, chainOrTable H a k (i, ⟨r, by omega⟩)) ∈ O.fixed
    · simp [swapOracle, hmem, hys]
    · simp [swapAux, hmem, hys]

private def chainSwapEquiv (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt) :
    (WotsDom Salt X L w → X) × (Fin L × Fin w → X) ≃
      (WotsDom Salt X L w → X) × (Fin L × Fin w → X) where
  toFun p := (realOracle O a p.1 p.2, swapAux O a p.1 (realVal O a p.1 p.2) p.2)
  invFun p :=
    (swapOracle O a p.1 (chainOrTable p.1 a p.2) p.2,
     swapAux O a p.1 (chainOrTable p.1 a p.2) p.2)
  left_inv := fun ⟨H₀, k⟩ => by
    have hyeq := chainOrTable_realOracle O a H₀ k
    refine Prod.ext (funext fun ⟨a', i', r', x'⟩ => ?_) ?_
    · simp only [swapOracle, hyeq]
      by_cases h : a' = a ∧ r'.val + 1 < w ∧ (a', i', r', x') ∉ O.fixed ∧
          x' = realVal O a H₀ k (i', r')
      · obtain ⟨rfl, hr, hnot, rfl⟩ := h
        simp [swapAux, hr, hnot]
      · simp [realOracle, h]
    · simp only [hyeq]
      exact swapAux_inv O a H₀ (realOracle O a H₀ k) (realVal O a H₀ k) k
        fun i r hr hnot => by simp [realOracle, hr, hnot]
  right_inv := fun ⟨H, k⟩ => by
    have hyeq := realVal_swapOracle O a H k
    refine Prod.ext (funext fun ⟨a', i', r', x'⟩ => ?_) ?_
    · simp only [realOracle, hyeq]
      by_cases h : a' = a ∧ r'.val + 1 < w ∧ (a', i', r', x') ∉ O.fixed ∧
          x' = chainOrTable H a k (i', r')
      · obtain ⟨rfl, hr, hnot, rfl⟩ := h
        simp [swapAux, hr, hnot]
      · simp [swapOracle, h]
    · simp only [hyeq]
      exact swapAux_inv O a H (swapOracle O a H (chainOrTable H a k) k) (chainOrTable H a k) k
        fun i r hr hnot => by simp [swapOracle, hr, hnot]

private theorem toPMF_eq_of_agree_on_fixed [Fintype Salt] [Fintype X] [Nonempty X]
    (O : BitFixingOracle (WotsDom Salt X L w) X P) {H₁ H₂ : WotsDom Salt X L w → X}
    (hag : ∀ d ∈ O.fixed, H₁ d = H₂ d) :
    O.toPMF H₁ = O.toPMF H₂ := by
  have hsingle (H : WotsDom Salt X L w → X) (hmem : ∀ d ∈ O.fixed, H d = O.vals d) :
      (O.toPMF H).toReal = 1 / (Fintype.card X : ℝ) ^ (O.fixedᶜ : Finset _).card := by
    have hset : ({H} : Set _) ∩ O.toPMF.support =
        {G | ∀ x ∈ O.fixedᶜ, G x = H x} ∩ O.toPMF.support := by
      ext G
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        O.mem_support_toPMF_iff, Finset.mem_compl]
      refine ⟨fun ⟨rfl, h⟩ => ⟨fun _ _ => rfl, h⟩, fun ⟨hc, hf⟩ => ⟨funext fun x => ?_, hf⟩⟩
      by_cases hx : x ∈ O.fixed
      · exact (hf x hx).trans (hmem x hx).symm
      · exact hc x hx
    have hpmf : O.toPMF.toOuterMeasure {H} =
        O.toPMF.toOuterMeasure {G | ∀ x ∈ O.fixedᶜ, G x = H x} := by
      simp only [PMF.toOuterMeasure_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun G _ => ?_
      by_cases hs : G ∈ O.toPMF.support
      · have hiff : G ∈ ({H} : Set _) ↔ G ∈ {G | ∀ x ∈ O.fixedᶜ, G x = H x} := by
          simpa [hs] using Set.ext_iff.mp hset G
        by_cases hm : G ∈ ({H} : Set _)
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.mp hm)]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.mpr hm)]
      · have h0 : O.toPMF G = 0 := (O.toPMF.apply_eq_zero_iff G).mpr hs
        have hne : G ≠ H := fun heq => hs (heq ▸ (O.mem_support_toPMF_iff H).mpr hmem)
        simp [Set.indicator, h0, hne]
    have hr := congrArg ENNReal.toReal hpmf
    rw [PMF.toOuterMeasure_apply_singleton] at hr
    exact hr.trans (O.toPMF_cylinder_toReal disjoint_compl_left H)
  by_cases h1 : ∀ d ∈ O.fixed, H₁ d = O.vals d
  · have h2 : ∀ d ∈ O.fixed, H₂ d = O.vals d := fun d hd => (hag d hd).symm.trans (h1 d hd)
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      ((hsingle H₁ h1).trans (hsingle H₂ h2).symm)
  · have h2 : ¬ ∀ d ∈ O.fixed, H₂ d = O.vals d := fun h => h1 fun d hd => (hag d hd).trans (h d hd)
    rw [(O.toPMF.apply_eq_zero_iff H₁).mpr (mt (O.mem_support_toPMF_iff H₁).mp h1),
        (O.toPMF.apply_eq_zero_iff H₂).mpr (mt (O.mem_support_toPMF_iff H₂).mp h2)]

omit [DecidableEq Salt] [DecidableEq X] in
private theorem avg_sk_eq_chainOrTable [Fintype X] [Nonempty X]
    (H : WotsDom Salt X L w → X) (a : Salt) (f : (Fin L × Fin w → X) → ℝ) :
    ∑ sk : Fin L → X, (uniformOracle (Fin L) X sk).toReal *
      f (fun (i, r) => wotsChain H a i 0 r.val (sk i)) =
    ∑ k : Fin L × Fin w → X, (uniformOracle (Fin L × Fin w) X k).toReal *
      f (chainOrTable H a k) := by
  by_cases hw : 0 < w
  · let S : Finset (Fin L × Fin w) := Finset.univ.filter fun p => p.2.val = 0
    rw [sum_uniform_split S]
    have hinner (k_hi : {u : Fin L × Fin w // u ∉ S} → X) :
        ∑ k_lo : {u : Fin L × Fin w // u ∈ S} → X,
          (uniformOracle {u : Fin L × Fin w // u ∈ S} X k_lo).toReal *
            f (chainOrTable H a (patchTable S k_hi k_lo)) =
        ∑ sk : Fin L → X, (uniformOracle (Fin L) X sk).toReal *
          f (fun (i, r) => wotsChain H a i 0 r.val (sk i)) := by
      let e0 : {u : Fin L × Fin w // u ∈ S} ≃ Fin L :=
        { toFun := fun ⟨(i, _), _⟩ => i
          invFun := fun i => ⟨(i, ⟨0, hw⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          left_inv := fun ⟨(_, _), hr⟩ =>
            Subtype.ext (Prod.ext rfl (Fin.ext (Finset.mem_filter.mp hr).2.symm))
          right_inv := fun _ => rfl }
      let e : ({u : Fin L × Fin w // u ∈ S} → X) ≃ (Fin L → X) :=
        Equiv.arrowCongr e0 (Equiv.refl X)
      simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal]
      rw [Fintype.card_congr e]
      refine Fintype.sum_equiv e _ _ fun k_lo => congrArg _ (congrArg f (funext fun ⟨i, _⟩ => ?_))
      have hm : (i, ⟨0, hw⟩) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      simp [chainOrTable, hw, patchTable, hm, e, e0]
    simp_rw [hinner, ← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle _ X), one_mul]
  · have hw0 : w = 0 := by omega
    subst hw0
    let z0 : Fin L × Fin 0 → X := fun (_, r) => r.elim0
    have hl (sk : Fin L → X) : (fun (i, (r : Fin 0)) => wotsChain H a i 0 r.val (sk i)) = z0 :=
      funext fun (_, r) => r.elim0
    have hr (k : Fin L × Fin 0 → X) : chainOrTable H a k = z0 := funext fun (_, r) => r.elim0
    simp_rw [hl, hr, ← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle _ X)]

/-- **Chain-Planting Coupling Inequality.** Replaces `(H, chain(H, a, sk))` with
`(plantAll H₀ a k, k)` at cost `Pr[badFix O a k]`. -/
public theorem plantAll_coupling_le [Fintype Salt] [Fintype X] [Nonempty X]
    (O : BitFixingOracle (WotsDom Salt X L w) X P) (a : Salt)
    (f : (WotsDom Salt X L w → X) → (Fin L × Fin w → X) → ℝ)
    (hf : ∀ H y, 0 ≤ f H y ∧ f H y ≤ 1) :
    ∑ H : WotsDom Salt X L w → X, (O.toPMF H).toReal *
      ∑ sk : Fin L → X, (uniformOracle (Fin L) X sk).toReal *
        f H (fun (i, r) => wotsChain H a i 0 r.val (sk i)) ≤
      ∑ H₀ : WotsDom Salt X L w → X, (O.toPMF H₀).toReal *
        ∑ k : Fin L × Fin w → X, (uniformOracle (Fin L × Fin w) X k).toReal *
          (f (plantAll H₀ a k) k + if badFix O a k then (1 : ℝ) else 0) := by
  simp_rw [avg_sk_eq_chainOrTable]
  have hbij :
      ∑ H : WotsDom Salt X L w → X, (O.toPMF H).toReal *
        ∑ k : Fin L × Fin w → X, (uniformOracle (Fin L × Fin w) X k).toReal *
          f H (chainOrTable H a k) =
      ∑ H₀ : WotsDom Salt X L w → X, (O.toPMF H₀).toReal *
        ∑ k : Fin L × Fin w → X, (uniformOracle (Fin L × Fin w) X k).toReal *
          f (realOracle O a H₀ k) (realVal O a H₀ k) := by
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (chainSwapEquiv O a) _ _ fun ⟨H₀, k⟩ => ?_).symm
    have hfst := congrArg ENNReal.toReal (toPMF_eq_of_agree_on_fixed O (H₁ := realOracle O a H₀ k)
      (H₂ := H₀) fun d hd => by simp [realOracle, hd])
    simp only [chainSwapEquiv, Equiv.coe_fn_mk, hfst, chainOrTable_realOracle, uniformOracle,
      Probability.PMF.uniformOfFintype_apply_toReal]
  rw [hbij]
  refine Finset.sum_le_sum fun H₀ _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg
  by_cases hbf : badFix O a k
  · rw [ite_eq_left hbf]
    linarith [(hf (realOracle O a H₀ k) (realVal O a H₀ k)).2, (hf (plantAll H₀ a k) k).1]
  · rw [ite_eq_right hbf, add_zero, realVal_eq_k_of_not_badFix O a H₀ hbf,
      realOracle_eq_plantAll_of_not_badFix O a H₀ hbf]

end ChainCoupling

end Cslib.Crypto.AIROM.SaltedWOTS
