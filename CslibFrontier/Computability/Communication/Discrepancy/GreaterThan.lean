/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Computability.Communication.Discrepancy.Transport
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrepancy Upper Bound for the Greater-Than Function

This module constructs a hard joint distribution `greaterThanDist` on pairs of `n`-bit strings
for the Greater-Than Boolean function `greaterThanBits n` (following the standard shared-prefix
coupling / discrepancy lower bound for Greater-Than, e.g. Viola 2015) and proves an `O(1 / √n)`
upper bound on its discrepancy, yielding a `log₂(n) / 2 - 6` public-coin randomized
communication complexity lower bound at error `1/3`.

## Main definitions

* `Cslib.Communication.greaterThanBits`: the Greater-Than Boolean function on `n`-bit strings
  (with `Fin.last` as the most significant bit), reusing `Cslib.Communication.greaterThan` via
  `Cslib.BitString.equivFin`.
* `Cslib.Communication.greaterThanDist`, `Cslib.Communication.greaterThanDistSucc`,
  `Cslib.Communication.greaterThanDistExplicit`: the hard joint distribution on pairs of bit
  strings, defined both recursively on the most significant bit and via an explicit three-step
  sampling procedure (draw a split coordinate `k` uniformly from `0, …, n - 1`, sample a shared
  prefix above `k`, set opposing bits at `k`, and sample remaining suffix bits uniformly, via
  `Cslib.Communication.greaterThanSplitAt`).

## Main results

* `Cslib.Communication.greaterThanDistExplicit_eq_greaterThanDistSucc`: the explicit three-step
  sampling distribution agrees identically with the recursive definition `greaterThanDistSucc`.
* `Cslib.Communication.discrepancy_greaterThanSucc_rect_lt`,
  `Cslib.Communication.discrepancy_greaterThanSucc_rect_le`: for every combinatorial rectangle
  `S × T` in `BitString (m + 1) × BitString (m + 1)` with uniform densities
  `s = |S| / 2^(m + 1)` and `t = |T| / 2^(m + 1)`, the rectangle discrepancy is at most
  `20 * √(s * t) / √(m + 1)` (strictly `<` when `S` and `T` are nonempty).
* `Cslib.Communication.discrepancy_greaterThan_lt`:
  `discrepancy (greaterThanDist n hn) (greaterThanBits n) < 20 / √n` for every `n ≥ 1`.
* `Cslib.Communication.ecomplexity_greaterThan_lower_bound`: every `1/3`-error public-coin
  randomized protocol for `greaterThanBits n` requires at least `log₂(n) / 2 - 6` bits of
  communication.
-/

public section

namespace Cslib.Communication

open Finset Cslib Cslib.BitString Cslib.Communication Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### The Greater-Than Boolean function on `n`-bit strings -/

/-- The Greater-Than Boolean function `GT_n` on `n`-bit strings, interpreting bit strings as
binary numerals via `Cslib.BitString.equivFin` (with `Fin.last` as the most significant bit)
and reusing `Cslib.Communication.greaterThan`. -/
@[expose] def greaterThanBits (n : ℕ) (x y : BitString n) : Bool :=
  Cslib.Communication.greaterThan (BitString.equivFin n x) (BitString.equivFin n y)

/-- Splitting `greaterThanBits (n + 1)` on the most significant bit (`Fin.last n`). -/
theorem greaterThanBits_snoc {n : ℕ} (x y : BitString n) (a b : Bool) :
    greaterThanBits (n + 1) (Fin.snoc x a) (Fin.snoc y b) =
      match a, b with
      | true, false => true
      | false, true => false
      | _, _ => greaterThanBits n x y := by
  have hx_lt := (BitString.equivFin n x).isLt
  have hy_lt := (BitString.equivFin n y).isLt
  have hval (z : BitString n) (c : Bool) :
      (BitString.equivFin (n + 1) (Fin.snoc z c) : ℕ) =
        (BitString.equivFin n z : ℕ) + c.toNat * 2 ^ n := by
    rw [BitString.val_equivFin_succ, Fin.init_snoc, Fin.snoc_last]
  simp only [greaterThanBits, Cslib.Communication.greaterThan, Fin.lt_def, hval]
  cases a <;> cases b
  · simp only [Bool.toNat_false, zero_mul, add_zero]
  · simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero]
    exact decide_eq_false (by omega)
  · simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero]
    exact decide_eq_true (by omega)
  · simp only [Bool.toNat_true, one_mul, add_lt_add_iff_right]

/-! ### The hard distribution `μ_n` for Greater-Than -/

/-- Append the bit `z` as the new most significant bit of both strings. -/
private def snocPair {m : ℕ} (z : Bool) (q : BitString m × BitString m) :
    BitString (m + 1) × BitString (m + 1) :=
  (Fin.snoc (α := fun _ => Bool) q.1 z, Fin.snoc (α := fun _ => Bool) q.2 z)

/-- A pair of `(m + 1)`-bit strings is the top bit and the lower bits of the first string, the
lower bits of the second string, and (last) the top bit of the second string. -/
private def snocPairEquiv (m : ℕ) :
    (Bool × BitString m × BitString m) × Bool ≃ BitString (m + 1) × BitString (m + 1) :=
  ((Equiv.prodAssoc _ _ _).symm.prodCongr (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans <|
      (Fin.snocEquiv fun _ => Bool).prodCongr
        ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Bool))

/-- Forward action of `snocPairEquiv`. -/
private theorem snocPairEquiv_apply (m : ℕ) (w b : Bool) (u v : BitString m) :
    snocPairEquiv m ((w, u, v), b) =
      (Fin.snoc (α := fun _ => Bool) u w, Fin.snoc (α := fun _ => Bool) v b) :=
  rfl

/-- The distribution on `BitString (m + 1) × BitString (m + 1)` where the most significant bits
are opposite uniform bits `(w, !w)` and the lower `m` bits are independent uniform strings. -/
private noncomputable def gtDiffMSB (m : ℕ) : PMF (BitString (m + 1) × BitString (m + 1)) :=
  (PMF.uniformOfFintype (Bool × BitString m × BitString m)).map fun t => snocPairEquiv m (t, !t.1)

/-- The coin showing `true` (split at the new top bit) with probability `1 / (m + 2)`. -/
private noncomputable def topCoin (m : ℕ) : PMF Bool :=
  Cslib.Probability.PMF.coin ⟨((m + 2 : ℕ) : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _),
    inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 2))⟩

/-- Recursive construction of the hard distribution `μ_{m+1}` on
`BitString (m + 1) × BitString (m + 1)`. -/
noncomputable def greaterThanDistSucc : (m : ℕ) → PMF (BitString (m + 1) × BitString (m + 1))
  | 0 => gtDiffMSB 0
  | m + 1 =>
    (topCoin m).bind fun isTop =>
      if isTop then gtDiffMSB (m + 1)
      else (PMF.uniformOfFintype Bool).bind fun z => (greaterThanDistSucc m).map (snocPair z)

/-- The hard distribution `μ_n` for `GT_n` on `BitString n × BitString n`, defined for `n ≥ 1`. -/
@[expose] noncomputable def greaterThanDist (n : ℕ) (hn : 0 < n) :
    PMF (BitString n × BitString n) :=
  (greaterThanDistSucc (n - 1)).map (Equiv.prodCongr
    (Equiv.arrowCongr (finCongr (Nat.sub_add_cancel hn)) (Equiv.refl Bool))
    (Equiv.arrowCongr (finCongr (Nat.sub_add_cancel hn)) (Equiv.refl Bool)))

/-- The pair map of `greaterThanDistExplicit` at split position `k`: keep `q.1`, and let the second
string copy `q.1` above `k`, flip it at `k`, and take `q.2` below `k`. -/
@[expose] def greaterThanSplitAt {m : ℕ} (k : Fin (m + 1))
    (q : BitString (m + 1) × BitString (m + 1)) :
    BitString (m + 1) × BitString (m + 1) :=
  (q.1, fun i => if k.val < i.val then q.1 i else if i = k then !q.1 k else q.2 i)

/-- Explicit three-step sampling definition of `μ_{m+1}`:
sample `k : Fin (m + 1)` uniformly, sample a shared prefix `z` above `k`, opposite bits `(w, !w)`
at `k`, and independent suffixes `(x', y')` below `k` (here `Fin.last` is the most significant
bit, matching `BitString.equivFin`). -/
@[expose] noncomputable def greaterThanDistExplicit (m : ℕ) :
    PMF (BitString (m + 1) × BitString (m + 1)) :=
  (PMF.uniformOfFintype (Fin (m + 1))).bind fun k =>
    (PMF.uniformOfFintype (BitString (m + 1) × BitString (m + 1))).map (greaterThanSplitAt k)

/-- Mass of `gtDiffMSB m` at `(Fin.snoc x' a, Fin.snoc y' b)`. -/
private theorem gtDiffMSB_apply_snoc (m : ℕ) (x' y' : BitString m) (a b : Bool) :
    gtDiffMSB m (Fin.snoc (α := fun _ => Bool) x' a, Fin.snoc (α := fun _ => Bool) y' b) =
      if a = !b then ((2 * 2 ^ m * 2 ^ m : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  have hinj : Function.Injective fun t : Bool × BitString m × BitString m =>
      snocPairEquiv m (t, !t.1) :=
    (snocPairEquiv m).injective.comp fun _ _ h => (Prod.mk.inj h).1
  split_ifs with hab
  · subst hab
    rw [gtDiffMSB, show (Fin.snoc (α := fun _ => Bool) x' !b, Fin.snoc (α := fun _ => Bool) y' b) =
      snocPairEquiv m ((!b, x', y'), !!b) by simp [snocPairEquiv_apply],
      Cslib.Probability.PMF.map_apply_of_injective _ hinj]
    simp [Fintype.card_prod, mul_assoc]
  · rw [PMF.apply_eq_zero_iff, gtDiffMSB, PMF.support_map]
    rintro ⟨⟨w, u, v⟩, -, h⟩
    have h' := (snocPairEquiv m).injective (h.trans (snocPairEquiv_apply m a b x' y').symm)
    cases h'
    exact hab (Bool.not_not _).symm

/-- Mass of a law pushed through `snocPair z` at `(Fin.snoc x' a, Fin.snoc y' b)`. -/
private theorem map_snocPair_apply {m : ℕ} (D : PMF (BitString m × BitString m)) (z : Bool)
    (x' y' : BitString m) (a b : Bool) :
    D.map (snocPair z) (Fin.snoc (α := fun _ => Bool) x' a, Fin.snoc (α := fun _ => Bool) y' b) =
      if a = z ∧ b = z then D (x', y') else 0 := by
  split_ifs with hz
  · obtain ⟨rfl, rfl⟩ := hz
    refine Cslib.Probability.PMF.map_apply_of_injective D (fun q q' h => ?_) (x', y')
    have h1 := congrArg Fin.init (congrArg Prod.fst h)
    have h2 := congrArg Fin.init (congrArg Prod.snd h)
    simp only [snocPair, Fin.init_snoc] at h1 h2
    exact Prod.ext h1 h2
  · rw [PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨q, -, h⟩
    have h1 := congrFun (congrArg Prod.fst h) (Fin.last m)
    have h2 := congrFun (congrArg Prod.snd h) (Fin.last m)
    simp only [snocPair, Fin.snoc_last] at h1 h2
    exact hz ⟨h1.symm, h2.symm⟩

/-- Masses of `topCoin m`. -/
private theorem topCoin_apply (m : ℕ) (b : Bool) :
    topCoin m b =
      if b then ((m + 2 : ℕ) : ℝ≥0∞)⁻¹ else ((m + 1 : ℕ) : ℝ≥0∞) / ((m + 2 : ℕ) : ℝ≥0∞) := by
  have h1sub : (1 - ((m + 2 : ℕ) : ℝ)⁻¹ : ℝ) = ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
    field_simp; push_cast; ring
  rw [topCoin, Cslib.Probability.PMF.coin_apply, h1sub, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- Point masses of `greaterThanDistSucc 0`: opposite `1`-bit strings each have mass `1 / 2`,
and equal `1`-bit strings have mass `0`. -/
theorem greaterThanDistSucc_zero_apply (x y : BitString 1) :
    greaterThanDistSucc 0 (x, y) = if x 0 = !y 0 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  have hx : x = Fin.snoc (α := fun _ => Bool) (Fin.init x) (x (Fin.last 0)) :=
    (Fin.snoc_init_self x).symm
  have hy : y = Fin.snoc (α := fun _ => Bool) (Fin.init y) (y (Fin.last 0)) :=
    (Fin.snoc_init_self y).symm
  rw [hx, hy, greaterThanDistSucc, gtDiffMSB_apply_snoc]
  norm_num
  rfl

/-- Mass of `greaterThanDistSucc (m + 1)` at `(Fin.snoc x' a, Fin.snoc y' b)`. -/
theorem greaterThanDistSucc_succ_apply_snoc (m : ℕ) (x' y' : BitString (m + 1))
    (a b : Bool) :
    greaterThanDistSucc (m + 1)
        (Fin.snoc (α := fun _ => Bool) x' a, Fin.snoc (α := fun _ => Bool) y' b) =
      if a = b then
        ((m + 1 : ℕ) : ℝ≥0∞) / ((2 * (m + 2) : ℕ) : ℝ≥0∞) * greaterThanDistSucc m (x', y')
      else
        ((2 * (m + 2) * 2 ^ (m + 1) * 2 ^ (m + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hsame :
      ((m + 1 : ℕ) : ℝ≥0∞) / ((m + 2 : ℕ) : ℝ≥0∞) * (2⁻¹ * greaterThanDistSucc m (x', y')) =
        ((m + 1 : ℕ) : ℝ≥0∞) / ((2 * (m + 2) : ℕ) : ℝ≥0∞) * greaterThanDistSucc m (x', y') := by
    rw [div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    ring
  have hdiff : ((m + 2 : ℕ) : ℝ≥0∞)⁻¹ * ((2 * 2 ^ (m + 1) * 2 ^ (m + 1) : ℕ) : ℝ≥0∞)⁻¹ =
      ((2 * (m + 2) * 2 ^ (m + 1) * 2 ^ (m + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inr (by simp))]
    push_cast; ring_nf
  simp only [greaterThanDistSucc, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    topCoin_apply, ↓reduceIte, Bool.false_eq_true, gtDiffMSB_apply_snoc,
    PMF.uniformOfFintype_apply, Fintype.card_bool, map_snocPair_apply]
  cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    Bool.not_false, Bool.not_true, and_self, and_false, false_and, mul_zero, zero_add, add_zero,
    Nat.cast_ofNat, hsame, hdiff]

/-- Helper: splitting a uniform distribution on `Fin (m + 2)` into `Fin.last (m + 1)` vs
`Fin.castSucc`. -/
private theorem uniform_fin_succ_eq_bernoulli (m : ℕ) :
    PMF.uniformOfFintype (Fin (m + 2)) =
      (topCoin m).bind fun isTop =>
        if isTop then PMF.pure (Fin.last (m + 1))
        else (PMF.uniformOfFintype (Fin (m + 1))).map Fin.castSucc := by
  ext i
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.bind_apply, tsum_fintype,
    Fintype.sum_bool, topCoin_apply, ↓reduceIte, Bool.false_eq_true, PMF.pure_apply]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [PMF.map_apply, (Fin.castSucc_ne_last _).symm]
  · rw [Cslib.Probability.PMF.map_apply_of_injective _ (Fin.castSucc_injective _)]
    simp only [Fin.castSucc_ne_last, ↓reduceIte, mul_zero, zero_add, PMF.uniformOfFintype_apply,
      Fintype.card_fin]
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

/-- A uniform pair pushed through a map that ignores the top bit of the second string. -/
private theorem uniformOfFintype_map_of_snocPairEquiv {m : ℕ} {β : Type*}
    (f : BitString (m + 1) × BitString (m + 1) → β) (g : Bool × BitString m × BitString m → β)
    (h : ∀ t, f (snocPairEquiv m t) = g t.1) :
    (PMF.uniformOfFintype _).map f = (PMF.uniformOfFintype _).map g := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (snocPairEquiv m), PMF.map_comp,
    ← Cslib.Probability.PMF.uniformOfFintype_prod_map_fst (α := Bool × BitString m × BitString m)
      (β := Bool), PMF.map_comp]
  exact congrArg (PMF.map · _) (funext h)

/-- Splitting at the most significant bit samples opposite top bits: this is `gtDiffMSB`. -/
private theorem uniformOfFintype_map_greaterThanSplitAt_last (m : ℕ) :
    (PMF.uniformOfFintype _).map (greaterThanSplitAt (Fin.last m)) = gtDiffMSB m := by
  refine uniformOfFintype_map_of_snocPairEquiv _ _ fun ⟨⟨w, u, v⟩, b⟩ => ?_
  simp only [greaterThanSplitAt, snocPairEquiv_apply, Prod.mk.injEq, true_and]
  funext i
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc, Fin.castSucc_ne_last i', i'.isLt.not_gt]

/-- Splitting below the most significant bit samples a shared uniform top bit above a split of
the lower bits. -/
private theorem uniformOfFintype_map_greaterThanSplitAt_castSucc {m : ℕ} (j : Fin (m + 1)) :
    (PMF.uniformOfFintype _).map (greaterThanSplitAt j.castSucc) =
      (PMF.uniformOfFintype Bool).bind fun z =>
        ((PMF.uniformOfFintype _).map (greaterThanSplitAt j)).map (snocPair z) := by
  simp only [PMF.map_comp, Function.comp_def, Cslib.Probability.PMF.uniformOfFintype_bind_map]
  refine uniformOfFintype_map_of_snocPairEquiv _ _ fun ⟨⟨z, u, v⟩, w⟩ => ?_
  simp only [greaterThanSplitAt, snocPair, snocPairEquiv_apply, Prod.mk.injEq, true_and]
  funext i
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · simp [Fin.snoc_last, j.isLt]
  · simp [Fin.snoc_castSucc, Fin.castSucc_inj]

/-- The explicit three-step sampling distribution agrees identically with the recursive
definition `greaterThanDistSucc`. -/
theorem greaterThanDistExplicit_eq_greaterThanDistSucc (m : ℕ) :
    greaterThanDistExplicit m = greaterThanDistSucc m := by
  unfold greaterThanDistExplicit
  induction m with
  | zero =>
    have hfin : PMF.uniformOfFintype (Fin 1) = PMF.pure (Fin.last 0) := by
      ext i; simp [Fin.fin_one_eq_zero i]
    rw [hfin, PMF.pure_bind, uniformOfFintype_map_greaterThanSplitAt_last]
    rfl
  | succ m ih =>
    rw [uniform_fin_succ_eq_bernoulli m, PMF.bind_bind, greaterThanDistSucc]
    refine congrArg (PMF.bind _) (funext fun isTop => ?_)
    cases isTop
    · -- `k = Fin.castSucc j`: the top bits agree
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def,
        uniformOfFintype_map_greaterThanSplitAt_castSucc, ← ih, PMF.map_bind]
      exact PMF.bind_comm _ _ _
    · -- `k = Fin.last (m + 1)`: the top bits differ
      simp only [↓reduceIte, PMF.pure_bind, uniformOfFintype_map_greaterThanSplitAt_last]

/-! ### Elementary algebraic inequalities for the Greater-Than induction -/

/-- `√(pq) + √((1 - p)(1 - q)) ≤ 1 - (p - q)^2 / 4` for `p, q ∈ [0, 1]`. -/
private theorem sqrt_mul_add_sqrt_one_sub_le {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q)) ≤ 1 - (p - q) ^ 2 / 4 := by
  have h1 : Real.sqrt (p * q) = Real.sqrt p * Real.sqrt q := Real.sqrt_mul hp0 q
  have h2 : Real.sqrt ((1 - p) * (1 - q)) = Real.sqrt (1 - p) * Real.sqrt (1 - q) :=
    Real.sqrt_mul (by linarith) (1 - q)
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hsq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hsp1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp1
  have hsq1 : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq1
  have hs1p : 0 ≤ Real.sqrt (1 - p) := Real.sqrt_nonneg _
  have hs1q : 0 ≤ Real.sqrt (1 - q) := Real.sqrt_nonneg _
  have hs1p1 : Real.sqrt (1 - p) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hs1q1 : Real.sqrt (1 - q) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsp_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  have hsq_sq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  have hs1p_sq : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hs1q_sq : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hdiff1 : (p - q) ^ 2 ≤ 4 * (Real.sqrt p - Real.sqrt q) ^ 2 := by
    have hfac : p - q = (Real.sqrt p - Real.sqrt q) * (Real.sqrt p + Real.sqrt q) := by
      nlinarith
    rw [hfac, mul_pow]
    nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt q)]
  have hdiff2 : (p - q) ^ 2 ≤ 4 * (Real.sqrt (1 - p) - Real.sqrt (1 - q)) ^ 2 := by
    have hfac : q - p = (Real.sqrt (1 - p) - Real.sqrt (1 - q)) *
        (Real.sqrt (1 - p) + Real.sqrt (1 - q)) := by
      nlinarith
    have hsq_eq : (p - q) ^ 2 = (q - p) ^ 2 := by ring
    rw [hsq_eq, hfac, mul_pow]
    nlinarith [sq_nonneg (Real.sqrt (1 - p) - Real.sqrt (1 - q))]
  rw [h1, h2]
  nlinarith

/-- For `n ≥ 2`, `√((n - 1) / n) < 1 - 1 / (2 * n)`. -/
private theorem sqrt_pred_div_lt {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) < 1 - 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
  rw [hcast]
  have hrhs : 0 < 1 - 1 / (2 * (n : ℝ)) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  rw [Real.sqrt_lt' hrhs]
  have hsq : (1 - 1 / (2 * (n : ℝ))) ^ 2 =
      ((n : ℝ) - 1) / (n : ℝ) + 1 / (4 * (n : ℝ) ^ 2) := by
    field_simp [hn_pos.ne']
    ring
  rw [hsq]
  linarith [show (0 : ℝ) < 1 / (4 * (n : ℝ) ^ 2) by positivity]

/-- Core algebraic step of the rectangle discrepancy induction, proved simultaneously
for both signs via `|p - q|`, with strict inequality whenever `0 < s` and `0 < t`. -/
private theorem gt_induction_step_lt {n : ℕ} (hn : 2 ≤ n) {s t p q : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
        (20 * Real.sqrt (2 * p * s * (2 * q * t)) / Real.sqrt ((n - 1 : ℕ) : ℝ)) +
      ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
        (20 * Real.sqrt (2 * (1 - p) * s * (2 * (1 - q) * t)) / Real.sqrt ((n - 1 : ℕ) : ℝ)) +
      (2 / (n : ℝ)) * |p - q| * s * t <
    20 * Real.sqrt (s * t) / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hst_pos : 0 < s * t := mul_pos hs0 ht0
  have hst_le : s * t ≤ 1 := by nlinarith
  have hsqrt_st_pos : 0 < Real.sqrt (s * t) := Real.sqrt_pos.mpr hst_pos
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_m_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hterm (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      ((n - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
        (20 * Real.sqrt (2 * u * s * (2 * v * t)) / Real.sqrt ((n - 1 : ℕ) : ℝ)) =
      20 * Real.sqrt (s * t) / Real.sqrt (n : ℝ) *
        (Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.sqrt (u * v)) := by
    have h1 : 2 * u * s * (2 * v * t) = 4 * (u * v) * (s * t) := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_div hm_pos.le]
    have hmsq : Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = ((n - 1 : ℕ) : ℝ) := Real.sq_sqrt hm_pos.le
    have hnsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [hn_pos.ne', hsqrt_m_pos.ne', hsqrt_n_pos.ne']
    rw [hmsq, hnsq]
    ring
  have hst_le_sqrt : s * t ≤ Real.sqrt (s * t) := by
    have hsq : (s * t) ^ 2 ≤ s * t := by nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  have hterm3 :
      (2 / (n : ℝ)) * |p - q| * s * t ≤
        20 * Real.sqrt (s * t) / Real.sqrt (n : ℝ) * (|p - q| / (10 * Real.sqrt (n : ℝ))) := by
    have hrew : (2 / (n : ℝ)) * |p - q| * s * t = (2 / (n : ℝ)) * |p - q| * (s * t) := by ring
    rw [hrew]
    have hle := mul_le_mul_of_nonneg_left hst_le_sqrt
      (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn_pos.le) (abs_nonneg (p - q)))
    refine hle.trans_eq ?_
    have hnsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [hn_pos.ne', hsqrt_n_pos.ne']
    rw [hnsq]
    ring
  rw [hterm p q hp0 hq0, hterm (1 - p) (1 - q) (by linarith) (by linarith)]
  set C := 20 * Real.sqrt (s * t) / Real.sqrt (n : ℝ)
  have hC_pos : 0 < C := by positivity
  set S := Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q))
  have hS_nonneg : 0 ≤ S := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hS_le : S ≤ 1 - (p - q) ^ 2 / 4 := sqrt_mul_add_sqrt_one_sub_le hp0 hp1 hq0 hq1
  have hroot_lt : Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) < 1 - 1 / (2 * (n : ℝ)) :=
    sqrt_pred_div_lt hn
  -- Compare the bracket `√((n-1)/n) * S + |p - q| / (10 √n)` strictly against `1`.
  have hbracket_lt :
      Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * S + |p - q| / (10 * Real.sqrt (n : ℝ)) < 1 := by
    set d := |p - q|
    have hd0 : 0 ≤ d := abs_nonneg _
    have hd1 : d ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hd_sq : d ^ 2 = (p - q) ^ 2 := sq_abs (p - q)
    have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hA_le : 1 / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hB_le : d ^ 2 / 4 ≤ 1 := by nlinarith
    have hprod_le : (1 - 1 / (2 * (n : ℝ))) * (1 - d ^ 2 / 4) ≤
        1 - 1 / (4 * (n : ℝ)) - d ^ 2 / 8 := by
      have hab : (1 / (2 * (n : ℝ))) * (d ^ 2 / 4) ≤
          (1 / (2 * (n : ℝ)) + d ^ 2 / 4) / 2 := by
        have h1 : (1 / (2 * (n : ℝ))) * (d ^ 2 / 4) ≤ 1 / (2 * (n : ℝ)) :=
          mul_le_of_le_one_right (by positivity) hB_le
        have h2 : (1 / (2 * (n : ℝ))) * (d ^ 2 / 4) ≤ d ^ 2 / 4 :=
          mul_le_of_le_one_left (by positivity) hA_le
        linarith
      have hexp : (1 - 1 / (2 * (n : ℝ))) * (1 - d ^ 2 / 4) =
          1 - 1 / (2 * (n : ℝ)) - d ^ 2 / 4 + (1 / (2 * (n : ℝ))) * (d ^ 2 / 4) := by ring
      have hhalf : (1 / (2 * (n : ℝ))) / 2 = 1 / (4 * (n : ℝ)) := by ring
      linarith
    have hamgm : d / (Real.sqrt 8 * Real.sqrt (n : ℝ)) ≤ 1 / (4 * (n : ℝ)) + d ^ 2 / 8 := by
      have hsq : 0 ≤ (1 / (2 * Real.sqrt (n : ℝ)) - d / Real.sqrt 8) ^ 2 := sq_nonneg _
      have h8sq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
      have hnsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have h8pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
      have hexp :
          (1 / (2 * Real.sqrt (n : ℝ)) - d / Real.sqrt 8) ^ 2 =
            1 / (4 * (n : ℝ)) + d ^ 2 / 8 - d / (Real.sqrt 8 * Real.sqrt (n : ℝ)) := by
        rw [sub_sq, div_pow, div_pow, one_pow, mul_pow, hnsq, h8sq]
        have hmid :
            2 * (1 / (2 * Real.sqrt (n : ℝ))) * (d / Real.sqrt 8) =
              d / (Real.sqrt 8 * Real.sqrt (n : ℝ)) := by
          field_simp [hsqrt_n_pos.ne', h8pos.ne']
        linarith
      linarith
    have h8_lt_10 : Real.sqrt 8 < 10 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hcoeff : d / (10 * Real.sqrt (n : ℝ)) ≤ d / (Real.sqrt 8 * Real.sqrt (n : ℝ)) := by
      refine div_le_div_of_nonneg_left hd0 (by positivity) ?_
      exact mul_le_mul_of_nonneg_right h8_lt_10.le hsqrt_n_pos.le
    rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
    · rw [← hS0, mul_zero, zero_add]
      have h10 : (1 : ℝ) < 10 * Real.sqrt (n : ℝ) := by
        have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hn_pos.le]; norm_cast; omega
        linarith
      exact (div_lt_one (by positivity)).mpr (lt_of_le_of_lt hd1 h10)
    · have h1 : Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * S < (1 - 1 / (2 * (n : ℝ))) * S :=
        mul_lt_mul_of_pos_right hroot_lt hS_pos
      have h2 : (1 - 1 / (2 * (n : ℝ))) * S ≤ (1 - 1 / (2 * (n : ℝ))) * (1 - d ^ 2 / 4) := by
        rw [hd_sq]
        exact mul_le_mul_of_nonneg_left hS_le (by linarith)
      linarith
  have hcombine :
      C * (Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.sqrt (p * q)) +
        C * (Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.sqrt ((1 - p) * (1 - q))) +
        (2 / (n : ℝ)) * |p - q| * s * t ≤
      C * (Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * S + |p - q| / (10 * Real.sqrt (n : ℝ))) := by
    have : C * (Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.sqrt (p * q)) +
        C * (Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.sqrt ((1 - p) * (1 - q))) =
        C * (Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * S) := by
      simp only [S]; ring
    linarith [hterm3]
  have hstrict :
      C * (Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * S + |p - q| / (10 * Real.sqrt (n : ℝ))) <
        C * 1 :=
    mul_lt_mul_of_pos_left hbracket_lt hC_pos
  linarith

/-! ### Rectangle discrepancy induction for `GT_n` -/

/-- Injectivity of `Fin.snoc · b` on any subset of `BitString m`. -/
private theorem snoc_injOn (m : ℕ) (b : Bool) (S : Finset (BitString (m + 1))) :
    Set.InjOn (fun u : BitString m => Fin.snoc (α := fun _ => Bool) u b)
      ((fun u : BitString m => Fin.snoc (α := fun _ => Bool) u b) ⁻¹'
        (S : Set (BitString (m + 1)))) := by
  intro u₁ _ u₂ _ h
  simpa [Fin.init_snoc] using congrArg Fin.init h

/-- Helper: splitting a sum over a `Finset (BitString (m + 1))` by the most significant bit
`Fin.last m`. -/
private theorem sum_bitString_succ_split {m : ℕ} (S : Finset (BitString (m + 1)))
    (g : BitString (m + 1) → ℝ) :
    ∑ x ∈ S, g x =
      (∑ x' ∈ S.preimage (fun u => Fin.snoc (α := fun _ => Bool) u false)
          (snoc_injOn m false S), g (Fin.snoc (α := fun _ => Bool) x' false)) +
      (∑ x' ∈ S.preimage (fun u => Fin.snoc (α := fun _ => Bool) u true)
          (snoc_injOn m true S), g (Fin.snoc (α := fun _ => Bool) x' true)) := by
  classical
  have hdisj : Disjoint (S.filter fun x => x (Fin.last m) = false)
      (S.filter fun x => x (Fin.last m) = true) := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    simp only [Finset.mem_filter] at h0 h1
    exact Bool.false_ne_true (h0.2.symm.trans h1.2)
  have hunion : S = (S.filter fun x => x (Fin.last m) = false) ∪
      (S.filter fun x => x (Fin.last m) = true) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    cases hx : x (Fin.last m) <;> simp
  conv_lhs => rw [hunion, Finset.sum_union hdisj]
  have hside (b : Bool) :
      ∑ x ∈ S.filter (fun x => x (Fin.last m) = b), g x =
        ∑ x' ∈ S.preimage (fun u => Fin.snoc (α := fun _ => Bool) u b)
          (snoc_injOn m b S), g (Fin.snoc (α := fun _ => Bool) x' b) := by
    refine Finset.sum_bij (fun x _ => Fin.init x) (fun x hx => ?_) ?_ ?_ ?_
    · simp only [Finset.mem_filter] at hx
      rw [Finset.mem_preimage, ← hx.2, Fin.snoc_init_self]
      exact hx.1
    · intro x₁ hx₁ x₂ hx₂ hinit
      simp only [Finset.mem_filter] at hx₁ hx₂
      rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, hinit, hx₁.2, hx₂.2]
    · intro u hu
      rw [Finset.mem_preimage] at hu
      exact ⟨Fin.snoc (α := fun _ => Bool) u b,
        Finset.mem_filter.mpr ⟨hu, Fin.snoc_last _ _⟩, Fin.init_snoc _ _⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx
      rw [← hx.2, Fin.snoc_init_self]
  rw [hside false, hside true]

/-- Nonempty strict rectangle discrepancy bound: for every `m : ℕ` and
nonempty rectangle `S × T` in `BitString (m + 1) × BitString (m + 1)`, the rectangle
discrepancy of `GT_{m+1}` under `μ_{m+1}` is strictly less than
`20 * √((|S|/2^(m+1)) * (|T|/2^(m+1))) / √(m + 1)`. -/
theorem discrepancy_greaterThanSucc_rect_lt (m : ℕ) (S T : Finset (BitString (m + 1)))
    (hS : S.Nonempty) (hT : T.Nonempty) :
    |∑ x ∈ S, ∑ y ∈ T, (greaterThanDistSucc m (x, y)).toReal *
        signVal (greaterThanBits (m + 1) x y)| <
      20 * Real.sqrt ((S.card / (2 ^ (m + 1) : ℝ)) * (T.card / (2 ^ (m + 1) : ℝ))) /
        Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  induction m with
  | zero =>
    have hS1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
    have hT1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
    have hprod_ge : (1 / 4 : ℝ) ≤ (S.card / (2 ^ 1 : ℝ)) * (T.card / (2 ^ 1 : ℝ)) := by
      nlinarith
    have hsqrt_ge : (1 / 2 : ℝ) ≤
        Real.sqrt ((S.card / (2 ^ 1 : ℝ)) * (T.card / (2 ^ 1 : ℝ))) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hprod_ge
    have hsum_le :
        |∑ x ∈ S, ∑ y ∈ T, (greaterThanDistSucc 0 (x, y)).toReal *
            signVal (greaterThanBits 1 x y)| ≤ 1 := by
      calc
        |∑ x ∈ S, ∑ y ∈ T, (greaterThanDistSucc 0 (x, y)).toReal *
            signVal (greaterThanBits 1 x y)|
          ≤ ∑ x ∈ S, |∑ y ∈ T, (greaterThanDistSucc 0 (x, y)).toReal *
              signVal (greaterThanBits 1 x y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ S, ∑ y ∈ T, |(greaterThanDistSucc 0 (x, y)).toReal *
              signVal (greaterThanBits 1 x y)| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x ∈ S, ∑ y ∈ T, (greaterThanDistSucc 0 (x, y)).toReal := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [abs_mul, abs_signVal, mul_one, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∑ x : BitString 1, ∑ y : BitString 1, (greaterThanDistSucc 0 (x, y)).toReal := by
            refine (Finset.sum_le_sum fun x _ =>
              Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun _ =>
              Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        _ = 1 := by
            rw [← Fintype.sum_prod_type', Cslib.Probability.PMF.sum_toReal]
    simp only [zero_add, Nat.cast_one, Real.sqrt_one, div_one]
    linarith
  | succ m ih =>
    let S₀ : Finset (BitString (m + 1)) :=
      S.preimage (fun u => Fin.snoc (α := fun _ => Bool) u false) (snoc_injOn (m + 1) false S)
    let S₁ : Finset (BitString (m + 1)) :=
      S.preimage (fun u => Fin.snoc (α := fun _ => Bool) u true) (snoc_injOn (m + 1) true S)
    let T₀ : Finset (BitString (m + 1)) :=
      T.preimage (fun u => Fin.snoc (α := fun _ => Bool) u false) (snoc_injOn (m + 1) false T)
    let T₁ : Finset (BitString (m + 1)) :=
      T.preimage (fun u => Fin.snoc (α := fun _ => Bool) u true) (snoc_injOn (m + 1) true T)
    have hScard : S₀.card + S₁.card = S.card := by
      have := sum_bitString_succ_split S (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
      exact_mod_cast this.symm
    have hTcard : T₀.card + T₁.card = T.card := by
      have := sum_bitString_succ_split T (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
      exact_mod_cast this.symm
    let n : ℕ := m + 2
    have hn2 : 2 ≤ n := by omega
    have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    set s : ℝ := S.card / (2 ^ n : ℝ)
    set t : ℝ := T.card / (2 ^ n : ℝ)
    set p : ℝ := S₀.card / (S.card : ℝ)
    set q : ℝ := T₀.card / (T.card : ℝ)
    have hs0 : 0 < s := by positivity
    have ht0 : 0 < t := by positivity
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := (div_le_one hSpos).mpr (by exact_mod_cast (by omega : S₀.card ≤ S.card))
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := (div_le_one hTpos).mpr (by exact_mod_cast (by omega : T₀.card ≤ T.card))
    have hdens (A : Finset (BitString (m + 2))) (A₀ A₁ : Finset (BitString (m + 1)))
        (hApos : (0 : ℝ) < A.card) (hAcard : A₀.card + A₁.card = A.card) :
        (A.card / (2 ^ n : ℝ) ≤ 1) ∧
        ((A₀.card : ℝ) / (2 ^ (m + 1) : ℝ) =
          2 * (A₀.card / (A.card : ℝ)) * (A.card / (2 ^ n : ℝ))) ∧
        ((A₁.card : ℝ) / (2 ^ (m + 1) : ℝ) =
          2 * (1 - A₀.card / (A.card : ℝ)) * (A.card / (2 ^ n : ℝ))) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [div_le_one (by positivity)]
        have := Finset.card_le_univ A
        rw [BitString.card] at this
        exact_mod_cast this
      · simp only [n, pow_succ]
        field_simp [hApos.ne']
      · have h1 : (A₁.card : ℝ) = (A.card : ℝ) - (A₀.card : ℝ) := by
          have : (A₀.card : ℝ) + (A₁.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hAcard
          linarith
        rw [h1]
        simp only [n, pow_succ]
        field_simp [hApos.ne']
    obtain ⟨hs1, hs₀_eq, hs₁_eq⟩ := hdens S S₀ S₁ hSpos hScard
    obtain ⟨ht1, ht₀_eq, ht₁_eq⟩ := hdens T T₀ T₁ hTpos hTcard
    -- Split the rectangle sum into the 4 quadrant rectangles `S₀×T₀`, `S₁×T₁`, `S₀×T₁`, `S₁×T₀`.
    have hsplit :
        (∑ x ∈ S, ∑ y ∈ T, (greaterThanDistSucc (m + 1) (x, y)).toReal *
            signVal (greaterThanBits (m + 2) x y)) =
          ((m + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
            (∑ x' ∈ S₀, ∑ y' ∈ T₀, (greaterThanDistSucc m (x', y')).toReal *
              signVal (greaterThanBits (m + 1) x' y')) +
          ((m + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
            (∑ x' ∈ S₁, ∑ y' ∈ T₁, (greaterThanDistSucc m (x', y')).toReal *
              signVal (greaterThanBits (m + 1) x' y')) +
          (2 / (n : ℝ)) * (p - q) * s * t := by
      rw [sum_bitString_succ_split S]
      simp_rw [sum_bitString_succ_split T, Finset.sum_add_distrib]
      have hdiag (b : Bool) (A B : Finset (BitString (m + 1))) :
          (∑ x' ∈ A, ∑ y' ∈ B,
            (greaterThanDistSucc (m + 1)
                (Fin.snoc (α := fun _ => Bool) x' b,
                 Fin.snoc (α := fun _ => Bool) y' b)).toReal *
              signVal (greaterThanBits (m + 2)
                (Fin.snoc (α := fun _ => Bool) x' b)
                (Fin.snoc (α := fun _ => Bool) y' b))) =
          ((m + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
            (∑ x' ∈ A, ∑ y' ∈ B, (greaterThanDistSucc m (x', y')).toReal *
              signVal (greaterThanBits (m + 1) x' y')) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [greaterThanDistSucc_succ_apply_snoc, greaterThanBits_snoc]
        cases b <;>
          simp only [↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast] <;>
          (push_cast [n]; ring)
      have hoff (b : Bool) (A B : Finset (BitString (m + 1))) (u v : ℝ)
          (hA : (A.card : ℝ) / (2 ^ (m + 1) : ℝ) = 2 * u * s)
          (hB : (B.card : ℝ) / (2 ^ (m + 1) : ℝ) = 2 * v * t) :
          (∑ x' ∈ A, ∑ y' ∈ B,
            (greaterThanDistSucc (m + 1)
                (Fin.snoc (α := fun _ => Bool) x' b,
                 Fin.snoc (α := fun _ => Bool) y' !b)).toReal *
              signVal (greaterThanBits (m + 2)
                (Fin.snoc (α := fun _ => Bool) x' b)
                (Fin.snoc (α := fun _ => Bool) y' !b))) =
          signVal b * ((2 / (n : ℝ)) * u * v * s * t) := by
        have hconst : ∀ x' ∈ A, ∀ y' ∈ B,
            (greaterThanDistSucc (m + 1)
                (Fin.snoc (α := fun _ => Bool) x' b,
                 Fin.snoc (α := fun _ => Bool) y' !b)).toReal *
              signVal (greaterThanBits (m + 2)
                (Fin.snoc (α := fun _ => Bool) x' b)
                (Fin.snoc (α := fun _ => Bool) y' !b)) =
            signVal b * (2 * (n : ℝ) * (2 ^ (m + 1) : ℝ) * (2 ^ (m + 1) : ℝ))⁻¹ := by
          intro x' _ y' _
          rw [greaterThanDistSucc_succ_apply_snoc, greaterThanBits_snoc]
          cases b <;>
            simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
              ↓reduceIte, signVal_false, signVal_true, one_mul, neg_one_mul, mul_one, mul_neg_one,
              ENNReal.toReal_inv, ENNReal.toReal_natCast] <;>
            (push_cast [n]; rfl)
        rw [Finset.sum_congr rfl fun x' hx' =>
              Finset.sum_congr rfl fun y' hy' => hconst x' hx' y' hy']
        simp only [Finset.sum_const, nsmul_eq_mul]
        have h1 : (A.card : ℝ) = 2 * u * s * (2 ^ (m + 1) : ℝ) := by
          rw [← hA, div_mul_cancel₀ _ (by positivity)]
        have h2 : (B.card : ℝ) = 2 * v * t * (2 ^ (m + 1) : ℝ) := by
          rw [← hB, div_mul_cancel₀ _ (by positivity)]
        rw [h1, h2]
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn_ne]
      have h01 := hoff false S₀ T₁ p (1 - q) hs₀_eq ht₁_eq
      have h10 := hoff true S₁ T₀ (1 - p) q hs₁_eq ht₀_eq
      simp only [Bool.not_false, Bool.not_true, signVal_false, signVal_true] at h01 h10
      rw [hdiag false S₀ T₀, hdiag true S₁ T₁, h01, h10]
      ring
    -- Apply the induction hypothesis to `(S₀, T₀)` and `(S₁, T₁)`.
    have hbound_diag (A B : Finset (BitString (m + 1))) (u v : ℝ)
        (hA : (A.card : ℝ) / (2 ^ (m + 1) : ℝ) = 2 * u * s)
        (hB : (B.card : ℝ) / (2 ^ (m + 1) : ℝ) = 2 * v * t) :
        |∑ x' ∈ A, ∑ y' ∈ B, (greaterThanDistSucc m (x', y')).toReal *
            signVal (greaterThanBits (m + 1) x' y')| ≤
          20 * Real.sqrt (2 * u * s * (2 * v * t)) / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      rw [← hA, ← hB]
      by_cases hne : A.Nonempty ∧ B.Nonempty
      · exact (ih A B hne.1 hne.2).le
      · rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hne
        rcases hne with rfl | rfl <;> simp
    have hbound00 := hbound_diag S₀ T₀ p q hs₀_eq ht₀_eq
    have hbound11 := hbound_diag S₁ T₁ (1 - p) (1 - q) hs₁_eq ht₁_eq
    have hcoeff_nonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by positivity
    have htri :
        |∑ x ∈ S, ∑ y ∈ T, (greaterThanDistSucc (m + 1) (x, y)).toReal *
            signVal (greaterThanBits (m + 2) x y)| ≤
          ((m + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
            (20 * Real.sqrt (2 * p * s * (2 * q * t)) / Real.sqrt ((m + 1 : ℕ) : ℝ)) +
          ((m + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
            (20 * Real.sqrt (2 * (1 - p) * s * (2 * (1 - q) * t)) / Real.sqrt ((m + 1 : ℕ) : ℝ)) +
          (2 / (n : ℝ)) * |p - q| * s * t := by
      rw [hsplit]
      have h1 := abs_add_le
        (((m + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
            (∑ x' ∈ S₀, ∑ y' ∈ T₀, (greaterThanDistSucc m (x', y')).toReal *
              signVal (greaterThanBits (m + 1) x' y')) +
          ((m + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
            (∑ x' ∈ S₁, ∑ y' ∈ T₁, (greaterThanDistSucc m (x', y')).toReal *
              signVal (greaterThanBits (m + 1) x' y')))
        ((2 / (n : ℝ)) * (p - q) * s * t)
      have h2 := abs_add_le
        (((m + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
            (∑ x' ∈ S₀, ∑ y' ∈ T₀, (greaterThanDistSucc m (x', y')).toReal *
              signVal (greaterThanBits (m + 1) x' y')))
        (((m + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) *
            (∑ x' ∈ S₁, ∑ y' ∈ T₁, (greaterThanDistSucc m (x', y')).toReal *
              signVal (greaterThanBits (m + 1) x' y')))
      have h3 : |(2 / (n : ℝ)) * (p - q) * s * t| = (2 / (n : ℝ)) * |p - q| * s * t := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ)),
          abs_of_pos hs0, abs_of_pos ht0]
      rw [abs_mul, abs_mul, abs_of_nonneg hcoeff_nonneg] at h2
      have hm1 := mul_le_mul_of_nonneg_left hbound00 hcoeff_nonneg
      have hm2 := mul_le_mul_of_nonneg_left hbound11 hcoeff_nonneg
      linarith
    have hstep := gt_induction_step_lt hn2 hs0 hs1 ht0 ht1 hp0 hp1 hq0 hq1
    have hsub : n - 1 = m + 1 := rfl
    rw [hsub] at hstep
    exact htri.trans_lt hstep

/-- General non-strict rectangle discrepancy bound for possibly empty rectangles. -/
theorem discrepancy_greaterThanSucc_rect_le (m : ℕ) (S T : Finset (BitString (m + 1))) :
    |∑ x ∈ S, ∑ y ∈ T, (greaterThanDistSucc m (x, y)).toReal *
        signVal (greaterThanBits (m + 1) x y)| ≤
      20 * Real.sqrt ((S.card / (2 ^ (m + 1) : ℝ)) * (T.card / (2 ^ (m + 1) : ℝ))) /
        Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  by_cases h : S.Nonempty ∧ T.Nonempty
  · exact (discrepancy_greaterThanSucc_rect_lt m S T h.1 h.2).le
  · rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at h
    rcases h with rfl | rfl <;> simp

/-- The discrepancy of `GT_{m+1}` with respect to `μ_{m+1}`
is strictly less than `20 / √(m + 1)`. -/
private theorem discrepancy_greaterThanSucc_lt (m : ℕ) :
    Cslib.Communication.discrepancy (greaterThanDistSucc m) (greaterThanBits (m + 1)) <
      20 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  obtain ⟨S, T, hST⟩ :=
    Cslib.Communication.exists_abs_sum_eq_discrepancy (greaterThanDistSucc m)
      (greaterThanBits (m + 1))
  rw [← hST]
  by_cases h : S.Nonempty ∧ T.Nonempty
  · refine (discrepancy_greaterThanSucc_rect_lt m S T h.1 h.2).trans_le ?_
    have hs1 : (S.card : ℝ) / (2 ^ (m + 1) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := Finset.card_le_univ S
      rw [BitString.card] at this
      exact_mod_cast this
    have ht1 : (T.card : ℝ) / (2 ^ (m + 1) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := Finset.card_le_univ T
      rw [BitString.card] at this
      exact_mod_cast this
    have hsqrt_le :
        Real.sqrt ((S.card / (2 ^ (m + 1) : ℝ)) * (T.card / (2 ^ (m + 1) : ℝ))) ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_
      have h0 : (0 : ℝ) ≤ S.card / (2 ^ (m + 1) : ℝ) := by positivity
      have h1 : (0 : ℝ) ≤ T.card / (2 ^ (m + 1) : ℝ) := by positivity
      nlinarith
    have hnum :
        20 * Real.sqrt ((S.card / (2 ^ (m + 1) : ℝ)) * (T.card / (2 ^ (m + 1) : ℝ))) ≤ 20 := by
      linarith
    exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
  · rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at h
    rcases h with rfl | rfl
    · simp only [Finset.sum_empty, abs_zero]
      positivity
    · simp only [Finset.sum_empty, Finset.sum_const_zero, abs_zero]
      positivity

/-- For every `n ≥ 1`, the discrepancy of `GT_n` with respect to `greaterThanDist n hn` is
strictly less than `20 / √n`. -/
theorem discrepancy_greaterThan_lt (n : ℕ) (hn : 0 < n) :
    Cslib.Communication.discrepancy (greaterThanDist n hn) (greaterThanBits n) <
      20 / Real.sqrt (n : ℝ) := by
  let e : BitString (n - 1 + 1) ≃ BitString n :=
    Equiv.arrowCongr (finCongr (Nat.sub_add_cancel hn)) (Equiv.refl Bool)
  have hdisc :
      Cslib.Communication.discrepancy (greaterThanDist n hn) (greaterThanBits n) =
        Cslib.Communication.discrepancy (greaterThanDistSucc (n - 1))
          (fun x y => greaterThanBits n (e x) (e y)) :=
    (Cslib.Communication.discrepancy_comap_equiv e e (greaterThanDist n hn)
      (greaterThanDistSucc (n - 1)) (greaterThanBits n) fun x y => by
        change greaterThanDistSucc (n - 1) (x, y) =
          ((greaterThanDistSucc (n - 1)).map (Equiv.prodCongr e e)) (e x, e y)
        rw [Cslib.Probability.PMF.map_equiv_apply]
        simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.symm_apply_apply]).symm
  rw [hdisc]
  have hgt : (fun x y : BitString (n - 1 + 1) => greaterThanBits n (e x) (e y)) =
      greaterThanBits (n - 1 + 1) := by
    funext x y
    simp only [greaterThanBits, Cslib.Communication.greaterThan, Fin.lt_def]
    congr 1
    have hval (z : BitString (n - 1 + 1)) :
        (BitString.equivFin n (e z) : ℕ) = (BitString.equivFin (n - 1 + 1) z : ℕ) := by
      rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
      refine (Equiv.sum_comp (finCongr (Nat.sub_add_cancel hn))
        (fun i : Fin n => (e z i).toNat * 2 ^ (i : ℕ))).symm.trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [e, Equiv.arrowCongr_apply, finCongr_apply]
    simp [hval]
  rw [hgt]
  have hsub : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  simpa [hsub] using discrepancy_greaterThanSucc_lt (n - 1)

/-- Public-coin randomized communication complexity lower bound for the `n`-bit Greater-Than
function: any `1/3`-error public-coin protocol requires at least `log₂(n) / 2 - 6` bits. -/
theorem ecomplexity_greaterThan_lower_bound (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal (Real.logb 2 (n : ℝ) / 2 - 6) ≤
      (Cslib.Communication.PublicCoin.ecomplexityFun (1 / 3) (greaterThanBits n) : ℝ≥0∞) := by
  cases h : Cslib.Communication.PublicCoin.ecomplexityFun (1 / 3) (greaterThanBits n)
      using ENat.recTopCoe with
  | top => simp
  | coe c =>
      have hle' : Cslib.Communication.PublicCoin.ecomplexityFun (1 / 2 - 1 / 6)
          (greaterThanBits n) ≤ c := by
        rw [show (1 / 2 - 1 / 6 : ℝ) = 1 / 3 by norm_num]
        exact h.le
      have hdisc := Cslib.Communication.PublicCoin.two_mul_le_two_pow_mul_discrepancy
        (γ := 1 / 6) (c := c) hle' (greaterThanDist n hn)
      have hlt := discrepancy_greaterThan_lt n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hbound : Real.sqrt (n : ℝ) ≤ 60 * (2 : ℝ) ^ c := by
        have h1 : (1 / 3 : ℝ) < (2 : ℝ) ^ c * (20 / Real.sqrt (n : ℝ)) := by
          have : (2 : ℝ) ^ c * Cslib.Communication.discrepancy (greaterThanDist n hn)
              (greaterThanBits n) < (2 : ℝ) ^ c * (20 / Real.sqrt (n : ℝ)) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
          linarith
        have h2 := (lt_div_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp (by
          rw [← mul_div_assoc] at h1; exact h1)
        linarith
      have hlog : Real.logb 2 (n : ℝ) / 2 - 6 ≤ (c : ℝ) := by
        have h60 : Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ (c + 6) := by
          have : (60 : ℝ) ≤ 64 := by norm_num
          have h64 : (2 : ℝ) ^ (c + 6) = 64 * (2 : ℝ) ^ c := by rw [pow_add]; ring
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ c by positivity]
        have hlog1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (Real.sqrt_pos.mpr hn_pos) h60
        rw [Real.logb_two_pow, Real.sqrt_eq_rpow,
          Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog1
        push_cast at hlog1
        linarith
      rw [ENat.toENNReal_coe]
      simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hlog

end Cslib.Communication

