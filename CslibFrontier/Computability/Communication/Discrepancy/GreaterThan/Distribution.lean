/-
Copyright (c) 2026 Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Greater-Than Function and Its Hard Shared-Prefix Distribution

Defines the `n`-bit Greater-Than Boolean function `greaterThanBits` and the hard shared-prefix
joint distribution `greaterThanDist` / `greaterThanDistSucc` / `greaterThanDistExplicit` used in
the `O(1 / √n)` discrepancy upper bound for Greater-Than.

## Main definitions

* `Cslib.Communication.greaterThanBits`: the Greater-Than Boolean function on `n`-bit strings
  (with `Fin.last` as the most significant bit), reusing `Cslib.Communication.greaterThan` via
  `Cslib.BitString.equivFin`.
* `Cslib.Communication.greaterThanDist`, `Cslib.Communication.greaterThanDistSucc`,
  `Cslib.Communication.greaterThanDistExplicit`: the hard joint distribution on pairs of bit
  strings, defined both recursively on the most significant bit and via an explicit three-step
  sampling procedure via `Cslib.Communication.greaterThanSplitAt`.

## Main results

* `Cslib.Communication.greaterThanBits_snoc`: splitting `greaterThanBits (n + 1)` on the most
  significant bit.
* `Cslib.Communication.greaterThanDistSucc_zero_apply`,
  `Cslib.Communication.greaterThanDistSucc_succ_apply_snoc`: point-mass formulas for
  `greaterThanDistSucc`.
* `Cslib.Communication.greaterThanDistExplicit_eq_greaterThanDistSucc`: the explicit three-step
  sampling distribution agrees identically with the recursive definition `greaterThanDistSucc`.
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
  · refine Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _ fun ⟨w, u, v⟩ _ h => ?_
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
  · refine Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _ fun q _ h => ?_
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
  simp only [greaterThanDistSucc, Cslib.Probability.PMF.bind_bool_apply, topCoin_apply, ↓reduceIte,
    Bool.false_eq_true, gtDiffMSB_apply_snoc, PMF.uniformOfFintype_apply, Fintype.card_bool,
    map_snocPair_apply]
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
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Cslib.Probability.PMF.bind_bool_apply,
    topCoin_apply, ↓reduceIte, Bool.false_eq_true, PMF.pure_apply]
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
    rw [uniform_fin_succ_eq_bernoulli m, greaterThanDistSucc]
    pmf_swap with isTop
    cases isTop
    · -- `k = Fin.castSucc j`: the top bits agree
      simp only [Bool.false_eq_true, ↓reduceIte,
        uniformOfFintype_map_greaterThanSplitAt_castSucc, ← ih, pmf_norm]
      pmf_swap
    · -- `k = Fin.last (m + 1)`: the top bits differ
      simp only [↓reduceIte, PMF.pure_bind, uniformOfFintype_map_greaterThanSplitAt_last]

end Cslib.Communication
