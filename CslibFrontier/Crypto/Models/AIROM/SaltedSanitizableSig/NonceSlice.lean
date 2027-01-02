/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Product -- shake: keep

/-!
# Shared Nonce-Slice Planting and Key-Hitting Engine

Internal helper module shared by `SanAccEngine` (Sanitizer-Accountability Event 2) and
`Transparency` (hybrid decoupling of per-signature nonces `x : Nonce`).

Embeds the `(a, x)` nonce slice `Unit + (FixMsg x MutMsg)` into `Salt x SanitRoQuery` via
`Sum.inl () |-> (a, .com x)` and `Sum.inr (fm, mm) |-> (a, .tag x fm mm)`, supplies the `badNonces`
budget bound `sum_a (badNonces O a).card <= P` for `SaltedSlice.bfrom_weighted_resample_le`, and
exposes `queryNonce` / `plantNonce_eq_of_not_hit` for reuse with `SaltedSlice.evalFlagOf`,
`SaltedSlice.abs_plantOf_step_le`, and `SaltedSlice.sum_evalFlagOf_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section NonceSlice

variable {SanPK Salt FixMsg MutMsg Nonce R : Type}

/-- Domain of the `(a, x)` nonce slice inside `SanitRoQuery`: `Sum.inl ()` selects `.com x`, and
`Sum.inr (fm, mm)` selects `.tag x fm mm`. -/
public abbrev NonceSliceDom (FixMsg MutMsg : Type) : Type :=
  Unit ⊕ (FixMsg × MutMsg)

/-- Injection of the `(a, x)` nonce slice into `Salt x SanitRoQuery`. -/
@[expose] public def nonceSliceEmbed (a : Salt) (x : Nonce) :
    NonceSliceDom FixMsg MutMsg → Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R
  | Sum.inl () => (a, .com x)
  | Sum.inr (fm, mm) => (a, .tag x fm mm)

/-- `nonceSliceEmbed a x` is injective. -/
public theorem nonceSliceEmbed_injective (a : Salt) (x : Nonce) :
    Function.Injective
      (nonceSliceEmbed (SanPK := SanPK) (FixMsg := FixMsg) (MutMsg := MutMsg) (R := R) a x) := by
  rintro (⟨⟩ | ⟨fm1, mm1⟩) (⟨⟩ | ⟨fm2, mm2⟩) h
  · rfl
  · simp only [nonceSliceEmbed, Prod.mk.injEq, reduceCtorEq, and_false] at h
  · simp only [nonceSliceEmbed, Prod.mk.injEq, reduceCtorEq, and_false] at h
  · simp only [nonceSliceEmbed, Prod.mk.injEq, SanitRoQuery.tag.injEq] at h
    rcases h with ⟨_, _, rfl, rfl⟩
    rfl

/-- Extract the optional nonce referenced by a `SanitRoQuery` (`some x` for `.com x` or
`.tag x _ _`, `none` for `.sig` and `.cham`). -/
@[expose] public def queryNonce : SanitRoQuery SanPK FixMsg MutMsg Nonce R → Option Nonce
  | .com x => some x
  | .tag x _ _ => some x
  | .sig _ _ _ _ => none
  | .cham _ => none

/-- Replace the `(a, x)` nonce slice of `H` with `f : NonceSliceDom FixMsg MutMsg -> R`. -/
@[expose] public def plantNonce [DecidableEq Salt] [DecidableEq Nonce] (a : Salt) (x : Nonce)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (f : NonceSliceDom FixMsg MutMsg → R) :
    Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R
  | (a', .com x') => if a' = a ∧ x' = x then f (Sum.inl ()) else H (a', .com x')
  | (a', .tag x' fm mm) => if a' = a ∧ x' = x then f (Sum.inr (fm, mm)) else H (a', .tag x' fm mm)
  | q => H q

/-- Extending `f` along `nonceSliceEmbed a x` over `H` equals `plantNonce a x H f`. -/
public theorem extend_eq_plantNonce [DecidableEq Salt] [DecidableEq Nonce] (a : Salt) (x : Nonce)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (f : NonceSliceDom FixMsg MutMsg → R) :
    Function.extend (nonceSliceEmbed a x) f H = plantNonce a x H f := by
  funext ⟨a', q⟩
  cases q with
  | com x' =>
    by_cases h : a' = a ∧ x' = x
    · rcases h with ⟨rfl, rfl⟩
      change Function.extend (nonceSliceEmbed a' x') f H (nonceSliceEmbed a' x' (Sum.inl ())) = _
      rw [(nonceSliceEmbed_injective a' x').extend_apply]
      simp [plantNonce]
    · have hnot : ¬ ∃ u : NonceSliceDom FixMsg MutMsg,
          nonceSliceEmbed (SanPK := SanPK) (R := R) a x u = (a', SanitRoQuery.com x') := by
        rintro ⟨⟨⟩ | ⟨_, _⟩, hu⟩
        · simp only [nonceSliceEmbed, Prod.mk.injEq, SanitRoQuery.com.injEq] at hu
          exact h ⟨hu.1.symm, hu.2.symm⟩
        · simp only [nonceSliceEmbed, Prod.mk.injEq, reduceCtorEq, and_false] at hu
      rw [Function.extend_apply' _ _ _ hnot]
      simp [plantNonce, h]
  | tag x' fm mm =>
    by_cases h : a' = a ∧ x' = x
    · rcases h with ⟨rfl, rfl⟩
      change Function.extend (nonceSliceEmbed a' x') f H
        (nonceSliceEmbed a' x' (Sum.inr (fm, mm))) = _
      rw [(nonceSliceEmbed_injective a' x').extend_apply]
      simp [plantNonce]
    · have hnot : ¬ ∃ u : NonceSliceDom FixMsg MutMsg,
          nonceSliceEmbed (SanPK := SanPK) (R := R) a x u = (a', SanitRoQuery.tag x' fm mm) := by
        rintro ⟨⟨⟩ | ⟨_, _⟩, hu⟩
        · simp only [nonceSliceEmbed, Prod.mk.injEq, reduceCtorEq, and_false] at hu
        · simp only [nonceSliceEmbed, Prod.mk.injEq, SanitRoQuery.tag.injEq] at hu
          rcases hu with ⟨hu1, hu2, _, _⟩
          exact h ⟨hu1.symm, hu2.symm⟩
      rw [Function.extend_apply' _ _ _ hnot]
      simp [plantNonce, h]
  | sig pkSan fm tc d =>
    have hnot : ¬ ∃ u : NonceSliceDom FixMsg MutMsg,
        nonceSliceEmbed (SanPK := SanPK) (R := R) a x u = (a', SanitRoQuery.sig pkSan fm tc d) := by
      rintro ⟨⟨⟩ | ⟨_, _⟩, hu⟩ <;> simp only [nonceSliceEmbed, Prod.mk.injEq, reduceCtorEq,
        and_false] at hu
    rw [Function.extend_apply' _ _ _ hnot]
    rfl
  | cham u =>
    have hnot : ¬ ∃ v : NonceSliceDom FixMsg MutMsg,
        nonceSliceEmbed (SanPK := SanPK) (R := R) a x v = (a', SanitRoQuery.cham u) := by
      rintro ⟨⟨⟩ | ⟨_, _⟩, hv⟩ <;> simp only [nonceSliceEmbed, Prod.mk.injEq, reduceCtorEq,
        and_false] at hv
    rw [Function.extend_apply' _ _ _ hnot]
    rfl

/-- Fixed nonces under salt `a` in a bit-fixing oracle `O`. -/
@[expose] public def badNonces [DecidableEq Salt] [DecidableEq Nonce] {P : ℕ}
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P) (a : Salt) :
    Finset Nonce :=
  (O.fixed.filter fun q => q.1 = a).biUnion fun q => (queryNonce q.2).toFinset

/-- Any nonce `x` outside `badNonces O a` has its entire `(a, x)` slice unfixed in `O`. -/
public theorem nonceSliceEmbed_notMem_fixed [DecidableEq Salt] [DecidableEq Nonce] {P : ℕ}
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (a : Salt) (x : Nonce) (hx : x ∉ badNonces O a) (u : NonceSliceDom FixMsg MutMsg) :
    nonceSliceEmbed a x u ∉ O.fixed := by
  intro hmem
  apply hx
  refine Finset.mem_biUnion.mpr ⟨nonceSliceEmbed a x u, Finset.mem_filter.mpr ⟨hmem, ?_⟩, ?_⟩
  · cases u with
    | inl u =>
      cases u
      rfl
    | inr p => rfl
  · cases u with
    | inl u =>
      cases u
      simp [nonceSliceEmbed, queryNonce]
    | inr p => simp [nonceSliceEmbed, queryNonce]

/-- Total count of bad nonces across all salts is at most `P`. -/
public theorem sum_card_badNonces_le [Fintype Salt] [DecidableEq Salt] [DecidableEq Nonce] {P : ℕ}
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P) :
    ∑ a : Salt, (badNonces O a).card ≤ P := by
  have h1 (a : Salt) : (badNonces O a).card ≤ (O.fixed.filter fun q => q.1 = a).card := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ q ∈ O.fixed.filter (fun q => q.1 = a), ((queryNonce q.2).toFinset).card
        ≤ ∑ _ ∈ O.fixed.filter (fun q => q.1 = a), 1 := Finset.sum_le_sum fun q _ => by
          cases queryNonce q.2 <;> simp
      _ = (O.fixed.filter fun q => q.1 = a).card := by simp
  exact (Finset.sum_le_sum fun a _ => h1 a).trans
    ((Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := O.fixed)
      (t := (Finset.univ : Finset Salt)) fun _ _ => Finset.mem_univ _).symm ▸ O.card_le)

/-- Pointwise agreement of `plantNonce a x H f` with `H` outside the `(a, x)` nonce slice
selected by `queryNonce`. -/
public theorem plantNonce_eq_of_not_hit [DecidableEq Salt] [DecidableEq Nonce]
    (a : Salt) (x : Nonce) (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (f : NonceSliceDom FixMsg MutMsg → R) (q : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R)
    (h : ¬ (q.1 = a ∧ queryNonce q.2 = some x)) :
    plantNonce a x H f q = H q := by
  rcases q with ⟨a', rq⟩
  cases rq with
  | sig _ _ _ _ => rfl
  | cham _ => rfl
  | com x' =>
    have h' : ¬ (a' = a ∧ x' = x) := fun ⟨h1, h2⟩ => h ⟨h1, by simp [queryNonce, h2]⟩
    simp [plantNonce, h']
  | tag x' fm mm =>
    have h' : ¬ (a' = a ∧ x' = x) := fun ⟨h1, h2⟩ => h ⟨h1, by simp [queryNonce, h2]⟩
    simp [plantNonce, h']

private theorem sum_uniformOracle_update [Nonempty R] [Fintype FixMsg] [DecidableEq FixMsg]
    [Fintype MutMsg] [DecidableEq MutMsg] [Fintype R]
    (u : NonceSliceDom FixMsg MutMsg) (F : (NonceSliceDom FixMsg MutMsg → R) → ℝ) :
    ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal * F f =
      ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        ((Fintype.card R : ℝ)⁻¹ * ∑ t' : R, F (Function.update f u t')) := by
  have hupd := congrArg (fun ν : PMF (NonceSliceDom FixMsg MutMsg → R) =>
      ∑ f, (ν f).toReal * F f)
    (Probability.PMF.uniformOfFintype_update (ι := NonceSliceDom FixMsg MutMsg) (γ := R) u).symm
  rw [Probability.PMF.sum_bind_mul] at hupd
  calc ∑ f, (uniformOracle _ R f).toReal * F f
      = ∑ t' : R, (PMF.uniformOfFintype R t').toReal *
          ∑ f, (uniformOracle _ R f).toReal * F (Function.update f u t') := by
        simpa only [uniformOracle, Probability.PMF.sum_map_mul] using hupd
    _ = ∑ f, (uniformOracle _ R f).toReal *
          ((Fintype.card R : ℝ)⁻¹ * ∑ t' : R, F (Function.update f u t')) := by
        simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Under a uniform `NonceSliceDom -> R` table, the coordinate `f u1` at any `u1 != u0` is
independent of `f u0` and uniform over `R`. -/
public theorem sum_uniformOracle_coord_indep [Nonempty R] [Fintype FixMsg] [DecidableEq FixMsg]
    [Fintype MutMsg] [DecidableEq MutMsg] [Fintype R]
    {u0 u1 : NonceSliceDom FixMsg MutMsg} (hne : u0 ≠ u1) (g : R → R → ℝ) :
    ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal * g (f u0) (f u1) =
      ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        ((Fintype.card R : ℝ)⁻¹ * ∑ t' : R, g (f u0) t') := by
  rw [sum_uniformOracle_update u1 (fun f => g (f u0) (f u1))]
  refine Finset.sum_congr rfl fun f _ => congrArg (_ * ·) (congrArg _ ?_)
  exact Finset.sum_congr rfl fun t' _ => by simp [Function.update_of_ne hne]

private def hitCoordInd [DecidableEq R] (f : NonceSliceDom FixMsg MutMsg → R) :
    Option (NonceSliceDom FixMsg MutMsg × R) → ℝ
  | none => 0
  | some (u2, y) => if f u2 = y then 1 else 0

private theorem sum_uniformOracle_twoCoord_pair_le {α : Type} [Nonempty R]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype R] [DecidableEq R]
    (u0 u1 : NonceSliceDom FixMsg MutMsg) (tc tg : R) (ν : PMF α)
    (hitCoord : α → Option (NonceSliceDom FixMsg MutMsg × R))
    (hdisj : ∀ a u2 y, hitCoord a = some (u2, y) → u2 ≠ u0 ∧ u2 ≠ u1) :
    ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        (if f u0 = tc ∧ f u1 = tg then
          ∑' a, (ν a).toReal * hitCoordInd f (hitCoord a)
        else 0) ≤
      (Fintype.card R : ℝ)⁻¹ * ∑ f : NonceSliceDom FixMsg MutMsg → R,
        (uniformOracle _ R f).toReal * (if f u0 = tc ∧ f u1 = tg then (1 : ℝ) else 0) := by
  let hitB (f : NonceSliceDom FixMsg MutMsg → R) (a : α) : Bool :=
    decide (f u0 = tc ∧ f u1 = tg) && match hitCoord a with
      | none => false
      | some (u2, y) => decide (f u2 = y)
  let G : PMF Bool := (uniformOracle _ R).bind fun f => ν.bind fun a => PMF.pure (hitB f a)
  let E : PMF Bool := (uniformOracle _ R).bind fun f => PMF.pure (decide (f u0 = tc ∧ f u1 = tg))
  have hL : ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        (if f u0 = tc ∧ f u1 = tg then ∑' a, (ν a).toReal * hitCoordInd f (hitCoord a) else 0) =
      (G true).toReal := by
    rw [Probability.PMF.bind_apply_toReal]
    refine Finset.sum_congr rfl fun f _ => congrArg (_ * ·) ?_
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)]
    by_cases hc : f u0 = tc ∧ f u1 = tg
    · simp only [hc, and_self, ↓reduceIte, hitB, decide_true, Bool.true_and]
      refine tsum_congr fun a => by
        rw [ENNReal.toReal_mul]
        cases hitCoord a <;> simp [hitCoordInd]
        split_ifs <;> simp
    · simp [hc, hitB]
  have hR : (Fintype.card R : ℝ)⁻¹ * ∑ f : NonceSliceDom FixMsg MutMsg → R,
        (uniformOracle _ R f).toReal * (if f u0 = tc ∧ f u1 = tg then (1 : ℝ) else 0) =
      ((Fintype.card R : ENNReal)⁻¹ * E true).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Probability.PMF.bind_apply_toReal]
    exact congrArg _ (Finset.sum_congr rfl fun f _ => by
      by_cases hc : f u0 = tc ∧ f u1 = tg <;> simp [hc])
  rw [hL, hR]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (PMF.apply_ne_top _ _)) ?_
  rw [show G = ν.bind fun a => (uniformOracle _ R).bind fun f => PMF.pure (hitB f a) from
    PMF.bind_comm .., PMF.bind_apply]
  refine Probability.PMF.tsum_mul_le_of_support ν fun a _ => ?_
  cases hha : hitCoord a with
  | none => simp [hitB, hha]
  | some p =>
    rcases p with ⟨u2, y⟩
    have ⟨h20, h21⟩ := hdisj a u2 y hha
    have hupd := congrArg (fun μ : PMF (NonceSliceDom FixMsg MutMsg → R) =>
      (μ.bind fun f => PMF.pure (hitB f a)) true) (Probability.PMF.uniformOfFintype_update u2).symm
    change ((PMF.uniformOfFintype _).bind fun f => PMF.pure (hitB f a)) true ≤ _
    rw [hupd, PMF.bind_bind]
    simp_rw [PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm, PMF.bind_apply, tsum_fintype]
    rw [show (Fintype.card R : ENNReal)⁻¹ * E true =
        ∑ f : NonceSliceDom FixMsg MutMsg → R, (PMF.uniformOfFintype _ f) *
          ((Fintype.card R : ENNReal)⁻¹ * (if f u0 = tc ∧ f u1 = tg then 1 else 0)) by
      simp [E, uniformOracle, PMF.bind_apply, Finset.mul_sum, mul_comm]]
    refine le_of_eq (Finset.sum_congr rfl fun f _ => congrArg (_ * ·) ?_)
    rw [PMF.bind_apply, tsum_fintype]
    simp_rw [PMF.uniformOfFintype_apply, ← Finset.mul_sum]
    refine congrArg _ ?_
    simp only [hitB, hha, Function.update_of_ne h20.symm, Function.update_of_ne h21.symm,
      Function.update_self]
    by_cases hc : f u0 = tc ∧ f u1 = tg <;> simp [hc]

/-- If a `PMF a` depends on a uniform `NonceSliceDom -> R` table only through two coordinates
`(f u0, f u1)` and tests whether `f u2 = y` on some third coordinate `u2 != u0, u1`, the expected
hit probability is at most `1 / |R|`. -/
public theorem sum_uniformOracle_twoCoord_hit_le {α : Type} [Nonempty R]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype R] [DecidableEq R]
    (u0 u1 : NonceSliceDom FixMsg MutMsg) (ν : R → R → PMF α)
    (hitCoord : α → Option (NonceSliceDom FixMsg MutMsg × R))
    (hdisj : ∀ a u2 y, hitCoord a = some (u2, y) → u2 ≠ u0 ∧ u2 ≠ u1) :
    ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        (∑' a, (ν (f u0) (f u1) a).toReal * match hitCoord a with
          | none => (0 : ℝ) | some (u2, y) => if f u2 = y then 1 else 0) ≤
      1 / (Fintype.card R : ℝ) := by
  have hpart (f : NonceSliceDom FixMsg MutMsg → R) (F : R → R → ℝ) :
      F (f u0) (f u1) = ∑ tc : R, ∑ tg : R, if f u0 = tc ∧ f u1 = tg then F tc tg else 0 := by
    rw [Finset.sum_eq_single (f u0), Finset.sum_eq_single (f u1)]
    · simp
    · exact fun tg _ hne => by simp [Ne.symm hne]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun tc _ hne => by simp [Ne.symm hne]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hinner (tc : R) :
      ∑ f : NonceSliceDom FixMsg MutMsg → R, ∑ tg : R,
          (if f u0 = tc ∧ f u1 = tg then (uniformOracle _ R f).toReal *
            ∑' a, (ν tc tg a).toReal * hitCoordInd f (hitCoord a) else 0) ≤
        (Fintype.card R : ℝ)⁻¹ * ∑ tg : R, ∑ f : NonceSliceDom FixMsg MutMsg → R,
          (uniformOracle _ R f).toReal * (if f u0 = tc ∧ f u1 = tg then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun tg _ => ?_
    refine (Finset.sum_congr rfl fun f _ => ?_).trans_le
      (sum_uniformOracle_twoCoord_pair_le u0 u1 tc tg (ν tc tg) hitCoord hdisj)
    by_cases hc : f u0 = tc ∧ f u1 = tg <;> simp [hc]
  refine (Finset.sum_congr rfl fun f _ => hpart f (fun tc tg => (uniformOracle _ R f).toReal *
    ∑' a, (ν tc tg a).toReal * hitCoordInd f (hitCoord a))).trans_le ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun tc _ => hinner tc).trans_eq ?_
  rw [← Finset.mul_sum, one_div]
  refine (congrArg ((Fintype.card R : ℝ)⁻¹ * ·) ((Finset.sum_congr rfl fun tc _ =>
    Finset.sum_comm).trans (Finset.sum_comm.trans ?_))).trans (mul_one _)
  have h1 (f : NonceSliceDom FixMsg MutMsg → R) :
      ∑ tc : R, ∑ tg : R, (uniformOracle _ R f).toReal *
        (if f u0 = tc ∧ f u1 = tg then (1 : ℝ) else 0) = (uniformOracle _ R f).toReal := by
    have := (hpart f (fun _ _ => (uniformOracle _ R f).toReal)).symm
    refine (Finset.sum_congr rfl fun tc _ => Finset.sum_congr rfl fun tg _ => ?_).trans this
    by_cases hc : f u0 = tc ∧ f u1 = tg <;> simp [hc]
  simp_rw [h1]
  exact Probability.PMF.sum_toReal _

end NonceSlice

end Cslib.Crypto.AIROM.SaltedSanitizableSig
