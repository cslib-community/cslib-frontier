/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shared Nonce-Slice Planting and Key-Hitting Engine

Internal helper module shared by `SanAccEngine` (Sanitizer-Accountability Event 2) and
`Transparency` (hybrid decoupling of per-signature nonces `x : Nonce`).

Embeds the `(a, x)` nonce slice `Unit + (FixMsg x MutMsg)` into `Salt x SanitRoQuery` via
`Sum.inl () |-> (a, .com x)` and `Sum.inr (fm, mm) |-> (a, .tag x fm mm)`, supplies the `badNonces`
budget bound `sum_a (badNonces O a).card <= P` for `SaltedSlice.bfrom_weighted_resample_le`, and
proves the nonce-hit latching separation (`abs_plantNonce_step_le`) and query-bounded sum
(`sum_evalNonceFlag_le`).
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

/-- Stateful oracle answering with `H` and latching `true` on any query to the `(a, x)` nonce slice.
-/
@[expose] public def flagNonceOracle [DecidableEq Salt] [DecidableEq Nonce]
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (a : Salt) (x : Nonce) :
    (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) → StateT Bool ProbComp R :=
  fun (a', q) s => pure (H (a', q), s || decide (a' = a ∧ queryNonce q = some x))

/-- Run `p` against `flagNonceOracle H a x` starting at flag `s`, returning `true` if hit and
otherwise running `next`. -/
@[expose] public def evalNonceFlag {α : Type} [DecidableEq Salt] [DecidableEq Nonce]
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (a : Salt) (x : Nonce) (s : Bool)
    (p : ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α)
    (next : α → ProbComp Bool) : ProbComp Bool :=
  (ProbOracleComp.runState p (flagNonceOracle H a x)).run s >>=
    fun (v, hit) => if hit then pure true else next v

private theorem evalNonceFlag_query_inr {α : Type} [DecidableEq Salt] [DecidableEq Nonce]
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (a : Salt) (x : Nonce) (s : Bool)
    (q : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R)
    (cont : R → ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α)
    (next : α → ProbComp Bool) :
    evalNonceFlag H a x s (OracleComp.query (Sum.inr q) >>= cont) next =
      evalNonceFlag H a x (s || decide (q.1 = a ∧ queryNonce q.2 = some x)) (cont (H q)) next := by
  change evalNonceFlag H a x s (ProbOracleComp.query q >>= cont) next = _
  rw [evalNonceFlag, runState_bind, runState_query, evalNonceFlag]
  congr 1

private theorem prob_evalNonceFlag_inl {α : Type} [DecidableEq Salt] [DecidableEq Nonce]
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (a : Salt) (x : Nonce) (s : Bool)
    (m : ℕ)
    (cont : Fin (m + 1) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalNonceFlag H a x s (OracleComp.query (Sum.inl m) >>= cont) next] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[evalNonceFlag H a x s (cont c) next] := by
  have heq : evalNonceFlag H a x s (OracleComp.query (Sum.inl m) >>= cont) next =
      ProbComp.unifFin m >>= fun c => evalNonceFlag H a x s (cont c) next := by
    simp only [evalNonceFlag, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

private theorem evalNonceFlag_true {α : Type} [DecidableEq Salt] [DecidableEq Nonce]
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (a : Salt) (x : Nonce)
    (p : ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalNonceFlag H a x true p next] = 1 := by
  induction p using OracleComp.induction with
  | pure v => simp [evalNonceFlag, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[evalNonceFlag H a x true (OracleComp.query (Sum.inl m) >>= cont) next] = 1
      rw [prob_evalNonceFlag_inl]
      simp_rw [ih]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (by positivity)]
    | inr q =>
      change Pr[evalNonceFlag H a x true (OracleComp.query (Sum.inr q) >>= cont) next] = 1
      rw [evalNonceFlag_query_inr, Bool.true_or]
      exact ih (H q)

private theorem prob_evalNonceFlag_inr {α : Type} [DecidableEq Salt] [DecidableEq Nonce]
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (a : Salt) (x : Nonce)
    (q : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R)
    (cont : R → ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalNonceFlag H a x false (OracleComp.query (Sum.inr q) >>= cont) next] =
      if q.1 = a ∧ queryNonce q.2 = some x then 1
      else Pr[evalNonceFlag H a x false (cont (H q)) next] := by
  rw [evalNonceFlag_query_inr, Bool.false_or]
  by_cases h : q.1 = a ∧ queryNonce q.2 = some x <;> simp [h, evalNonceFlag_true]

private theorem plantNonce_eq_of_not_hit [DecidableEq Salt] [DecidableEq Nonce]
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

/-- Separate a planted-nonce-slice step from a blind step by the nonce-hit probability. -/
public theorem abs_plantNonce_step_le {α : Type} [DecidableEq Salt] [DecidableEq Nonce]
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (f : NonceSliceDom FixMsg MutMsg → R) (a : Salt) (x : Nonce)
    {p : ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α}
    (c₁ c₂ : α → ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool)
    (h : α → ProbComp Bool)
    (hbase : ∀ v,
      |Pr[(c₁ v).run fun q => pure (plantNonce a x H f q)] -
        Pr[(c₂ v).run fun q => pure (H q)]| ≤ Pr[h v]) :
    |Pr[(p >>= c₁).run fun q => pure (plantNonce a x H f q)] -
      Pr[(p >>= c₂).run fun q => pure (H q)]| ≤ Pr[evalNonceFlag H a x false p h] := by
  induction p using OracleComp.induction with
  | pure v => simpa [evalNonceFlag, runState_pure, pure_bind] using hbase v
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change |Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= fun v => cont v >>= c₁) _] -
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= fun v => cont v >>= c₂) _]| ≤
          Pr[evalNonceFlag H a x false (OracleComp.query (Sum.inl m) >>= cont) h]
      rw [prob_run_query_inl, prob_run_query_inl, prob_evalNonceFlag_inl,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c)) (by positivity)
    | inr q =>
      change |Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= fun v => cont v >>= c₁) _] -
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= fun v => cont v >>= c₂) _]| ≤
          Pr[evalNonceFlag H a x false (OracleComp.query (Sum.inr q) >>= cont) h]
      rw [prob_run_query_inr, prob_run_query_inr, prob_evalNonceFlag_inr]
      by_cases hhit : q.1 = a ∧ queryNonce q.2 = some x
      · rw [ite_eq_left hhit]
        have hadv : (Game.advantage
            (ProbComp.eval (ProbOracleComp.run (cont (plantNonce a x H f q) >>= c₁)
              fun z => pure (plantNonce a x H f z)))
            (ProbComp.eval (ProbOracleComp.run (cont (H q) >>= c₂)
              fun z => pure (H z))) : ℝ) ≤ 1 :=
          NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
        rwa [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hadv
      · rw [ite_eq_right hhit, plantNonce_eq_of_not_hit a x H f q hhit]
        exact ih (H q)

/-- Union bound on the sum over nonces `x` of `evalNonceFlag` for an `n`-query program. -/
public theorem sum_evalNonceFlag_le {α : Type} [Fintype Nonce] [DecidableEq Salt]
    [DecidableEq Nonce] (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (a : Salt)
    {p : ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α} {n : ℕ}
    (hp : p.IsQueryBounded n) (next : Nonce → α → ProbComp Bool) {C : ℝ}
    (hnext : ∀ v, ∑ x : Nonce, Pr[next x v] ≤ C) :
    ∑ x : Nonce, Pr[evalNonceFlag H a x false p (next x)] ≤ C + (n : ℝ) := by
  induction hp with
  | pure v m =>
    have hrew (x : Nonce) : Pr[evalNonceFlag H a x false (pure v) (next x)] = Pr[next x v] := by
      simp [evalNonceFlag, runState_pure, pure_bind]
    simp_rw [hrew]
    linarith [hnext v, Nat.cast_nonneg (α := ℝ) m]
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      simp_rw [prob_evalNonceFlag_inl H a _ false d cont]
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr q =>
      simp only [Sum.elim_inr]
      simp_rw [prob_evalNonceFlag_inr H a _ q cont]
      cases hqn : queryNonce q.2 with
      | none =>
        have hrest : ∑ x : Nonce,
            (if q.1 = a ∧ (none : Option Nonce) = some x then (1 : ℝ) else
              Pr[evalNonceFlag H a x false (cont (H q)) (next x)]) =
            ∑ x : Nonce, Pr[evalNonceFlag H a x false (cont (H q)) (next x)] :=
          Finset.sum_congr rfl fun x _ => by simp
        rw [hrest]
        have ihq := ih (H q)
        cast_linarith
      | some qx =>
        by_cases ha : q.1 = a
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ qx), ite_eq_left ⟨ha, rfl⟩]
          have hrest : ∑ x ∈ Finset.univ.erase qx,
              (if q.1 = a ∧ some qx = some x then (1 : ℝ) else
                Pr[evalNonceFlag H a x false (cont (H q)) (next x)]) ≤ C + (m : ℝ) :=
            (Finset.sum_congr rfl fun x hx => by
              simp only [Option.some.injEq, Ne.symm (Finset.ne_of_mem_erase hx), and_false,
                ↓reduceIte]).trans_le <|
              (Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans (ih (H q))
          cast_linarith
        · have hrest : ∑ x : Nonce,
              (if q.1 = a ∧ some qx = some x then (1 : ℝ) else
                Pr[evalNonceFlag H a x false (cont (H q)) (next x)]) =
              ∑ x : Nonce, Pr[evalNonceFlag H a x false (cont (H q)) (next x)] :=
            Finset.sum_congr rfl fun x _ => by simp [ha]
          rw [hrest]
          have ihq := ih (H q)
          cast_linarith

/-- Lift a pointwise absolute-difference bound under a shared `ProbComp` bind. -/
public theorem abs_bind_sub_le_prob {α : Type} (p : ProbComp α) (g₁ g₂ h : α → ProbComp Bool)
    (hle : ∀ v, |Pr[g₁ v] - Pr[g₂ v]| ≤ Pr[h v]) :
    |Pr[p >>= g₁] - Pr[p >>= g₂]| ≤ Pr[p >>= h] := by
  simp_rw [ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
  have hs (k : α → ProbComp Bool) : Summable fun v => (ProbComp.eval p v).toReal * Pr[k v] :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _)) (Probability.PMF.summable_toReal _)
  rw [← (hs g₁).tsum_sub (hs g₂), abs_le]
  constructor
  · rw [← tsum_neg]
    refine Summable.tsum_le_tsum (fun v => ?_) (hs h).neg ((hs g₁).sub (hs g₂))
    have hv := mul_le_mul_of_nonneg_left (abs_le.mp (hle v)).1
      (ENNReal.toReal_nonneg (a := ProbComp.eval p v))
    linarith
  · refine Summable.tsum_le_tsum (fun v => ?_) ((hs g₁).sub (hs g₂)) (hs h)
    have hv := mul_le_mul_of_nonneg_left (abs_le.mp (hle v)).2
      (ENNReal.toReal_nonneg (a := ProbComp.eval p v))
    linarith

/-- Lift a pointwise nonce-sum bound under a shared `ProbComp` bind. -/
public theorem sum_prob_bind_le {α : Type} [Fintype Nonce] (p : ProbComp α)
    (g : Nonce → α → ProbComp Bool) {C : ℝ}
    (hle : ∀ v, ∑ x : Nonce, Pr[g x v] ≤ C) :
    ∑ x : Nonce, Pr[p >>= g x] ≤ C := by
  have hs (x : Nonce) : Summable fun v => (ProbComp.eval p v).toReal * Pr[g x v] :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _)) (Probability.PMF.summable_toReal _)
  simp_rw [ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
  rw [← Summable.tsum_finsetSum fun x _ => hs x]
  have hts : Summable fun v => (ProbComp.eval p v).toReal * C :=
    (Probability.PMF.summable_toReal _).mul_right C
  refine (Summable.tsum_le_tsum (fun v => ?_) (summable_sum fun x _ => hs x) hts).trans_eq ?_
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hle v) ENNReal.toReal_nonneg
  · rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]

/-- Swap a finite `PMF` expectation with a `tsum` over a bounded `[0, 1]` integrand. -/
public theorem sum_uniform_tsum_comm {α ι : Type} [Fintype ι] (μ : PMF ι) (ν : PMF α)
    (g : ι → α → ℝ) (hg : ∀ i a, 0 ≤ g i a ∧ g i a ≤ 1) :
    ∑ i : ι, (μ i).toReal * ∑' a, (ν a).toReal * g i a =
      ∑' a, (ν a).toReal * ∑ i : ι, (μ i).toReal * g i a := by
  have hs (i : ι) : Summable fun a => (μ i).toReal * ((ν a).toReal * g i a) :=
    Summable.mul_left _ (Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (hg i a).1)
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (hg i a).2)
      (Probability.PMF.summable_toReal ν))
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun i _ => hs i]
  refine tsum_congr fun a => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sum_uniformOracle_update_eq [AddCommGroup R] [Fintype FixMsg] [DecidableEq FixMsg]
    [Fintype MutMsg] [DecidableEq MutMsg] [Fintype R]
    (u : NonceSliceDom FixMsg MutMsg) (F : (NonceSliceDom FixMsg MutMsg → R) → ℝ) :
    ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal * F f =
      ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        ((Fintype.card R : ℝ)⁻¹ * ∑ t' : R, F (Function.update f u t')) := by
  classical
  have hpmf := (BitFixingOracle.toPMF_bind_update_uniform
    (O := (⟨∅, le_rfl, fun _ => 0⟩ : BitFixingOracle (NonceSliceDom FixMsg MutMsg) R 0))
    (x := u) (by simp)).symm
  rw [BitFixingOracle.toPMF_empty_eq_uniformOracle] at hpmf
  conv_lhs => rw [hpmf]
  simp_rw [Probability.PMF.bind_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  have hmap (f' : NonceSliceDom FixMsg MutMsg → R) :
      (PMF.map (fun y => Function.update f u y) (PMF.uniformOfFintype R) f').toReal =
        ∑ t' : R, if f' = Function.update f u t' then (Fintype.card R : ℝ)⁻¹ else 0 := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp)]
    exact Finset.sum_congr rfl fun t' _ => by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [Finset.sum_eq_single (Function.update f u t')]
  · simp
  · exact fun f' _ hne' => by simp [hne']
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Under a uniform `NonceSliceDom -> R` table, the coordinate `f u1` at any `u1 != u0` is
independent of `f u0` and uniform over `R`. -/
public theorem sum_uniformOracle_coord_indep [AddCommGroup R] [Fintype FixMsg] [DecidableEq FixMsg]
    [Fintype MutMsg] [DecidableEq MutMsg] [Fintype R]
    {u0 u1 : NonceSliceDom FixMsg MutMsg} (hne : u0 ≠ u1) (g : R → R → ℝ) :
    ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal * g (f u0) (f u1) =
      ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        ((Fintype.card R : ℝ)⁻¹ * ∑ t' : R, g (f u0) t') := by
  rw [sum_uniformOracle_update_eq u1 (fun f => g (f u0) (f u1))]
  refine Finset.sum_congr rfl fun f _ => congrArg (_ * ·) (congrArg _ ?_)
  exact Finset.sum_congr rfl fun t' _ => by simp [Function.update_of_ne hne]

/-- Summability helper for exchanging a `PMF` `tsum` with a uniform-oracle average. -/
public theorem summable_pmf_mul_uniform {α : Type}
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype R] [Nonempty R]
    (ν : PMF α) (g : (NonceSliceDom FixMsg MutMsg → R) → α → ℝ)
    (hg : ∀ f a, 0 ≤ g f a ∧ g f a ≤ 1) :
    Summable fun a => (ν a).toReal *
      ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal * g f a :=
  Summable.of_nonneg_of_le
    (fun a => mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun f _ =>
      mul_nonneg ENNReal.toReal_nonneg (hg f a).1))
    (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg
      ((Finset.sum_le_sum fun f _ =>
        mul_le_of_le_one_right ENNReal.toReal_nonneg (hg f a).2).trans_eq
        (Probability.PMF.sum_toReal _)))
    (Probability.PMF.summable_toReal ν)

private theorem sum_uniformOracle_twoCoord_pair_le {α : Type} [AddCommGroup R]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [Fintype R] [DecidableEq R]
    (u0 u1 : NonceSliceDom FixMsg MutMsg) (tc tg : R) (ν : PMF α)
    (hitCoord : α → Option (NonceSliceDom FixMsg MutMsg × R))
    (hdisj : ∀ a u2 y, hitCoord a = some (u2, y) → u2 ≠ u0 ∧ u2 ≠ u1) :
    ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        (if f u0 = tc ∧ f u1 = tg then
          ∑' a, (ν a).toReal * match hitCoord a with
            | none => (0 : ℝ) | some (u2, y) => if f u2 = y then 1 else 0
        else 0) ≤
      (Fintype.card R : ℝ)⁻¹ * ∑ f : NonceSliceDom FixMsg MutMsg → R,
        (uniformOracle _ R f).toReal * (if f u0 = tc ∧ f u1 = tg then (1 : ℝ) else 0) := by
  let ind (f : NonceSliceDom FixMsg MutMsg → R) (a : α) : ℝ :=
    if f u0 = tc ∧ f u1 = tg then
      match hitCoord a with | none => 0 | some (u2, y) => if f u2 = y then 1 else 0
    else 0
  have hind_bd : ∀ f a, 0 ≤ ind f a ∧ ind f a ≤ 1 := fun f a => by
    dsimp only [ind]
    by_cases hc : f u0 = tc ∧ f u1 = tg
    · simp only [hc, and_self, ↓reduceIte]
      cases hitCoord a with
      | none => norm_num
      | some p =>
        rcases p with ⟨u2, y⟩
        dsimp only
        split_ifs <;> norm_num
    · simp [hc]
  have hrew : ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        (if f u0 = tc ∧ f u1 = tg then
          ∑' a, (ν a).toReal * match hitCoord a with
            | none => (0 : ℝ) | some (u2, y) => if f u2 = y then 1 else 0
        else 0) =
      ∑' a, (ν a).toReal * ∑ f : NonceSliceDom FixMsg MutMsg → R,
        (uniformOracle _ R f).toReal * ind f a := by
    rw [← sum_uniform_tsum_comm _ ν ind hind_bd]
    refine Finset.sum_congr rfl fun f _ => congrArg (_ * ·) ?_
    by_cases hc : f u0 = tc ∧ f u1 = tg <;> simp [hc, ind]
  rw [hrew]
  let C : ℝ := (Fintype.card R : ℝ)⁻¹ * ∑ f : NonceSliceDom FixMsg MutMsg → R,
    (uniformOracle _ R f).toReal * (if f u0 = tc ∧ f u1 = tg then (1 : ℝ) else 0)
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
  have hpt (a : α) : ∑ f : NonceSliceDom FixMsg MutMsg → R,
      (uniformOracle _ R f).toReal * ind f a ≤ C := by
    cases hha : hitCoord a with
    | none => simpa [ind, hha] using hC0
    | some p =>
      rcases p with ⟨u2, y⟩
      have ⟨h20, h21⟩ := hdisj a u2 y hha
      rw [sum_uniformOracle_update_eq u2 (fun f => ind f a)]
      refine le_of_eq ?_
      dsimp only [C]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only [ind]
      simp only [hha, Function.update_of_ne h20.symm, Function.update_of_ne h21.symm,
        Function.update_self]
      by_cases hc : f u0 = tc ∧ f u1 = tg
      · simp only [hc, and_self, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, mul_one]
        ring
      · simp [hc]
  refine (Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hpt a) ENNReal.toReal_nonneg)
    (summable_pmf_mul_uniform ν ind hind_bd)
    ((Probability.PMF.summable_toReal ν).mul_right C)).trans_eq ?_
  rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]

/-- If a `PMF a` depends on a uniform `NonceSliceDom -> R` table only through two coordinates
`(f u0, f u1)` and tests whether `f u2 = y` on some third coordinate `u2 != u0, u1`, the expected
hit probability is at most `1 / |R|`. -/
public theorem sum_uniformOracle_twoCoord_hit_le {α : Type} [AddCommGroup R]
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
  refine (Finset.sum_congr rfl fun f _ => hpart f (fun tc tg => (uniformOracle _ R f).toReal *
    ∑' a, (ν tc tg a).toReal * match hitCoord a with
      | none => (0 : ℝ) | some (u2, y) => if f u2 = y then 1 else 0)).trans_le ?_
  rw [Finset.sum_comm]
  have hinner (tc : R) :
      ∑ f : NonceSliceDom FixMsg MutMsg → R, ∑ tg : R,
          (if f u0 = tc ∧ f u1 = tg then (uniformOracle _ R f).toReal *
            ∑' a, (ν tc tg a).toReal * match hitCoord a with
              | none => (0 : ℝ) | some (u2, y) => if f u2 = y then 1 else 0
          else 0) ≤
        (Fintype.card R : ℝ)⁻¹ * ∑ tg : R, ∑ f : NonceSliceDom FixMsg MutMsg → R,
          (uniformOracle _ R f).toReal * (if f u0 = tc ∧ f u1 = tg then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun tg _ => ?_
    refine (Finset.sum_congr rfl fun f _ => ?_).trans_le
      (sum_uniformOracle_twoCoord_pair_le u0 u1 tc tg (ν tc tg) hitCoord hdisj)
    by_cases hc : f u0 = tc ∧ f u1 = tg <;> simp [hc]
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
