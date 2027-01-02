/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.IndUpd
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedUpdatableEnc.IndCpa
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Breaks and Salted Separation for Updatable Encryption

This module constructs zero-RO-query preprocessing table adversaries against the unsalted
(`Salt = Unit`) symmetric-epoch updatable encryption scheme for both `IND$-CPA` (`q = 1`) and
`IND-UPD` (`q = 0`, arbitrary `srcEpoch`, including corrupted epochs). Whenever
`|K| * |N| * mLen <= S`, the offline stage encodes the entire oracle `H ((), ., .)` into `S`
advice bits via `Cslib.BitString.fintypeEncodingOfCardLe`, and the online stage tests membership
of the received ciphertext body in `{H ((), k, ct.nonce) | k : K}` with zero oracle queries.

Both attacks achieve advantage at least `1 - |K| / 2 ^ mLen`. Combining them with
`airom_saltedUE_indCpa_sqrt_le` and `airom_saltedUE_indUpd_sqrt_le` gives a concrete separation
witness `salted_vs_unsalted_ue_separation` on `E = 2`, `corrupt = {0}`, `tokSet = empty`,
`eStar = 1`, `K = BitString 7`, `N = BitString 7`, `mLen = 9`, `S = 147456`, `T = 0` (`>= 1 / 2`
unsalted vs `< 1 / 4` salted with `Salt = BitString 32` across both `IND$-CPA` and `IND-UPD`),
followed by closed non-vacuity and edge-case examples.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.unsaltedUECpaTableAdversary`: zero-RO-query
  `IND$-CPA` preprocessing distinguisher (`q = 1`).
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.unsaltedUEUpdTableAdversary`: zero-RO-query
  `IND-UPD` preprocessing distinguisher (`q = 0`).

## Main results

* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.isQueryBounded_unsaltedUECpaTableAdversary`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.advantage_unsaltedUECpaTableAdversary_ge`.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.isQueryBounded_unsaltedUEUpdTableAdversary`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.advantage_unsaltedUEUpdTableAdversary_ge`.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.salted_vs_unsalted_ue_separation`.
-/

namespace Cslib.Crypto.AIROM.SaltedUpdatableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Oracle-Table Encoding and Membership Test -/

private noncomputable def unsaltedTableEmb {K N : Type} [Fintype K] [Fintype N] {mLen S : ℕ}
    (hS : Fintype.card K * Fintype.card N * mLen ≤ S) :
    (K × N → BitString mLen) ↪ BitString S :=
  open scoped Classical in
  BitString.fintypeEncodingOfCardLe (K × N → BitString mLen) (by
    classical
    rw [Fintype.card_fun, BitString.card, Fintype.card_prod, ← pow_mul]
    have hmul : mLen * (Fintype.card K * Fintype.card N) = Fintype.card K * Fintype.card N * mLen :=
      Nat.mul_comm _ _
    rw [hmul]
    exact Nat.pow_le_pow_right two_pos hS)

private noncomputable def unsaltedMemPred {K N : Type} [Fintype K] {mLen : ℕ}
    (tbl : K × N → BitString mLen) (ct : UECiphertext N mLen) : Bool :=
  open scoped Classical in decide (∃ k : K, ct.body = tbl (k, ct.nonce))

private theorem card_filter_unsaltedMemPred_le {K N : Type} [Fintype K] {mLen : ℕ}
    (tbl : K × N → BitString mLen) (r : N) :
    ((Finset.univ.filter fun u : BitString mLen => unsaltedMemPred tbl ⟨r, u⟩ = true).card : ℝ) ≤
      (Fintype.card K : ℝ) := by
  classical
  have hsub : (Finset.univ.filter fun u : BitString mLen => unsaltedMemPred tbl ⟨r, u⟩ = true) ⊆
      Finset.univ.image fun k : K => tbl (k, r) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, unsaltedMemPred,
      decide_eq_true_eq] at hu
    obtain ⟨k, rfl⟩ := hu
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le

/-! ### Zero-RO-Query Unsalted `IND$-CPA` Break (`q = 1`) -/

/-- Zero-RO-query preprocessing distinguisher against unsalted (`Salt = Unit`) updatable
encryption `IND$-CPA` (`q = 1`): requests one encryption of `0` in `eStar` and checks whether its
body lies in the precomputed oracle image `{H ((), k, r) | k : K}`. -/
public noncomputable def unsaltedUECpaTableAdversary {K N : Type} [Fintype K] [Fintype N]
    {E mLen S : ℕ} (corrupt : Finset (Fin E)) (eStar : Fin E)
    (hS : Fintype.card K * Fintype.card N * mLen ≤ S) :
    UECpaAdversary Unit K E corrupt N Unit mLen S where
  preprocess H := unsaltedTableEmb hS fun p => H ((), p.1, p.2)
  online σ inp :=
    match inp.last with
    | none => pure (.query (.enc eStar 0) ())
    | some (_, .enc ct) =>
      pure (.guess (unsaltedMemPred (Function.invFun (unsaltedTableEmb hS) σ) ct))
    | some (_, .upd _) => pure (.guess false)

/-- `unsaltedUECpaTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedUECpaTableAdversary {K N : Type} [Fintype K]
    [Fintype N] {E mLen S : ℕ} (corrupt : Finset (Fin E)) (eStar : Fin E)
    (hS : Fintype.card K * Fintype.card N * mLen ≤ S) :
    (unsaltedUECpaTableAdversary corrupt eStar hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ inp => by
    dsimp only [unsaltedUECpaTableAdversary]
    cases inp.last with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some p =>
      rcases p with ⟨_, rep⟩
      cases rep <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem prob_unsaltedCpaReal_eq_one {K N : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N] [Nonempty N] [DecidableEq N]
    {E mLen S : ℕ} (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (hS : Fintype.card K * Fintype.card N * mLen ≤ S) :
    Pr[ueCpaRealGame corrupt tokSet 1 (unsaltedUECpaTableAdversary corrupt eStar hS)] = 1 := by
  classical
  have hinner (H : UEDomain Unit K N → BitString mLen) :
      Pr[(ueCpaRealExp corrupt tokSet 1 ((unsaltedUECpaTableAdversary corrupt eStar hS).online
        ((unsaltedUECpaTableAdversary corrupt eStar hS).preprocess H))).run
        fun x => pure (H x)] = 1 := by
    have hinv := Function.leftInverse_invFun (unsaltedTableEmb hS).injective
      (fun p : K × N => H ((), p.1, p.2))
    simp only [ueCpaRealExp, ueCpaRealLoop, unsaltedUECpaTableAdversary, ueEncM, run_bind,
      run_sample, run_query, run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, hinv, zero_add]
    have hmem (k : K) (r : N) :
        unsaltedMemPred (fun p => H ((), p.1, p.2)) ⟨r, H ((), k, r)⟩ = true :=
      decide_eq_true ⟨k, rfl⟩
    simp_rw [hmem, PMF.pure_apply, ite_true, ENNReal.toReal_one, mul_one,
      ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [ueCpaRealGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [hinner, mul_one]
  exact Probability.PMF.sum_toReal _

private theorem sum_pmf_le_const {α : Type} [Fintype α] (μ : PMF α) (f : α → ℝ) {c : ℝ}
    (hf : ∀ x, f x ≤ c) : ∑ x, (μ x).toReal * f x ≤ c :=
  (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])

private theorem avg_unif_bool_le {α : Type} [Fintype α] [Nonempty α] (p : α → Bool)
    (s : Finset α) {c : ℝ} (hsub : ∀ x, p x = true → x ∈ s) (hcard : (s.card : ℝ) ≤ c) :
    ∑ x : α, ((PMF.uniformOfFintype α) x).toReal * ((PMF.pure (p x)) true).toReal ≤
      c / (Fintype.card α : ℝ) := by
  classical
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum, PMF.pure_apply,
    apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero]
  rw [inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hle : ((Finset.univ.filter fun x => p x = true).card : ℝ) ≤ c :=
    (by exact_mod_cast Finset.card_le_card fun x hx =>
      hsub x (Finset.mem_filter.mp hx).2 : _ ≤ (s.card : ℝ)).trans hcard
  refine (le_of_eq ?_).trans hle
  rw [← Finset.sum_boole]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : p x = true <;> simp [h, eq_comm]

private theorem prob_unsaltedCpaIdeal_le {K N : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N] [Nonempty N] [DecidableEq N]
    {E mLen S : ℕ} (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (hS : Fintype.card K * Fintype.card N * mLen ≤ S) :
    Pr[ueCpaIdealGame corrupt tokSet eStar 1 (unsaltedUECpaTableAdversary corrupt eStar hS)] ≤
      (Fintype.card K : ℝ) / (2 : ℝ) ^ mLen := by
  classical
  have hinner (H : UEDomain Unit K N → BitString mLen) :
      Pr[(ueCpaIdealExp corrupt tokSet eStar 1
        ((unsaltedUECpaTableAdversary corrupt eStar hS).online
          ((unsaltedUECpaTableAdversary corrupt eStar hS).preprocess H))).run
        fun x => pure (H x)] ≤ (Fintype.card K : ℝ) / (2 : ℝ) ^ mLen := by
    let tbl : K × N → BitString mLen := fun p => H ((), p.1, p.2)
    have hinv := Function.leftInverse_invFun (unsaltedTableEmb hS).injective tbl
    simp only [ueCpaIdealExp, ueCpaIdealLoop, unsaltedUECpaTableAdversary, self_mem_ueComponent,
      ↓reduceIte, run_bind, run_sample, run_pure, pure_bind, ProbComp.probability_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, show Function.invFun (unsaltedTableEmb hS)
        (unsaltedTableEmb hS fun p => H ((), p.1, p.2)) = tbl from hinv]
    exact sum_pmf_le_const _ _ fun _ => sum_pmf_le_const _ _ fun _ => sum_pmf_le_const _ _
      fun r => by
        simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
          avg_unif_bool_le (fun u => unsaltedMemPred tbl ⟨r, u⟩)
            (Finset.univ.filter fun u => unsaltedMemPred tbl ⟨r, u⟩ = true)
            (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            (card_filter_unsaltedMemPred_le tbl r)
  rw [ueCpaIdealGame, airomGame, Probability.PMF.bind_apply_toReal]
  exact sum_pmf_le_const _ _ hinner

private theorem adv_ge_of_one_and_le {g₁ g₂ : Game} {c : ℝ}
    (h1 : Pr[g₁] = 1) (h2 : Pr[g₂] ≤ c) : 1 - c ≤ (Game.advantage g₁ g₂ : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, h1]
  linarith [le_abs_self (1 - Pr[g₂])]

/-- **Unsalted `IND$-CPA` Fixed-Advice Break.** Whenever `|K| * |N| * mLen <= S`, the zero-RO-query
`unsaltedUECpaTableAdversary` breaks unsalted (`Salt = Unit`) updatable encryption at `q = 1` with
advantage at least `1 - |K| / 2 ^ mLen`. -/
public theorem advantage_unsaltedUECpaTableAdversary_ge {K N : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N] [Nonempty N] [DecidableEq N]
    {E mLen S : ℕ} (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (hS : Fintype.card K * Fintype.card N * mLen ≤ S) :
    1 - (Fintype.card K : ℝ) / (2 : ℝ) ^ mLen ≤
      (Game.advantage
        (ueCpaRealGame corrupt tokSet 1 (unsaltedUECpaTableAdversary corrupt eStar hS))
        (ueCpaIdealGame corrupt tokSet eStar 1 (unsaltedUECpaTableAdversary corrupt eStar hS)) :
        ℝ) :=
  adv_ge_of_one_and_le (prob_unsaltedCpaReal_eq_one corrupt tokSet eStar hS)
    (prob_unsaltedCpaIdeal_le corrupt tokSet eStar hS)

/-! ### Zero-RO-Query Unsalted `IND-UPD` Break (`q = 0`) -/

/-- Zero-RO-query preprocessing distinguisher against unsalted (`Salt = Unit`) updatable
encryption `IND-UPD` (`q = 0`): submits `(srcEpoch, 0, fun _ => true)` and checks whether
`ctStar.body` lies in `{H ((), k, ctStar.nonce) | k : K}`. -/
public noncomputable def unsaltedUEUpdTableAdversary {K N : Type} [Fintype K] [Fintype N]
    {E mLen S : ℕ} (corrupt : Finset (Fin E)) (srcEpoch : Fin E)
    (hS : Fintype.card K * Fintype.card N * mLen ≤ S) :
    UEUpdAdversary Unit K E corrupt N Unit mLen S where
  preprocess H := unsaltedTableEmb hS fun p => H ((), p.1, p.2)
  online σ inp :=
    match inp.view with
    | .choose => pure (.challenge srcEpoch 0 (fun _ => true) ())
    | .after _ _ ctStar _ =>
      pure (.guess (unsaltedMemPred (Function.invFun (unsaltedTableEmb hS) σ) ctStar))

/-- `unsaltedUEUpdTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedUEUpdTableAdversary {K N : Type} [Fintype K]
    [Fintype N] {E mLen S : ℕ} (corrupt : Finset (Fin E)) (srcEpoch : Fin E)
    (hS : Fintype.card K * Fintype.card N * mLen ≤ S) :
    (unsaltedUEUpdTableAdversary corrupt srcEpoch hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ inp => by
    dsimp only [unsaltedUEUpdTableAdversary]
    cases inp.view <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem prob_unsaltedUpdFalse_eq_one {K N : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N] [Nonempty N] [DecidableEq N]
    {E mLen S : ℕ} (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E))
    (eStar srcEpoch : Fin E) (hS : Fintype.card K * Fintype.card N * mLen ≤ S) :
    Pr[ueIndUpdGame corrupt tokSet eStar 0 false
      (unsaltedUEUpdTableAdversary corrupt srcEpoch hS)] = 1 := by
  classical
  have hinner (H : UEDomain Unit K N → BitString mLen) :
      Pr[(ueIndUpdExp corrupt tokSet eStar 0 false
        ((unsaltedUEUpdTableAdversary corrupt srcEpoch hS).online
          ((unsaltedUEUpdTableAdversary corrupt srcEpoch hS).preprocess H))).run
        fun x => pure (H x)] = 1 := by
    have hinv := Function.leftInverse_invFun (unsaltedTableEmb hS).injective
      (fun p : K × N => H ((), p.1, p.2))
    simp only [ueIndUpdExp, ueCpaRealLoop, unsaltedUEUpdTableAdversary, ueEncM, ueTokGenM,
      ueUpdate, Bool.false_eq_true, ↓reduceIte, run_bind, run_sample, run_query,
      run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      hinv, zero_add]
    have hmem (ks : Fin E → K) (r0 rStar : N) :
        unsaltedMemPred (fun p => H ((), p.1, p.2))
          ⟨rStar, H ((), ks srcEpoch, r0) + (H ((), ks srcEpoch, r0) + H ((), ks eStar, rStar))⟩ =
          true :=
      decide_eq_true ⟨ks eStar, BitString.add_cancel_left _ _⟩
    simp_rw [hmem, PMF.pure_apply, ite_true, ENNReal.toReal_one, mul_one,
      ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [ueIndUpdGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [hinner, mul_one]
  exact Probability.PMF.sum_toReal _

private theorem prob_unsaltedUpd_hit_le {K N : Type}
    [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]
    {mLen : ℕ} (k : K) (r : N) :
    ∑ H : UEDomain Unit K N → BitString mLen,
      (uniformOracle (UEDomain Unit K N) (BitString mLen) H).toReal *
        ((PMF.pure (unsaltedMemPred (fun p => H ((), p.1, p.2))
          ⟨r, (fun _ => true) + H ((), k, r)⟩)) true).toReal ≤
      (Fintype.card K : ℝ) / (2 : ℝ) ^ mLen := by
  classical
  have : Nonempty K := ⟨k⟩
  have : Nonempty N := ⟨r⟩
  set m1 : BitString mLen := fun _ => true
  by_cases hm : mLen = 0
  · subst hm
    have hK1 : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    simp only [pow_zero, div_one]
    exact (sum_pmf_le_const _ _ fun _ => Probability.PMF.toReal_apply_le_one _ _).trans hK1
  · have hm1 : m1 ≠ 0 := fun h0 => by simpa [m1] using congrFun h0 ⟨0, Nat.pos_of_ne_zero hm⟩
    let x₀ : UEDomain Unit K N := ((), k, r)
    let pred (H : UEDomain Unit K N → BitString mLen) :=
      unsaltedMemPred (fun p => H ((), p.1, p.2)) ⟨r, m1 + H x₀⟩
    have hval := congrArg (fun p : PMF Bool => (p true).toReal)
      (Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
        (p := fun _ : UEDomain Unit K N → BitString mLen => x₀) (fun _ _ => rfl)
        (fun H => PMF.pure (pred H))).symm
    rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal] at hval
    rw [show uniformOracle (UEDomain Unit K N) (BitString mLen) = PMF.uniformOfFintype _ from rfl,
      hval]
    refine sum_pmf_le_const _ _ fun H => ?_
    rw [Probability.PMF.bind_apply_toReal]
    simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      avg_unif_bool_le (fun v => pred (Function.update H x₀ v))
        (Finset.univ.image fun k' : K => m1 + H ((), k', r)) (fun v hv => by
          simp only [pred, unsaltedMemPred, decide_eq_true_eq, Function.update_self] at hv
          obtain ⟨k', hk'⟩ := hv
          have hne : k' ≠ k := fun heq => hm1 (by
            subst heq
            simpa [x₀, BitString.add_cancel_right] using congrArg (· + v) hk')
          rw [Function.update_of_ne (fun h => hne (by simpa [x₀] using h))] at hk'
          exact Finset.mem_image.mpr ⟨k', Finset.mem_univ k', by
            simpa [BitString.add_cancel_left] using (congrArg (m1 + ·) hk').symm⟩)
        (by exact_mod_cast Finset.card_image_le)

private theorem prob_unsaltedUpdTrue_le {K N : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N] [Nonempty N] [DecidableEq N]
    {E mLen S : ℕ} (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E))
    (eStar srcEpoch : Fin E) (hS : Fintype.card K * Fintype.card N * mLen ≤ S) :
    Pr[ueIndUpdGame corrupt tokSet eStar 0 true
      (unsaltedUEUpdTableAdversary corrupt srcEpoch hS)] ≤
      (Fintype.card K : ℝ) / (2 : ℝ) ^ mLen := by
  classical
  set m1 : BitString mLen := fun _ => true
  have hinner (H : UEDomain Unit K N → BitString mLen) :
      Pr[(ueIndUpdExp corrupt tokSet eStar 0 true
        ((unsaltedUEUpdTableAdversary corrupt srcEpoch hS).online
          ((unsaltedUEUpdTableAdversary corrupt srcEpoch hS).preprocess H))).run
        fun x => pure (H x)] =
      ∑ ks : Fin E → K, (PMF.uniformOfFintype (Fin E → K) ks).toReal *
        ∑ rStar : N, (PMF.uniformOfFintype N rStar).toReal *
          ((PMF.pure (unsaltedMemPred (fun p => H ((), p.1, p.2))
            ⟨rStar, m1 + H ((), ks eStar, rStar)⟩)) true).toReal := by
    have hinv := Function.leftInverse_invFun (unsaltedTableEmb hS).injective
      (fun p : K × N => H ((), p.1, p.2))
    have hN_ne : (Fintype.card N : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := N)
    simp only [ueIndUpdExp, ueCpaRealLoop, unsaltedUEUpdTableAdversary, ueEncM, ↓reduceIte,
      run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.probability_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, hinv, Fintype.sum_unique,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hN_ne, m1]
  rw [ueIndUpdGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ ((PMF.uniformOfFintype (Fin E → K) _).toReal), ← Finset.mul_sum]
  refine sum_pmf_le_const _ _ fun ks => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ ((PMF.uniformOfFintype N _).toReal), ← Finset.mul_sum]
  exact sum_pmf_le_const _ _ fun rStar => prob_unsaltedUpd_hit_le (ks eStar) rStar

/-- **Unsalted `IND-UPD` Fixed-Advice Break.** Whenever `|K| * |N| * mLen <= S`, the zero-RO-query
`unsaltedUEUpdTableAdversary` breaks unsalted (`Salt = Unit`) updatable encryption `IND-UPD` at
`q = 0` (for any `srcEpoch : Fin E`, including corrupted epochs) with advantage at least
`1 - |K| / 2 ^ mLen`. -/
public theorem advantage_unsaltedUEUpdTableAdversary_ge {K N : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N] [Nonempty N] [DecidableEq N]
    {E mLen S : ℕ} (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E))
    (eStar srcEpoch : Fin E) (hS : Fintype.card K * Fintype.card N * mLen ≤ S) :
    1 - (Fintype.card K : ℝ) / (2 : ℝ) ^ mLen ≤
      (Game.advantage
        (ueIndUpdGame corrupt tokSet eStar 0 false
          (unsaltedUEUpdTableAdversary corrupt srcEpoch hS))
        (ueIndUpdGame corrupt tokSet eStar 0 true
          (unsaltedUEUpdTableAdversary corrupt srcEpoch hS)) : ℝ) :=
  adv_ge_of_one_and_le (prob_unsaltedUpdFalse_eq_one corrupt tokSet eStar srcEpoch hS)
    (prob_unsaltedUpdTrue_le corrupt tokSet eStar srcEpoch hS)

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted Updatable Encryption Separation Witness.** With identical parameters
`E = 2`, `corrupt = {0}`, `tokSet = empty`, `eStar = 1`, `K = BitString 7`, `N = BitString 7`,
`mLen = 9`, `S = 147456`, and `T = 0` online RO queries:
* Unsalted (`Salt = Unit`) zero-query adversaries achieve advantage `>= 1 / 2` (in fact `>= 3 / 4`)
  on both `IND$-CPA` (`q = 1`) and `IND-UPD` (`q = 0`, `srcEpoch = 0`, in `corrupt`).
* Every `(147456, 0)`-`AI-ROM` adversary against the salted scheme with `Salt = BitString 32` has
  advantage strictly below `1 / 4` on both `IND$-CPA` (`q = 1`) and `IND-UPD` (`q = 0`). -/
public theorem salted_vs_unsalted_ue_separation :
    let corrupt : Finset (Fin 2) := {0}
    let tokSet : Finset (Fin 2 × Fin 2) := ∅
    let eStar : Fin 2 := 1
    let S : ℕ := 147456
    (∃ (hS : Fintype.card (BitString 7) * Fintype.card (BitString 7) * 9 ≤ S),
      (unsaltedUECpaTableAdversary corrupt eStar hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (ueCpaRealGame (Salt := Unit) corrupt tokSet 1
          (unsaltedUECpaTableAdversary corrupt eStar hS))
        (ueCpaIdealGame (Salt := Unit) corrupt tokSet eStar 1
          (unsaltedUECpaTableAdversary corrupt eStar hS)) : ℝ) ∧
      (unsaltedUEUpdTableAdversary corrupt (0 : Fin 2) hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (ueIndUpdGame (Salt := Unit) corrupt tokSet eStar 0 false
          (unsaltedUEUpdTableAdversary corrupt (0 : Fin 2) hS))
        (ueIndUpdGame (Salt := Unit) corrupt tokSet eStar 0 true
          (unsaltedUEUpdTableAdversary corrupt (0 : Fin 2) hS)) : ℝ)) ∧
    (∀ (A : UECpaAdversary (BitString 32) (BitString 7) 2 corrupt (BitString 7) Unit 9 S),
      A.IsQueryBounded 0 →
      (Game.advantage (ueCpaRealGame corrupt tokSet 1 A)
        (ueCpaIdealGame corrupt tokSet eStar 1 A) : ℝ) < 1 / 4) ∧
    (∀ (A : UEUpdAdversary (BitString 32) (BitString 7) 2 corrupt (BitString 7) Unit 9 S),
      A.IsQueryBounded 0 →
      (Game.advantage (ueIndUpdGame corrupt tokSet eStar 0 false A)
        (ueIndUpdGame corrupt tokSet eStar 0 true A) : ℝ) < 1 / 4) := by
  intro corrupt tokSet eStar S
  have hClean : ∀ e ∈ corrupt, ¬ ueReachable tokSet eStar e := by
    intro e he hreach
    simp only [corrupt, Finset.mem_singleton] at he
    subst he
    have hr : ueReachable tokSet (1 : Fin 2) 0 := hreach
    cases hr with
    | tail _ hadj => simp [ueTokAdj, tokSet] at hadj
  have hUcard : (ueComponent tokSet eStar).card = 1 := by
    have heq : ueComponent tokSet eStar = {eStar} := by
      ext e
      simp only [mem_ueComponent_iff, Finset.mem_singleton]
      exact ⟨fun hr => by cases hr with | refl => rfl | tail _ h => simp [ueTokAdj, tokSet] at h,
        fun h => h ▸ Relation.ReflTransGen.refl⟩
    rw [heq, Finset.card_singleton]
  have hS : Fintype.card (BitString 7) * Fintype.card (BitString 7) * 9 ≤ S := by simp [S]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hsq_le {c : ℝ} (hc : c ≤ (1 / 256 : ℝ) ^ 2) :
      (1 + 2 * Real.log 2) * Real.sqrt c ≤ 3 * (1 / 256) :=
    mul_le_mul (by linarith) ((Real.sqrt_le_sqrt hc).trans_eq (Real.sqrt_sq (by norm_num)))
      (Real.sqrt_nonneg _) (by norm_num)
  refine ⟨⟨hS, isQueryBounded_unsaltedUECpaTableAdversary _ _ hS, ?_,
    isQueryBounded_unsaltedUEUpdTableAdversary _ _ hS, ?_⟩, ?_, ?_⟩
  · have h := advantage_unsaltedUECpaTableAdversary_ge (N := BitString 7) corrupt tokSet eStar hS
    simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at h
    norm_num at h ⊢
    linarith
  · have h := advantage_unsaltedUEUpdTableAdversary_ge (N := BitString 7) corrupt tokSet eStar
      (0 : Fin 2) hS
    simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at h
    norm_num at h ⊢
    linarith
  · intro A hA
    have h := airom_saltedUE_indCpa_sqrt_le (q := 1) corrupt tokSet eStar hClean A hA (slack := 6)
      (by norm_num)
    rw [hUcard, h2pow] at h
    simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, S] at h
    have hsq := hsq_le (c := 1 * ((147456 : ℝ) + 6) * ((1 + 1) * 0 + 2 * 1) / (2 ^ 32 * 2 ^ 7))
      (by norm_num)
    norm_num at h hsq ⊢
    linarith
  · intro A hA
    have h := airom_saltedUE_indUpd_sqrt_le (q := 0) corrupt tokSet eStar hClean A hA (slack := 6)
      (by norm_num)
    rw [hUcard, h2pow] at h
    simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, S] at h
    have hsq := hsq_le
      (c := 2 * 1 * ((147456 : ℝ) + 6) * ((0 + 2) * 0 + 2 * 0 + 3) / (2 ^ 32 * 2 ^ 7)) (by norm_num)
    norm_num at h hsq ⊢
    linarith

/-! ### Non-vacuity and Edge-Case Witnesses -/

private abbrev w3Corrupt : Finset (Fin 3) := {2}
private abbrev w3TokSet : Finset (Fin 3 × Fin 3) := {(0, 1)}

private theorem witness3_clean_and_card :
    (∀ e ∈ w3Corrupt, ¬ ueReachable w3TokSet 0 e) ∧
      ((ueComponent w3TokSet 0).card : ℝ) ≤ 2 := by
  have hsub : ∀ x : Fin 3, ueReachable w3TokSet 0 x → x ∈ ({0, 1} : Finset (Fin 3)) := by
    intro x hx
    induction hx with
    | refl => simp
    | tail _ hadj _ =>
      simp only [ueTokAdj, w3TokSet, Finset.mem_singleton, Prod.mk.injEq] at hadj
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  refine ⟨fun e he hr => ?_, ?_⟩
  · simp only [w3Corrupt, Finset.mem_singleton] at he
    subst he
    exact absurd (hsub 2 hr) (by decide)
  · exact_mod_cast (Finset.card_le_card fun e he =>
      hsub e (mem_ueComponent_iff.mp he)).trans (by decide)

private example :
    let H : UEDomain Bool (Fin 4) (Fin 4) → BitString 2 :=
      fun (a, k, r) => fun i => xor (a == (i.val == 0)) (k.val + r.val == i.val)
    let ks : Fin 3 → Fin 4 := fun e => e.castLT (by omega)
    let ct0 := ueEnc false (ks 0) H 1 (fun i => i.val == 0)
    let res := ueUpdatePath false ks H 0 ct0 [(1, 2), (2, 3)]
    res.1 = 2 ∧ res.2.nonce = 3 ∧ ueDec false (ks res.1) H res.2 = (fun i => i.val == 0) := by
  exact ⟨rfl, rfl, (ueDec_updatePath false _ _ 0 _ [(1, 2), (2, 3)]).trans (ueDec_enc _ _ _ _ _)⟩

private theorem isQueryBounded_query_pure {ι α β : Type} (x : ι) (b : β) :
    ((ProbOracleComp.query x : ProbOracleComp (fun _ : ι => α) α) >>= fun _ =>
      pure b).IsQueryBounded 1 := by
  simpa only [Nat.add_zero] using
    (IsQueryBounded.query x).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure b 0

private noncomputable def w3CpaOnline :
    UECpaOnline (Fin 4) (Fin 32) 3 w3Corrupt (Fin 16) Unit 4 := fun inp =>
  match inp.last with
  | none => ProbOracleComp.query (inp.salt, 0, 0) >>= fun _ => pure (.query (.enc 0 0) ())
  | some _ => pure (.guess false)

private theorem isQueryBounded_w3CpaOnline : ∀ c, (w3CpaOnline c).IsQueryBounded 1 := fun c => by
  dsimp only [w3CpaOnline]
  cases c.last with
  | none => exact isQueryBounded_query_pure _ _
  | some _ => exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private example :
    let O0 : BitFixingOracle (UEDomain (Fin 4) (Fin 32) (Fin 16)) (BitString 4) 0 :=
      ⟨∅, le_rfl, fun _ => 0⟩
    (Game.advantage (bfromGame O0 (ueCpaRealExp w3Corrupt w3TokSet 1) w3CpaOnline)
      (bfromGame O0 (ueCpaIdealExp w3Corrupt w3TokSet 0 1) w3CpaOnline) : ℝ) < 1 := by
  intro O0
  obtain ⟨hClean, hUR⟩ := witness3_clean_and_card
  have h := bfrom_saltedUE_indCpa_le (q := 1) O0 w3Corrupt w3TokSet 0 hClean w3CpaOnline
    isQueryBounded_w3CpaOnline
  simp only [Nat.cast_zero, mul_zero, zero_div, zero_add, Fintype.card_fin] at h
  norm_num at h ⊢
  linarith

private example :
    let A : UECpaAdversary (Fin 4) (Fin 32) 3 w3Corrupt (Fin 16) Unit 4 0 :=
      { preprocess := fun _ i => i.elim0, online := fun _ => w3CpaOnline }
    (Game.advantage (ueCpaRealGame w3Corrupt w3TokSet 1 A)
      (ueCpaIdealGame w3Corrupt w3TokSet 0 1 A) : ℝ) < 1 := by
  intro A
  obtain ⟨hClean, hUR⟩ := witness3_clean_and_card
  have hA : A.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_w3CpaOnline
  have h := airom_saltedUE_indCpa_zero_advice_le (q := 1) w3Corrupt w3TokSet 0 hClean A hA
  simp only [Fintype.card_fin] at h
  norm_num at h ⊢
  linarith

private example :
    let A : UEUpdAdversary (Fin 4) (Fin 64) 3 w3Corrupt (Fin 64) Unit 4 0 :=
      { preprocess := fun _ i => i.elim0
        online := fun _ inp =>
          match inp.view with
          | .choose =>
            ProbOracleComp.query (inp.salt, 0, 0) >>= fun _ =>
              pure (.challenge 2 0 (fun _ => true) ())
          | .after _ _ _ _ => pure (.guess true) }
    (Game.advantage (ueIndUpdGame w3Corrupt w3TokSet 0 0 false A)
      (ueIndUpdGame w3Corrupt w3TokSet 0 0 true A) : ℝ) < 1 := by
  intro A
  obtain ⟨hClean, hUR⟩ := witness3_clean_and_card
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ inp => by
    dsimp only [A]
    cases inp.view with
    | choose => exact isQueryBounded_query_pure _ _
    | after _ _ _ _ => exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  have h := airom_saltedUE_indUpd_zero_advice_le (q := 0) w3Corrupt w3TokSet 0 hClean A hA
  simp only [Fintype.card_fin] at h
  norm_num at h ⊢
  linarith

private example
    (A : ∀ n, UECpaAdversary (BitString n) (BitString n) (n + 1) ∅ (BitString n) Unit n (2 ^ n))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.advantage
      (ueCpaRealGame ∅ ∅ n (A n)) (ueCpaIdealGame ∅ ∅ (0 : Fin (n + 1)) n (A n))) :=
  negligible_airom_saltedUE_indCpa (PolynomiallyBounded.id.add (.const 1))
    PolynomiallyBounded.id PolynomiallyBounded.id negligible_bitString_two_pow
    (Filter.Eventually.of_forall fun n => by simp)
    (Filter.Eventually.of_forall fun n => by simp)
    (fun _ => ∅) (fun _ => ∅) (fun _ => 0)
    (Filter.Eventually.of_forall fun _ _ he => absurd he (Finset.notMem_empty _))
    A (Filter.Eventually.of_forall hA)

private example
    (A : ∀ n, UEUpdAdversary (BitString n) (BitString n) (n + 1) ∅ (BitString n) Unit n (2 ^ n))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.advantage
      (ueIndUpdGame ∅ ∅ (0 : Fin (n + 1)) n false (A n))
      (ueIndUpdGame ∅ ∅ (0 : Fin (n + 1)) n true (A n))) :=
  negligible_airom_saltedUE_indUpd (PolynomiallyBounded.id.add (.const 1))
    PolynomiallyBounded.id PolynomiallyBounded.id negligible_bitString_two_pow
    (Filter.Eventually.of_forall fun n => by simp)
    (Filter.Eventually.of_forall fun n => by simp)
    (fun _ => ∅) (fun _ => ∅) (fun _ => 0)
    (Filter.Eventually.of_forall fun _ _ he => absurd he (Finset.notMem_empty _))
    A (Filter.Eventually.of_forall hA)

end Cslib.Crypto.AIROM.SaltedUpdatableEnc
