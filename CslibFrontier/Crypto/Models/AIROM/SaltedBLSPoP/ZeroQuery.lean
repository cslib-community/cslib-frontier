/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zero-Query (`T = 0`) Blind-MAC Bounds for Salted PoP-BLS Multi-Signatures

Proves the unconditional `T = 0` `BF-ROM` unforgeability bounds `P / |Salt| + 1 / |G0|` for
adaptive `q`-signing-query (`EUF-CMA`) and key-only (`EUF-KOA`) salted PoP-BLS multi-signatures
via `ProbOracleComp.eval_run_eq_of_isQueryBounded_zero` and
`SaltedSlice.cylinderAcc_blindMacLoop_le`.

Even when the adversary cancels the honest public key via `signers.sum = 0` (for example
`signers = [pk, -pk]`), any zero-query adversary must still guess the fresh proof-of-possession
hash `H(a, Sum.inr pk_r)` for some nonzero cosigner `pk_r` in `signers.erase pk`, yielding the
exact same `1 / |G0|` blind-MAC bound.

## Main results

* `Cslib.Crypto.AIROM.SaltedBLSPoP.bfrom_saltedBLSPoP_zero_le`: concrete `(P, 0)`-`BF-ROM`
  adaptive `EUF-CMA` bound `P / |Salt| + 1 / |G0|`.
* `Cslib.Crypto.AIROM.SaltedBLSPoP.bfrom_saltedBLSPoPKoa_zero_le`: concrete `(P, 0)`-`BF-ROM`
  key-only `EUF-KOA` bound `P / |Salt| + 1 / |G0|`.
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private def blsPlantSlice {Salt M X : Type} [DecidableEq Salt]
    (a : Salt) (H0 : Salt × M → X) (h : M → X) : Salt × M → X :=
  fun p => if p.1 = a then h p.2 else H0 p

private theorem extend_eq_blsPlantSlice {Salt M X : Type} [DecidableEq Salt]
    (a : Salt) (H0 : Salt × M → X) (h : M → X) :
    Function.extend (fun m : M => (a, m)) h H0 = blsPlantSlice a H0 h := by
  funext ⟨a', m'⟩
  by_cases ha : a' = a
  · subst ha
    have hinj : Function.Injective (fun m : M => (a', m)) := fun _ _ hm => by simpa using hm
    simp [blsPlantSlice, hinj.extend_apply]
  · have hnot : ¬ ∃ m : M, (a, m) = (a', m') := by
      rintro ⟨_, h⟩
      exact ha (congrArg Prod.fst h).symm
    simp [blsPlantSlice, ha, Function.extend_apply' _ _ _ hnot]

section ZeroQueries

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

private theorem exists_nonzero_of_sum_eq_zero [DecidableEq G₁] {pk : G₁} {signers : List G₁}
    (hpk : pk ≠ 0) (hmem : pk ∈ signers) (hsum : signers.sum = 0) :
    ∃ pkr ∈ signers.erase pk, pkr ≠ 0 := by
  by_contra hall
  push Not at hall
  have herase_zero : (signers.erase pk).sum = 0 := List.sum_eq_zero fun x hx => hall x hx
  have hperm := List.perm_cons_erase hmem
  have htot : signers.sum = pk + (signers.erase pk).sum := by
    rw [hperm.sum_eq, List.sum_cons]
  rw [htot, herase_zero, add_zero] at hsum
  exact hpk hsum

private theorem pair_eq_iff_eq_inv_smul {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) {c : F} (hc : c ≠ 0) (σ h : G₀) :
    pair σ g₁ = pair h (c • g₁) ↔ h = c⁻¹ • σ := by
  rw [map_smul, ← LinearMap.smul_apply, ← map_smul, hpair.eq_iff]
  exact ⟨fun heq => by rw [heq, ← mul_smul, inv_mul_cancel₀ hc, one_smul],
    fun heq => by rw [heq, ← mul_smul, mul_inv_cancel₀ hc, one_smul]⟩

private noncomputable def blindPopStep [DecidableEq Salt] [DecidableEq G₁]
    (g₁ : G₁) (hg₁ : Function.Bijective fun c : F => c • g₁)
    (k : ℕ) (sk : Fˣ) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    Option (State × G₀) → ProbComp (((M ⊕ G₁) × State) ⊕ ((M ⊕ G₁) × G₀))
  | st =>
    let pk := (sk : F) • g₁
    let reply := st.map fun (s, y) => (s, (sk : F) • y)
    let dlog₁ := (Equiv.ofBijective (fun c : F => c • g₁) hg₁).symm
    (B ⟨pk, (sk : F) • hStar, a, reply⟩).run (fun x => pure (H0 x)) >>= fun
      | .sign m st' => pure (.inl (.inl m, st'))
      | .forge m signers sig pops =>
        if hcond : sig.salt = a ∧ pk ∈ signers ∧ signers.Nodup ∧ signers.length ≤ k + 1 then
          if hsum : signers.sum ≠ 0 then
            pure (.inr (.inl m, (dlog₁ signers.sum)⁻¹ • sig.elem))
          else
            let hpk : pk ≠ 0 := fun hz =>
              sk.ne_zero (hg₁.1 (show (sk : F) • g₁ = (0 : F) • g₁ by
                rw [zero_smul]
                exact hz))
            let hex := exists_nonzero_of_sum_eq_zero hpk hcond.2.1 (not_not.mp hsum)
            let pkr := Classical.choose hex
            pure (.inr (.inr pkr, (dlog₁ pkr)⁻¹ • pops pkr))
        else pure (.inr (.inl m, 0))

private theorem checkPoPs_mem_le [DecidableEq Salt] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀)
    (h : M ⊕ G₁ → G₀) (pops : G₁ → G₀) {pkr : G₁} :
    ∀ pks : List G₁, pkr ∈ pks →
      Pr[(checkPoPs (M := M) pair g₁ a pops pks).run fun x => pure (blsPlantSlice a H0 h x)] ≤
        Pr[pure (decide (pair (pops pkr) g₁ = pair (h (.inr pkr)) pkr))]
  | [], hmem => by cases hmem
  | pk :: rest, hmem => by
    unfold checkPoPs
    simp only [run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure, blsPlantSlice,
      ↓reduceIte]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · cases hb : decide (pair (pops pkr) g₁ = pair (h (.inr pkr)) pkr)
      · simp
      · simpa using Probability.PMF.toReal_apply_le_one _ _
    · have ih := checkPoPs_mem_le pair g₁ a H0 h pops rest hrest
      cases hb : decide (pair (pops pk) g₁ = pair (h (.inr pk)) pk)
      · simp
      · simpa only [hb, Bool.true_and, blsPlantSlice, bind_pure, ProbComp.eval_pure] using ih

private theorem forge_zero_le_blindPop [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁]
    [DecidableEq G₀] [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (k : ℕ) (sk : Fˣ) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀) (h : M ⊕ G₁ → G₀)
    (msgLog : List M) (m : M) (signers : List G₁) (sig : SaltedBLSPoPSig Salt G₀)
    (pops : G₁ → G₀) :
    Pr[(ProbOracleComp.query (a, Sum.inl m) >>= fun y =>
        let baseOk := decide (m ∉ msgLog ∧ sig.salt = a ∧ (sk : F) • g₁ ∈ signers ∧
          signers.Nodup ∧ signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair y signers.sum)
        if baseOk && true then checkPoPs pair g₁ a pops (signers.erase ((sk : F) • g₁))
        else pure baseOk).run fun x => pure (blsPlantSlice a H0 h x)] ≤
      Pr[(match
          ((let dlog₁ := (Equiv.ofBijective (fun c : F => c • g₁) hg₁).symm
            if hcond : sig.salt = a ∧ (sk : F) • g₁ ∈ signers ∧ signers.Nodup ∧
                signers.length ≤ k + 1 then
              if hsum : signers.sum ≠ 0 then
                Sum.inr (Sum.inl m, (dlog₁ signers.sum)⁻¹ • sig.elem)
              else
                let hpk : (sk : F) • g₁ ≠ 0 := fun hz =>
                  sk.ne_zero (hg₁.1 (show (sk : F) • g₁ = (0 : F) • g₁ by
                    rw [zero_smul]
                    exact hz))
                let hex := exists_nonzero_of_sum_eq_zero hpk hcond.2.1 (not_not.mp hsum)
                let pkr := Classical.choose hex
                Sum.inr (Sum.inr pkr, (dlog₁ pkr)⁻¹ • pops pkr)
            else Sum.inr (Sum.inl m, 0)) : ((M ⊕ G₁) × State) ⊕ ((M ⊕ G₁) × G₀)) with
        | .inr (x, t) => ProbOracleComp.query x >>= fun t' =>
            pure (decide (x ∉ (msgLog.map Sum.inl ++ [Sum.inr ((sk : F) • g₁)]) ∧ t' = t))
        | .inl _ => pure false).run fun x => pure (h x)] := by
  let dlog₁ := (Equiv.ofBijective (fun c : F => c • g₁) hg₁).symm
  have hdlog (x : G₁) : dlog₁ x • g₁ = x :=
    (Equiv.ofBijective (fun c : F => c • g₁) hg₁).apply_symm_apply x
  have hdlog_ne {x : G₁} (hx : x ≠ 0) : dlog₁ x ≠ 0 :=
    fun hz => hx (by rw [← hdlog x, hz, zero_smul])
  rw [run_bind, run_query]
  simp only [blsPlantSlice, ↓reduceIte, Bool.and_true, pure_bind]
  by_cases hcond : sig.salt = a ∧ (sk : F) • g₁ ∈ signers ∧ signers.Nodup ∧
      signers.length ≤ k + 1
  · rw [dite_eq_left hcond]
    by_cases hsum : signers.sum ≠ 0
    · rw [dite_eq_left hsum]
      by_cases hm : m ∉ msgLog ∧ pair sig.elem g₁ = pair (h (.inl m)) signers.sum
      · have hnot : Sum.inl m ∉ msgLog.map Sum.inl ++ [Sum.inr ((sk : F) • g₁)] := by simp [hm.1]
        have heq : h (.inl m) = (dlog₁ signers.sum)⁻¹ • sig.elem :=
          (pair_eq_iff_eq_inv_smul hpair (hdlog_ne hsum) _ _).mp (by simpa [hdlog] using hm.2)
        refine (Probability.PMF.toReal_apply_le_one _ _).trans_eq ?_
        simp [run_query, ProbComp.eval_pure, hnot, heq, dlog₁]
      · have hfalse : ¬ (m ∉ msgLog ∧ sig.salt = a ∧ (sk : F) • g₁ ∈ signers ∧ signers.Nodup ∧
            signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair (h (.inl m)) signers.sum) :=
          fun hw => hm ⟨hw.1, hw.2.2.2.2.2⟩
        simp [hfalse, run_pure]
    · rw [dite_eq_right hsum]
      have hpk : (sk : F) • g₁ ≠ 0 := fun hz =>
        sk.ne_zero (hg₁.1 (by simpa [zero_smul] using hz))
      let hex := exists_nonzero_of_sum_eq_zero hpk hcond.2.1 (not_not.mp hsum)
      let pkr := Classical.choose hex
      have ⟨hpkr_mem, hpkr_ne⟩ := Classical.choose_spec hex
      have hpkr_ne_pk : pkr ≠ (sk : F) • g₁ := fun heq =>
        (List.nodup_cons.mp ((List.perm_cons_erase hcond.2.1).nodup_iff.mp hcond.2.2.1)).1
          (by simpa [pkr, heq] using hpkr_mem)
      by_cases hbase : m ∉ msgLog ∧ sig.salt = a ∧ (sk : F) • g₁ ∈ signers ∧ signers.Nodup ∧
          signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair (h (.inl m)) signers.sum
      · rw [decide_eq_true hbase, ite_eq_left rfl]
        refine (checkPoPs_mem_le pair g₁ a H0 h pops _ hpkr_mem).trans_eq ?_
        have hiff' := pair_eq_iff_eq_inv_smul hpair (hdlog_ne hpkr_ne) (pops pkr) (h (.inr pkr))
        rw [hdlog pkr] at hiff'
        rw [run_bind, run_query]
        simp [run_pure, ProbComp.eval_pure, hiff', dlog₁, pkr, hpkr_ne_pk]
      · simp [hbase, run_pure, ProbComp.eval_pure]
  · rw [dite_eq_right hcond]
    simp [run_pure, ProbComp.eval_pure, show ¬ (m ∉ msgLog ∧ sig.salt = a ∧ (sk : F) • g₁ ∈ signers
      ∧ signers.Nodup ∧ signers.length ≤ k + 1 ∧
      pair sig.elem g₁ = pair (h (.inl m)) signers.sum) from
      fun hw => hcond ⟨hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1⟩]

private theorem prob_blsLoop_zero_le_blindPop [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁]
    [DecidableEq G₀] [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (k : ℕ) (sk : Fˣ) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀) (h : M ⊕ G₁ → G₀)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (rem : ℕ) (msgLog : List M) (st : Option (State × G₀)),
      Pr[(blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • h (.inr ((sk : F) • g₁))) B
          rem msgLog (st.map fun (s, y) => (s, (sk : F) • y))).run
          fun x => pure (blsPlantSlice a H0 h x)] ≤
        Pr[(blindMacLoop (blindPopStep g₁ hg₁ k sk a H0 (h (.inr ((sk : F) • g₁))) B)
          rem (msgLog.map Sum.inl ++ [Sum.inr ((sk : F) • g₁)]) st).run fun x => pure (h x)]
  | rem, msgLog, st => by
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [blsMultiSigLoop, blindMacLoop, blindPopStep, run_bind, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_bind, ProbComp.eval_bind,
      eval_run_eq_of_isQueryBounded_zero (hB _) (blsPlantSlice a H0 h) H0, PMF.bind_bind,
      PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun resp => mul_le_mul_of_nonneg_left ?_ zero_le
    cases resp with
    | forge m signers sig pops =>
      have hf := forge_zero_le_blindPop (State := State) hg₁ hpair k sk a H0 h msgLog m signers
        sig pops
      have hf' := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hf
      dsimp only
      split_ifs at hf' ⊢
      · exact hf'.trans_eq (by
          simp only [ProbComp.eval_pure, PMF.pure_bind, run_bind, run_query, run_pure, pure_bind]
          exact congrArg (fun b => PMF.pure b true) (decide_eq_decide.mpr Iff.rfl))
      · exact hf'.trans_eq (by
          simp only [ProbComp.eval_pure, PMF.pure_bind, run_bind, run_query, run_pure, pure_bind]
          exact congrArg (fun b => PMF.pure b true) (decide_eq_decide.mpr Iff.rfl))
      · exact hf'.trans_eq (by
          simp only [ProbComp.eval_pure, PMF.pure_bind, run_bind, run_query, run_pure, pure_bind]
          exact congrArg (fun b => PMF.pure b true) (decide_eq_decide.mpr Iff.rfl))
    | sign m st' =>
      cases rem with
      | zero => simp [run_pure, ProbComp.eval_pure, PMF.pure_bind]
      | succ rem' =>
        simp only [run_bind, run_query, pure_bind, ProbComp.eval_pure, PMF.pure_bind, blsPlantSlice,
          ↓reduceIte]
        have ih := prob_blsLoop_zero_le_blindPop hg₁ hpair k sk a H0 h hB rem' (m :: msgLog)
          (some (st', h (.inl m)))
        rw [List.map_cons, List.cons_append, Option.map_some] at ih
        simpa only [blsPlantSlice] using
          (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ih

private theorem goodSalt_zero_le [Fintype M] [DecidableEq M] [Fintype G₁] [DecidableEq G₁]
    [Fintype G₀] [DecidableEq Salt] [DecidableEq Gₜ] {k q : ℕ}
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : Fˣ) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∑ h : M ⊕ G₁ → G₀, (uniformOracle (M ⊕ G₁) G₀ h).toReal *
        Pr[(blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • h (.inr ((sk : F) • g₁)))
          B q [] none).run fun x => pure (blsPlantSlice a H0 h x)] ≤
      1 / (Fintype.card G₀ : ℝ) := by
  classical
  let xStar : M ⊕ G₁ := Sum.inr ((sk : F) • g₁)
  have hsplit : ∑ h : M ⊕ G₁ → G₀, (uniformOracle (M ⊕ G₁) G₀ h).toReal *
        Pr[(blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • h xStar) B q [] none).run
          fun x => pure (blsPlantSlice a H0 h x)] =
      ∑ hStar : G₀, ∑ h : M ⊕ G₁ → G₀,
        if h xStar = hStar then
          (uniformOracle (M ⊕ G₁) G₀ h).toReal *
            Pr[(blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none).run
              fun x => pure (blsPlantSlice a H0 h x)]
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single (h xStar)]
    · simp
    · intro hStar _ hne
      rw [ite_eq_right (Ne.symm hne)]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  rw [hsplit]
  have hterm (hStar : G₀) : ∑ h : M ⊕ G₁ → G₀,
        (if h xStar = hStar then
          (uniformOracle (M ⊕ G₁) G₀ h).toReal *
            Pr[(blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none).run
              fun x => pure (blsPlantSlice a H0 h x)]
        else 0) ≤ (1 / (Fintype.card G₀ : ℝ)) * (1 / (Fintype.card G₀ : ℝ)) := by
    have hle : ∑ h : M ⊕ G₁ → G₀,
          (if h xStar = hStar then
            (uniformOracle (M ⊕ G₁) G₀ h).toReal *
              Pr[(blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none).run
                fun x => pure (blsPlantSlice a H0 h x)]
          else 0) ≤
        cylinderAcc (uniformOracle (M ⊕ G₁) G₀) [xStar].toFinset (fun _ => hStar)
          (blindMacLoop (blindPopStep g₁ hg₁ k sk a H0 hStar B) q [xStar] none) := by
      dsimp only [cylinderAcc]
      rw [show [xStar].toFinset = {xStar} by simp]
      refine Finset.sum_le_sum fun h _ => ?_
      by_cases hx : h xStar = hStar
      · simp only [hx, ↓reduceIte, Finset.mem_singleton, forall_eq]
        exact mul_le_mul_of_nonneg_left
          (by
            have hp := prob_blsLoop_zero_le_blindPop hg₁ hpair k sk a H0 h hB q [] none
            simpa only [xStar, hx, Option.map_none, List.map_nil, List.nil_append] using hp)
          ENNReal.toReal_nonneg
      · simp [hx]
    rw [show [xStar].toFinset = {xStar} by simp] at hle
    have hcyl := cylinderAcc_blindMacLoop_le (blindPopStep g₁ hg₁ k sk a H0 hStar B) q [xStar]
      none (fun _ => hStar)
    have hcard : [xStar].toFinset = {xStar} := by simp
    rw [hcard] at hcyl
    rw [Finset.card_singleton, pow_one] at hcyl
    exact hle.trans hcyl
  have hGne : (Fintype.card G₀ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := G₀)
  refine (Finset.sum_le_sum fun hStar _ => hterm hStar).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hGne]

private theorem bfrom_saltedBLSPoP_zero_salt_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype G₁] [DecidableEq G₁]
    [Fintype G₀] [DecidableEq Gₜ] {P k q : ℕ}
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded 0)
    (sk : Fˣ) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H : Salt × (M ⊕ G₁) → G₀, (O.toPMF H).toReal *
        Pr[(ProbOracleComp.query (a, Sum.inr ((sk : F) • g₁)) >>= fun hStar =>
          blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none).run
          fun x => pure (H x)] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) := by
  classical
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hterm (a : Salt) : ∑ H : Salt × (M ⊕ G₁) → G₀, (O.toPMF H).toReal *
        Pr[(ProbOracleComp.query (a, Sum.inr ((sk : F) • g₁)) >>= fun hStar =>
          blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none).run
          fun x => pure (H x)] ≤
      (if a ∈ badSalts then (1 : ℝ) else 0) + 1 / (Fintype.card G₀ : ℝ) := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      have hle1 : ∑ H : Salt × (M ⊕ G₁) → G₀, (O.toPMF H).toReal *
          Pr[(ProbOracleComp.query (a, Sum.inr ((sk : F) • g₁)) >>= fun hStar =>
            blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none).run
            fun x => pure (H x)] ≤ 1 :=
        (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)
      linarith [show (0 : ℝ) ≤ 1 / (Fintype.card G₀ : ℝ) by positivity]
    · rw [ite_eq_right ha, zero_add]
      have hres := congrArg (fun ν : PMF Bool => (ν true).toReal)
        (O.toPMF_bind_bind_extend (e := fun x : M ⊕ G₁ => (a, x))
          (fun _ _ hx => by simpa using hx)
          (fun x hx => ha (Finset.mem_image.mpr ⟨(a, x), hx, rfl⟩))
          fun H => ProbComp.eval
            ((ProbOracleComp.query (a, Sum.inr ((sk : F) • g₁)) >>= fun hStar =>
              blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none).run
              fun x => pure (H x))).symm
      simp_rw [extend_eq_blsPlantSlice, Probability.PMF.bind_apply_toReal] at hres
      rw [hres]
      refine (Finset.sum_le_sum fun H0 _ => mul_le_mul_of_nonneg_left ?_
        ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal,
          one_mul])
      simpa only [run_bind, run_query, blsPlantSlice, ↓reduceIte, pure_bind] using
        goodSalt_zero_le hg₁ hpair sk a H0 hB
  have hbad : (badSalts.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
    inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hSne, one_mul]
  gcongr

/-- Split `bfromGame O (saltedBLSPoPExp pair g₁ k q) B` over `sk`, salt `a`, and oracle `H`. -/
public theorem bfrom_saltedBLSPoP_split [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype G₀] [Fintype G₁] [DecidableEq G₁] [DecidableEq Gₜ] {P k q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    (Game.succProbability (bfromGame O (saltedBLSPoPExp pair g₁ k q) B) : ℝ) =
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ sk : Fˣ, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H : Salt × (M ⊕ G₁) → G₀, (O.toPMF H).toReal *
          Pr[(ProbOracleComp.query (a, Sum.inr ((sk : F) • g₁)) >>= fun hStar =>
            blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none).run
            fun x => pure (H x)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedBLSPoPExp, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by
        rw [mul_left_comm]
        exact congrArg _ (mul_left_comm _ _ _))

/-- **Zero-Query (`T = 0`) BF-ROM Salted PoP-BLS Multi-Signature `EUF-CMA` Bound.** Any
`0`-RO-query adaptive `q`-signing-query adversary with at most `k` cosigners forges with
probability at most `P / |Salt| + 1 / |G0|` against any `P`-bit-fixing oracle `O`. -/
public theorem bfrom_saltedBLSPoP_zero_le [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype G₀] [Fintype G₁] [DecidableEq G₁] [DecidableEq Gₜ] {P k q : ℕ}
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (saltedBLSPoPExp pair g₁ k q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) := by
  have hFne : (Fintype.card Fˣ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Fˣ)
  rw [bfrom_saltedBLSPoP_split]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sk _ =>
    bfrom_saltedBLSPoP_zero_salt_le hg₁ hpair O hB sk) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hFne, one_mul]

/-- **Zero-Query (`T = 0`) BF-ROM Salted PoP-BLS Multi-Signature `EUF-KOA` Bound.** Any
`0`-RO-query key-only adversary with at most `k` cosigners forges with probability at most
`P / |Salt| + 1 / |G0|` against any `P`-bit-fixing oracle `O`. -/
public theorem bfrom_saltedBLSPoPKoa_zero_le [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype G₀] [Fintype G₁] [DecidableEq G₁] [DecidableEq Gₜ] {P k : ℕ}
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    {B : SaltedBLSPoPKoaOnline M G₁ Salt G₀} (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (saltedBLSPoPKoaExp pair g₁ k) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) := by
  refine bfrom_saltedBLSPoP_zero_le hg₁ hpair O (q := 0) fun c => ?_
  exact ((hB ⟨c.pk, c.pop, c.salt⟩).bind (m := 0) fun _ => .pure _ 0).mono (Nat.zero_le 0)

end ZeroQueries

end Cslib.Crypto.AIROM.SaltedBLSPoP
