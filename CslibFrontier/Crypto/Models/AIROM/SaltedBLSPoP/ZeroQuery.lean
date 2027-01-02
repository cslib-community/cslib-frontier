/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.SaltSplit
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Zero-Query (`T = 0`) Blind-MAC Bounds for Salted PoP-BLS Multi-Signatures

Proves the unconditional `T = 0` `BF-ROM` unforgeability bounds `P / |Salt| + 1 / |G0|` for
adaptive `q`-signing-query (`EUF-CMA`) and key-only (`EUF-KOA`) salted PoP-BLS multi-signatures
via `ProbOracleComp.eval_run_eq_of_isQueryBounded_zero`, `SaltedSlice.cylinderAcc_blindMacLoop_le`,
and the shared `Internal.SaltSplit` good-salt averaging bound.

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
  have htot : signers.sum = pk + (signers.erase pk).sum := by
    rw [(List.perm_cons_erase hmem).sum_eq, List.sum_cons]
  rw [htot, herase_zero, add_zero] at hsum
  exact hpk hsum

private noncomputable def blindPopForge [DecidableEq Salt] [DecidableEq G₁]
    (g₁ : G₁) (hg₁ : Function.Bijective fun c : F => c • g₁)
    (k : ℕ) (sk : Fˣ) (a : Salt) (m : M) (signers : List G₁) (sig : SaltedBLSPoPSig Salt G₀)
    (pops : G₁ → G₀) : (M ⊕ G₁) × G₀ :=
  let pk := (sk : F) • g₁
  let dlog₁ := (Equiv.ofBijective (fun c : F => c • g₁) hg₁).symm
  if hcond : sig.salt = a ∧ pk ∈ signers ∧ signers.Nodup ∧ signers.length ≤ k + 1 then
    if hsum : signers.sum ≠ 0 then
      (.inl m, (dlog₁ signers.sum)⁻¹ • sig.elem)
    else
      let ⟨_, hmem, _, _⟩ := hcond
      let hpk : pk ≠ 0 := fun hz =>
        sk.ne_zero (hg₁.1 (show (sk : F) • g₁ = (0 : F) • g₁ by
          rw [zero_smul]
          exact hz))
      let pkr := Classical.choose (exists_nonzero_of_sum_eq_zero hpk hmem (not_not.mp hsum))
      (.inr pkr, (dlog₁ pkr)⁻¹ • pops pkr)
  else (.inl m, 0)

private noncomputable def blindPopStep [DecidableEq Salt] [DecidableEq G₁]
    (g₁ : G₁) (hg₁ : Function.Bijective fun c : F => c • g₁)
    (k : ℕ) (sk : Fˣ) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    Option (State × G₀) → ProbComp (((M ⊕ G₁) × State) ⊕ ((M ⊕ G₁) × G₀))
  | st =>
    let reply := st.map fun (s, y) => (s, (sk : F) • y)
    (B ⟨(sk : F) • g₁, (sk : F) • hStar, a, reply⟩).run (fun x => pure (H0 x)) >>= fun
      | .sign m st' => pure (.inl (.inl m, st'))
      | .forge m signers sig pops => pure (.inr (blindPopForge g₁ hg₁ k sk a m signers sig pops))

private theorem forge_zero_le_blindPop [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁]
    [DecidableEq G₀] [DecidableEq Gₜ] {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hg₁ : Function.Bijective fun c : F => c • g₁) (hpair : Function.Injective (pair · g₁))
    (k : ℕ) (sk : Fˣ) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀) (h : M ⊕ G₁ → G₀)
    (msgLog : List M) (m : M) (signers : List G₁) (sig : SaltedBLSPoPSig Salt G₀)
    (pops : G₁ → G₀) :
    Pr[(ProbOracleComp.query (a, Sum.inl m) >>= fun y =>
        let baseOk := decide (m ∉ msgLog ∧ sig.salt = a ∧ (sk : F) • g₁ ∈ signers ∧
          signers.Nodup ∧ signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair y signers.sum)
        if baseOk && true then checkPoPs pair g₁ a pops (signers.erase ((sk : F) • g₁))
        else pure baseOk).run fun x => pure (blsPlantSlice a H0 h x)] ≤
      Pr[(let (x, t) := blindPopForge g₁ hg₁ k sk a m signers sig pops
          ProbOracleComp.query x >>= fun t' =>
            pure (decide (x ∉ (msgLog.map Sum.inl ++ [Sum.inr ((sk : F) • g₁)]) ∧ t' = t))).run
        fun x => pure (h x)] := by
  let dlog₁ := (Equiv.ofBijective (fun c : F => c • g₁) hg₁).symm
  have hdlog (x : G₁) : dlog₁ x • g₁ = x := (Equiv.ofBijective _ hg₁).apply_symm_apply x
  have hps (z : M ⊕ G₁) : blsPlantSlice a H0 h (a, z) = h z := by simp [blsPlantSlice, plantOracle]
  have hiff {x : G₁} (hx : x ≠ 0) (σ y : G₀) : pair σ g₁ = pair y x ↔ y = (dlog₁ x)⁻¹ • σ := by
    have hc : dlog₁ x ≠ 0 := fun hz => hx (by rw [← hdlog x, hz, zero_smul])
    rw [show pair y x = pair (dlog₁ x • y) g₁ by
      conv_lhs => rw [← hdlog x]
      rw [map_smul, ← LinearMap.smul_apply, ← map_smul], hpair.eq_iff]
    exact ⟨fun h => by rw [h, inv_smul_smul₀ hc], fun h => by rw [h, smul_inv_smul₀ hc]⟩
  simp only [run_bind, run_query, hps, Bool.and_true, pure_bind, blindPopForge]
  by_cases hbase : m ∉ msgLog ∧ sig.salt = a ∧ (sk : F) • g₁ ∈ signers ∧ signers.Nodup ∧
      signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair (h (.inl m)) signers.sum
  · have ⟨hmn, hsalt, hmem, hnodup, hlen, hpeq⟩ := hbase
    rw [decide_eq_true hbase, ite_eq_left rfl, dite_eq_left ⟨hsalt, hmem, hnodup, hlen⟩]
    by_cases hsum : signers.sum ≠ 0
    · rw [dite_eq_left hsum]
      exact (Probability.PMF.toReal_apply_le_one _ _).trans_eq (by
        simp [ProbComp.eval_pure, hmn, (hiff hsum sig.elem (h (.inl m))).mp hpeq, dlog₁])
    · rw [dite_eq_right hsum]
      have hpk : (sk : F) • g₁ ≠ 0 := fun hz => sk.ne_zero (hg₁.1 (by simpa [zero_smul] using hz))
      set pkr := Classical.choose (exists_nonzero_of_sum_eq_zero hpk hmem (not_not.mp hsum))
      have hpkr := Classical.choose_spec (exists_nonzero_of_sum_eq_zero hpk hmem (not_not.mp hsum))
      have hpkr_ne_pk : pkr ≠ (sk : F) • g₁ := fun heq =>
        (List.nodup_cons.mp ((List.perm_cons_erase hmem).nodup_iff.mp hnodup)).1
          (by simpa [pkr, heq] using hpkr.1)
      have hck (pks : List G₁) (hm' : pkr ∈ pks) :
          Pr[(checkPoPs (M := M) pair g₁ a pops pks).run fun x => pure (blsPlantSlice a H0 h x)] ≤
            Pr[pure (decide (pair (pops pkr) g₁ = pair (h (.inr pkr)) pkr))] := by
        induction pks with
        | nil => cases hm'
        | cons pk rest ih =>
          simp only [checkPoPs, run_bind, run_query, pure_bind, hps]
          by_cases hp : pair (pops pk) g₁ = pair (h (.inr pk)) pk
          · rcases List.mem_cons.mp hm' with rfl | hrest
            · simp [hp, ProbComp.eval_pure, Probability.PMF.toReal_apply_le_one]
            · simpa [hp, run_pure, bind_pure] using ih hrest
          · simp [hp, ProbComp.eval_pure]
      exact (hck _ hpkr.1).trans_eq (by
        simp [ProbComp.eval_pure, dlog₁, pkr, hpkr_ne_pk, hiff hpkr.2])
  · simp [hbase, run_pure, ProbComp.eval_pure]

private theorem prob_blsLoop_zero_le_blindPop [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁]
    [DecidableEq G₀] [DecidableEq Gₜ] {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hg₁ : Function.Bijective fun c : F => c • g₁) (hpair : Function.Injective (pair · g₁))
    (k : ℕ) (sk : Fˣ) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀) (h : M ⊕ G₁ → G₀)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded 0)
    (rem : ℕ) (msgLog : List M) (st : Option (State × G₀)) :
    Pr[(blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • h (.inr ((sk : F) • g₁))) B rem
        msgLog (st.map fun (s, y) => (s, (sk : F) • y))).run fun x => pure (blsPlantSlice a H0 h x)]
      ≤ Pr[(blindMacLoop (blindPopStep g₁ hg₁ k sk a H0 (h (.inr ((sk : F) • g₁))) B) rem
          (msgLog.map Sum.inl ++ [Sum.inr ((sk : F) • g₁)]) st).run fun x => pure (h x)] := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [blsMultiSigLoop, blindMacLoop, blindPopStep, run_bind, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_bind, ProbComp.eval_bind,
    eval_run_eq_of_isQueryBounded_zero (hB _) (blsPlantSlice a H0 h) H0, PMF.bind_bind,
    PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun resp => mul_le_mul_of_nonneg_left ?_ zero_le
  cases resp with
  | forge m signers sig pops =>
    exact ((ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      (forge_zero_le_blindPop hg₁ hpair k sk a H0 h msgLog m signers sig pops)).trans_eq
      (by simp [ProbComp.eval_pure, PMF.pure_bind, run_query])
  | sign m st' =>
    cases rem with
    | zero => simp [run_pure, ProbComp.eval_pure, PMF.pure_bind]
    | succ rem' =>
      simp only [run_bind, run_query, pure_bind, ProbComp.eval_pure, PMF.pure_bind,
        blsPlantSlice, plantOracle, and_self, ↓reduceIte]
      simpa only [List.map_cons, List.cons_append, Option.map_some, blsPlantSlice, plantOracle,
        and_self] using (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
        (prob_blsLoop_zero_le_blindPop hg₁ hpair k sk a H0 h hB rem' (m :: msgLog)
          (some (st', h (.inl m))))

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
  classical
  rw [bfrom_saltedBLSPoP_split]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul Finset.univ _
      ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ)) fun sk _ => ?_)
      (by positivity)).trans_eq (by
    simp [mul_add, show (Fintype.card Fˣ : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero (α := Fˣ)])
  refine (bfrom_salted_goodSalt_le O _ (fun _ _ => 0) (err := 1 / (Fintype.card G₀ : ℝ))
    (fun _ _ => Probability.PMF.toReal_apply_le_one _ _) (by positivity) (fun _ _ => le_rfl)
    fun a H0 _ => ?_).trans_eq (by simp)
  let xStar : M ⊕ G₁ := Sum.inr ((sk : F) • g₁)
  simp only [add_zero, run_bind, run_query, pure_bind,
    show ∀ h, blsPlantSlice a H0 h (a, Sum.inr ((sk : F) • g₁)) = h xStar from fun _ => by
      simp [blsPlantSlice, plantOracle, xStar]]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : M ⊕ G₁ → G₀ => h xStar)
    (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  simp_rw [Finset.sum_filter]
  refine (Finset.sum_le_card_nsmul Finset.univ _
      (1 / (Fintype.card G₀ : ℝ) * (1 / (Fintype.card G₀ : ℝ))) fun hStar _ => ?_).trans_eq (by
    simp [show (Fintype.card G₀ : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero (α := G₀)])
  refine (Finset.sum_le_sum fun h _ => ?_).trans
    ((cylinderAcc_blindMacLoop_le (blindPopStep g₁ hg₁ k sk a H0 hStar B) q [xStar]
      none (fun _ => hStar)).trans_eq (by simp))
  by_cases hx : h xStar = hStar
  · simpa [hx, xStar] using mul_le_mul_of_nonneg_left
      (prob_blsLoop_zero_le_blindPop hg₁ hpair k sk a H0 h hB q [] none) ENNReal.toReal_nonneg
  · simp [hx]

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
