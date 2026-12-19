/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.Indifferentiability.SingleStage

import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMD
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Classical Indifferentiability Composition and Separations

This module re-exports the single-stage indifferentiability composition theorem and its concrete
prefix-free Merkle–Damgård and Sponge instantiations from
`CslibFrontier.Crypto.Models.Indifferentiability.SingleStage` (after
[MaurerRennerHolenstein2004], [CoronDodisMalinaudPuniya2005], and
[BertoniDaemenPeetersVanAssche2008]), and proves two complementary boundary separations:

1. **Plain Merkle–Damgård counterexample (secret-prefix MAC `H(k :: m)`):**
   `secretPrefixMacGame` is EUF-CMA secure in the ideal random-oracle world against every
   `qF`-RO-query adversary with forging probability at most `qF / |B| + 1 / |H|`
   (`succProbability_secretPrefixMacGame_ideal_le`, and exact probability `1 / |H|` for a
   1-MAC-query / 0-RO-query adversary in `pr_secretPrefixMacGame_ideal_singleQuery`), yet is
   broken with probability `1` by an explicit 2-query length-extension adversary when instantiated
   with unpadded plain Merkle–Damgård `mdIter` (`pr_secretPrefixMacGame_mdIter_eq_one`).
2. **Multi-stage separation (isolated two-stage prefix compression):**
   Even though prefix-free Merkle–Damgård (`stopBitEncode`) is provably indifferentiable from a
   random oracle with simulator `simPrefixFreeMD` (`QueryBounded 1`) and advantage at most
   `Q² / |H|`, an explicit `(L, 1)`-query isolated two-stage adversary wins
   `twoStageCompressionRealGame` with probability `1`
   (`pr_twoStageCompressionRealGame_prefixFreeMD_eq_one`), whereas every `(q₁, q₂)`-query
   isolated two-stage ideal adversary wins `twoStageCompressionIdealGame` with probability at most
   `q₁ / 2^n + |H| * q₂ / (2^n)^L + 1 / |H|` (`succProbability_twoStageCompressionIdealGame_le`,
   combined in `multiStage_composition_separation`). This shows mathematically why single-stage
   indifferentiability composition does not extend naively to multi-stage games whose stages
   cannot share simulator state.

## Scope

* **Information-theoretic / query-bounded model:** All cryptosystems, adversaries, and simulators
  are arbitrary probabilistic oracle programs (`ProbOracleComp`) constrained by query/cost budgets
  without computational runtime bounds.
* **Citation status (unregistered query-bounded steps, `#5293`):** `[MaurerRennerHolenstein2004]`,
  `[CoronDodisMalinaudPuniya2005]`, and `[BertoniDaemenPeetersVanAssche2008]` are cited as
  background from bibliographic metadata only; internal section, theorem, and page locators or
  `CslibFrontierResults/` entries are omitted (tracking issue `#5293`).

## Main definitions

* `Cslib.Crypto.SecretPrefixMacState`, `Cslib.Crypto.MacForgery`,
  `Cslib.Crypto.secretPrefixMacGame`, `Cslib.Crypto.secretPrefixMacLenExtAdversary`,
  `Cslib.Crypto.secretPrefixMacSingleQueryAdversary`: secret-prefix MAC game and adversaries.
* `Cslib.Crypto.TwoStageAdversary`, `Cslib.Crypto.TwoStageAdversary.QueryBounded`,
  `Cslib.Crypto.twoStageCompressionTarget`, `Cslib.Crypto.twoStageCompressionRealGame`,
  `Cslib.Crypto.twoStageCompressionIdealGame`, `Cslib.Crypto.twoStageCompressionMDAdversary`:
  isolated two-stage prefix-compression game and adversaries.

## Main results

* `Cslib.Crypto.secretPrefixMacGame_queryBounded`,
  `Cslib.Crypto.secretPrefixMacLenExtAdversary_queryBounded`,
  `Cslib.Crypto.secretPrefixMacGame_mdIter_eq_pure_true`,
  `Cslib.Crypto.pr_secretPrefixMacGame_mdIter_eq_one`: plain-MD length-extension break with
  probability `1`.
* `Cslib.Crypto.succProbability_secretPrefixMacGame_ideal_le`,
  `Cslib.Crypto.secretPrefixMacSingleQueryAdversary_queryBounded`,
  `Cslib.Crypto.pr_secretPrefixMacGame_ideal_singleQuery`: ideal-RO EUF-CMA security of the
  secret-prefix MAC.
* `Cslib.Crypto.roAnswer_cache_none_of_not_mem_transcript`: lazy random-oracle freshness invariant
  preserving `none` for any query absent from the transcript.
* `Cslib.Crypto.twoStageCompressionMDAdversary_queryBounded`,
  `Cslib.Crypto.twoStageCompressionRealGame_prefixFreeMD_eq_pure_true`,
  `Cslib.Crypto.pr_twoStageCompressionRealGame_prefixFreeMD_eq_one`,
  `Cslib.Crypto.succProbability_twoStageCompressionIdealGame_le`,
  `Cslib.Crypto.multiStage_composition_separation`: multi-stage separation against indifferentiable
  prefix-free Merkle–Damgård.

## References

* [U. Maurer, R. Renner, and C. Holenstein, *Indifferentiability, Impossibility Results on
  Reductions, and Applications to the Random Oracle
  Methodology*][MaurerRennerHolenstein2004].
* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgård Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.PRF
open scoped ENNReal

/-! ### Plain-MD Counterexample: Secret-Prefix MAC (`H(k :: m)`) -/

/-- Challenger state of the secret-prefix MAC EUF-CMA game: the uniformly sampled secret prefix
key block `key` and the list `queried` of messages authenticated so far. -/
structure SecretPrefixMacState (B : Type) where
  /-- Secret prefix key block. -/
  key : B
  /-- Messages submitted to the MAC oracle. -/
  queried : List (List B)

/-- Forgery output of a secret-prefix MAC adversary: a message block list `msg` and a candidate
authentication tag `tag`. -/
structure MacForgery (B H : Type) where
  /-- Forged message. -/
  msg : List B
  /-- Candidate authentication tag. -/
  tag : H

/-- Secret-prefix MAC EUF-CMA single-stage game (`mac(k, m) = H(k :: m)`): samples `k ← $ᵗ B`,
authenticates each queried message `m` as `H(k :: m)`, and accepts a forgery `⟨m*, t*⟩` iff
`m*` was never queried and `t* = H(k :: m*)`. -/
@[expose] noncomputable def secretPrefixMacGame {H B : Type}
    [Fintype B] [Nonempty B] [DecidableEq B] [DecidableEq H] :
    SingleStageGame (List B) H (List B) (fun _ => H) (MacForgery B H) where
  State := SecretPrefixMacState B
  init := do
    let k ← ProbOracleComp.sample ($ᵗ B)
    pure (SecretPrefixMacState.mk k [])
  answer m st := do
    let t ← ProbOracleComp.query (spec := fun _ : List B => H) (st.key :: m)
    pure (t, SecretPrefixMacState.mk st.key (m :: st.queried))
  finalize forgery st :=
    if forgery.msg ∈ st.queried then
      pure false
    else do
      let expected ← ProbOracleComp.query (spec := fun _ : List B => H) (st.key :: forgery.msg)
      pure (decide (forgery.tag = expected))

/-- `secretPrefixMacGame` makes `0` hash queries in `init`, `1` hash query per `answer` call,
and at most `1` hash query in `finalize`. -/
theorem secretPrefixMacGame_queryBounded {H B : Type}
    [Fintype B] [Nonempty B] [DecidableEq B] [DecidableEq H] :
    (secretPrefixMacGame (H := H) (B := B)).QueryBounded 0 1 1 where
  init_le := by
    exact (ProbOracleComp.isCostBounded_sample (fun _ => 1) ($ᵗ B)).bind
      fun k => .pure (SecretPrefixMacState.mk k []) 0
  answer_le m st := by
    exact ((ProbOracleComp.isCostBounded_query (fun _ => 1) (st.key :: m)).bind
      fun t => .pure (t, SecretPrefixMacState.mk st.key (m :: st.queried)) 0).mono (by simp)
  finalize_le forgery st := by
    dsimp only [secretPrefixMacGame]
    split_ifs
    · exact .pure false 1
    · exact ((ProbOracleComp.isCostBounded_query (spec := fun _ : List B => H)
          (fun _ => 1) (st.key :: forgery.msg)).bind
        fun expected => .pure (decide (forgery.tag = expected)) 0).mono (by simp)

/-- Explicit 2-query length-extension adversary breaking `secretPrefixMacGame` under plain
Merkle–Damgård (`mdIter`): queries the MAC oracle on `[m₁]` to obtain `t₁ = H([k, m₁])`, queries
the compression oracle `P` directly on `(t₁, m₂)` to obtain `t₂ = f(t₁, m₂) = H([k, m₁, m₂])`,
and outputs the fresh forgery `⟨[m₁, m₂], t₂⟩`. -/
@[expose] def secretPrefixMacLenExtAdversary {H B : Type} (m₁ m₂ : B) :
    SingleStageAdversary (fun _ : List B => H) (H × B) H (MacForgery B H) where
  run := do
    let t₁ ← singleStageQueryG (GSpec := fun _ : List B => H) (AuxQuery := H × B) (AuxResp := H)
      [m₁]
    let t₂ ← singleStageQueryAux (GSpec := fun _ : List B => H) (AuxQuery := H × B) (AuxResp := H)
      (t₁, m₂)
    pure (MacForgery.mk [m₁, m₂] t₂)

/-- `secretPrefixMacLenExtAdversary m₁ m₂` makes `1` MAC query and `1` compression query. -/
theorem secretPrefixMacLenExtAdversary_queryBounded {H B : Type} (m₁ m₂ : B) :
    (secretPrefixMacLenExtAdversary (H := H) m₁ m₂).QueryBounded 1 1 where
  game_le := by
    unfold secretPrefixMacLenExtAdversary singleStageQueryG singleStageQueryAux
    exact ((ProbOracleComp.isCostBounded_query singleStageCountG (.inl [m₁])).bind fun t₁ =>
      (ProbOracleComp.isCostBounded_query singleStageCountG (.inr (t₁, m₂))).bind fun t₂ =>
        .pure (MacForgery.mk [m₁, m₂] t₂) 0).mono (by simp)
  aux_le := by
    unfold secretPrefixMacLenExtAdversary singleStageQueryG singleStageQueryAux
    exact ((ProbOracleComp.isCostBounded_query singleStageCountAux (.inl [m₁])).bind fun t₁ =>
      (ProbOracleComp.isCostBounded_query singleStageCountAux (.inr (t₁, m₂))).bind fun t₂ =>
        .pure (MacForgery.mk [m₁, m₂] t₂) 0).mono (by simp)

/-- Under plain Merkle–Damgård (`mdIter iv`), `secretPrefixMacLenExtAdversary m₁ m₂` always forges
successfully (`PMF.pure true`). -/
theorem secretPrefixMacGame_mdIter_eq_pure_true {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [Nonempty B] [DecidableEq B]
    (iv : H) (m₁ m₂ : B) :
    singleStageRealGame secretPrefixMacGame (mdIter iv) (indiffEagerUniformFunc (H × B) H)
      (secretPrefixMacLenExtAdversary m₁ m₂) = PMF.pure true := by
  rw [indiffEagerUniformFunc, singleStageRealGame_eagerOracle]
  have hfixed (f : H × B → H) :
      ((OracleComp.interpret
          (sumHandler ProbComp.unifOracle
            (fun x => OracleComp.interpret (fun p => PMF.pure (f p)) (mdIter iv x)))
          secretPrefixMacGame.init).bind fun g₀ =>
        (ProbOracleComp.runWith
          (sumHandler (m := StateT (SecretPrefixMacState B) PMF)
            (fun gq gSt =>
              OracleComp.interpret
                (sumHandler ProbComp.unifOracle
                  (fun x => OracleComp.interpret (fun p => PMF.pure (f p)) (mdIter iv x)))
                ((secretPrefixMacGame.answer gq).run gSt))
            (fun pq gSt => PMF.pure (f pq, gSt)))
          (secretPrefixMacLenExtAdversary m₁ m₂).run g₀).bind fun (out, g₁) =>
            OracleComp.interpret
              (sumHandler ProbComp.unifOracle
                (fun x => OracleComp.interpret (fun p => PMF.pure (f p)) (mdIter iv x)))
              (secretPrefixMacGame.finalize out g₁)) = PMF.pure true := by
    unfold secretPrefixMacGame secretPrefixMacLenExtAdversary singleStageQueryG
      singleStageQueryAux
    simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, StateT.run_bind,
      StateT.run_pure]
    dsimp only [StateT.run]
    simp only [interp_norm, ProbComp.eval_uniform, interpret_mdIter_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, List.mem_singleton, List.cons.injEq,
      List.cons_ne_self, and_false, ↓reduceIte]
    have hall :
        (fun k : B => PMF.pure (decide (f (mdEval f iv [k, m₁], m₂) = mdEval f iv [k, m₁, m₂]))) =
        fun _ => PMF.pure true := by
      funext k
      simp [mdEval]
    rw [hall]
    exact PMF.bind_const _ _
  calc
    _ = (PMF.uniformOfFintype (H × B → H)).bind fun _ => PMF.pure true := by
          congr 1
          funext f
          exact hfixed f
    _ = PMF.pure true := PMF.bind_const _ _

/-- Under plain Merkle–Damgård (`mdIter iv`), the 2-query length-extension adversary breaks
`secretPrefixMacGame` with probability `1`. -/
theorem pr_secretPrefixMacGame_mdIter_eq_one {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [Nonempty B] [DecidableEq B]
    (iv : H) (m₁ m₂ : B) :
    Pr[singleStageRealGame secretPrefixMacGame (mdIter iv) (indiffEagerUniformFunc (H × B) H)
        (secretPrefixMacLenExtAdversary m₁ m₂)] = 1 := by
  rw [secretPrefixMacGame_mdIter_eq_pure_true]
  simp

section SecretPrefixMacIdeal

private structure MacIdealState (H B : Type) where
  macCache : RandomOracle.Cache (fun _ : List B => H)
  roCache : RandomOracle.Cache (fun _ : List B => H)
  queried : List (List B)
  hit : Bool

private def macCombineCache {H B : Type} [DecidableEq B] (k : B) (st : MacIdealState H B) :
    RandomOracle.Cache (fun _ : List B => H)
  | [] => st.roCache []
  | b :: rest => if b = k then st.macCache rest else st.roCache (b :: rest)

private noncomputable def macH1 {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B] (k : B) :
    (q : ℕ ⊕ (List B ⊕ List B)) →
      StateT (MacIdealState H B) PMF
        (probOracleSpec (SingleStageSpec (fun _ : List B => H) (List B) H) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr (.inl m) => fun st =>
      (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) m st.macCache).map
        fun (t, mc') => (t, ⟨mc', st.roCache, m :: st.queried, st.hit⟩)
  | .inr (.inr q) => fun st =>
      match q with
      | b :: rest =>
        if b = k then
          (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) rest st.macCache).map
            fun (t, mc') => (t, ⟨mc', st.roCache, st.queried, true⟩)
        else
          (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) (b :: rest) st.roCache).map
            fun (t, rc') => (t, ⟨st.macCache, rc', st.queried, st.hit⟩)
      | [] =>
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) [] st.roCache).map
          fun (t, rc') => (t, ⟨st.macCache, rc', st.queried, st.hit⟩)

private noncomputable def macH2 {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B] (k : B) :
    (q : ℕ ⊕ (List B ⊕ List B)) →
      StateT (MacIdealState H B) PMF
        (probOracleSpec (SingleStageSpec (fun _ : List B => H) (List B) H) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr (.inl m) => fun st =>
      (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) m st.macCache).map
        fun (t, mc') => (t, ⟨mc', st.roCache, m :: st.queried, st.hit⟩)
  | .inr (.inr q) => fun st =>
      (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) q st.roCache).map
        fun (t, rc') => (t, ⟨st.macCache, rc', st.queried, st.hit || decide (q.head? = some k)⟩)

private structure MacBaseState (H B : Type) where
  macCache : RandomOracle.Cache (fun _ : List B => H)
  roCache : RandomOracle.Cache (fun _ : List B => H)
  queried : List (List B)

private noncomputable def macBaseHandler {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B] :
    (q : ℕ ⊕ (List B ⊕ List B)) →
      StateT (MacBaseState H B) PMF
        (probOracleSpec (SingleStageSpec (fun _ : List B => H) (List B) H) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr (.inl m) => fun st =>
      (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) m st.macCache).map
        fun (t, mc') => (t, ⟨mc', st.roCache, m :: st.queried⟩)
  | .inr (.inr q) => fun st =>
      (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) q st.roCache).map
        fun (t, rc') => (t, ⟨st.macCache, rc', st.queried⟩)

private theorem macCombineCache_update_mac {H B : Type} [DecidableEq B] (k : B)
    (st : MacIdealState H B) (m : List B) (v : H) (qs : List (List B)) (h' : Bool) :
    macCombineCache k ⟨Function.update st.macCache m (some v), st.roCache, qs, h'⟩ =
      Function.update (macCombineCache k st) (k :: m) (some v) := by
  funext q
  cases q with
  | nil => simp [macCombineCache]
  | cons b rest =>
    by_cases hbk : b = k
    · subst hbk
      by_cases hm : rest = m
      · subst hm
        simp [macCombineCache]
      · have hne : b :: rest ≠ b :: m := fun h => hm (List.cons.inj h).2
        simp [macCombineCache, Function.update_of_ne hm, Function.update_of_ne hne]
    · simp [macCombineCache, hbk]

private theorem macCombineCache_update_ro {H B : Type} [DecidableEq B] (k : B)
    (st : MacIdealState H B) (q₀ : List B) (hq₀ : q₀.head? ≠ some k) (v : H) :
    macCombineCache k ⟨st.macCache, Function.update st.roCache q₀ (some v), st.queried, st.hit⟩ =
      Function.update (macCombineCache k st) q₀ (some v) := by
  funext q
  cases q with
  | nil =>
    by_cases h0 : ([] : List B) = q₀
    · subst h0
      simp [macCombineCache]
    · simp [macCombineCache, Function.update_of_ne h0]
  | cons b rest =>
    by_cases hbk : b = k
    · subst hbk
      have hne : b :: rest ≠ q₀ := by
        intro heq
        subst heq
        exact hq₀ rfl
      simp [macCombineCache, Function.update_of_ne hne]
    · by_cases heq : b :: rest = q₀
      · subst heq
        simp [macCombineCache, hbk]
      · simp [macCombineCache, hbk, Function.update_of_ne heq]

private theorem macCombineCache_congr_meta {H B : Type} [DecidableEq B] (k : B)
    (st : MacIdealState H B) (qs' : List (List B)) (hit' : Bool) :
    macCombineCache k ⟨st.macCache, st.roCache, qs', hit'⟩ = macCombineCache k st := by
  funext q'
  cases q' <;> simp [macCombineCache]

private theorem macH1_map_macCache {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B] (k : B) (st : MacIdealState H B) (m : List B)
    (qs' : List (List B)) (hit' : Bool) :
    (RandomOracle.answer (fun _ : List B => PMF.uniformOfFintype H) m st.macCache).map
        (β := H × ((secretPrefixMacGame (H := H) (B := B)).State ×
          RandomOracle.Cache (fun _ : List B => H)))
        (fun (t, mc') =>
          (t, (SecretPrefixMacState.mk k qs', macCombineCache k ⟨mc', st.roCache, qs', hit'⟩))) =
      (RandomOracle.answer (fun _ : List B => PMF.uniformOfFintype H) (k :: m)
        (macCombineCache k st)).map
        (β := H × ((secretPrefixMacGame (H := H) (B := B)).State ×
          RandomOracle.Cache (fun _ : List B => H)))
        (fun (t, f') => (t, (SecretPrefixMacState.mk k qs', f'))) := by
  cases hc : st.macCache m with
  | some v =>
    have hc' : macCombineCache k st (k :: m) = some v := by simp [macCombineCache, hc]
    rw [RandomOracle.answer_of_some _ _ _ _ hc, RandomOracle.answer_of_some _ _ _ _ hc',
      PMF.pure_map, PMF.pure_map]
    dsimp only
    rw [macCombineCache_congr_meta]
  | none =>
    have hc' : macCombineCache k st (k :: m) = none := by simp [macCombineCache, hc]
    rw [RandomOracle.answer_of_none _ _ _ hc, RandomOracle.answer_of_none _ _ _ hc',
      PMF.map_comp, PMF.map_comp]
    congr 1
    funext v
    dsimp only [Function.comp_def]
    rw [macCombineCache_update_mac]

private theorem macH1_map_roCache {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B] (k : B) (st : MacIdealState H B) (q : List B)
    (hq : q.head? ≠ some k) :
    (RandomOracle.answer (fun _ : List B => PMF.uniformOfFintype H) q st.roCache).map
        (β := H × ((secretPrefixMacGame (H := H) (B := B)).State ×
          RandomOracle.Cache (fun _ : List B => H)))
        (fun (t, rc') =>
          (t, (SecretPrefixMacState.mk k st.queried,
            macCombineCache k ⟨st.macCache, rc', st.queried, st.hit⟩))) =
      (RandomOracle.answer (fun _ : List B => PMF.uniformOfFintype H) q
        (macCombineCache k st)).map
        (β := H × ((secretPrefixMacGame (H := H) (B := B)).State ×
          RandomOracle.Cache (fun _ : List B => H)))
        (fun (t, f') => (t, (SecretPrefixMacState.mk k st.queried, f'))) := by
  have hcache : macCombineCache k st q = st.roCache q := by
    cases q with
    | nil => rfl
    | cons b rest =>
      have hne : b ≠ k := fun h => hq (by simp [h])
      simp [macCombineCache, hne]
  cases hc : st.roCache q with
  | some v =>
    have hc' : macCombineCache k st q = some v := hcache.trans hc
    rw [RandomOracle.answer_of_some _ _ _ _ hc, RandomOracle.answer_of_some _ _ _ _ hc',
      PMF.pure_map, PMF.pure_map]
  | none =>
    have hc' : macCombineCache k st q = none := hcache.trans hc
    rw [RandomOracle.answer_of_none _ _ _ hc, RandomOracle.answer_of_none _ _ _ hc',
      PMF.map_comp, PMF.map_comp]
    congr 1
    funext v
    dsimp only [Function.comp_def]
    rw [macCombineCache_update_ro k st q hq v]

private theorem macH1_step_map_state {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B] (k : B)
    (q : ℕ ⊕ (List B ⊕ List B)) (st : MacIdealState H B) :
    (macH1 (H := H) k q st).map
        (β := _ × ((secretPrefixMacGame (H := H) (B := B)).State ×
          RandomOracle.Cache (fun _ : List B => H)))
        (fun (a, st') => (a, (SecretPrefixMacState.mk k st'.queried, macCombineCache k st'))) =
      sumHandler
        (m := StateT ((secretPrefixMacGame (H := H) (B := B)).State ×
          RandomOracle.Cache (fun _ : List B => H)) PMF)
        (fun n => StateT.lift (ProbComp.unifOracle n))
        (sumHandler
          (fun gq (s : (secretPrefixMacGame (H := H) (B := B)).State ×
              RandomOracle.Cache (fun _ : List B => H)) =>
            (ProbOracleComp.runWith (RandomOracle.answer (fun _ => PMF.uniformOfFintype H))
              ((secretPrefixMacGame.answer gq).run s.1) s.2).map
              fun ((resp, g'), f') => (resp, (g', f')))
          (fun aq (s : (secretPrefixMacGame (H := H) (B := B)).State ×
              RandomOracle.Cache (fun _ : List B => H)) =>
            (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) aq s.2).map
              fun (resp, f') => (resp, (s.1, f'))))
        q (SecretPrefixMacState.mk k st.queried, macCombineCache k st) := by
  rcases q with n | (m | q)
  · simp [macH1, StateT.lift, PMF.map]
  · dsimp only [macH1, secretPrefixMacGame, StateT.run]
    simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, StateT.run_bind,
      StateT.run_pure, pmf_norm, Function.comp_def]
    dsimp only [StateT.run]
    simpa only [PMF.map, Function.comp_def, secretPrefixMacGame] using
      macH1_map_macCache (H := H) k st m (m :: st.queried) st.hit
  · simp only [macH1, OracleComp.sumHandler]
    cases q with
    | nil =>
      rw [PMF.map_comp]
      exact macH1_map_roCache (H := H) k st [] (by simp)
    | cons b rest =>
      by_cases hbk : b = k
      · subst hbk
        simp only [↓reduceIte, PMF.map_comp]
        exact macH1_map_macCache (H := H) b st rest st.queried true
      · simp only [hbk, ↓reduceIte, PMF.map_comp]
        exact macH1_map_roCache (H := H) k st (b :: rest) (by simp [hbk])

private theorem macH1_map_state {H B α : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B] (k : B)
    (prog : ProbOracleComp (SingleStageSpec (fun _ : List B => H) (List B) H) α) :
    ((OracleComp.interpret (macH1 k) prog).run ⟨fun _ => none, fun _ => none, [], false⟩).map
        (β := α × ((secretPrefixMacGame (H := H) (B := B)).State ×
          RandomOracle.Cache (fun _ : List B => H)))
        (fun (a, st) => (a, (SecretPrefixMacState.mk k st.queried, macCombineCache k st))) =
      ProbOracleComp.runWith
        (sumHandler
          (m := StateT ((secretPrefixMacGame (H := H) (B := B)).State ×
            RandomOracle.Cache (fun _ : List B => H)) PMF)
          (fun gq (s : (secretPrefixMacGame (H := H) (B := B)).State ×
              RandomOracle.Cache (fun _ : List B => H)) =>
            (ProbOracleComp.runWith (RandomOracle.answer (fun _ => PMF.uniformOfFintype H))
              ((secretPrefixMacGame.answer gq).run s.1) s.2).map
              fun ((resp, g'), f') => (resp, (g', f')))
          (fun aq (s : (secretPrefixMacGame (H := H) (B := B)).State ×
              RandomOracle.Cache (fun _ : List B => H)) =>
            (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) aq s.2).map
              fun (resp, f') => (resp, (s.1, f'))))
        prog (SecretPrefixMacState.mk k [], fun _ => none) := by
  let initSt : MacIdealState H B := ⟨fun _ => none, fun _ => none, [], false⟩
  have hinit : macCombineCache (H := H) k initSt = fun _ => none := by
    funext q
    cases q <;> simp [macCombineCache, initSt]
  let f : MacIdealState H B →
      (secretPrefixMacGame (H := H) (B := B)).State ×
        RandomOracle.Cache (fun _ : List B => H) :=
    fun st => (SecretPrefixMacState.mk k st.queried, macCombineCache k st)
  have hmap := OracleComp.run_interpret_map_state (macH1 k) _ f
    (macH1_step_map_state k) prog initSt
  simpa only [ProbOracleComp.runWith_eq_run_interpret, hinit, initSt, f] using hmap

private theorem mac_identicalUntilBad {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (k : B) :
    IdenticalUntilBad (macH1 (H := H) k) (macH2 (H := H) k) (fun st => st.hit = true) where
  agree := by
    rintro (n | (m | q)) ⟨mc, rc, qs, hit⟩ hhit a ⟨mc', rc', qs', hit'⟩ hhit'
    · rfl
    · rfl
    · obtain rfl : hit = false := Bool.eq_false_iff.mpr hhit
      obtain rfl : hit' = false := Bool.eq_false_iff.mpr hhit'
      cases q with
      | nil => simp [macH1, macH2]
      | cons b rest =>
        by_cases hbk : b = k
        · subst hbk
          simp [macH1, macH2, PMF.map_apply]
        · simp [macH1, macH2, hbk]
  absorb_first := by
    rintro (n | (m | q)) ⟨mc, rc, qs, _⟩ rfl x hp
    · supp_cases hp [macH1, StateT.lift] with ⟨_, -, rfl⟩
      rfl
    · supp_cases hp [macH1] with ⟨_, -, rfl⟩
      rfl
    · cases q with
      | nil =>
        supp_cases hp [macH1] with ⟨_, -, rfl⟩
        rfl
      | cons b rest =>
        by_cases hbk : b = k
        · supp_cases hp [macH1, hbk] with ⟨_, -, rfl⟩
          rfl
        · supp_cases hp [macH1, hbk] with ⟨_, -, rfl⟩
          rfl
  absorb_second := by
    rintro (n | (m | q)) ⟨mc, rc, qs, _⟩ rfl x hp
    · supp_cases hp [macH2, StateT.lift] with ⟨_, -, rfl⟩
      rfl
    · supp_cases hp [macH2] with ⟨_, -, rfl⟩
      rfl
    · supp_cases hp [macH2] with ⟨_, -, rfl⟩
      rfl

private theorem macH2_macCache_none_of_not_mem {H B α : Type} [Fintype H] [Nonempty H]
    [DecidableEq B] (k : B)
    (prog : ProbOracleComp (SingleStageSpec (fun _ : List B => H) (List B) H) α)
    {a : α} {st : MacIdealState H B}
    (hmem : (a, st) ∈
      ((OracleComp.interpret (macH2 k) prog).run ⟨fun _ => none, fun _ => none, [], false⟩).support)
    {m : List B} (hnm : m ∉ st.queried) :
    st.macCache m = none := by
  have hinv := OracleComp.run_interpret_invariant (macH2 k)
    (fun st => ∀ m, m ∉ st.queried → st.macCache m = none) ?_ prog
    ⟨fun _ => none, fun _ => none, [], false⟩ (fun _ _ => rfl) a st hmem
  · exact hinv m hnm
  · rintro (n | (m₀ | q)) st₀ h0 x st₁ hp m' hm'
    · supp_cases hp [macH2, StateT.lift] with ⟨_, -, rfl, rfl⟩
      exact h0 m' hm'
    · supp_cases hp [macH2] with ⟨⟨y, mc'⟩, hy, rfl, rfl⟩
      simp only [List.mem_cons, not_or] at hm'
      cases hc₀ : st₀.macCache m₀ with
      | some v =>
        rw [RandomOracle.answer_of_some _ _ _ _ hc₀] at hy
        supp_cases hy
        exact h0 m' hm'.2
      | none =>
        rw [RandomOracle.answer_of_none _ _ _ hc₀] at hy
        supp_cases hy with ⟨v, rfl⟩
        dsimp only
        rw [Function.update_of_ne hm'.1]
        exact h0 m' hm'.2
    · supp_cases hp [macH2] with ⟨⟨y, rc'⟩, -, rfl, rfl⟩
      exact h0 m' hm'

private def macTranscriptHit {H B : Type} [DecidableEq B] (k : B)
    (tr : Transcript (probOracleSpec (SingleStageSpec (fun _ : List B => H) (List B) H))) :
    Bool :=
  tr.any fun e => match e.1 with
    | .inr (.inr q) => decide (q.head? = some k)
    | _ => false

private theorem mac_withTranscript_eq_h2 {H B α : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (k : B) (prog : ProbOracleComp (SingleStageSpec (fun _ : List B => H) (List B) H) α) :
    ((OracleComp.interpret (withTranscript macBaseHandler) prog).run
        (⟨fun _ => none, fun _ => none, []⟩, [])).map
        (fun (a, (st, tr)) => (a, ⟨st.macCache, st.roCache, st.queried, macTranscriptHit k tr⟩)) =
      (OracleComp.interpret (macH2 k) prog).run ⟨fun _ => none, fun _ => none, [], false⟩ := by
  refine OracleComp.run_interpret_map_state (withTranscript macBaseHandler) (macH2 k)
    (fun (st, tr) => ⟨st.macCache, st.roCache, st.queried, macTranscriptHit k tr⟩)
    (fun q ⟨st, tr⟩ => ?_) prog _
  rcases q with n | (m | q)
  · simp [withTranscript, macBaseHandler, macH2, StateT.lift, macTranscriptHit, PMF.map]
  · simp only [withTranscript, macBaseHandler, macH2, PMF.map_comp, Function.comp_def]
    congr 1
  · simp only [withTranscript, macBaseHandler, macH2, PMF.map_comp, Function.comp_def]
    congr 1
    funext ⟨t, rc'⟩
    simp [macTranscriptHit, Bool.or_comm]

private theorem mac_hit_prob_le {H B : Type} [Fintype B] [Nonempty B] [DecidableEq B]
    (qF : ℕ)
    (tr : Transcript (probOracleSpec (SingleStageSpec (fun _ : List B => H) (List B) H)))
    (htr : (tr.map fun e => Sum.elim (fun _ => 0) singleStageCountAux e.1).sum ≤ qF) :
    (PMF.uniformOfFintype B).toOuterMeasure {k | macTranscriptHit k tr = true} ≤
      (qF : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  let extract :
      (q : ℕ ⊕ (List B ⊕ List B)) ×
        probOracleSpec (SingleStageSpec (fun _ : List B => H) (List B) H) q → Option B :=
    fun e => match e.1 with
      | .inr (.inr q) => q.head?
      | _ => none
  let targets : List B := tr.filterMap extract
  have hsub : {k : B | macTranscriptHit k tr = true} ⊆ {k : B | k ∈ targets} := by
    intro k hk
    simp only [Set.mem_ofPred_eq, macTranscriptHit, List.any_eq_true] at hk
    obtain ⟨e, he, hhit⟩ := hk
    refine List.mem_filterMap.mpr ⟨e, he, ?_⟩
    rcases e with ⟨n | (m | q), r⟩
    · simp at hhit
    · simp at hhit
    · simp only [decide_eq_true_eq] at hhit
      exact hhit
  have hlen : targets.length ≤
      (tr.map fun e => Sum.elim (fun _ => 0) singleStageCountAux e.1).sum := by
    clear htr hsub
    dsimp only [targets]
    induction tr with
    | nil => simp
    | cons e rest ih =>
      rcases e with ⟨n | (m | q), r⟩
      · simp [extract, ih]
      · simp [extract, ih]
      · simp only [List.filterMap_cons, List.map_cons, List.sum_cons, Sum.elim_inr,
          singleStageCountAux_inr]
        cases extract ⟨.inr (.inr q), r⟩ <;> simp <;> omega
  calc
    (PMF.uniformOfFintype B).toOuterMeasure {k | macTranscriptHit k tr = true}
        ≤ (PMF.uniformOfFintype B).toOuterMeasure {k | k ∈ targets} :=
          MeasureTheory.measure_mono hsub
    _ ≤ (targets.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card B) :=
          Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le targets
    _ ≤ (qF : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
          rw [one_div]
          gcongr
          exact_mod_cast hlen.trans htr

private structure MacBaseOutcome (H B α : Type) where
  out : α
  st : MacBaseState H B
  tr : Transcript (probOracleSpec (SingleStageSpec (fun _ : List B => H) (List B) H))

private def toMacBaseOutcome {H B α : Type}
    (x : α × (MacBaseState H B ×
      Transcript (probOracleSpec (SingleStageSpec (fun _ : List B => H) (List B) H)))) :
    MacBaseOutcome H B α :=
  let (a, stTr) := x
  let (st, tr) := stTr
  ⟨a, st, tr⟩

private theorem mac_avg_bad_le {H B α : Type} [Fintype H] [Nonempty H]
    [Fintype B] [Nonempty B] [DecidableEq B] (qF : ℕ)
    (prog : ProbOracleComp (SingleStageSpec (fun _ : List B => H) (List B) H) α)
    (hprog : IsCostBounded (Sum.elim (fun _ => 0) singleStageCountAux) prog qF) :
    ((PMF.uniformOfFintype B).bind fun k =>
      ((OracleComp.interpret (macH2 k) prog).run
        ⟨fun _ => none, fun _ => none, [], false⟩).map fun x => x.2.hit) true ≤
      (qF : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  let runT := ((OracleComp.interpret (withTranscript macBaseHandler) prog).run
    (⟨fun _ => none, fun _ => none, []⟩, [])).map toMacBaseOutcome
  let trLaw := runT.map MacBaseOutcome.tr
  have hmap (k : B) :
      ((OracleComp.interpret (macH2 k) prog).run
        ⟨fun _ => none, fun _ => none, [], false⟩).map (fun x => x.2.hit) =
        trLaw.map (macTranscriptHit k) := by
    rw [← mac_withTranscript_eq_h2 k prog, PMF.map_comp]
    simp only [trLaw, runT, PMF.map_comp, Function.comp_def, toMacBaseOutcome]
  simp_rw [hmap]
  rw [PMF.bind_apply]
  have hswap :
      (∑' k : B, PMF.uniformOfFintype B k * (trLaw.map (macTranscriptHit k)) true) =
        ∑' tr, trLaw tr *
          (PMF.uniformOfFintype B).toOuterMeasure {k | macTranscriptHit k tr = true} := by
    simp only [PMF.map_apply, PMF.toOuterMeasure_apply]
    conv_lhs =>
      arg 1
      ext k
      rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun tr => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    by_cases h : macTranscriptHit k tr = true <;> simp [h, mul_comm]
  rw [hswap]
  refine Probability.PMF.tsum_mul_le_of_support trLaw fun tr htr => ?_
  simp only [trLaw, runT, PMF.mem_support_map_iff] at htr
  obtain ⟨out, ⟨⟨res, st, tr'⟩, hmem, rfl⟩, rfl⟩ := htr
  exact mac_hit_prob_le qF tr' (hprog.transcript_cost_le macBaseHandler hmem)

private theorem secretPrefixMac_ideal_eq {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B]
    (A' : SingleStageAdversary (fun _ : List B => H) (List B) H (MacForgery B H)) :
    singleStageIdealGame secretPrefixMacGame (indiffLazyUniformRO (List B) H) A' =
      (PMF.uniformOfFintype B).bind fun k =>
        ((OracleComp.interpret (macH1 k) A'.run).run
          ⟨fun _ => none, fun _ => none, [], false⟩).bind fun (forgery, st) =>
            if forgery.msg ∈ st.queried then
              PMF.pure false
            else
              (RandomOracle.answer (fun _ => PMF.uniformOfFintype H)
                (k :: forgery.msg) (macCombineCache k st)).map
                fun (expected, _) => decide (forgery.tag = expected) := by
  rw [singleStageIdealGame_eq_runWith]
  dsimp only [indiffLazyUniformRO]
  rw [PMF.pure_bind]
  have hinit :
      ProbOracleComp.runWith (RandomOracle.answer (fun _ : List B => PMF.uniformOfFintype H))
        (secretPrefixMacGame (H := H) (B := B)).init
        (fun _ => none : RandomOracle.Cache (fun _ : List B => H)) =
      PMF.map
        (β := (secretPrefixMacGame (H := H) (B := B)).State ×
          RandomOracle.Cache (fun _ : List B => H))
        (fun k => (SecretPrefixMacState.mk k [], fun _ => none))
        (PMF.uniformOfFintype B) := by
    rw [ProbOracleComp.runWith_eq_run_interpret]
    dsimp only [secretPrefixMacGame]
    simp only [interp_norm, ProbComp.eval_uniform]
    change ((PMF.uniformOfFintype B).map fun a =>
        (a, (fun _ => none : RandomOracle.Cache (fun _ : List B => H)))).bind
      (fun p => PMF.pure (SecretPrefixMacState.mk p.1 [], p.2)) = _
    rw [PMF.bind_map]
    rfl
  rw [hinit, PMF.bind_map]
  congr 1
  funext k
  dsimp only [Function.comp_def]
  rw [← macH1_map_state k A'.run, PMF.bind_map]
  congr 1
  funext ⟨forgery, st⟩
  dsimp only [Function.comp_def, secretPrefixMacGame]
  split_ifs
  · rw [ProbOracleComp.runWith_eq_run_interpret]
    simp only [interp_norm, PMF.monad_pure_eq_pure, PMF.pure_map]
  · rw [ProbOracleComp.runWith_eq_run_interpret]
    simp only [interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
      PMF.pure_map]
    rfl

/-- **Ideal-RO EUF-CMA security of the secret-prefix MAC**: against a lazy random oracle, every
ideal adversary making at most `qF` direct `F`-queries (and arbitrarily many MAC queries) forges
`secretPrefixMacGame` with probability at most `qF / |B| + 1 / |H|`. In particular, a `0`-RO-query
adversary succeeds with probability at most `1 / |H|`. -/
theorem succProbability_secretPrefixMacGame_ideal_le {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [Nonempty B] [DecidableEq B]
    (A' : SingleStageAdversary (fun _ : List B => H) (List B) H (MacForgery B H))
    (qG qF : ℕ) (hA' : A'.QueryBounded qG qF) :
    Pr[singleStageIdealGame secretPrefixMacGame (indiffLazyUniformRO (List B) H) A'] ≤
      (qF : ℝ) / Fintype.card B + 1 / Fintype.card H := by
  have henn :
      singleStageIdealGame secretPrefixMacGame (indiffLazyUniformRO (List B) H) A' true ≤
        (qF : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ + (Fintype.card H : ℝ≥0∞)⁻¹ := by
    rw [secretPrefixMac_ideal_eq]
    refine le_trans
      (Probability.PMF.bind_apply_le_add_const_on_support _ true fun k _ => ?_)
      (add_le_add (mac_avg_bad_le qF A'.run hA'.aux_le) le_rfl)
    let r1 := (OracleComp.interpret (macH1 k) A'.run).run
      ⟨fun _ => none, fun _ => none, [], false⟩
    let r2 := (OracleComp.interpret (macH2 k) A'.run).run
      ⟨fun _ => none, fun _ => none, [], false⟩
    let next : MacForgery B H × MacIdealState H B → PMF Bool := fun (forgery, st) =>
      if forgery.msg ∈ st.queried then
        PMF.pure false
      else
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype H)
          (k :: forgery.msg) (macCombineCache k st)).map
          fun (expected, _) => decide (forgery.tag = expected)
    change (r1.bind next) true ≤
      (r2.map fun x => x.2.hit) true + (Fintype.card H : ℝ≥0∞)⁻¹
    have hiub := mac_identicalUntilBad (H := H) k
    rw [← PMF.toOuterMeasure_apply_singleton (r1.bind next) true]
    refine (Probability.PMF.toOuterMeasure_bind_le_add r1 next {x | x.2.hit = true} {true}
      (Fintype.card H : ℝ≥0∞)⁻¹ ?_).trans_eq ?_
    · rintro ⟨forgery, st⟩ hmem hnot
      have hmem2 : (forgery, st) ∈ r2.support := by
        rwa [PMF.mem_support_iff, ← hiub.run_apply A'.run _ forgery st hnot, ← PMF.mem_support_iff]
      dsimp only [next]
      split_ifs with hq
      · simp
      · have hnone : macCombineCache k st (k :: forgery.msg) = none := by
          simp only [macCombineCache, ↓reduceIte]
          exact macH2_macCache_none_of_not_mem k A'.run hmem2 hq
        rw [RandomOracle.answer_of_none _ _ _ hnone, PMF.map_comp, PMF.toOuterMeasure_map_apply]
        have hpre :
            ((fun y : H × RandomOracle.Cache (fun _ : List B => H) =>
                decide (forgery.tag = y.1)) ∘
              fun v : H =>
                (v, Function.update (macCombineCache k st) (k :: forgery.msg) (some v))) ⁻¹'
              ({true} : Set Bool) = {forgery.tag} := by
          ext v
          simp [eq_comm]
        rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    · rw [hiub.bad_eq, Probability.PMF.map_apply_eq_toOuterMeasure]
  have hB : (Fintype.card B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ennreal_to_real at henn
  rw [← div_eq_mul_inv, ← one_div] at henn
  exact henn

/-- Concrete 1-MAC-query / 0-RO-query ideal adversary: queries the MAC oracle on `[m₁]` and outputs
the fresh message `[m₁, m₂]` with fixed candidate tag `tag`. -/
@[expose] def secretPrefixMacSingleQueryAdversary {H B : Type} (m₁ m₂ : B) (tag : H) :
    SingleStageAdversary (fun _ : List B => H) (List B) H (MacForgery B H) where
  run := do
    let _ ← singleStageQueryG (GSpec := fun _ : List B => H) (AuxQuery := List B) (AuxResp := H)
      [m₁]
    pure (MacForgery.mk [m₁, m₂] tag)

/-- `secretPrefixMacSingleQueryAdversary m₁ m₂ tag` makes `1` MAC query and `0` direct
`F`-queries. -/
theorem secretPrefixMacSingleQueryAdversary_queryBounded {H B : Type} (m₁ m₂ : B) (tag : H) :
    (secretPrefixMacSingleQueryAdversary m₁ m₂ tag).QueryBounded 1 0 where
  game_le := by
    unfold secretPrefixMacSingleQueryAdversary singleStageQueryG
    exact ((ProbOracleComp.isCostBounded_query singleStageCountG (.inl [m₁])).bind
      fun _ => .pure (MacForgery.mk [m₁, m₂] tag) 0).mono (by simp)
  aux_le := by
    unfold secretPrefixMacSingleQueryAdversary singleStageQueryG
    exact ((ProbOracleComp.isCostBounded_query singleStageCountAux (.inl [m₁])).bind
      fun _ => .pure (MacForgery.mk [m₁, m₂] tag) 0).mono (by simp)

/-- In the ideal random-oracle world, `secretPrefixMacSingleQueryAdversary m₁ m₂ tag` succeeds
with exact probability `1 / |H|`. -/
theorem pr_secretPrefixMacGame_ideal_singleQuery {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [Nonempty B] [DecidableEq B]
    (m₁ m₂ : B) (tag : H) :
    Pr[singleStageIdealGame secretPrefixMacGame (indiffLazyUniformRO (List B) H)
        (secretPrefixMacSingleQueryAdversary m₁ m₂ tag)] =
      1 / Fintype.card H := by
  have heq :
      singleStageIdealGame secretPrefixMacGame (indiffLazyUniformRO (List B) H)
        (secretPrefixMacSingleQueryAdversary m₁ m₂ tag) true =
        (Fintype.card H : ℝ≥0∞)⁻¹ := by
    rw [secretPrefixMac_ideal_eq]
    refine Probability.PMF.bind_apply_of_forall _ fun k => ?_
    unfold secretPrefixMacSingleQueryAdversary singleStageQueryG ProbOracleComp.query
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    simp only [macH1, RandomOracle.answer_of_none (fun _ : List B => PMF.uniformOfFintype H)
      (fun _ => none) [m₁] rfl, OracleComp.run_interpret_pure, pmf_norm, Function.comp_def]
    refine Probability.PMF.bind_apply_of_forall _ fun v₁ => ?_
    simp only [List.mem_singleton, List.cons.injEq, List.cons_ne_self, and_false, ↓reduceIte]
    have hnone : macCombineCache k
        ⟨Function.update (fun _ => none) [m₁] (some v₁), fun _ => none, [[m₁]], false⟩
        [k, m₁, m₂] = none := by
      simp [macCombineCache, Function.update_of_ne]
    rw [RandomOracle.answer_of_none _ _ _ hnone, PMF.map_comp,
      Probability.PMF.map_apply_eq_toOuterMeasure]
    have hpre : {v : H | decide (tag = v) = true} = {tag} := by
      ext v
      simp [eq_comm]
    change (PMF.uniformOfFintype H).toOuterMeasure {v : H | decide (tag = v) = true} = _
    rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  change (singleStageIdealGame secretPrefixMacGame (indiffLazyUniformRO (List B) H)
    (secretPrefixMacSingleQueryAdversary m₁ m₂ tag) true).toReal = 1 / Fintype.card H
  rw [heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

end SecretPrefixMacIdeal

/-! ### Multi-Stage Separation: Isolated Two-Stage Prefix-Compression Game -/

/-- An isolated two-stage adversary interacting with an auxiliary oracle `AuxQuery → AuxResp`:
Stage 1 receives `In₁` and outputs a bounded state/advice `Advice`; Stage 2 receives
`(Advice, In₂)` without direct access to Stage 1's internal state or simulator state, and outputs
`Out`. Unlike the non-oracle computational `Cslib.Crypto.TwoStage` in
`CslibFrontier.Crypto.Computational.TwoStage`, both stages here are adaptive `ProbOracleComp`
programs querying a shared auxiliary oracle. -/
structure TwoStageAdversary (AuxQuery AuxResp In₁ Advice In₂ Out : Type) where
  /-- First-stage adaptive oracle program. -/
  stage1 : In₁ → ProbOracleComp (fun _ : AuxQuery => AuxResp) Advice
  /-- Second-stage adaptive oracle program isolated from Stage 1 except via `Advice`. -/
  stage2 : Advice → In₂ → ProbOracleComp (fun _ : AuxQuery => AuxResp) Out

/-- Query budget predicate for an isolated two-stage adversary: Stage 1 makes at most `q₁`
auxiliary oracle queries and Stage 2 makes at most `q₂` auxiliary oracle queries (ignoring private
coin draws). -/
structure TwoStageAdversary.QueryBounded {AuxQuery AuxResp In₁ Advice In₂ Out : Type}
    (A : TwoStageAdversary AuxQuery AuxResp In₁ Advice In₂ Out) (q₁ q₂ : ℕ) : Prop where
  /-- Query budget for Stage 1. -/
  stage1_le : ∀ x, ProbOracleComp.IsQueryBounded (A.stage1 x) q₁
  /-- Query budget for Stage 2. -/
  stage2_le : ∀ a y, ProbOracleComp.IsQueryBounded (A.stage2 a y) q₂

/-- Target nonempty payload message `List.ofFn xs ++ [z]` of length `L + 1`. -/
@[expose] def twoStageCompressionTarget {n L : ℕ} (xs : Fin L → BitString n) (z : BitString n) :
    {m : List (BitString n) // m ≠ []} :=
  ⟨List.ofFn xs ++ [z], by simp⟩

/-- Real-world execution of the two-stage prefix-compression game against `(C^P, P)`:
1. Sample a uniform `L`-block prefix `xs ← $ᵗ (Fin L → BitString n)`.
2. Stage 1 runs `A.stage1 xs` with oracle `P` and outputs a digest-sized advice `advice : H`.
3. Sample a fresh uniform final block `z ← $ᵗ (BitString n)`.
4. Stage 2 runs `A.stage2 advice z` with oracle `P` and outputs a candidate digest `d : H`.
5. Win iff `d = C^P(List.ofFn xs ++ [z])`. -/
noncomputable def twoStageCompressionRealGame {n : ℕ} {H PQuery PResp : Type}
    [DecidableEq H]
    (C : IndiffConstruction {m : List (BitString n) // m ≠ []} H PQuery PResp)
    (P : IndiffOracle PQuery PResp) (L : ℕ)
    (A : TwoStageAdversary PQuery PResp (Fin L → BitString n) H (BitString n) H) : Game :=
  P.init.bind fun p₀ =>
    (PMF.uniformOfFintype (Fin L → BitString n)).bind fun xs =>
      (ProbOracleComp.runWith P.answer (A.stage1 xs) p₀).bind fun (advice, p₁) =>
        (PMF.uniformOfFintype (BitString n)).bind fun z =>
          (ProbOracleComp.runWith P.answer (A.stage2 advice z) p₁).bind fun (d, p₂) =>
            ((OracleComp.interpret P.answer (C (twoStageCompressionTarget xs z))).run p₂).map
              fun (expected, _) => decide (d = expected)

/-- Ideal-world execution of the two-stage prefix-compression game against `F`:
Stage 1 and Stage 2 interact with the shared ideal oracle `F`, passing only `advice : H` across
the stage boundary. -/
noncomputable def twoStageCompressionIdealGame {n : ℕ} {H : Type}
    [DecidableEq H]
    (F : IndiffOracle {m : List (BitString n) // m ≠ []} H) (L : ℕ)
    (A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
      (Fin L → BitString n) H (BitString n) H) : Game :=
  F.init.bind fun f₀ =>
    (PMF.uniformOfFintype (Fin L → BitString n)).bind fun xs =>
      (ProbOracleComp.runWith F.answer (A'.stage1 xs) f₀).bind fun (advice, f₁) =>
        (PMF.uniformOfFintype (BitString n)).bind fun z =>
          (ProbOracleComp.runWith F.answer (A'.stage2 advice z) f₁).bind fun (d, f₂) =>
            (F.answer (twoStageCompressionTarget xs z) f₂).map
              fun (expected, _) => decide (d = expected)

private theorem mdIter_isQueryBounded {H B : Type} (iv : H) (bs : List B) :
    (mdIter iv bs).IsQueryBounded bs.length := by
  induction bs generalizing iv with
  | nil => exact .pure iv 0
  | cons b bs ih =>
    refine ((IsCostBounded.query (iv, b)).bind fun h => ih h).mono ?_
    simp [Nat.add_comm]

private theorem stopBitEncode_append_singleton {n : ℕ} (xs : List (BitString n))
    (z : BitString n) :
    stopBitEncode (xs ++ [z]) =
      xs.map (Fin.snoc (α := fun _ => Bool) · false) ++
        [Fin.snoc (α := fun _ => Bool) z true] := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [List.cons_append, stopBitEncode, List.map_cons]
      exact congrArg (Fin.snoc (α := fun _ => Bool) a false :: ·) ih

/-- Explicit isolated `(L, 1)`-query two-stage adversary breaking prefix-free Merkle–Damgård
(`stopBitEncode`) in the two-stage prefix-compression game: Stage 1 computes the intermediate
chaining value over the `L` non-final blocks `xs` and sends it as `advice : H`; Stage 2 applies
one final compression step with `Fin.snoc z true`. -/
@[expose] def twoStageCompressionMDAdversary {n : ℕ} {H : Type} (iv : H) (L : ℕ) :
    TwoStageAdversary (H × BitString (n + 1)) H
      (Fin L → BitString n) H (BitString n) H where
  stage1 xs :=
    OracleComp.interpret (fun p => ProbOracleComp.query p)
      (mdIter iv ((List.ofFn xs).map (Fin.snoc (α := fun _ => Bool) · false)))
  stage2 advice z :=
    ProbOracleComp.query (spec := fun _ : H × BitString (n + 1) => H)
      (advice, Fin.snoc (α := fun _ => Bool) z true)

/-- `twoStageCompressionMDAdversary iv L` makes `L` compression queries in Stage 1 and `1`
compression query in Stage 2. -/
theorem twoStageCompressionMDAdversary_queryBounded {n : ℕ} {H : Type} (iv : H) (L : ℕ) :
    (twoStageCompressionMDAdversary (n := n) iv L).QueryBounded L 1 where
  stage1_le xs := by
    have h := (mdIter_isQueryBounded iv
      ((List.ofFn xs).map (Fin.snoc (α := fun _ => Bool) · false))).probOracleComp
    simpa [twoStageCompressionMDAdversary] using h
  stage2_le advice z :=
    ProbOracleComp.IsQueryBounded.query (advice, Fin.snoc (α := fun _ => Bool) z true)

/-- Under prefix-free Merkle–Damgård (`stopBitEncode`), `twoStageCompressionMDAdversary iv L`
wins `twoStageCompressionRealGame` with certainty (`PMF.pure true`). -/
theorem twoStageCompressionRealGame_prefixFreeMD_eq_pure_true {n : ℕ} {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] (iv : H) (L : ℕ) :
    twoStageCompressionRealGame
      (prefixFreeMDConstruction iv
        (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
      (indiffEagerUniformFunc (H × BitString (n + 1)) H) L
      (twoStageCompressionMDAdversary iv L) = PMF.pure true := by
  unfold twoStageCompressionRealGame indiffEagerUniformFunc indiffEagerOracle
    prefixFreeMDConstruction twoStageCompressionMDAdversary twoStageCompressionTarget
  dsimp only
  have hreadOnly {α : Type} (f : H × BitString (n + 1) → H)
      (prog : ProbOracleComp (fun _ : H × BitString (n + 1) => H) α) :
      ProbOracleComp.runWith
        (fun p (impl : H × BitString (n + 1) → H) => PMF.pure (impl p, impl)) prog f =
        (OracleComp.interpret (sumHandler ProbComp.unifOracle (fun p => PMF.pure (f p))) prog).map
          (·, f) := by
    rw [ProbOracleComp.runWith_eq_run_interpret]
    simpa only [PMF.pure_map] using ProbOracleComp.run_interpret_readOnly
      (fun p (impl : H × BitString (n + 1) → H) => PMF.pure (impl p)) prog f
  have hreadOnlyC (f : H × BitString (n + 1) → H) (bs : List (BitString (n + 1))) :
      (OracleComp.interpret (m := StateT (H × BitString (n + 1) → H) PMF)
        (fun p (impl : H × BitString (n + 1) → H) => PMF.pure (impl p, impl))
        (mdIter iv bs)).run f =
        PMF.pure (mdEval f iv bs, f) := by
    have h := OracleComp.run_interpret_readOnly
      (fun p (impl : H × BitString (n + 1) → H) => PMF.pure (impl p)) (mdIter iv bs) f
    simpa only [PMF.monad_map_eq_map, PMF.pure_map, interpret_mdIter_pure] using h
  have hmdLift (f : H × BitString (n + 1) → H) (bs : List (BitString (n + 1))) :
      OracleComp.interpret (sumHandler ProbComp.unifOracle (fun p => PMF.pure (f p)))
        (OracleComp.interpret (fun p => ProbOracleComp.query p) (mdIter iv bs)) =
        PMF.pure (mdEval f iv bs) := by
    rw [OracleComp.interpret_interpret]
    have hq :
        (fun p => OracleComp.interpret
          (sumHandler ProbComp.unifOracle (fun p => PMF.pure (f p)))
          (ProbOracleComp.query p)) =
        (fun p => PMF.pure (f p)) := funext fun p => by simp [interp_norm]
    rw [hq, interpret_mdIter_pure]
  drop_uniform with f
  drop_uniform with xs
  rw [hreadOnly f, hmdLift f, PMF.pure_map, PMF.pure_bind]
  dsimp only
  drop_uniform with z
  rw [hreadOnly f]
  simp only [interp_norm, PMF.pure_map, PMF.pure_bind, hreadOnlyC,
    stopBitEncode_append_singleton, mdEval_concat, decide_true]

/-- Under prefix-free Merkle–Damgård (`stopBitEncode`), `twoStageCompressionMDAdversary iv L`
wins `twoStageCompressionRealGame` with probability `1`. -/
theorem pr_twoStageCompressionRealGame_prefixFreeMD_eq_one {n : ℕ} {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] (iv : H) (L : ℕ) :
    Pr[twoStageCompressionRealGame
        (prefixFreeMDConstruction iv
          (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
        (indiffEagerUniformFunc (H × BitString (n + 1)) H) L
        (twoStageCompressionMDAdversary iv L)] = 1 := by
  rw [twoStageCompressionRealGame_prefixFreeMD_eq_pure_true]
  simp

section TwoStageIdealBound

private structure StageOutcome (Q R α : Type) where
  out : α
  cache : RandomOracle.Cache (fun _ : Q => R)
  tr : Transcript (fun _ : Q => R)

private def toStageOutcome {Q R α : Type}
    (x : α × (RandomOracle.Cache (fun _ : Q => R) × Transcript (fun _ : Q => R))) :
    StageOutcome Q R α :=
  let (a, st) := x
  let (c, tr) := st
  ⟨a, c, tr⟩

private theorem roAnswer_comm_snd {Q R : Type} [DecidableEq Q]
    (dist : Q → PMF R) (q q' : Q) (c : RandomOracle.Cache (fun _ : Q => R)) :
    ((RandomOracle.answer dist q c).bind fun (_, c₁) => RandomOracle.answer dist q' c₁) =
      (RandomOracle.answer dist q' c).bind fun (v', c₁') =>
        (RandomOracle.answer dist q c₁').map fun (_, c₂) => (v', c₂) := by
  have h := congrArg (PMF.map fun ((_, v'), c₂) => (v', c₂))
    (RandomOracle.answer_comm dist q q' c)
  simp only [pmf_norm, Function.comp_def] at h
  simpa only [show (fun x : R × RandomOracle.Cache (fun _ : Q => R) => (x.1, x.2)) = id from rfl,
    PMF.map_id] using h

private theorem runWith_roAnswer_comm_query {Q R β : Type} [DecidableEq Q]
    (dist : Q → PMF R) (q : Q) (P₂ : ProbOracleComp (fun _ : Q => R) β)
    (c : RandomOracle.Cache (fun _ : Q => R)) (tr₀ : Transcript (fun _ : Q => R)) :
    ((RandomOracle.answer dist q c).bind fun (_, c₁) =>
      ProbOracleComp.runWith (withTranscript (RandomOracle.answer dist)) P₂ (c₁, tr₀)) =
    (ProbOracleComp.runWith (withTranscript (RandomOracle.answer dist)) P₂ (c, tr₀)).bind
      fun (b, (c₁, tr)) =>
        (RandomOracle.answer dist q c₁).map fun (_, c₂) => (b, (c₂, tr)) := by
  induction P₂ using OracleComp.induction generalizing c tr₀ with
  | pure b =>
    simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm,
      PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.map, Function.comp_def]
  | query_bind req cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret, interp_norm,
      PMF.monad_bind_eq_bind]
    rcases req with k | q'
    · simp only [StateT.run_lift, pmf_norm]
      pmf_swap with a
      simpa only [ProbOracleComp.runWith_eq_run_interpret, PMF.bind_bind] using ih a c tr₀
    · simp only [withTranscript, StateT.run, pmf_norm, Function.comp_def]
      calc
        (RandomOracle.answer dist q c).bind (fun (_, c₁) =>
          (RandomOracle.answer dist q' c₁).bind fun (v', c₂) =>
            (OracleComp.interpret
              (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                (withTranscript (RandomOracle.answer dist))) (cont v')).run
              (c₂, ⟨q', v'⟩ :: tr₀))
            = ((RandomOracle.answer dist q c).bind fun (_, c₁) =>
                RandomOracle.answer dist q' c₁).bind fun (v', c₂) =>
                (OracleComp.interpret
                  (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                    (withTranscript (RandomOracle.answer dist))) (cont v')).run
                  (c₂, ⟨q', v'⟩ :: tr₀) := by
              rw [PMF.bind_bind]
        _ = ((RandomOracle.answer dist q' c).bind fun (v', c₁') =>
              (RandomOracle.answer dist q c₁').map fun (_, c₂) => (v', c₂)).bind fun (v', c₂) =>
                (OracleComp.interpret
                  (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                    (withTranscript (RandomOracle.answer dist))) (cont v')).run
                  (c₂, ⟨q', v'⟩ :: tr₀) := by
              rw [roAnswer_comm_snd]
        _ = (RandomOracle.answer dist q' c).bind fun (v', c₁') =>
              (RandomOracle.answer dist q c₁').bind fun (_, c₂) =>
                (OracleComp.interpret
                  (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                    (withTranscript (RandomOracle.answer dist))) (cont v')).run
                  (c₂, ⟨q', v'⟩ :: tr₀) := by
              simp only [pmf_norm, Function.comp_def]
        _ = _ := by
              congr 1
              funext ⟨v', c₁'⟩
              simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
                ih v' c₁' (⟨q', v'⟩ :: tr₀)

private theorem runWith_roAnswer_marginal_second {Q R α β : Type} [DecidableEq Q]
    (dist : Q → PMF R) (P₁ : ProbOracleComp (fun _ : Q => R) α)
    (P₂ : ProbOracleComp (fun _ : Q => R) β)
    (c : RandomOracle.Cache (fun _ : Q => R)) (tr₀ : Transcript (fun _ : Q => R)) :
    ((ProbOracleComp.runWith (RandomOracle.answer dist) P₁ c).bind fun (_, c₁) =>
      ((ProbOracleComp.runWith (withTranscript (RandomOracle.answer dist)) P₂ (c₁, tr₀)).map
        toStageOutcome).map fun r => (r.out, r.tr)) =
    ((ProbOracleComp.runWith (withTranscript (RandomOracle.answer dist)) P₂ (c, tr₀)).map
      toStageOutcome).map fun r => (r.out, r.tr) := by
  induction P₁ using OracleComp.induction generalizing c with
  | pure a =>
    simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, PMF.monad_pure_eq_pure,
      PMF.pure_bind]
  | query_bind req cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_eq_run_interpret, interp_norm,
      PMF.monad_bind_eq_bind]
    rcases req with k | q
    · simp only [StateT.run_lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind]
      have hconst :
          (fun a => ((OracleComp.interpret
            (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
              (RandomOracle.answer dist)) (cont a)).run c).bind fun (_, c₁) =>
            (((OracleComp.interpret
              (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                (withTranscript (RandomOracle.answer dist))) P₂).run (c₁, tr₀)).map
              toStageOutcome).map fun r => (r.out, r.tr)) =
          fun _ => (((OracleComp.interpret
            (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
              (withTranscript (RandomOracle.answer dist))) P₂).run (c, tr₀)).map
            toStageOutcome).map fun r => (r.out, r.tr) := by
        funext a
        simpa only [ProbOracleComp.runWith_eq_run_interpret] using ih a c
      rw [hconst]
      exact PMF.bind_const _ _
    · rw [PMF.bind_bind]
      have hih :
          (fun (v, c₁) => ((OracleComp.interpret
            (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
              (RandomOracle.answer dist)) (cont v)).run c₁).bind fun (_, c₂) =>
            (((OracleComp.interpret
              (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                (withTranscript (RandomOracle.answer dist))) P₂).run (c₂, tr₀)).map
              toStageOutcome).map fun (r : StageOutcome Q R β) => (r.out, r.tr)) =
          fun (_, c₁) => (((OracleComp.interpret
            (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
              (withTranscript (RandomOracle.answer dist))) P₂).run (c₁, tr₀)).map
            toStageOutcome).map fun (r : StageOutcome Q R β) => (r.out, r.tr) := by
        funext ⟨v, c₁⟩
        simpa only [ProbOracleComp.runWith_eq_run_interpret] using ih v c₁
      rw [hih]
      have hcomm := congrArg
        (fun μ : PMF (β × (RandomOracle.Cache (fun _ : Q => R) × Transcript (fun _ : Q => R))) =>
          (μ.map toStageOutcome).map fun (r : StageOutcome Q R β) => (r.out, r.tr))
        (runWith_roAnswer_comm_query dist q P₂ c tr₀)
      simp only [ProbOracleComp.runWith_eq_run_interpret, PMF.map_bind] at hcomm
      change ((RandomOracle.answer dist q c).bind fun a =>
        (((OracleComp.interpret
          (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
            (withTranscript (RandomOracle.answer dist))) P₂).run (a.2, tr₀)).map
          toStageOutcome).map fun (r : StageOutcome Q R β) => (r.out, r.tr)) = _
      rw [hcomm]
      calc
        ((OracleComp.interpret
          (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
            (withTranscript (RandomOracle.answer dist))) P₂).run (c, tr₀)).bind
          (fun (b, (c₁, tr)) =>
            (((RandomOracle.answer dist q c₁).map fun (_, c₂) => (b, (c₂, tr))).map
              toStageOutcome).map fun (r : StageOutcome Q R β) => (r.out, r.tr))
            = ((OracleComp.interpret
                (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                  (withTranscript (RandomOracle.answer dist))) P₂).run (c, tr₀)).bind
                fun (b, (_, tr)) => PMF.pure (b, tr) := by
              congr 1
              funext ⟨b, c₁, tr⟩
              simp only [PMF.map_comp, Function.comp_def, toStageOutcome]
              exact PMF.map_const _ _
        _ = (((OracleComp.interpret
              (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                (withTranscript (RandomOracle.answer dist))) P₂).run (c, tr₀)).map
              toStageOutcome).map fun (r : StageOutcome Q R β) => (r.out, r.tr) := by
              simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, toStageOutcome]

/-- Lazy random-oracle freshness invariant: if query `q` is uncached before running `prog` under
`withTranscript (RandomOracle.answer dist)` and never appears in the recorded transcript `tr`,
then `q` remains uncached (`c' q = none`) in the resulting cache `c'`. -/
theorem roAnswer_cache_none_of_not_mem_transcript {Q R α : Type} [DecidableEq Q]
    (dist : Q → PMF R) (prog : ProbOracleComp (fun _ : Q => R) α)
    (c c' : RandomOracle.Cache (fun _ : Q => R)) (res : α) (tr : Transcript (fun _ : Q => R))
    (hmem : (res, (c', tr)) ∈
      (ProbOracleComp.runWith (withTranscript (RandomOracle.answer dist)) prog (c, [])).support)
    (q : Q) (hc : c q = none) (hnot : ∀ e ∈ tr, e.1 ≠ q) :
    c' q = none := by
  have hinv := ProbOracleComp.runWith_invariant (withTranscript (RandomOracle.answer dist))
    (fun (cur, seen) => (∀ e ∈ seen, e.1 ≠ q) → cur q = none) ?_ prog (c, [])
    (fun _ => hc) res (c', tr) hmem
  · exact hinv hnot
  · intro q' ⟨cur, seen⟩ h0 ans ⟨cur', seen'⟩ hp hnot'
    supp_cases hp [withTranscript] with ⟨⟨v, cur₁⟩, hv, rfl, hst⟩
    dsimp only at hst
    rcases hst with ⟨rfl, rfl⟩
    have hne : q' ≠ q := hnot' ⟨q', v⟩ (by simp)
    have hseen : ∀ e ∈ seen, e.1 ≠ q := fun e he => hnot' e (by simp [he])
    cases hcur : cur q' with
    | some v₀ =>
      rw [RandomOracle.answer_of_some _ _ _ _ hcur] at hv
      supp_cases hv
      exact h0 hseen
    | none =>
      rw [RandomOracle.answer_of_none _ _ _ hcur] at hv
      supp_cases hv with ⟨w, _, rfl, rfl⟩
      rw [Function.update_of_ne (Ne.symm hne)]
      exact h0 hseen

private theorem twoStage_hit_z_le {n L : ℕ} {H : Type}
    (xs : Fin L → BitString n) (q₁ : ℕ)
    (tr₁ : Transcript (fun _ : {m : List (BitString n) // m ≠ []} => H))
    (hlen : tr₁.length ≤ q₁) :
    (PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {z | ∃ e ∈ tr₁, e.1 = twoStageCompressionTarget xs z} ≤
      (q₁ : ℝ≥0∞) * (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ := by
  let targets : List (BitString n) := tr₁.map fun e => e.1.val.getLast e.1.property
  have hsub :
      {z : BitString n | ∃ e ∈ tr₁, e.1 = twoStageCompressionTarget xs z} ⊆
        {z : BitString n | z ∈ targets} := by
    intro z ⟨e, he, hEq⟩
    refine List.mem_map.mpr ⟨e, he, ?_⟩
    have hval : e.1.val = List.ofFn xs ++ [z] := congrArg Subtype.val hEq
    simp only [hval, List.getLast_append_singleton]
  calc
    (PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {z | ∃ e ∈ tr₁, e.1 = twoStageCompressionTarget xs z}
        ≤ (PMF.uniformOfFintype (BitString n)).toOuterMeasure {z | z ∈ targets} :=
          MeasureTheory.measure_mono hsub
    _ ≤ (targets.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card (BitString n)) :=
          Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le targets
    _ ≤ (q₁ : ℝ≥0∞) * (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ := by
          rw [one_div]
          gcongr
          simpa only [targets, List.length_map, Nat.cast_le] using hlen

private theorem twoStage_hit_xs_le {n L : ℕ} {H : Type}
    (z : BitString n) (q₂ : ℕ)
    (tr₂ : Transcript (fun _ : {m : List (BitString n) // m ≠ []} => H))
    (hlen : tr₂.length ≤ q₂) :
    (PMF.uniformOfFintype (Fin L → BitString n)).toOuterMeasure
        {xs | ∃ e ∈ tr₂, e.1 = twoStageCompressionTarget xs z} ≤
      (q₂ : ℝ≥0∞) * (Fintype.card (Fin L → BitString n) : ℝ≥0∞)⁻¹ := by
  let extract :
      (q : {m : List (BitString n) // m ≠ []}) × H → Option (Fin L → BitString n) :=
    fun e =>
      let pref := e.1.val.dropLast
      if h : pref.length = L then
        some (fun i => pref[i.val]'(by omega))
      else none
  let targets : List (Fin L → BitString n) := tr₂.filterMap extract
  have hsub :
      {xs : Fin L → BitString n | ∃ e ∈ tr₂, e.1 = twoStageCompressionTarget xs z} ⊆
        {xs : Fin L → BitString n | xs ∈ targets} := by
    intro xs ⟨e, he, hEq⟩
    refine List.mem_filterMap.mpr ⟨e, he, ?_⟩
    have hpref : e.1.val.dropLast = List.ofFn xs := by
      have hval : e.1.val = List.ofFn xs ++ [z] := congrArg Subtype.val hEq
      rw [hval, List.dropLast_concat]
    dsimp only [extract]
    have hlen_p : e.1.val.dropLast.length = L := by rw [hpref, List.length_ofFn]
    rw [dite_eq_left hlen_p]
    congr 1
    funext i
    simp [hpref]
  have hlen_t : targets.length ≤ q₂ := (List.length_filterMap_le extract tr₂).trans hlen
  calc
    (PMF.uniformOfFintype (Fin L → BitString n)).toOuterMeasure
        {xs | ∃ e ∈ tr₂, e.1 = twoStageCompressionTarget xs z}
        ≤ (PMF.uniformOfFintype (Fin L → BitString n)).toOuterMeasure {xs | xs ∈ targets} :=
          MeasureTheory.measure_mono hsub
    _ ≤ (targets.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card (Fin L → BitString n)) :=
          Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le targets
    _ ≤ (q₂ : ℝ≥0∞) * (Fintype.card (Fin L → BitString n) : ℝ≥0∞)⁻¹ := by
          rw [one_div]
          gcongr

private noncomputable def twoStageHitInd {n L : ℕ} {H : Type}
    (xs : Fin L → BitString n) (z : BitString n)
    (tr : Transcript (fun _ : {m : List (BitString n) // m ≠ []} => H)) : ℝ≥0∞ :=
  open Classical in
  if ∃ e ∈ tr, e.1 = twoStageCompressionTarget xs z then 1 else 0

private theorem runWith_roAnswer_eq_map_stageOutcome {Q R α : Type} [DecidableEq Q]
    (dist : Q → PMF R) (prog : ProbOracleComp (fun _ : Q => R) α)
    (c : RandomOracle.Cache (fun _ : Q => R)) :
    ProbOracleComp.runWith (RandomOracle.answer dist) prog c =
      ((ProbOracleComp.runWith (withTranscript (RandomOracle.answer dist)) prog (c, [])).map
        toStageOutcome).map fun r => (r.out, r.cache) := by
  rw [PMF.map_comp]
  exact (ProbOracleComp.run_interpret_withTranscript (RandomOracle.answer dist) prog c []).symm

private theorem twoStage_game_eq_outcomes {n L : ℕ} {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
      (Fin L → BitString n) H (BitString n) H) :
    let ans := RandomOracle.answer (fun (_ : {m : List (BitString n) // m ≠ []}) =>
      PMF.uniformOfFintype H)
    twoStageCompressionIdealGame
        (indiffLazyUniformRO {m : List (BitString n) // m ≠ []} H) L A' =
      (PMF.uniformOfFintype (Fin L → BitString n)).bind fun xs =>
        ((ProbOracleComp.runWith (withTranscript ans) (A'.stage1 xs) (fun _ => none, [])).map
          toStageOutcome).bind fun r₁ =>
          (PMF.uniformOfFintype (BitString n)).bind fun z =>
            ((ProbOracleComp.runWith (withTranscript ans) (A'.stage2 r₁.out z)
              (r₁.cache, [])).map toStageOutcome).bind fun r₂ =>
              (ans (twoStageCompressionTarget xs z) r₂.cache).map
                fun (expected, _) => decide (r₂.out = expected) := by
  intro ans
  unfold twoStageCompressionIdealGame indiffLazyUniformRO
  dsimp only
  rw [PMF.pure_bind]
  congr 1
  funext xs
  rw [runWith_roAnswer_eq_map_stageOutcome, PMF.bind_map]
  congr 1
  funext r₁
  dsimp only [Function.comp_def]
  congr 1
  funext z
  rw [runWith_roAnswer_eq_map_stageOutcome, PMF.bind_map]
  rfl

private theorem twoStage_pointwise_le {n L : ℕ} {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
      (Fin L → BitString n) H (BitString n) H)
    (xs : Fin L → BitString n) (z : BitString n)
    (r₁ r₂ : StageOutcome {m : List (BitString n) // m ≠ []} H H)
    (h1 : r₁ ∈ ((ProbOracleComp.runWith (withTranscript (RandomOracle.answer
      (fun _ => PMF.uniformOfFintype H))) (A'.stage1 xs) (fun _ => none, [])).map
      toStageOutcome).support)
    (h2 : r₂ ∈ ((ProbOracleComp.runWith (withTranscript (RandomOracle.answer
      (fun _ => PMF.uniformOfFintype H))) (A'.stage2 r₁.out z) (r₁.cache, [])).map
      toStageOutcome).support) :
    ((RandomOracle.answer (fun _ => PMF.uniformOfFintype H)
        (twoStageCompressionTarget xs z) r₂.cache).map
        fun (expected, _) => decide (r₂.out = expected)) true ≤
      twoStageHitInd xs z r₁.tr + twoStageHitInd xs z r₂.tr + (Fintype.card H : ℝ≥0∞)⁻¹ := by
  classical
  by_cases he1 : ∃ e ∈ r₁.tr, e.1 = twoStageCompressionTarget xs z
  · have h1eq : twoStageHitInd xs z r₁.tr = 1 := by simp [twoStageHitInd, he1]
    exact (PMF.coe_le_one _ _).trans (h1eq ▸ le_self_add.trans le_self_add)
  · by_cases he2 : ∃ e ∈ r₂.tr, e.1 = twoStageCompressionTarget xs z
    · have h2eq : twoStageHitInd xs z r₂.tr = 1 := by simp [twoStageHitInd, he2]
      exact (PMF.coe_le_one _ _).trans (h2eq ▸ le_add_self.trans le_self_add)
    · push Not at he1 he2
      simp only [PMF.mem_support_map_iff] at h1 h2
      obtain ⟨⟨a₁, c₁, tr₁⟩, hm1, hEq1⟩ := h1
      obtain ⟨⟨a₂, c₂, tr₂⟩, hm2, hEq2⟩ := h2
      cases hEq1
      cases hEq2
      dsimp only [toStageOutcome] at hm2 he1 he2 ⊢
      have hc1 : c₁ (twoStageCompressionTarget xs z) = none :=
        roAnswer_cache_none_of_not_mem_transcript _ (A'.stage1 xs) (fun _ => none) c₁ a₁ tr₁
          hm1 (twoStageCompressionTarget xs z) rfl he1
      have hc2 : c₂ (twoStageCompressionTarget xs z) = none :=
        roAnswer_cache_none_of_not_mem_transcript _ (A'.stage2 a₁ z) c₁ c₂ a₂ tr₂
          hm2 (twoStageCompressionTarget xs z) hc1 he2
      rw [RandomOracle.answer_of_none _ _ _ hc2, PMF.map_comp,
        Probability.PMF.map_apply_eq_toOuterMeasure]
      have hpre : {v : H | decide (a₂ = v) = true} = {a₂} := by
        ext v
        simp [eq_comm]
      change (PMF.uniformOfFintype H).toOuterMeasure {v : H | decide (a₂ = v) = true} ≤ _
      rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
      exact le_add_self

private theorem twoStage_term1_le {n L q₁ q₂ : ℕ} {H : Type}
    [Fintype H] [Nonempty H]
    (A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
      (Fin L → BitString n) H (BitString n) H)
    (hA' : A'.QueryBounded q₁ q₂) :
    let ans := RandomOracle.answer (fun (_ : {m : List (BitString n) // m ≠ []}) =>
      PMF.uniformOfFintype H)
    (∑' xs : Fin L → BitString n, PMF.uniformOfFintype (Fin L → BitString n) xs *
      ∑' r₁, ((ProbOracleComp.runWith (withTranscript ans) (A'.stage1 xs) (fun _ => none, [])).map
        toStageOutcome) r₁ *
        ∑' z : BitString n, PMF.uniformOfFintype (BitString n) z * twoStageHitInd xs z r₁.tr) ≤
      (q₁ : ℝ≥0∞) * (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ := by
  classical
  intro ans
  refine Probability.PMF.tsum_mul_le_of_support _ fun xs _ =>
    Probability.PMF.tsum_mul_le_of_support _ fun r₁ hr₁ => ?_
  simp only [PMF.mem_support_map_iff] at hr₁
  obtain ⟨⟨a₁, c₁, tr₁⟩, hmem, rfl⟩ := hr₁
  have hlen : tr₁.length ≤ q₁ := (hA'.stage1_le xs).length_transcript_le ans hmem
  have hev :
      (∑' z : BitString n, PMF.uniformOfFintype (BitString n) z * twoStageHitInd xs z tr₁) =
        (PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {z | ∃ e ∈ tr₁, e.1 = twoStageCompressionTarget xs z} := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun z => ?_
    simp only [twoStageHitInd, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp
  dsimp only [toStageOutcome]
  rw [hev]
  exact twoStage_hit_z_le xs q₁ tr₁ hlen

private theorem twoStage_fixed_advice_eq {n L : ℕ} {H : Type}
    [Fintype H] [Nonempty H]
    (A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
      (Fin L → BitString n) H (BitString n) H)
    (a : H) (xs : Fin L → BitString n) (z : BitString n) :
    let ans := RandomOracle.answer (fun (_ : {m : List (BitString n) // m ≠ []}) =>
      PMF.uniformOfFintype H)
    (∑' r₁, ((ProbOracleComp.runWith (withTranscript ans) (A'.stage1 xs) (fun _ => none, [])).map
        toStageOutcome) r₁ *
      ∑' r₂, ((ProbOracleComp.runWith (withTranscript ans) (A'.stage2 a z) (r₁.cache, [])).map
        toStageOutcome) r₂ * twoStageHitInd xs z r₂.tr) =
    ∑' r₂, ((ProbOracleComp.runWith (withTranscript ans) (A'.stage2 a z) (fun _ => none, [])).map
      toStageOutcome) r₂ * twoStageHitInd xs z r₂.tr := by
  classical
  intro ans
  have hmarg := congrArg (fun μ => (μ.map fun (_, tr) =>
      decide (∃ e ∈ tr, e.1 = twoStageCompressionTarget xs z)) true)
    (runWith_roAnswer_marginal_second
      (fun (_ : {m : List (BitString n) // m ≠ []}) => PMF.uniformOfFintype H)
      (A'.stage1 xs) (A'.stage2 a z) (fun _ => none) [])
  rw [runWith_roAnswer_eq_map_stageOutcome, PMF.bind_map, PMF.map_bind] at hmarg
  have hmap (μ : PMF (StageOutcome {m : List (BitString n) // m ≠ []} H H)) :
      ((μ.map fun r => (r.out, r.tr)).map fun (_, tr) =>
          decide (∃ e ∈ tr, e.1 = twoStageCompressionTarget xs z)) true =
        ∑' r₂, μ r₂ * twoStageHitInd xs z r₂.tr := by
    rw [PMF.map_comp, PMF.map_apply]
    refine tsum_congr fun r₂ => ?_
    simp only [Function.comp_def, eq_comm (a := true), decide_eq_true_eq, twoStageHitInd]
    split_ifs <;> simp
  rw [PMF.bind_apply, hmap] at hmarg
  simpa only [Function.comp_def, hmap] using hmarg

private noncomputable def twoStageRun1 {n L : ℕ} {H : Type} [Fintype H] [Nonempty H]
    (A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
      (Fin L → BitString n) H (BitString n) H)
    (xs : Fin L → BitString n) :
    PMF (StageOutcome {m : List (BitString n) // m ≠ []} H H) :=
  (ProbOracleComp.runWith
    (withTranscript (RandomOracle.answer (fun _ => PMF.uniformOfFintype H)))
    (A'.stage1 xs) (fun _ => none, [])).map toStageOutcome

private noncomputable def twoStageRun2 {n L : ℕ} {H : Type} [Fintype H] [Nonempty H]
    (A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
      (Fin L → BitString n) H (BitString n) H)
    (a : H) (z : BitString n)
    (c : RandomOracle.Cache (fun _ : {m : List (BitString n) // m ≠ []} => H)) :
    PMF (StageOutcome {m : List (BitString n) // m ≠ []} H H) :=
  (ProbOracleComp.runWith
    (withTranscript (RandomOracle.answer (fun _ => PMF.uniformOfFintype H)))
    (A'.stage2 a z) (c, [])).map toStageOutcome

private theorem twoStage_term2_advice_le {n L q₁ q₂ : ℕ} {H : Type}
    [Fintype H] [Nonempty H]
    (A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
      (Fin L → BitString n) H (BitString n) H)
    (hA' : A'.QueryBounded q₁ q₂) (a : H) :
    (∑' xs : Fin L → BitString n, PMF.uniformOfFintype (Fin L → BitString n) xs *
      ∑' r₁, twoStageRun1 A' xs r₁ *
        ∑' z : BitString n, PMF.uniformOfFintype (BitString n) z *
          ∑' r₂, twoStageRun2 A' a z r₁.cache r₂ * twoStageHitInd xs z r₂.tr) ≤
      (q₂ : ℝ≥0∞) * (Fintype.card (Fin L → BitString n) : ℝ≥0∞)⁻¹ := by
  classical
  have hdrop (xs : Fin L → BitString n) :
      (∑' r₁, twoStageRun1 A' xs r₁ *
        ∑' z : BitString n, PMF.uniformOfFintype (BitString n) z *
          ∑' r₂, twoStageRun2 A' a z r₁.cache r₂ * twoStageHitInd xs z r₂.tr) =
      ∑' z : BitString n, PMF.uniformOfFintype (BitString n) z *
        ∑' r₂, twoStageRun2 A' a z (fun _ => none) r₂ * twoStageHitInd xs z r₂.tr := by
    conv_lhs =>
      arg 1
      ext r₁
      rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun z => ?_
    simp only [twoStageRun1, twoStageRun2]
    rw [← twoStage_fixed_advice_eq A' a xs z, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun r₁ => by ring
  have hswap (z : BitString n) :
      (∑' xs : Fin L → BitString n, PMF.uniformOfFintype (Fin L → BitString n) xs *
        (PMF.uniformOfFintype (BitString n) z *
          ∑' r₂, twoStageRun2 A' a z (fun _ => none) r₂ * twoStageHitInd xs z r₂.tr)) =
      PMF.uniformOfFintype (BitString n) z *
        ∑' r₂, twoStageRun2 A' a z (fun _ => none) r₂ *
          ∑' xs : Fin L → BitString n,
            PMF.uniformOfFintype (Fin L → BitString n) xs * twoStageHitInd xs z r₂.tr := by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun r₂ => tsum_congr fun xs => by ring
  simp_rw [hdrop]
  conv_lhs =>
    arg 1
    ext xs
    rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  simp_rw [hswap]
  refine Probability.PMF.tsum_mul_le_of_support _ fun z _ =>
    Probability.PMF.tsum_mul_le_of_support _ fun r₂ hr₂ => ?_
  simp only [twoStageRun2, PMF.mem_support_map_iff] at hr₂
  obtain ⟨⟨a₂, c₂, tr₂⟩, hmem, rfl⟩ := hr₂
  have hlen : tr₂.length ≤ q₂ := (hA'.stage2_le a z).length_transcript_le _ hmem
  have hev :
      (∑' xs : Fin L → BitString n,
        PMF.uniformOfFintype (Fin L → BitString n) xs * twoStageHitInd xs z tr₂) =
      (PMF.uniformOfFintype (Fin L → BitString n)).toOuterMeasure
        {xs | ∃ e ∈ tr₂, e.1 = twoStageCompressionTarget xs z} := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun xs => ?_
    simp only [twoStageHitInd, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp
  dsimp only [toStageOutcome]
  rw [hev]
  exact twoStage_hit_xs_le z q₂ tr₂ hlen

private theorem twoStage_term2_le {n L q₁ q₂ : ℕ} {H : Type}
    [Fintype H] [Nonempty H]
    (A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
      (Fin L → BitString n) H (BitString n) H)
    (hA' : A'.QueryBounded q₁ q₂) :
    (∑' xs : Fin L → BitString n, PMF.uniformOfFintype (Fin L → BitString n) xs *
      ∑' r₁, twoStageRun1 A' xs r₁ *
        ∑' z : BitString n, PMF.uniformOfFintype (BitString n) z *
          ∑' r₂, twoStageRun2 A' r₁.out z r₁.cache r₂ * twoStageHitInd xs z r₂.tr) ≤
      (Fintype.card H : ℝ≥0∞) *
        ((q₂ : ℝ≥0∞) * (Fintype.card (Fin L → BitString n) : ℝ≥0∞)⁻¹) := by
  classical
  calc
    _ ≤ ∑' xs : Fin L → BitString n, PMF.uniformOfFintype (Fin L → BitString n) xs *
          ∑' r₁, twoStageRun1 A' xs r₁ *
            ∑' z : BitString n, PMF.uniformOfFintype (BitString n) z *
              ∑ a : H, ∑' r₂, twoStageRun2 A' a z r₁.cache r₂ * twoStageHitInd xs z r₂.tr := by
          refine tsum_le_tsum fun xs => mul_le_mul_of_nonneg_left ?_ zero_le
          refine tsum_le_tsum fun r₁ => mul_le_mul_of_nonneg_left ?_ zero_le
          refine tsum_le_tsum fun z => mul_le_mul_of_nonneg_left ?_ zero_le
          exact Finset.single_le_sum
            (f := fun a : H => ∑' r₂, twoStageRun2 A' a z r₁.cache r₂ * twoStageHitInd xs z r₂.tr)
            (fun _ _ => zero_le) (Finset.mem_univ r₁.out)
    _ = ∑ a : H,
          ∑' xs : Fin L → BitString n, PMF.uniformOfFintype (Fin L → BitString n) xs *
            ∑' r₁, twoStageRun1 A' xs r₁ *
              ∑' z : BitString n, PMF.uniformOfFintype (BitString n) z *
                ∑' r₂, twoStageRun2 A' a z r₁.cache r₂ * twoStageHitInd xs z r₂.tr := by
          simp only [Finset.mul_sum,
            Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    _ ≤ ∑ _a : H, (q₂ : ℝ≥0∞) * (Fintype.card (Fin L → BitString n) : ℝ≥0∞)⁻¹ :=
          Finset.sum_le_sum fun a _ => twoStage_term2_advice_le A' hA' a
    _ = (Fintype.card H : ℝ≥0∞) *
          ((q₂ : ℝ≥0∞) * (Fintype.card (Fin L → BitString n) : ℝ≥0∞)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Ideal-RO security of the two-stage prefix-compression game**: against a lazy random oracle,
every isolated `(q₁, q₂)`-query two-stage adversary wins `twoStageCompressionIdealGame` with
probability at most `q₁ / 2^n + |H| * q₂ / (2^n)^L + 1 / |H|`. -/
theorem succProbability_twoStageCompressionIdealGame_le {n : ℕ} {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (L q₁ q₂ : ℕ)
    (A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
      (Fin L → BitString n) H (BitString n) H)
    (hA' : A'.QueryBounded q₁ q₂) :
    Pr[twoStageCompressionIdealGame
        (indiffLazyUniformRO {m : List (BitString n) // m ≠ []} H) L A'] ≤
      (q₁ : ℝ) / Fintype.card (BitString n) +
        (Fintype.card H : ℝ) * (q₂ : ℝ) / (Fintype.card (BitString n) : ℝ) ^ L +
        1 / Fintype.card H := by
  let ans := RandomOracle.answer (fun (_ : {m : List (BitString n) // m ≠ []}) =>
    PMF.uniformOfFintype H)
  have henn :
      twoStageCompressionIdealGame
          (indiffLazyUniformRO {m : List (BitString n) // m ≠ []} H) L A' true ≤
        (q₁ : ℝ≥0∞) * (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ +
          (Fintype.card H : ℝ≥0∞) *
            ((q₂ : ℝ≥0∞) * (Fintype.card (Fin L → BitString n) : ℝ≥0∞)⁻¹) +
          (Fintype.card H : ℝ≥0∞)⁻¹ := by
    rw [twoStage_game_eq_outcomes A']
    simp only [PMF.bind_apply]
    have hle :
        (∑' xs : Fin L → BitString n, PMF.uniformOfFintype (Fin L → BitString n) xs *
          ∑' r₁, twoStageRun1 A' xs r₁ *
            ∑' z : BitString n, PMF.uniformOfFintype (BitString n) z *
              ∑' r₂, twoStageRun2 A' r₁.out z r₁.cache r₂ *
                ((ans (twoStageCompressionTarget xs z) r₂.cache).map
                  fun (expected, _) => decide (r₂.out = expected)) true) ≤
        (∑' xs : Fin L → BitString n, PMF.uniformOfFintype (Fin L → BitString n) xs *
          ∑' r₁, twoStageRun1 A' xs r₁ *
            ∑' z : BitString n, PMF.uniformOfFintype (BitString n) z *
              ∑' r₂, twoStageRun2 A' r₁.out z r₁.cache r₂ *
                (twoStageHitInd xs z r₁.tr + twoStageHitInd xs z r₂.tr +
                  (Fintype.card H : ℝ≥0∞)⁻¹)) := by
      refine Probability.PMF.tsum_mul_mono_support _ fun xs _ =>
        Probability.PMF.tsum_mul_mono_support _ fun r₁ hr₁ =>
          Probability.PMF.tsum_mul_mono_support _ fun z _ =>
            Probability.PMF.tsum_mul_mono_support _ fun r₂ hr₂ =>
              twoStage_pointwise_le A' xs z r₁ r₂ hr₁ hr₂
    have hsplit :
        (∑' xs : Fin L → BitString n, PMF.uniformOfFintype (Fin L → BitString n) xs *
          ∑' r₁, twoStageRun1 A' xs r₁ *
            ∑' z : BitString n, PMF.uniformOfFintype (BitString n) z *
              ∑' r₂, twoStageRun2 A' r₁.out z r₁.cache r₂ *
                (twoStageHitInd xs z r₁.tr + twoStageHitInd xs z r₂.tr +
                  (Fintype.card H : ℝ≥0∞)⁻¹)) =
        (∑' xs : Fin L → BitString n, PMF.uniformOfFintype (Fin L → BitString n) xs *
          ∑' r₁, twoStageRun1 A' xs r₁ *
            ∑' z : BitString n, PMF.uniformOfFintype (BitString n) z *
              twoStageHitInd xs z r₁.tr) +
        (∑' xs : Fin L → BitString n, PMF.uniformOfFintype (Fin L → BitString n) xs *
          ∑' r₁, twoStageRun1 A' xs r₁ *
            ∑' z : BitString n, PMF.uniformOfFintype (BitString n) z *
              ∑' r₂, twoStageRun2 A' r₁.out z r₁.cache r₂ * twoStageHitInd xs z r₂.tr) +
        (Fintype.card H : ℝ≥0∞)⁻¹ := by
      simp only [mul_add, tsum_add, Probability.PMF.tsum_mul_const]
    exact (hle.trans_eq hsplit).trans
      (add_le_add (add_le_add (twoStage_term1_le A' hA') (twoStage_term2_le A' hA')) le_rfl)
  have hB : (Fintype.card (BitString n) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hBL : (Fintype.card (Fin L → BitString n) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ennreal_to_real at henn
  have hcardFn :
      (Fintype.card (Fin L → BitString n) : ℝ) = (Fintype.card (BitString n) : ℝ) ^ L := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [hcardFn] at henn
  have hrw :
      (q₁ : ℝ) * (Fintype.card (BitString n) : ℝ)⁻¹ +
        (Fintype.card H : ℝ) * ((q₂ : ℝ) * ((Fintype.card (BitString n) : ℝ) ^ L)⁻¹) +
        (Fintype.card H : ℝ)⁻¹ =
      (q₁ : ℝ) / Fintype.card (BitString n) +
        (Fintype.card H : ℝ) * (q₂ : ℝ) / (Fintype.card (BitString n) : ℝ) ^ L +
        1 / Fintype.card H := by
    ring
  rw [hrw] at henn
  exact henn

end TwoStageIdealBound

/-- **Multi-stage separation against indifferentiable prefix-free Merkle–Damgård**:
even though `prefixFreeMDConstruction iv stopBitEncode` is indifferentiable from a random oracle
with simulator `simPrefixFreeMD iv stopBitDecode` (`QueryBounded 1`) and single-stage error
`((qH * maxLen + qF)²) / |H|`:
1. the explicit `(L, 1)`-query isolated two-stage adversary `twoStageCompressionMDAdversary iv L`
   wins `twoStageCompressionRealGame` with probability `1`;
2. every `(q₁, q₂)`-query isolated two-stage ideal adversary wins `twoStageCompressionIdealGame`
   with probability at most `q₁ / 2^n + |H| * q₂ / (2^n)^L + 1 / |H|`.

Whenever `q₁ / 2^n + |H| * q₂ / (2^n)^L + 1 / |H| + Q² / |H| < 1`, no isolated two-stage ideal
adversary with budget `(q₁, q₂)` can emulate the real-world `(L, 1)`-query adversary within the
single-stage indifferentiability error bound `Q² / |H|`. -/
theorem multiStage_composition_separation {n : ℕ} {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] (iv : H) (L q₁ q₂ qH maxLen qF : ℕ) :
    ((simPrefixFreeMD iv (stopBitDecode (n := n))).QueryBounded 1 ∧
      ∀ D : IndiffDistinguisher {m : List (BitString n) // m ≠ []} H
        (H × BitString (n + 1)) H,
        D.CostBounded mdIndiffCountH qH →
        ProbOracleComp.QueriesSatisfy (mdIndiffPayloadLenLe maxLen) D →
        D.CostBounded mdIndiffCountP qF →
        indiffAdvantage
          (prefixFreeMDConstruction iv
            (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
          (indiffEagerUniformFunc (H × BitString (n + 1)) H)
          (indiffLazyUniformRO {m : List (BitString n) // m ≠ []} H)
          (simPrefixFreeMD iv stopBitDecode) D ≤
          ((qH * maxLen + qF : ℕ) : ℝ) ^ 2 / Fintype.card H) ∧
    ((twoStageCompressionMDAdversary (n := n) iv L).QueryBounded L 1 ∧
      Pr[twoStageCompressionRealGame
          (prefixFreeMDConstruction iv
            (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
          (indiffEagerUniformFunc (H × BitString (n + 1)) H) L
          (twoStageCompressionMDAdversary iv L)] = 1) ∧
    (∀ A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
        (Fin L → BitString n) H (BitString n) H,
      A'.QueryBounded q₁ q₂ →
      Pr[twoStageCompressionIdealGame
          (indiffLazyUniformRO {m : List (BitString n) // m ≠ []} H) L A'] ≤
        (q₁ : ℝ) / Fintype.card (BitString n) +
          (Fintype.card H : ℝ) * (q₂ : ℝ) / (Fintype.card (BitString n) : ℝ) ^ L +
          1 / Fintype.card H) :=
  ⟨⟨simPrefixFreeMD_queryBounded iv stopBitDecode,
    fun D hH hLen hF =>
      indiffAdvantage_prefixFreeMD_stopBitEncode_le iv D qH maxLen qF hH hLen hF⟩,
    ⟨twoStageCompressionMDAdversary_queryBounded iv L,
      pr_twoStageCompressionRealGame_prefixFreeMD_eq_one iv L⟩,
    fun A' hA' => succProbability_twoStageCompressionIdealGame_le L q₁ q₂ A' hA'⟩

end Cslib.Crypto
