/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.IdealModel
public import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.SuppCases

/-!
# Unified Flagged Execution Model & Ideal Coupling for `3HashTDH` UC POPRF

This module defines the shared flagged transition kernel
`OracleComp.withBadFlag (unifiedStep F outBits κ C d k isReal)` over `POPRFUnifiedState F d`
across all four static corruption sets `C : Finset (Fin 2)`, proves per-step quantitative bounds
on the explicit bad events, proves `IdenticalUntilBad` between the real (`isReal = true`) and ideal
(`isReal = false`) branches, and couples `idealFnHandler` (`IdealModel.lean`) to the `isReal =
false` branch (`eval_idealFn_eq_unified`).

## Explicit bad events

1. **Zero-tweak event (`isZeroTweak`)**: on a fresh honest-server (`0 ∉ C`) `H₃(d, info)` query,
   `k + m = 0` in `ZMod (F.order d)` occurs with exact probability `(F.order d)⁻¹`
   (`prob_isZeroTweak_eq_inv`).
2. **Fiat–Shamir Chaum–Pedersen DLEQ soundness forgery (`isDLEQForgery`)**: on a fresh
   corrupted-server (`0 ∈ C ∧ 1 ∉ C`) `H_chal(d, Y, B, A, T₁, T₂)` query for a false tuple
   `y * b ≠ a`, at most one challenge `c : ZMod (F.order d)` admits a valid response `s`
   (`isDLEQForgery_unique`), so forgery occurs with probability at most `(F.order d)⁻¹`
   (`prob_isDLEQForgery_le_inv`).
3. **DLEQ zero-knowledge programming collision (`prob_zkCollision_le`)**: on an honest-server
   `deliverToServer`, the uniform nonce `w : ZMod (F.order d)` collides with a previously queried
   `H_chal` key with probability at most `|dom(hChal)| / (F.order d)`.
4. **Honest-server `3HashTDH` forgery**: on a fresh honest-server (`0 ∉ C`) `H₂(x, info, u)` query
   matching `(k + H₃(d, info))⁻¹ • H₁(d, x)` when either client `1` is honest (`1 ∉ C`) or
   per-`info` server tickets are exhausted (`usedLog.count info ≥ allowedLog.count info`).

These constructions and couplings are original proof engineering in the call-bounded pull-based
programmable-RO UC layer (adapted to the [BonehShoup2023] Theorem 4.7 `IdenticalUntilBad`
framework).

## Main definitions

* `Cslib.Crypto.Protocols.UC.POPRF.isZeroTweak`,
  `Cslib.Crypto.Protocols.UC.POPRF.isDLEQForgery`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFUnifiedState`,
  `Cslib.Crypto.Protocols.UC.POPRF.preH1`,
  `Cslib.Crypto.Protocols.UC.POPRF.preH3`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepH3Flagged`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepHChalFlagged`,
  `Cslib.Crypto.Protocols.UC.POPRF.unifiedROStep`,
  `Cslib.Crypto.Protocols.UC.POPRF.unifiedStep`,
  `Cslib.Crypto.Protocols.UC.POPRF.unifiedUnflagged`.

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.prob_isZeroTweak_eq_inv`,
  `Cslib.Crypto.Protocols.UC.POPRF.isDLEQForgery_unique`,
  `Cslib.Crypto.Protocols.UC.POPRF.prob_isDLEQForgery_le_inv`,
  `Cslib.Crypto.Protocols.UC.POPRF.prob_zkCollision_le`: per-query bad-event probability bounds.
* `Cslib.Crypto.Protocols.UC.POPRF.unifiedStep_eq_of_corruptBoth`: exact kernel equality when
  `C = {0, 1}`.
* `Cslib.Crypto.Protocols.UC.POPRF.unified_identicalUntilBad`: `IdenticalUntilBad` between real
  and ideal branches for all `C`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (`IdenticalUntilBad`).
* [D. Chaum, T. P. Pedersen, *Wallet Databases with Observers*][ChaumPedersen1992]
  (locator not verified): special soundness of Chaum–Pedersen DLEQ proofs.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Probability
open scoped ENNReal
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Explicit bad-event predicates and single-step probability bounds -/

/-- Zero-tweak bad predicate: `k + m = 0` in `ZMod (F.order d)`. -/
@[expose] def isZeroTweak (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k m : ZMod (F.order d)) : Bool :=
  decide (k + m = 0)

/-- For any fixed secret key `k`, a uniform `H₃(d, info)` scalar hits `k + m = 0` with exact
probability `(F.order d)⁻¹`. -/
theorem prob_isZeroTweak_eq_inv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : ZMod (F.order d)) :
    (PMF.uniformOfFintype (ZMod (F.order d))).toOuterMeasure
        {m | isZeroTweak F d k m = true} = (F.order d : ℝ≥0∞)⁻¹ := by
  have hset : {m : ZMod (F.order d) | isZeroTweak F d k m = true} = {-k} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isZeroTweak, decide_eq_true_eq]
    constructor
    · intro h; exact eq_neg_of_add_eq_zero_right h
    · intro h; subst h; exact add_neg_cancel k
  rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card]

/-- Fiat–Shamir Chaum–Pedersen DLEQ soundness forgery predicate on `ck = (Y, B, A, T₁, T₂)` and
challenge `c : ZMod (F.order d)`: `(Y, B, A)` are valid encodings of a false DLEQ tuple `y * b ≠ a`
yet there exists a response scalar `s : ZMod (F.order d)` making the recomputed commitments match
`(T₁, T₂)`. -/
@[expose] def isDLEQForgery (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ck : HChalKey) (c : ZMod (F.order d)) : Prop :=
  (∃ y b a : ZMod (F.order d),
    ck.tweakedPK = F.encode d (y • F.generator d) ∧
    ck.evalElem = F.encode d (b • F.generator d) ∧
    ck.blindedElem = F.encode d (a • F.generator d) ∧
    y * b ≠ a) ∧
  ∃ s : ZMod (F.order d),
    dleqRecomputeT1 F d ck.tweakedPK { challenge := c.val, response := s.val } = ck.t1 ∧
    dleqRecomputeT2 F d ck.evalElem ck.blindedElem { challenge := c.val, response := s.val } = ck.t2

/-- **Chaum–Pedersen special soundness:** for any fixed false tuple and commitments `ck`, at most
one challenge `c : ZMod (F.order d)` satisfies `isDLEQForgery F d ck c`. -/
theorem isDLEQForgery_unique (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (ck : HChalKey)
    {c₁ c₂ : ZMod (F.order d)} (h₁ : isDLEQForgery F d ck c₁) (h₂ : isDLEQForgery F d ck c₂) :
    c₁ = c₂ := by
  rcases h₁ with ⟨⟨y, b, a, hY, hB, hA, hne⟩, ⟨s₁, ht1₁, ht2₁⟩⟩
  rcases h₂ with ⟨_, ⟨s₂, ht1₂, ht2₂⟩⟩
  have heq1 : F.encode d ((s₁ - c₁ * y) • F.generator d) =
      F.encode d ((s₂ - c₂ * y) • F.generator d) := by
    have h1 := dleqRecomputeT1_encode F d (y • F.generator d) c₁ s₁
    have h2 := dleqRecomputeT1_encode F d (y • F.generator d) c₂ s₂
    rw [sub_smul, mul_smul]
    rw [sub_smul, mul_smul]
    rw [← h1, ← hY, ht1₁, ← ht1₂, hY, h2]
  have heq2 : F.encode d ((s₁ * b - c₁ * a) • F.generator d) =
      F.encode d ((s₂ * b - c₂ * a) • F.generator d) := by
    have h1 := dleqRecomputeT2_encode F d (b • F.generator d) (a • F.generator d) c₁ s₁
    have h2 := dleqRecomputeT2_encode F d (b • F.generator d) (a • F.generator d) c₂ s₂
    rw [sub_smul, mul_smul, mul_smul]
    rw [sub_smul, mul_smul, mul_smul]
    rw [← h1, ← hB, ← hA, ht2₁, ← ht2₂, hB, hA, h2]
  have hs1 : s₁ - c₁ * y = s₂ - c₂ * y :=
    F.smul_generator_injective d (F.encode_injective d heq1)
  have hs2 : s₁ * b - c₁ * a = s₂ * b - c₂ * a :=
    F.smul_generator_injective d (F.encode_injective d heq2)
  have hprod : (c₁ - c₂) * (y * b - a) = 0 := by
    have hdiff : s₁ - s₂ = (c₁ - c₂) * y := by
      calc
        s₁ - s₂ = (s₁ - c₁ * y) - (s₂ - c₂ * y) + (c₁ - c₂) * y := by ring
        _ = (c₁ - c₂) * y := by rw [hs1]; ring
    calc
      (c₁ - c₂) * (y * b - a) = ((c₁ - c₂) * y) * b - (c₁ - c₂) * a := by ring
      _ = (s₁ - s₂) * b - (c₁ - c₂) * a := by rw [← hdiff]
      _ = (s₁ * b - c₁ * a) - (s₂ * b - c₂ * a) := by ring
      _ = 0 := sub_eq_zero.mpr hs2
  have hsub : c₁ - c₂ = 0 := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne)
  exact sub_eq_zero.mp hsub

/-- A uniform challenge `c : ZMod (F.order d)` satisfies `isDLEQForgery F d ck c` with probability
at most `(F.order d)⁻¹`. -/
theorem prob_isDLEQForgery_le_inv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ck : HChalKey) :
    (PMF.uniformOfFintype (ZMod (F.order d))).toOuterMeasure {c | isDLEQForgery F d ck c} ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  by_cases hex : ∃ c : ZMod (F.order d), isDLEQForgery F d ck c
  · rcases hex with ⟨c₀, hc₀⟩
    have hset : {c : ZMod (F.order d) | isDLEQForgery F d ck c} = {c₀} := by
      ext c
      exact ⟨fun hc => isDLEQForgery_unique F d ck hc hc₀, fun hc => hc ▸ hc₀⟩
    rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card]
  · have hset : {c : ZMod (F.order d) | isDLEQForgery F d ck c} = ∅ := by
      ext c
      exact ⟨fun hc => hex ⟨c, hc⟩, fun h => False.elim h⟩
    rw [hset]
    simp

/-- **DLEQ ZK programming collision bound:** for any finite set `dom` covering the active domain of
`hChal`, drawing uniform `w : ZMod (F.order d)` produces a commitment `t₁ = encode (w • g)` whose
key already lies in `hChal` with probability at most `dom.card * (F.order d)⁻¹`. -/
theorem prob_zkCollision_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (tweakedPK b a : List Bool) (hChal : HChalKey → Option (ZMod (F.order d)))
    (dom : Finset HChalKey) (hdom : ∀ ck, (hChal ck).isSome = true → ck ∈ dom) :
    (PMF.uniformOfFintype (ZMod (F.order d))).toOuterMeasure
      {w : ZMod (F.order d) | (hChal {
        tweakedPK := tweakedPK, evalElem := b, blindedElem := a,
        t1 := F.encode d (w • F.generator d),
        t2 := F.smul (d, w.val, b) }).isSome = true} ≤
      (dom.card : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  let mkCK (w : ZMod (F.order d)) : HChalKey :=
    { tweakedPK := tweakedPK, evalElem := b, blindedElem := a,
      t1 := F.encode d (w • F.generator d), t2 := F.smul (d, w.val, b) }
  let S : Finset (ZMod (F.order d)) := Finset.univ.filter fun w => (hChal (mkCK w)).isSome = true
  have hS : {w : ZMod (F.order d) | (hChal (mkCK w)).isSome = true} = (S : Set _) := by
    ext w; simp [S]
  have hinj : Function.Injective mkCK := fun w₁ w₂ h => by
    have ht1 : F.encode d (w₁ • F.generator d) = F.encode d (w₂ • F.generator d) :=
      congrArg HChalKey.t1 h
    exact F.smul_generator_injective d (F.encode_injective d ht1)
  have hcard : S.card ≤ dom.card := by
    have hsub : S.image mkCK ⊆ dom := by
      intro ck hck
      rcases Finset.mem_image.mp hck with ⟨w, hw, rfl⟩
      exact hdom (mkCK w) (Finset.mem_filter.mp hw).2
    calc
      S.card = (S.image mkCK).card := (Finset.card_image_of_injective S hinj).symm
      _ ≤ dom.card := Finset.card_le_card hsub
  rw [hS, PMF.toOuterMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply, ZMod.card, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le

/-! ### Unified flagged state and transition kernel (`POPRFUnifiedState`, `unifiedStep`) -/

/-- Shared function-table state for real (`isReal = true`) and ideal (`isReal = false`) executions
of the `3HashTDH` POPRF protocol across all four static corruption sets `C : Finset (Fin 2)`. -/
structure POPRFUnifiedState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Committed server public key (`some pk` at init when `0 ∉ C`, registered once when `0 ∈ C`). -/
  committedKey : Option (List Bool) := none
  /-- Server-authorized metadata log. -/
  allowedLog : List (List Bool) := []
  /-- Ideal POPRF ticket log (tracks consumed client evaluations when `C = {1}`). -/
  usedLog : List (List Bool) := []
  /-- Log of blinded requests answered by the honest server (`deliverToServer`). -/
  serverUsedLog : List (List Bool) := []
  /-- Pending honest-client session `(pending, r_sim)`. -/
  pending : Option (POPRFPending × (ZMod (F.order d))ˣ) := none
  /-- Pending honest-server outgoing response `(info, b, π)`. -/
  resp : Option POPRFServerResp := none
  /-- Ready honest-client digest. -/
  ready : Option ℕ := none
  /-- Trapdoor `H₁(d, x)` unit table (`H₁(d, x) = t • g`). -/
  h1 : List Bool → Option (ZMod (F.order d))ˣ := fun _ => none
  /-- Lazy `H₁(d', x)` table for `d' ≠ d`. -/
  h1Other : POPRFROQuery F → Option (List Bool) := fun _ => none
  /-- Lazy `H₃(d, info)` scalar table. -/
  h3 : List Bool → Option (ZMod (F.order d)) := fun _ => none
  /-- Lazy `H₃(d', info)` table for `d' ≠ d`. -/
  h3Other : POPRFROQuery F → Option ℕ := fun _ => none
  /-- Direct adversary / corrupted-party `H₂(x, info, u)` cache. -/
  h2 : H2Key → Option ℕ := fun _ => none
  /-- Programmable `H_chal(d, ...)` challenge scalar table. -/
  hChal : HChalKey → Option (ZMod (F.order d)) := fun _ => none
  /-- Lazy `H_chal(d', ...)` table for `d' ≠ d`. -/
  hChalOther : POPRFROQuery F → Option ℕ := fun _ => none
  /-- Lazy `fpoprf` random-function table `(keyTag?, info, x) ↦ digest`. -/
  table : POPRFTableKey → Option ℕ := fun _ => none

/-- Componentwise extensionality for `POPRFUnifiedState F d`. -/
theorem POPRFUnifiedState.ext {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {s₁ s₂ : POPRFUnifiedState F d}
    (h₁ : s₁.committedKey = s₂.committedKey) (h₂ : s₁.allowedLog = s₂.allowedLog)
    (h₃ : s₁.usedLog = s₂.usedLog) (h₄ : s₁.serverUsedLog = s₂.serverUsedLog)
    (h₅ : s₁.pending = s₂.pending) (h₆ : s₁.resp = s₂.resp) (h₇ : s₁.ready = s₂.ready)
    (h₈ : s₁.h1 = s₂.h1) (h₉ : s₁.h1Other = s₂.h1Other) (h₁₀ : s₁.h3 = s₂.h3)
    (h₁₁ : s₁.h3Other = s₂.h3Other) (h₁₂ : s₁.h2 = s₂.h2) (h₁₃ : s₁.hChal = s₂.hChal)
    (h₁₄ : s₁.hChalOther = s₂.hChalOther) (h₁₅ : s₁.table = s₂.table) : s₁ = s₂ := by
  cases s₁; cases s₂
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅
  rfl

/-- Pre-resolve a finite list of `H₁(d, ·)` trapdoor unit queries from `Uniform (ZMod q)ˣ`. -/
noncomputable abbrev preH1 (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    List (List Bool) → (List Bool → Option (ZMod (F.order d))ˣ) →
      PMF (List Bool → Option (ZMod (F.order d))ˣ) :=
  RandomOracle.answerList fun _ => PMF.uniformOfFintype (ZMod (F.order d))ˣ

/-- Pre-resolve a finite list of `H₃(d, ·)` metadata scalar queries from `Uniform (ZMod q)`. -/
noncomputable abbrev preH3 (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    List (List Bool) → (List Bool → Option (ZMod (F.order d))) →
      PMF (List Bool → Option (ZMod (F.order d))) :=
  RandomOracle.answerList fun _ => PMF.uniformOfFintype (ZMod (F.order d))

open Classical in
/-- Flagged lazy `H₃(d, info)` step: marks `stepBad = true` on a fresh honest-server (`0 ∉ C`)
draw hitting `k + m = 0`. -/
@[expose] noncomputable def stepH3Flagged (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (info : List Bool)
    (h3 : List Bool → Option (ZMod (F.order d))) :
    PMF ((ZMod (F.order d) × (List Bool → Option (ZMod (F.order d)))) × Bool) :=
  match h3 info with
  | some m => PMF.pure ((m, h3), false)
  | none => (PMF.uniformOfFintype (ZMod (F.order d))).map fun m =>
      ((m, Function.update h3 info (some m)), decide ((0 : Fin 2) ∉ C) && isZeroTweak F d k m)

/-- Dropping the flag of `stepH3Flagged` recovers `stepH3Fn`. -/
theorem stepH3Flagged_map_fst (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (info : List Bool)
    (h3 : List Bool → Option (ZMod (F.order d))) :
    (stepH3Flagged F C d k info h3).map Prod.fst = stepH3Fn F d info h3 := by
  classical
  cases h : h3 info with
  | some m =>
    simp [stepH3Flagged, stepH3Fn, RandomOracle.answer_of_some _ _ _ _ h, h]
  | none =>
    simp [stepH3Flagged, stepH3Fn, RandomOracle.answer_of_none _ _ _ h, h, PMF.map_comp,
      Function.comp_def]

open Classical in
/-- Flagged lazy `H_chal(d, ck)` step: marks `stepBad = true` on a fresh corrupted-server
(`0 ∈ C ∧ 1 ∉ C`) draw satisfying `isDLEQForgery F d ck c`. -/
@[expose] noncomputable def stepHChalFlagged (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (ck : HChalKey)
    (hChal : HChalKey → Option (ZMod (F.order d))) :
    PMF ((ZMod (F.order d) × (HChalKey → Option (ZMod (F.order d)))) × Bool) :=
  match hChal ck with
  | some c => PMF.pure ((c, hChal), false)
  | none => (PMF.uniformOfFintype (ZMod (F.order d))).map fun c =>
      ((c, Function.update hChal ck (some c)),
       decide ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ isDLEQForgery F d ck c))

/-- Dropping the flag of `stepHChalFlagged` recovers `stepHChalFn`. -/
theorem stepHChalFlagged_map_fst (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (ck : HChalKey) (hChal : HChalKey → Option (ZMod (F.order d))) :
    (stepHChalFlagged F C d ck hChal).map Prod.fst = stepHChalFn F d ck hChal := by
  classical
  cases h : hChal ck with
  | some c =>
    simp [stepHChalFlagged, stepHChalFn, RandomOracle.answer_of_some _ _ _ _ h, h]
  | none =>
    simp [stepHChalFlagged, stepHChalFn, RandomOracle.answer_of_none _ _ _ h, h, PMF.map_comp,
      Function.comp_def]

/-- Drop the flag of `stepH3Flagged` before a flag-independent continuation. -/
theorem stepH3Flagged_bind_eq {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (info : List Bool)
    (h3 : List Bool → Option (ZMod (F.order d)))
    (f : (ZMod (F.order d) × (List Bool → Option (ZMod (F.order d)))) × Bool → PMF α)
    (g : ZMod (F.order d) × (List Bool → Option (ZMod (F.order d))) → PMF α)
    (hfg : ∀ x, f x = g x.1) :
    (stepH3Flagged F C d k info h3).bind f = (stepH3Fn F d info h3).bind g := by
  rw [← stepH3Flagged_map_fst F C d k info h3, PMF.bind_map]
  exact congrArg (PMF.bind _) (funext hfg)

/-- Drop the flag of `stepHChalFlagged` before a flag-independent continuation. -/
theorem stepHChalFlagged_bind_eq {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (ck : HChalKey)
    (hChal : HChalKey → Option (ZMod (F.order d)))
    (f : (ZMod (F.order d) × (HChalKey → Option (ZMod (F.order d)))) × Bool → PMF α)
    (g : ZMod (F.order d) × (HChalKey → Option (ZMod (F.order d))) → PMF α)
    (hfg : ∀ x, f x = g x.1) :
    (stepHChalFlagged F C d ck hChal).bind f = (stepHChalFn F d ck hChal).bind g := by
  rw [← stepHChalFlagged_map_fst F C d ck hChal, PMF.bind_map]
  exact congrArg (PMF.bind _) (funext hfg)

open Classical in
/-- Unified random-oracle transition kernel returning `(reply, (nextState, stepBad))`. -/
@[expose] noncomputable def unifiedROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (isReal : Bool)
    (roQ : POPRFROQuery F) (s : POPRFUnifiedState F d) :
    PMF (POPRFROValue × (POPRFUnifiedState F d × Bool)) :=
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then
      (stepH1Fn F d x s.h1).map fun (t, h1') =>
        (.groupElem (F.encode d (t • F.generator d)), ({ s with h1 := h1' }, false))
    else
      (stepH1OtherFn F d' x s.h1Other).map fun (w, ho') =>
        (.groupElem w, ({ s with h1Other := ho' }, false))
  | .hashInfo d' info =>
    if F.encDesc d' == F.encDesc d then
      (stepH3Flagged F C d k info s.h3).map fun ((m, h3'), b3) =>
        (.scalar m.val, ({ s with h3 := h3' }, b3))
    else
      (stepH3OtherFn F d' info s.h3Other).map fun (m, ho') =>
        (.scalar m, ({ s with h3Other := ho' }, false))
  | .hashChal d' y b a t1 t2 =>
    if F.encDesc d' == F.encDesc d then
      let ck : HChalKey :=
        { tweakedPK := y, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
      (stepHChalFlagged F C d ck s.hChal).map fun ((ch, hc'), bChal) =>
        (.scalar ch.val, ({ s with hChal := hc' }, bChal))
    else
      (stepHChalOtherFn F d' y b a t1 t2 s.hChalOther).map fun (ch, ho') =>
        (.scalar ch, ({ s with hChalOther := ho' }, false))
  | .hashOut x info u =>
    let hk : H2Key := { input := x, info := info, elem := u }
    match s.h2 hk with
    | some y => PMF.pure (.digest y, (s, false))
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        match decodeDLogWord F d u with
        | some u0 =>
          if u0 == 0 then
            (dyadicSample outBits κ).eval.map fun y =>
              (.digest y, ({ s with h2 := Function.update s.h2 hk (some y) }, false))
          else
            (stepH1Fn F d x s.h1).bind fun (t, h1') =>
              (stepH3Flagged F C d k info s.h3).bind fun ((m, h3'), b3) =>
                let pkTag := impliedPKTag F d t m u0
                (stepTableFn outBits κ { keyTag := some pkTag, info := info, input := x }
                  s.table).map fun (y, tab') =>
                    (.digest y, ({ s with
                      h1 := h1', h3 := h3', table := tab',
                      h2 := Function.update s.h2 hk (some y) }, b3))
        | none =>
          (dyadicSample outBits κ).eval.map fun y =>
            (.digest y, ({ s with h2 := Function.update s.h2 hk (some y) }, false))
      else if (0 : Fin 2) ∉ C then
        (stepH1Fn F d x s.h1).bind fun (h1v, h1') =>
          (stepH3Flagged F C d k info s.h3).bind fun ((m, h3'), b3) =>
            let s₂ := { s with h1 := h1', h3 := h3' }
            let t : ZMod (F.order d) := k + m
            if t == 0 then
              (dyadicSample outBits κ).eval.map fun y =>
                (.digest y, ({ s₂ with h2 := Function.update s.h2 hk (some y) }, true))
            else if u == F.encode d ((t⁻¹ * (h1v : ZMod (F.order d))) • F.generator d) then
              if (1 : Fin 2) ∈ C ∧ s.usedLog.count info < s.allowedLog.count info then
                (stepTableFn outBits κ { keyTag := none, info := info, input := x } s.table).map
                  fun (y, tab') =>
                    (.digest y, ({ s₂ with
                      usedLog := info :: s.usedLog, table := tab',
                      h2 := Function.update s.h2 hk (some y) }, b3))
              else if isReal then
                (stepTableFn outBits κ { keyTag := none, info := info, input := x } s.table).map
                  fun (y, tab') =>
                    (.digest y, ({ s₂ with
                      table := tab', h2 := Function.update s.h2 hk (some y) }, true))
              else
                (dyadicSample outBits κ).eval.map fun y =>
                  (.digest y, ({ s₂ with h2 := Function.update s.h2 hk (some y) }, true))
            else
              (dyadicSample outBits κ).eval.map fun y =>
                (.digest y, ({ s₂ with h2 := Function.update s.h2 hk (some y) }, b3))
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (.digest y, ({ s with h2 := Function.update s.h2 hk (some y) }, false))

open Classical in
/-- Unified execution transition kernel for `withBadFlag` across all four static corruption sets
`C : Finset (Fin 2)`. -/
@[expose] noncomputable def unifiedStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (isReal : Bool) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      POPRFUnifiedState F d → PMF (POPRFExecSpec F q × (POPRFUnifiedState F d × Bool))
  | .inl (i, x), s =>
    if i ∈ C then PMF.pure (none, (s, false))
    else if i = 0 then match x with
      | .params => PMF.pure (some (.params d), (s, false))
      | .publicKey => PMF.pure (s.committedKey.map .publicKey, (s, false))
      | .allow info => PMF.pure (none, ({ s with allowedLog := info :: s.allowedLog }, false))
      | .serverEval info inp =>
        (stepH3Flagged F C d k info s.h3).bind fun ((m, h3'), b3) =>
          if k + m == 0 then
            if isReal then PMF.pure (none, ({ s with h3 := h3' }, true))
            else
              (stepH1Fn F d inp s.h1).bind fun (_, h1') =>
                (stepTableFn outBits κ { keyTag := none, info := info, input := inp } s.table).map
                  fun (y, tab') =>
                    (some (.value y), ({ s with h1 := h1', h3 := h3', table := tab' }, true))
          else
            (stepH1Fn F d inp s.h1).bind fun (_, h1') =>
              (stepTableFn outBits κ { keyTag := none, info := info, input := inp } s.table).map
                fun (y, tab') =>
                  (some (.value y), ({ s with h1 := h1', h3 := h3', table := tab' }, b3))
      | .eval _ _ | .poll => PMF.pure (none, (s, false))
    else match x with
      | .params => PMF.pure (some (.params d), (s, false))
      | .publicKey => PMF.pure (s.committedKey.map .publicKey, (s, false))
      | .eval info inp => match s.pending with
        | none =>
          (stepH1Fn F d inp s.h1).bind fun (_, h1') =>
            (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim =>
              (none, ({ s with
                h1 := h1', pending := some ({ info := info, input := inp }, rSim),
                ready := none }, false))
        | some _ => PMF.pure (none, (s, false))
      | .poll => PMF.pure (s.ready.map .value, (s, false))
      | .serverEval _ _ | .allow _ => PMF.pure (none, (s, false))
  | .inr (.inl _), s => PMF.pure (.inl none, (s, false))
  | .inr (.inr (.inl netQ)), s => match netQ with
    | .readParams => PMF.pure (.inr (.inl (.params d)), (s, false))
    | .readPK => PMF.pure (.inr (.inl (.pubKey s.committedKey)), (s, false))
    | .registerPK pk =>
      if decide ((0 : Fin 2) ∈ C) && s.committedKey.isNone && F.isElem (d, pk) then
        PMF.pure (.inr (.inl .ack), ({ s with committedKey := some pk }, false))
      else PMF.pure (.inr (.inl .ack), (s, false))
    | .readBlinded =>
      PMF.pure (.inr (.inl (.blinded (s.pending.map fun p =>
        { info := p.1.info, blindedMsg := F.encode d (p.2 • F.generator d) }))), (s, false))
    | .readResponse => PMF.pure (.inr (.inl (.resp s.resp)), (s, false))
    | .deliverToServer info a =>
      if allowDeliverToServer F C d s.serverUsedLog s.allowedLog s.resp
          (s.pending.map fun p =>
            { info := p.1.info, blindedMsg := F.encode d (p.2 • F.generator d) }) info a then
        (stepH3Flagged F C d k info s.h3).bind fun ((m, h3'), b3) =>
          let t : ZMod (F.order d) := k + m
          if t == 0 then PMF.pure (.inr (.inl .ack), ({ s with h3 := h3' }, true))
          else
            let b := F.smul (d, (t⁻¹ : ZMod (F.order d)).val, a)
            let tweakedPK := F.encode d (t • F.generator d)
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun w =>
              let t1 := F.encode d (w • F.generator d)
              let t2 := F.smul (d, w.val, b)
              let ck : HChalKey :=
                { tweakedPK := tweakedPK, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
              match s.hChal ck with
              | none =>
                (PMF.uniformOfFintype (ZMod (F.order d))).map fun ch =>
                  let π : DLEQProof := { challenge := ch.val, response := (w + ch * t).val }
                  (.inr (.inl .ack), ({ s with
                    h3 := h3', hChal := Function.update s.hChal ck (some ch),
                    resp := some { info := info, evalElem := b, proof := π },
                    serverUsedLog := info :: s.serverUsedLog }, b3))
              | some cOld =>
                if isReal then
                  let π : DLEQProof := { challenge := cOld.val, response := (w + cOld * t).val }
                  PMF.pure (.inr (.inl .ack), ({ s with
                    h3 := h3', resp := some { info := info, evalElem := b, proof := π },
                    serverUsedLog := info :: s.serverUsedLog }, true))
                else
                  (PMF.uniformOfFintype (ZMod (F.order d))).map fun ch =>
                    let π : DLEQProof := { challenge := ch.val, response := (w + ch * t).val }
                    (.inr (.inl .ack), ({ s with
                      h3 := h3', resp := some { info := info, evalElem := b, proof := π },
                      serverUsedLog := info :: s.serverUsedLog }, true))
      else PMF.pure (.inr (.inl .ack), (s, false))
    | .deliverToClient b π => match s.pending with
      | none => PMF.pure (.inr (.inl .ack), (s, false))
      | some (pend, rSim) =>
        if allowDeliverToClient F C d s.committedKey s.resp pend.info b π then
          match s.committedKey with
          | none => PMF.pure (.inr (.inl .ack), (s, false))
          | some pk =>
            (stepH3Flagged F C d k pend.info s.h3).bind fun ((m, h3'), b3) =>
              let tweakedPK := tweakPKWord F d pk m.val
              if tweakedPK == F.encode d 0 then
                PMF.pure (.inr (.inl .ack), ({ s with h3 := h3' }, b3))
              else
                let a := F.encode d (rSim • F.generator d)
                let t1 := dleqRecomputeT1 F d tweakedPK π
                let t2 := dleqRecomputeT2 F d b a π
                let ck : HChalKey :=
                  { tweakedPK := tweakedPK, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
                (stepHChalFlagged F C d ck s.hChal).bind fun ((cVal, hChal'), bChal) =>
                  let s₂ := { s with h3 := h3', hChal := hChal' }
                  if cVal.val == π.challenge then
                    let resp' := if (0 : Fin 2) ∈ C then s₂.resp else none
                    if (0 : Fin 2) ∈ C then
                      let b0 := (decodeDLogWord F d b).getD 1
                      let altPK :=
                        F.encode d (((rSim : ZMod (F.order d)) * b0⁻¹ - m) • F.generator d)
                      if altPK == pk then
                        (stepTableFn outBits κ
                          { keyTag := some pk, info := pend.info, input := pend.input }
                          s₂.table).map fun (y, tab') =>
                            (.inr (.inl .ack), ({ s₂ with
                              pending := none, resp := resp', ready := some y, table := tab' },
                              b3 || bChal))
                      else
                        let tag := if isReal then some altPK else some pk
                        (stepTableFn outBits κ
                          { keyTag := tag, info := pend.info, input := pend.input }
                          s₂.table).map fun (y, tab') =>
                            (.inr (.inl .ack), ({ s₂ with
                              pending := none, resp := resp', ready := some y, table := tab' },
                              true))
                    else
                      (stepTableFn outBits κ
                        { keyTag := none, info := pend.info, input := pend.input }
                        s₂.table).map fun (y, tab') =>
                          (.inr (.inl .ack), ({ s₂ with
                            pending := none, resp := resp', ready := some y, table := tab' },
                            b3 || bChal))
                  else PMF.pure (.inr (.inl .ack), (s₂, b3 || bChal))
        else PMF.pure (.inr (.inl .ack), (s, false))
  | .inr (.inr (.inr (.inl (i, roQ)))), s =>
    if i ∈ C then
      (unifiedROStep F outBits κ C d k isReal roQ s).map fun (v, sb) =>
        (.inr (.inr (.inl (some v))), sb)
    else PMF.pure (.inr (.inr (.inl none)), (s, false))
  | .inr (.inr (.inr (.inr roQ))), s =>
    (unifiedROStep F outBits κ C d k isReal roQ s).map fun (v, sb) => (.inr (.inr (.inr v)), sb)

/-- Flag-forgetting unflagged `StateT` view of `unifiedStep`. -/
@[expose] noncomputable def unifiedUnflagged (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (isReal : Bool) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      StateT (POPRFUnifiedState F d) PMF (POPRFExecSpec F q) :=
  fun q s => (unifiedStep F outBits κ C d k isReal q s).map (Prod.map id Prod.fst)

/-! ### Exact `C = {0, 1}` equality and universal `IdenticalUntilBad` -/

/-- Whenever both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`), the real and ideal unified steps
coincide identically. -/
theorem unifiedStep_eq_of_corruptBoth (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C) (d : F.Desc)
    (k : ZMod (F.order d))
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (s : POPRFUnifiedState F d) :
    unifiedStep F outBits κ C d k true q s = unifiedStep F outBits κ C d k false q s := by
  have hro : ∀ roQ, unifiedROStep F outBits κ C d k true roQ s =
      unifiedROStep F outBits κ C d k false roQ s := fun roQ => by
    cases roQ with
    | hashGroup _ _ | hashInfo _ _ | hashChal _ _ _ _ _ _ => rfl
    | hashOut x info u =>
      simp only [unifiedROStep]
      cases s.h2 { input := x, info := info, elem := u } with
      | some _ => rfl
      | none => simp [h0, h1]
  rcases q with ⟨i, x⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · have hi : i ∈ C := by
      fin_cases i
      · exact h0
      · exact h1
    simp [unifiedStep, hi]
  · rfl
  · cases netQ with
    | readParams | readPK | registerPK _ | readBlinded | readResponse => rfl
    | deliverToServer info a =>
      have hallow : allowDeliverToServer F C d s.serverUsedLog s.allowedLog s.resp
          (s.pending.map fun p =>
            { info := p.1.info, blindedMsg := F.encode d (p.2 • F.generator d) }) info a =
          false := by
        simp [allowDeliverToServer, h0]
      simp [unifiedStep, hallow]
    | deliverToClient b π =>
      cases hp : s.pending with
      | none => simp [unifiedStep, hp]
      | some p =>
        have hallow : allowDeliverToClient F C d s.committedKey s.resp p.1.info b π = false := by
          simp [allowDeliverToClient, h1]
        simp [unifiedStep, hp, hallow]
  · by_cases hi : i ∈ C <;> simp [unifiedStep, hi, hro]
  · simp [unifiedStep, hro]

private theorem map_pmf_false_congr {α β σ : Type} (μ : PMF α) (f g : α → PMF (β × (σ × Bool)))
    (a : β) (s' : σ) (h : ∀ x, f x (a, (s', false)) = g x (a, (s', false))) :
    (μ.bind f) (a, (s', false)) = (μ.bind g) (a, (s', false)) := by
  simp only [PMF.bind_apply]
  exact tsum_congr fun x => congrArg (_ * ·) (h x)

private theorem unifiedROStep_good_eq (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (roQ : POPRFROQuery F) (s : POPRFUnifiedState F d) (v : POPRFROValue)
    (s' : POPRFUnifiedState F d) :
    unifiedROStep F outBits κ C d k true roQ s (v, (s', false)) =
      unifiedROStep F outBits κ C d k false roQ s (v, (s', false)) := by
  cases roQ with
  | hashGroup _ _ | hashInfo _ _ | hashChal _ _ _ _ _ _ => rfl
  | hashOut x info u =>
    simp only [unifiedROStep]
    cases s.h2 { input := x, info := info, elem := u } with
    | some _ => rfl
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · simp [h01]
      · by_cases h0 : (0 : Fin 2) ∉ C
        · simp only [h0, ↓reduceIte]
          refine map_pmf_false_congr _ _ _ v s' fun ⟨h1v, h1'⟩ => ?_
          refine map_pmf_false_congr _ _ _ v s' fun ⟨⟨m, h3'⟩, b3⟩ => ?_
          by_cases ht0 : (k + m == 0) = true
          · simp [ht0]
          · by_cases hu :
                (u == F.encode d (((k + m)⁻¹ * (h1v : ZMod (F.order d))) • F.generator d)) = true
            · by_cases hc : (1 : Fin 2) ∈ C ∧ s.usedLog.count info < s.allowedLog.count info <;>
                simp [ht0, hu, hc, PMF.map_apply]
            · simp [ht0, hu]
        · simp [h01, h0]

/-- For every corruption set `C`, the flagged real and ideal unified handlers are identical until
`OracleComp.FlagBad`. -/
theorem unified_identicalUntilBad (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (unifiedStep F outBits κ C d k true))
      (OracleComp.withBadFlag (unifiedStep F outBits κ C d k false)) OracleComp.FlagBad := by
  have hwrap : ∀ {R : Type} (f : POPRFROValue → R) (roQ : POPRFROQuery F) (a : R)
      (s s' : POPRFUnifiedState F d),
      ((unifiedROStep F outBits κ C d k true roQ s).map fun (v, sb) => (f v, sb))
          (a, (s', false)) =
        ((unifiedROStep F outBits κ C d k false roQ s).map fun (v, sb) => (f v, sb))
          (a, (s', false)) := by
    intro R f roQ a s s'
    simp only [PMF.map_apply]
    refine tsum_congr fun ⟨v, s₁, b₁⟩ => ?_
    by_cases heq : (a, (s', false)) = (f v, (s₁, b₁))
    · rcases Prod.mk.inj heq with ⟨rfl, hsb⟩
      rcases Prod.mk.inj hsb with ⟨rfl, rfl⟩
      simp [unifiedROStep_good_eq]
    · simp [heq]
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q s a s' => ?_
  rcases q with ⟨i, x⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · by_cases hi : i ∈ C
    · simp [unifiedStep, hi]
    · by_cases h0 : i = 0
      · subst h0
        cases x with
        | serverEval info inp =>
          simp only [unifiedStep, hi, ↓reduceIte]
          refine map_pmf_false_congr _ _ _ a s' fun ⟨⟨m, h3'⟩, b3⟩ => ?_
          by_cases ht0 : (k + m == 0) = true
          · simp [ht0, PMF.pure_apply, PMF.bind_apply, PMF.map_apply]
          · simp [ht0]
        | params | publicKey | allow _ | eval _ _ | poll => simp [unifiedStep, hi]
      · simp [unifiedStep, hi, h0]
  · rfl
  · cases netQ with
    | readParams | readPK | registerPK _ | readBlinded | readResponse => rfl
    | deliverToServer info a0 =>
      simp only [unifiedStep]
      by_cases hallow : allowDeliverToServer F C d s.serverUsedLog s.allowedLog s.resp
          (s.pending.map fun p =>
            { info := p.1.info, blindedMsg := F.encode d (p.2 • F.generator d) }) info a0 = true
      · simp only [hallow, ↓reduceIte]
        refine map_pmf_false_congr _ _ _ a s' fun ⟨⟨m, h3'⟩, b3⟩ => ?_
        by_cases ht0 : (k + m == 0) = true
        · simp [ht0]
        · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
          refine map_pmf_false_congr _ _ _ a s' fun w => ?_
          cases s.hChal _ with
          | none => rfl
          | some cOld => simp [PMF.pure_apply, PMF.map_apply]
      · simp [hallow]
    | deliverToClient b π =>
      simp only [unifiedStep]
      cases hp : s.pending with
      | none => rfl
      | some p =>
        dsimp only
        by_cases hallow : allowDeliverToClient F C d s.committedKey s.resp p.1.info b π = true
        · simp only [hallow, ↓reduceIte]
          cases hpk : s.committedKey with
          | none => rfl
          | some pk =>
            dsimp only
            refine map_pmf_false_congr _ _ _ a s' fun ⟨⟨m, h3'⟩, b3⟩ => ?_
            by_cases htw : (tweakPKWord F d pk m.val == F.encode d 0) = true
            · simp [htw]
            · simp only [htw, Bool.false_eq_true, ↓reduceIte]
              refine map_pmf_false_congr _ _ _ a s' fun ⟨⟨cVal, hChal'⟩, bChal⟩ => ?_
              by_cases hchk : (cVal.val == π.challenge) = true
              · by_cases h0 : (0 : Fin 2) ∈ C
                · by_cases halt :
                    (F.encode d (((p.2 : ZMod (F.order d)) *
                      ((decodeDLogWord F d b).getD 1)⁻¹ - m) • F.generator d) == pk) = true
                  · simp [hchk, h0, halt]
                  · simp [hchk, h0, halt, PMF.map_apply]
                · simp [hchk, h0]
              · simp [hchk]
        · simp [hallow]
  · by_cases hi : i ∈ C
    · simpa only [unifiedStep, hi, ↓reduceIte] using
        hwrap (fun v => (.inr (.inr (.inl (some v))) :
          RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))) roQ a s s'
    · simp [unifiedStep, hi]
  · simpa only [unifiedStep] using
      hwrap (fun v => (.inr (.inr (.inr v)) :
        RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))) roQ a s s'


end Cslib.Crypto.Protocols.UC.POPRF

end
