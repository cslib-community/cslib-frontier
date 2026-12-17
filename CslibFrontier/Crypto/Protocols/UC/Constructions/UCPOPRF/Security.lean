/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.IdealUnified
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.RealUnified
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# UC Security Coupling and Concrete Corrupted-Server Soundness Bound for `3HashTDH` POPRF

This module combines the real-side (`RealUnified.lean`) and ideal-side (`Unified.lean`) flagged
couplings for `poprfReal`, `fpoprf`, and `poprfSim` in the call-bounded, pull-based,
static-corruption, programmable-RO UC framework to establish:

* `eval_exec_poprf_corruptBoth`: exact real/ideal UC execution equality when both server and client
  are corrupted (`0 ∈ C ∧ 1 ∈ C`, zero distinguishing advantage).
* `advantage_poprf_le_bad`: universal `IdenticalUntilBad` advantage bound across all four static
  corruption sets `C : Finset (Fin 2)` by `Game.succProbability` of the unified `FlagBad` event.
* `advantage_poprf_corruptServer_le` (and corollaries
  `advantage_poprf_corruptServer_le_of_queryBounded`,
  `advantage_poprf_corruptServer_le_of_order_ge`): concrete unconditional bound for any corrupted-
  server corruption set `0 ∈ C` (both `C = {0}` malicious server / honest client and `C = {0, 1}`):
  the client's private input `x` is hidden identically, and the only distinguishing event is a
  Fiat–Shamir Chaum–Pedersen DLEQ soundness forgery, bounded by `qChal / |G_d|` averaged over
  `d ← gen κ` (using `prob_isDLEQForgery_le_inv` and
  `ProbOracleComp.toOuterMeasure_runWith_le_of_good`).

## Honest scope note

These theorems are proved in the local typed pull-based static-corruption programmable-RO UC model
(`Cslib.Crypto.Protocols.UC.Execution`); no push-based UC theorem from Tyagi et al. (EUROCRYPT
2022) or RFC 9497 is claimed verbatim. Honest-server (`0 ∉ C`) computational reductions from
`FlagBad` to `3HashTDH` / one-more Gap-DH hardness (beyond the single-step zero-tweak
`prob_isZeroTweak_eq_inv` and DLEQ ZK collision `prob_zkCollision_le` bounds exported from
`Unified.lean`) are left for downstream work.

## Main definitions

* `Cslib.Crypto.Protocols.UC.POPRF.poprfChalCost`: query cost counting `deliverToClient` and
  `hashChal` random-oracle calls (`1` each, `0` for all other queries).

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.eval_exec_poprf_corruptBoth`
* `Cslib.Crypto.Protocols.UC.POPRF.advantage_poprf_le_bad`
* `Cslib.Crypto.Protocols.UC.POPRF.advantage_poprf_corruptServer_le`
* `Cslib.Crypto.Protocols.UC.POPRF.advantage_poprf_corruptServer_le_of_queryBounded`
* `Cslib.Crypto.Protocols.UC.POPRF.advantage_poprf_corruptServer_le_of_order_ge`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (`IdenticalUntilBad`).
* [D. Chaum, T. P. Pedersen, *Wallet Databases with Observers*][ChaumPedersen1992]
  (locator not verified): Chaum–Pedersen DLEQ special soundness.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution.
* RFC 9497 (Davidson, Faz-Hernandez, Sullivan, Wood, 2023, locator not verified): POPRF (`0x02`).
* Tyagi, Celi, Ristenpart, Sullivan, Tessaro, Wood, *A Fast and Simple Partially Oblivious PRF,
  with Applications*, EUROCRYPT 2022 (locator not verified): `3HashTDH` protocol.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Probability
open scoped ENNReal
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Exact both-corrupted equality and universal until-bad bound -/

/-- **Exact simulation when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`):** real and ideal
executions have the exact same output distribution with zero distinguishing advantage. -/
theorem eval_exec_poprf_corruptBoth (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 POPRFInput (POPRFOutput F.Desc) (POPRFRealNetQ F) (POPRFRealNetR F)
      AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 POPRFInput (POPRFOutput F.Desc) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (poprfReal F gen outBits) A C Z κ z).eval =
      (exec (fpoprf gen (poprfPKGen F) outBits).toProtocol
        (compSim (poprfSim F outBits) A) C Z κ z).eval := by
  rw [eval_exec_poprfReal_eq_realFn, eval_exec_poprfIdeal_eq_idealFn]
  congr 1; funext d; congr 1; funext k
  rw [eval_realFn_eq_unified, eval_idealFn_eq_unified]
  have hst : unifiedStep F outBits κ C d k true = unifiedStep F outBits κ C d k false := by
    funext q s
    exact unifiedStep_eq_of_corruptBoth F outBits κ h0 h1 d k q s
  rw [hst]

/-- **Universal bad-event advantage bound:** for every static corruption set `C : Finset (Fin 2)`,
the real-vs-ideal UC distinguishing advantage between `poprfReal` and `(fpoprf, poprfSim)` is
bounded by the probability that `FlagBad` fires in `withBadFlag (unifiedStep ... false)`. -/
theorem advantage_poprf_le_bad (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 POPRFInput (POPRFOutput F.Desc) (POPRFRealNetQ F) (POPRFRealNetR F)
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 POPRFInput (POPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (poprfReal F gen outBits) (fpoprf gen (poprfPKGen F) outBits).toProtocol A
      (compSim (poprfSim F outBits) A) C Z κ z ≤
      Game.succProbability ((gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ C d k false))
            (absorbAdversary C A Z κ z)
            ({ committedKey := if (0 : Fin 2) ∈ C then none
                               else some (F.encode d (k • F.generator d)) }, false)).map
            fun (_, (_, bad)) => bad) := by
  rw [advantage, eval_exec_poprfReal_eq_realFn, eval_exec_poprfIdeal_eq_idealFn]
  set P := absorbAdversary C A Z κ z
  have hbad : ∀ {α σ : Type} (μ : PMF (α × (σ × Bool))),
      μ.toOuterMeasure {x | OracleComp.FlagBad x.2} =
        (μ.map fun (_, (_, bad)) => bad) true := fun μ => by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact congrArg _ (Set.ext fun _ => by simp [OracleComp.FlagBad])
  refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun d => ?_
  refine Game.bind_apply_le_add_bind_apply _ _ _ _ true fun k => ?_
  rw [eval_realFn_eq_unified, eval_idealFn_eq_unified]
  have hiub := unified_identicalUntilBad F outBits κ C d k
  let s₀ : POPRFUnifiedState F d × Bool :=
    ({ committedKey := if (0 : Fin 2) ∈ C then none
                       else some (F.encode d (k • F.generator d)) }, false)
  have h1 := hiub.bind_apply_le P s₀ (PMF.pure ∘ Prod.fst) true
  have h2 := hiub.symm.bind_apply_le P s₀ (PMF.pure ∘ Prod.fst) true
  rw [hiub.bad_eq P s₀] at h1
  simpa only [PMF.bind_pure_comp, hbad] using And.intro h1 h2

/-! ### Concrete corrupted-server soundness & obliviousness bound (`0 ∈ C`) -/

/-- Query cost assigning `1` to `deliverToClient` and `hashChal` (corrupted-party or backdoor RO)
calls and `0` to all other queries. -/
@[expose] def poprfChalCost (F : DecodablePrimeOrderGroupFamily) :
    (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F) → ℕ
  | .inr (.inr (.inl (.deliverToClient _ _))) => 1
  | .inr (.inr (.inr (.inl (_, .hashChal _ _ _ _ _ _)))) => 1
  | .inr (.inr (.inr (.inr (.hashChal _ _ _ _ _ _)))) => 1
  | _ => 0

/-- Good-state invariant under corrupted server (`0 ∈ C ∧ 1 ∉ C`): the bad flag is `false`, any
committed public key is a valid group encoding, and no cached `H_chal` reply satisfies
`isDLEQForgery`. -/
private def CorruptServerGood (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : POPRFUnifiedState F d × Bool) : Prop :=
  st.2 = false ∧
  (∀ pk, st.1.committedKey = some pk → F.isElem (d, pk) = true) ∧
  (∀ ck c, st.1.hChal ck = some c → ¬isDLEQForgery F d ck c)

private theorem isDLEQForgery_of_deliverClient_mismatch (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {pk b : List Bool} {rSim : (ZMod (F.order d))ˣ} {m cVal : ZMod (F.order d)}
    {π : DLEQProof} (hpk : F.isElem (d, pk) = true) (hb : F.isElem (d, b) = true)
    (hbnz : b ≠ F.encode d 0) (hresp_lt : π.response < F.order d)
    (hchk : cVal.val = π.challenge)
    (halt : F.encode d
      (((rSim : ZMod (F.order d)) * ((decodeDLogWord F d b).getD 1)⁻¹ - m) • F.generator d) ≠ pk) :
    let tweakedPK := tweakPKWord F d pk m.val
    let a := F.encode d (rSim • F.generator d)
    let ck : HChalKey :=
      { tweakedPK := tweakedPK, evalElem := b, blindedElem := a,
        t1 := dleqRecomputeT1 F d tweakedPK π, t2 := dleqRecomputeT2 F d b a π }
    isDLEQForgery F d ck cVal := by
  obtain ⟨PK, hpkDec, hpkEnc⟩ := F.exists_decode_eq_some_of_isElem hpk
  obtain ⟨B, hbDec, hbEnc⟩ := F.exists_decode_eq_some_of_isElem hb
  let pk0 := decodeDLog F d PK
  let b0 := decodeDLog F d B
  have hpkEq : pk = F.encode d (pk0 • F.generator d) := by
    rw [← hpkEnc, decodeDLog_spec F d PK]
  have hbEq : b = F.encode d (b0 • F.generator d) := by
    rw [← hbEnc, decodeDLog_spec F d B]
  have hb0Dec : decodeDLogWord F d b = some b0 := by
    simp [decodeDLogWord, hbDec, b0]
  have hb0Ne : b0 ≠ 0 := by
    intro hz; apply hbnz; rw [hbEq, hz, zero_smul]
  have htwEq : tweakPKWord F d pk m.val = F.encode d ((pk0 + m) • F.generator d) := by
    rw [hpkEq, tweakPKWord_encode, ZMod.natCast_zmod_val]
  have hne : (pk0 + m) * b0 ≠ (rSim : ZMod (F.order d)) := by
    intro heq
    apply halt
    rw [hb0Dec, Option.getD_some, hpkEq]
    have hpk0 : (rSim : ZMod (F.order d)) * b0⁻¹ - m = pk0 := by
      have h1 : pk0 + m = (rSim : ZMod (F.order d)) * b0⁻¹ := by
        rw [← heq, mul_assoc, mul_inv_cancel₀ hb0Ne, mul_one]
      linear_combination -h1
    rw [hpk0]
  let s : ZMod (F.order d) := (π.response : ZMod (F.order d))
  have hsVal : s.val = π.response := ZMod.val_natCast_of_lt hresp_lt
  have hπEq : ({ challenge := cVal.val, response := s.val } : DLEQProof) = π := by
    cases π; simp only [DLEQProof.mk.injEq]; exact ⟨hchk, hsVal⟩
  exact ⟨⟨pk0 + m, b0, rSim, htwEq, hbEq, rfl, hne⟩, ⟨s, by rw [hπEq], by rw [hπEq]⟩⟩

private theorem stepH3Flagged_corruptServer_eq (F : DecodablePrimeOrderGroupFamily)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (d : F.Desc) (k : ZMod (F.order d))
    (info : List Bool) (h3 : List Bool → Option (ZMod (F.order d))) :
    stepH3Flagged F C d k info h3 = (stepH3Fn F d info h3).map fun p => (p, false) := by
  classical
  have hn : ¬((0 : Fin 2) ∉ C) := fun h => h h0
  cases h : h3 info with
  | some m => simp [stepH3Flagged, stepH3Fn, RandomOracle.answer_of_some _ _ _ _ h, h]
  | none =>
    simp [stepH3Flagged, stepH3Fn, RandomOracle.answer_of_none _ _ _ h, h, hn, PMF.map_comp,
      Function.comp_def]

private theorem toOuterMeasure_bind_eq_zero_of_support {α β : Type} (μ : PMF α)
    (f : α → PMF β) (S : Set β) (h : ∀ a ∈ μ.support, (f a).toOuterMeasure S = 0) :
    (μ.bind f).toOuterMeasure S = 0 := by
  rw [PMF.toOuterMeasure_bind_apply]
  exact tsum_eq_zero_iff.mpr fun a => by
    by_cases ha : μ a = 0
    · simp [ha]
    · rw [h a ((PMF.mem_support_iff μ a).mpr ha), mul_zero]

private theorem toOuterMeasure_map_eq_zero_of_support {α β : Type} (μ : PMF α) (f : α → β)
    (P : β → Prop) (h : ∀ a ∈ μ.support, ¬P (f a)) :
    (μ.map f).toOuterMeasure {x | P x} = 0 := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  exact fun a ha hfa => h a ha hfa

private theorem corruptServer_hChal_step_le (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (ck : HChalKey) {s : POPRFUnifiedState F d}
    (hgood : CorruptServerGood F d (s, false))
    {α : Type} (cont : ((ZMod (F.order d) × (HChalKey → Option (ZMod (F.order d)))) × Bool) →
      PMF (α × (POPRFUnifiedState F d × Bool)))
    (hcontGood : ∀ c hc, (∀ ck' c', hc ck' = some c' → ¬isDLEQForgery F d ck' c') →
      ¬isDLEQForgery F d ck c →
      (cont ((c, hc), false)).toOuterMeasure {r | ¬CorruptServerGood F d r.2} = 0) :
    ((stepHChalFlagged F C d ck s.hChal).bind cont).toOuterMeasure
        {r | ¬CorruptServerGood F d r.2} ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  cases hc : s.hChal ck with
  | some cOld =>
    simp only [stepHChalFlagged, hc, PMF.pure_bind]
    rw [hcontGood cOld s.hChal hgood.2.2 (hgood.2.2 ck cOld hc)]
    exact zero_le
  | none =>
    simp only [stepHChalFlagged, hc, PMF.bind_map, Function.comp_def, PMF.toOuterMeasure_bind_apply]
    have hle : ∀ c : ZMod (F.order d),
        (PMF.uniformOfFintype (ZMod (F.order d))) c *
          (cont ((c, Function.update s.hChal ck (some c)),
            decide ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ isDLEQForgery F d ck c))).toOuterMeasure
            {r | ¬CorruptServerGood F d r.2} ≤
        ({c | isDLEQForgery F d ck c} : Set (ZMod (F.order d))).indicator
          (PMF.uniformOfFintype (ZMod (F.order d))) c := fun c => by
      by_cases hfg : isDLEQForgery F d ck c
      · simp only [Set.indicator, Set.mem_ofPred_eq, hfg, ↓reduceIte]
        have hle1 : (cont ((c, Function.update s.hChal ck (some c)),
            decide ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ isDLEQForgery F d ck c))).toOuterMeasure
            {r | ¬CorruptServerGood F d r.2} ≤ 1 := by
          rw [PMF.toOuterMeasure_apply]
          exact (tsum_le_tsum (Set.indicator_le_self' fun _ _ => zero_le)).trans_eq
            (PMF.tsum_coe _)
        exact mul_le_of_le_one_right zero_le (by simpa only [hfg] using hle1)
      · simp only [Set.indicator, Set.mem_ofPred_eq, hfg, ↓reduceIte, and_false, decide_false]
        have hupd : ∀ ck' c', Function.update s.hChal ck (some c) ck' = some c' →
            ¬isDLEQForgery F d ck' c' := by
          intro ck' c' h'
          by_cases hck : ck' = ck
          · subst hck; simp only [Function.update_self, Option.some.injEq] at h'
            subst h'; exact hfg
          · rw [Function.update_of_ne hck] at h'; exact hgood.2.2 ck' c' h'
        rw [hcontGood c _ hupd hfg, mul_zero]
    calc
      ∑' c, (PMF.uniformOfFintype (ZMod (F.order d))) c * _
          ≤ ∑' c, ({c | isDLEQForgery F d ck c} : Set (ZMod (F.order d))).indicator
              (PMF.uniformOfFintype (ZMod (F.order d))) c := tsum_le_tsum hle
      _ = (PMF.uniformOfFintype (ZMod (F.order d))).toOuterMeasure
            {c | isDLEQForgery F d ck c} := by
        rw [PMF.toOuterMeasure_apply]
      _ ≤ (F.order d : ℝ≥0∞)⁻¹ := prob_isDLEQForgery_le_inv F d ck

private theorem corruptServer_roStep_le (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (d : F.Desc) (k : ZMod (F.order d)) (roQ : POPRFROQuery F) (s : POPRFUnifiedState F d)
    (hgood : CorruptServerGood F d (s, false)) :
    (unifiedROStep F outBits κ C d k false roQ s).toOuterMeasure
        {r | ¬CorruptServerGood F d r.2} ≤
      ((match roQ with | .hashChal _ _ _ _ _ _ => 1 | _ => 0 : ℕ) : ℝ≥0∞) *
        (F.order d : ℝ≥0∞)⁻¹ := by
  have hkeep : ∀ (s' : POPRFUnifiedState F d),
      s'.committedKey = s.committedKey → s'.hChal = s.hChal → CorruptServerGood F d (s', false) :=
    fun s' hck hch => ⟨rfl, fun pk hp => hgood.2.1 pk (hck ▸ hp),
      fun ck c hc => hgood.2.2 ck c (hch ▸ hc)⟩
  cases roQ with
  | hashGroup d' x =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · simp only [unifiedROStep, hdd, ↓reduceIte, Nat.cast_zero, zero_mul]
      exact (toOuterMeasure_map_eq_zero_of_support _ _ _ fun _ _ h => h (hkeep _ rfl rfl)).le
    · simp only [unifiedROStep, hdd, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul]
      exact (toOuterMeasure_map_eq_zero_of_support _ _ _ fun _ _ h => h (hkeep _ rfl rfl)).le
  | hashInfo d' info =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · simp only [unifiedROStep, hdd, ↓reduceIte, stepH3Flagged_corruptServer_eq F h0,
        PMF.map_comp, Function.comp_def, Nat.cast_zero, zero_mul]
      exact (toOuterMeasure_map_eq_zero_of_support _ _ _ fun _ _ h => h (hkeep _ rfl rfl)).le
    · simp only [unifiedROStep, hdd, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul]
      exact (toOuterMeasure_map_eq_zero_of_support _ _ _ fun _ _ h => h (hkeep _ rfl rfl)).le
  | hashChal d' y b a t1 t2 =>
    simp only [Nat.cast_one, one_mul]
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · simp only [unifiedROStep, hdd, ↓reduceIte]
      have hbind : ((stepHChalFlagged F C d
            { tweakedPK := y, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 } s.hChal).map
          fun x => (POPRFROValue.scalar x.1.1.val, ({ s with hChal := x.1.2 }, x.2))) =
          (stepHChalFlagged F C d
            { tweakedPK := y, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 } s.hChal).bind
          fun x => PMF.pure (POPRFROValue.scalar x.1.1.val, ({ s with hChal := x.1.2 }, x.2)) :=
        (PMF.bind_pure_comp _ _).symm
      rw [hbind]
      refine corruptServer_hChal_step_le F C d _ hgood
        (fun x => PMF.pure (POPRFROValue.scalar x.1.1.val, ({ s with hChal := x.1.2 }, x.2)))
        fun c hc hhc _ => ?_
      rw [PMF.toOuterMeasure_pure_apply]
      have hg : CorruptServerGood F d ({ s with hChal := hc }, false) :=
        ⟨rfl, hgood.2.1, hhc⟩
      simp [hg]
    · simp only [unifiedROStep, hdd, Bool.false_eq_true, ↓reduceIte]
      rw [toOuterMeasure_map_eq_zero_of_support _ _ _ fun _ _ h => h (hkeep _ rfl rfl)]
      exact zero_le
  | hashOut x info u =>
    simp only [unifiedROStep, Nat.cast_zero, zero_mul]
    cases s.h2 { input := x, info := info, elem := u } with
    | some _ => simp [PMF.toOuterMeasure_pure_apply, hgood]
    | none =>
      simp only [h0, h1, not_false_eq_true, and_self, ↓reduceIte]
      cases decodeDLogWord F d u with
      | none =>
        exact (toOuterMeasure_map_eq_zero_of_support _ _ _ fun _ _ h => h (hkeep _ rfl rfl)).le
      | some u0 =>
        by_cases hu0 : (u0 == 0) = true
        · simp only [hu0, ↓reduceIte]
          exact (toOuterMeasure_map_eq_zero_of_support _ _ _ fun _ _ h => h (hkeep _ rfl rfl)).le
        · simp only [hu0, Bool.false_eq_true, ↓reduceIte]
          refine (toOuterMeasure_bind_eq_zero_of_support _ _ _ fun _ _ => ?_).le
          rw [stepH3Flagged_corruptServer_eq F h0, PMF.bind_map]
          refine toOuterMeasure_bind_eq_zero_of_support _ _ _ fun _ _ => ?_
          exact toOuterMeasure_map_eq_zero_of_support _ _ _ fun _ _ h => h (hkeep _ rfl rfl)

private theorem corruptServer_deliverClient_le (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (d : F.Desc) (k : ZMod (F.order d)) (b : List Bool) (π : DLEQProof)
    (s : POPRFUnifiedState F d) (hgood : CorruptServerGood F d (s, false)) :
    (unifiedStep F outBits κ C d k false (.inr (.inr (.inl (.deliverToClient b π))))
        s).toOuterMeasure {r | ¬CorruptServerGood F d r.2} ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  have hkeep : ∀ (s' : POPRFUnifiedState F d),
      s'.committedKey = s.committedKey →
      (∀ ck c, s'.hChal ck = some c → ¬isDLEQForgery F d ck c) →
      CorruptServerGood F d (s', false) :=
    fun s' hck hch => ⟨rfl, fun pk hp => hgood.2.1 pk (hck ▸ hp), hch⟩
  simp only [unifiedStep]
  cases hp : s.pending with
  | none => simp [PMF.toOuterMeasure_pure_apply, hgood]
  | some p =>
    rcases p with ⟨pend, rSim⟩
    by_cases hallow : allowDeliverToClient F C d s.committedKey s.resp pend.info b π = true
    · simp only [hallow, ↓reduceIte]
      cases hpk : s.committedKey with
      | none => simp [PMF.toOuterMeasure_pure_apply, hgood]
      | some pk =>
        have hpkElem : F.isElem (d, pk) = true := hgood.2.1 pk hpk
        have hallow' := hallow
        simp only [allowDeliverToClient, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hallow'
        have hbElem : F.isElem (d, b) = true := hallow'.1.1.1.2
        have hbnz : b ≠ F.encode d 0 := hallow'.1.1.2
        have hresp_lt : π.response < F.order d := hallow'.2
        dsimp only
        rw [stepH3Flagged_corruptServer_eq F h0, PMF.bind_map, PMF.toOuterMeasure_bind_apply]
        refine (tsum_le_tsum
          (g := fun p3 => (stepH3Fn F d pend.info s.h3) p3 * (F.order d : ℝ≥0∞)⁻¹)
          fun p3 => ?_).trans_eq ?_
        · change _ ≤ (stepH3Fn F d pend.info s.h3) p3 * (F.order d : ℝ≥0∞)⁻¹
          gcongr
          rcases p3 with ⟨m, h3'⟩
          dsimp only [Function.comp_def]
          by_cases htw : (tweakPKWord F d pk m.val == F.encode d 0) = true
          · simp only [htw, ↓reduceIte, PMF.toOuterMeasure_pure_apply]
            have hg : CorruptServerGood F d
                ({ s with committedKey := some pk, pending := some (pend, rSim), h3 := h3' },
                  false) := hkeep _ hpk.symm hgood.2.2
            simp only [Set.mem_ofPred_eq, hg, not_true_eq_false, ↓reduceIte]
            exact zero_le
          · simp only [htw, Bool.false_eq_true, ↓reduceIte]
            refine corruptServer_hChal_step_le F C d _ hgood _ fun cVal hChal' hhc hnoF => ?_
            dsimp only
            by_cases hchk : (cVal.val == π.challenge) = true
            · have hchkEq : cVal.val = π.challenge := beq_iff_eq.mp hchk
              have haltEq : F.encode d
                  (((rSim : ZMod (F.order d)) * ((decodeDLogWord F d b).getD 1)⁻¹ - m) •
                    F.generator d) = pk := by
                by_contra hne
                exact hnoF (isDLEQForgery_of_deliverClient_mismatch F d hpkElem hbElem hbnz
                  hresp_lt hchkEq hne)
              simp only [hchk, h0, haltEq, beq_self_eq_true, ↓reduceIte, Bool.or_false]
              exact toOuterMeasure_map_eq_zero_of_support _ _ _ fun _ _ h =>
                h (hkeep _ hpk.symm hhc)
            · simp only [hchk, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
                PMF.toOuterMeasure_pure_apply]
              have hg : CorruptServerGood F d
                  ({ s with
                    committedKey := some pk, pending := some (pend, rSim),
                    h3 := h3', hChal := hChal' }, false) := hkeep _ hpk.symm hhc
              simp only [Set.mem_ofPred_eq, hg, not_true_eq_false, ↓reduceIte]
        · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · simp [hallow, PMF.toOuterMeasure_pure_apply, hgood]

private theorem corruptServer_flagBad_le (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (d : F.Desc) (k : ZMod (F.order d)) {α : Type} (P : ProbOracleComp (POPRFExecSpec F) α)
    {qChal : ℕ} (hq : P.IsCostBounded (Sum.elim (fun _ => 0) (poprfChalCost F)) qChal) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ C d k false)) P
        ({ committedKey := none }, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
      (qChal : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
  let h := OracleComp.withBadFlag (unifiedStep F outBits κ C d k false)
  have hle := ProbOracleComp.toOuterMeasure_runWith_le_of_good h h (CorruptServerGood F d)
    {x | OracleComp.FlagBad x.2} ∅ (poprfChalCost F) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    qChal 0 (F.order d : ℝ≥0∞)⁻¹ 0
    (fun ⟨_, ⟨_, b⟩⟩ hg hbad => by
      simp [CorruptServerGood] at hg; simp [OracleComp.FlagBad, hg.1] at hbad)
    (fun _ _ _ _ _ => le_rfl)
    (fun q ⟨s, b⟩ hg _ _ => by
      have hb : b = false := hg.1
      subst hb
      simp only [h, OracleComp.withBadFlag_false, Nat.cast_zero, zero_mul, add_zero]
      rcases q with ⟨i, x⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
      · simp only [poprfChalCost, Nat.cast_zero, zero_mul, unifiedStep]
        by_cases hi : i ∈ C
        · simp [hi, PMF.toOuterMeasure_pure_apply, hg]
        · have hi0 : i ≠ 0 := fun heq => hi (heq ▸ h0)
          simp only [hi, hi0, ↓reduceIte]
          cases x with
          | params | publicKey | poll | serverEval _ _ | allow _ =>
            simp [PMF.toOuterMeasure_pure_apply, hg]
          | eval info inp =>
            cases s.pending with
            | some _ => simp [PMF.toOuterMeasure_pure_apply, hg]
            | none =>
              refine (toOuterMeasure_bind_eq_zero_of_support _ _ _ fun _ _ => ?_).le
              exact toOuterMeasure_map_eq_zero_of_support _ _ _ fun _ _ h =>
                h ⟨rfl, hg.2.1, hg.2.2⟩
      · simp [poprfChalCost, unifiedStep, PMF.toOuterMeasure_pure_apply, hg]
      · cases netQ with
        | readParams | readPK | readBlinded | readResponse =>
          simp [poprfChalCost, unifiedStep, PMF.toOuterMeasure_pure_apply, hg]
        | registerPK pk =>
          simp only [poprfChalCost, Nat.cast_zero, zero_mul, unifiedStep]
          by_cases hreg :
              (decide ((0 : Fin 2) ∈ C) && s.committedKey.isNone && F.isElem (d, pk)) = true
          · have hpkE : F.isElem (d, pk) = true := by
              simp only [Bool.and_eq_true] at hreg; exact hreg.2
            simp only [hreg, ↓reduceIte, PMF.toOuterMeasure_pure_apply]
            have hg' : CorruptServerGood F d ({ s with committedKey := some pk }, false) :=
              ⟨rfl, fun pk' hp => by cases hp; exact hpkE, hg.2.2⟩
            simp [hg']
          · simp [hreg, PMF.toOuterMeasure_pure_apply, hg]
        | deliverToServer info a =>
          have hall : allowDeliverToServer F C d s.serverUsedLog s.allowedLog s.resp
              (s.pending.map fun p =>
                { info := p.1.info, blindedMsg := F.encode d (p.2 • F.generator d) })
              info a = false := by
            simp [allowDeliverToServer, h0]
          simp [poprfChalCost, unifiedStep, hall, PMF.toOuterMeasure_pure_apply, hg]
        | deliverToClient b π =>
          simp only [poprfChalCost, Nat.cast_one, one_mul]
          exact corruptServer_deliverClient_le F outBits κ h0 d k b π s hg
      · by_cases hi : i ∈ C
        · simp only [unifiedStep, hi, ↓reduceIte, PMF.toOuterMeasure_map_apply]
          have hset : ((fun x : POPRFROValue × (POPRFUnifiedState F d × Bool) =>
              ((.inr (.inr (.inl (some x.1))) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)),
                x.2)) ⁻¹' {r | ¬CorruptServerGood F d r.2}) = {r | ¬CorruptServerGood F d r.2} :=
            rfl
          rw [hset]
          have hcost : poprfChalCost F (.inr (.inr (.inr (.inl (i, roQ))))) =
              match roQ with | .hashChal _ _ _ _ _ _ => 1 | _ => 0 := by cases roQ <;> rfl
          rw [hcost]
          cases roQ <;> exact corruptServer_roStep_le F outBits κ h0 h1 d k _ s hg
        · simp [unifiedStep, hi, PMF.toOuterMeasure_pure_apply, hg]
      · simp only [unifiedStep, PMF.toOuterMeasure_map_apply]
        have hset : ((fun x : POPRFROValue × (POPRFUnifiedState F d × Bool) =>
            ((.inr (.inr (.inr x.1)) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)),
              x.2)) ⁻¹' {r | ¬CorruptServerGood F d r.2}) = {r | ¬CorruptServerGood F d r.2} :=
          rfl
        rw [hset]
        have hcost : poprfChalCost F (.inr (.inr (.inr (.inr roQ)))) =
            match roQ with | .hashChal _ _ _ _ _ _ => 1 | _ => 0 := by cases roQ <;> rfl
        rw [hcost]
        cases roQ <;> exact corruptServer_roStep_le F outBits κ h0 h1 d k _ s hg)
    (fun _ _ _ _ _ _ => ⟨by omega, by omega⟩)
    hq (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) P)
    (s := ({ committedKey := none }, false))
    ⟨rfl, fun _ h => (by cases h), fun _ _ h => (by cases h)⟩ (by omega) (by omega)
  simpa using hle

/-- **Concrete corrupted-server soundness & obliviousness bound (`0 ∈ C`):** for any corrupted-
server corruption set `0 ∈ C` (covering both `C = {0}` malicious server / honest client and
`C = {0, 1}`), if the combined adversary-environment `absorbAdversary C A Z κ z` makes at most
`qChal` `deliverToClient`/`hashChal` queries, then its real-vs-ideal UC distinguishing advantage is
bounded unconditionally by `𝔼_{d ← gen κ}[qChal / |G_d|]`. -/
theorem advantage_poprf_corruptServer_le (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 POPRFInput (POPRFOutput F.Desc) (POPRFRealNetQ F) (POPRFRealNetR F)
      AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 POPRFInput (POPRFOutput F.Desc) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {qChal : ℕ}
    (hq : (absorbAdversary C A Z κ z).IsCostBounded
      (Sum.elim (fun _ => 0) (poprfChalCost F)) qChal) :
    (advantage (poprfReal F gen outBits) (fpoprf gen (poprfPKGen F) outBits).toProtocol A
        (compSim (poprfSim F outBits) A) C Z κ z : ℝ≥0∞) ≤
      ∑' d, (gen κ).eval d * ((qChal : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [advantage, eval_exec_poprf_corruptBoth F gen outBits A h0 h1 Z κ z]
    simp
  · refine (ENNReal.coe_le_coe.mpr (advantage_poprf_le_bad F gen outBits A C Z κ z)).trans ?_
    rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    simp only [h0, ↓reduceIte, PMF.bind_apply]
    refine tsum_le_tsum fun d => ?_
    gcongr
    refine (tsum_le_tsum
      (g := fun k => (PMF.uniformOfFintype (ZMod (F.order d))) k *
        ((qChal : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹))
      fun k => ?_).trans_eq ?_
    · change (PMF.uniformOfFintype (ZMod (F.order d))) k * _ ≤
        (PMF.uniformOfFintype (ZMod (F.order d))) k * ((qChal : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹)
      gcongr
      have hbad : ((ProbOracleComp.runWith
            (OracleComp.withBadFlag (unifiedStep F outBits κ C d k false))
            (absorbAdversary C A Z κ z) ({ committedKey := none }, false)).map
            fun (_, (_, bad)) => bad) true =
          (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ C d k false))
            (absorbAdversary C A Z κ z) ({ committedKey := none }, false)).toOuterMeasure
            {x | OracleComp.FlagBad x.2} := by
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        exact congrArg _ (Set.ext fun _ => by simp [OracleComp.FlagBad])
      rw [hbad]
      exact corruptServer_flagBad_le F outBits κ h0 h1 d k _ hq
    · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Corrupted-server soundness & obliviousness bound from a total query budget `IsQueryBounded`. -/
theorem advantage_poprf_corruptServer_le_of_queryBounded (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 POPRFInput (POPRFOutput F.Desc) (POPRFRealNetQ F) (POPRFRealNetR F)
      AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 POPRFInput (POPRFOutput F.Desc) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {qTot : ℕ} (hq : (absorbAdversary C A Z κ z).IsQueryBounded qTot) :
    (advantage (poprfReal F gen outBits) (fpoprf gen (poprfPKGen F) outBits).toProtocol A
        (compSim (poprfSim F outBits) A) C Z κ z : ℝ≥0∞) ≤
      ∑' d, (gen κ).eval d * ((qTot : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) := by
  refine advantage_poprf_corruptServer_le F gen outBits A h0 Z κ z (hq.of_le fun q => ?_)
  rcases q with _ | (⟨_, _⟩ | (⟨_, _⟩ | (netQ | (⟨_, roQ⟩ | roQ))))
  · exact le_rfl
  · simp [poprfChalCost]
  · simp [poprfChalCost]
  · cases netQ <;> simp [poprfChalCost]
  · cases roQ <;> simp [poprfChalCost]
  · cases roQ <;> simp [poprfChalCost]

/-- Uniform scalar corollary of `advantage_poprf_corruptServer_le`: when every group sampled by
`gen κ` has order at least `qMin`, the corrupted-server advantage is at most `qChal / qMin`. -/
theorem advantage_poprf_corruptServer_le_of_order_ge (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 POPRFInput (POPRFOutput F.Desc) (POPRFRealNetQ F) (POPRFRealNetR F)
      AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 POPRFInput (POPRFOutput F.Desc) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {qChal qMin : ℕ}
    (hq : (absorbAdversary C A Z κ z).IsCostBounded
      (Sum.elim (fun _ => 0) (poprfChalCost F)) qChal)
    (hord : ∀ d ∈ (gen κ).eval.support, qMin ≤ F.order d) :
    (advantage (poprfReal F gen outBits) (fpoprf gen (poprfPKGen F) outBits).toProtocol A
        (compSim (poprfSim F outBits) A) C Z κ z : ℝ≥0∞) ≤
      (qChal : ℝ≥0∞) * (qMin : ℝ≥0∞)⁻¹ := by
  refine (advantage_poprf_corruptServer_le F gen outBits A h0 Z κ z hq).trans ?_
  calc
    ∑' d, (gen κ).eval d * ((qChal : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹)
        ≤ ∑' d, (gen κ).eval d * ((qChal : ℝ≥0∞) * (qMin : ℝ≥0∞)⁻¹) := by
          refine tsum_le_tsum fun d => ?_
          by_cases hd : (gen κ).eval d = 0
          · simp [hd]
          · gcongr
            exact hord d ((PMF.mem_support_iff _ d).mpr hd)
    _ = (qChal : ℝ≥0∞) * (qMin : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Cslib.Crypto.Protocols.UC.POPRF

end
