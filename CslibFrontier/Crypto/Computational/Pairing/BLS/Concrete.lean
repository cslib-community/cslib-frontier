/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete security and attack witnesses for BLS signatures

Concrete finite-resource packagings (`Game.SuccWithin`), conditional Coron banked co-CDH reduction
steps, native-to-typed decoding steps, asymptotic bridges, and explicit forgery witnesses for
Boneh–Lynn–Shacham (BLS) signatures, building on
`CslibFrontier/Crypto/Computational/Pairing/BLS.lean` and
`CslibFrontier/Crypto/Computational/Pairing/BLSSecurity.lean`.

All concrete `Game.SuccWithin` transfers and attack witnesses in this module are original library
packagings/witnesses (not registered theorem endpoints of [BonehShoup2023]):

* The conditional reduction steps (`*_of_coCdh_reduction_within`, `*_of_typed_reduction_within`)
  wrap the general-`Qs` banked Coron bound (`BLS.lean`,
  `succProbability_eufCmaGame_blsTypedROMScheme_le`) and native-to-typed decoding bound
  (`BLSSecurity.lean`, `succProbability_eufCmaGame_blsNativeROMScheme_le`) through
  `Game.SuccWithin.of_reduction` with an explicit `mapRes` resource translator; caller-supplied
  `WithinAdv` / `WithinTyped` admissibility is a class-(iv) hypothesis with no runtime or
  description-size certificate (#4088, #5285, #5293).
* The exact `0`-query win probability (`succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_eq`)
  and `= 1` forgery witnesses (`succProbability_blsZeroKeyEufCmaGame_eq_one`,
  `succProbability_blsRogueKeyGame_eq_one`, `succProbability_blsFixedHashScheme_collapsed_eq_one`)
  are unconditional game-level identities.

## Main definitions

* `Cslib.Crypto.PairingGroupFamily.blsTypedEufCmaGame`,
  `Cslib.Crypto.PairingGroupFamily.blsTypedSufCmaGame`: setup-lifted typed BLS games.
* `Cslib.Crypto.PairingGroupFamily.BLSTypedProbForger`,
  `Cslib.Crypto.PairingGroupFamily.BLSTypedProbForger.toForger`,
  `Cslib.Crypto.PairingGroupFamily.BLSTypedProbForger.toBankedCoCDHAdversary`: typed `ProbComp`
  forger record and explicit banked Coron co-CDH adversary wrapping `blsBankedReduction`.
* `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeEufCmaGame`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeSufCmaGame`,
  `Cslib.Crypto.DecodablePairingGroupFamily.BLSNativeProbForger`,
  `Cslib.Crypto.DecodablePairingGroupFamily.BLSNativeProbForger.toForger`,
  `Cslib.Crypto.DecodablePairingGroupFamily.BLSNativeProbForger.toTyped`: setup-lifted native
  word-level BLS games and forger adapter delegating to `blsDecodedForger`.
* `Cslib.Crypto.PairingGroupFamily.blsZeroSigForger`,
  `Cslib.Crypto.PairingGroupFamily.blsZeroKeyEufCmaGame`,
  `Cslib.Crypto.PairingGroupFamily.blsNaiveAggregateVerify`,
  `Cslib.Crypto.PairingGroupFamily.BLSRogueKeyAdversary`,
  `Cslib.Crypto.PairingGroupFamily.blsRogueKeyGame`,
  `Cslib.Crypto.PairingGroupFamily.blsRogueKeyAttack`,
  `Cslib.Crypto.PairingGroupFamily.blsFixedHashScheme`,
  `Cslib.Crypto.PairingGroupFamily.blsCollapsedHashForger`: concrete lower-bound and `= 1` forgery
  witnesses (including naive same-message aggregate verification without proofs of possession).

## Main results

* `Cslib.Crypto.PairingGroupFamily.blsTyped_sufCma_succWithin_iff_eufCma_succWithin`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNative_sufCma_succWithin_iff_eufCma_succWithin`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeGame_sufCma_succWithin_iff_eufCma`:
  concrete SUF-CMA / EUF-CMA equivalences over arbitrary `{Within}`.
* `Cslib.Crypto.PairingGroupFamily.succProbability_blsTypedROMScheme_banked_le`: concrete
  pointwise banked Coron co-CDH bound for `BLSTypedProbForger`.
* `Cslib.Crypto.PairingGroupFamily.blsTypedEufCma_succWithin_of_coCdh_reduction_within`,
  `Cslib.Crypto.PairingGroupFamily.blsTypedSufCma_succWithin_of_coCdh_reduction_within`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeEufCma_succWithin_of_typed_reduction_within`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeSufCma_succWithin_of_typed_reduction_within`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeEufCma_succWithin_of_coCdh_reduction_within`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeSufCma_succWithin_of_coCdh_reduction_within`:
  conditional concrete reduction steps with `mapRes` and `(68 / 25) * (maxQs + 1)` Coron loss (plus
  `1 / 2 ^ n` key-sampling loss for native schemes).
* `Cslib.Crypto.PrimeOrderGroupFamily.coCdh_of_succWithin`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNative_eufCma_of_coCdh_succWithin`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNative_sufCma_of_coCdh_succWithin`: concrete-to-
  asymptotic recovery of `CoCDH`, `EUFCMA`, and `SUFCMA`.
* `Cslib.Crypto.PairingGroupFamily.callBounded_blsZeroSigForger`,
  `Cslib.Crypto.PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_eq`:
  exact `(2 * q - 1) / q ^ 2` win probability for the `0`-query zero-signature guesser.
* `Cslib.Crypto.PairingGroupFamily.succProbability_blsZeroKeyEufCmaGame_eq_one`,
  `Cslib.Crypto.PairingGroupFamily.blsNaiveAggregateVerify_honest_eq_true`,
  `Cslib.Crypto.PairingGroupFamily.succProbability_blsRogueKeyGame_eq_one`,
  `Cslib.Crypto.PairingGroupFamily.succProbability_blsFixedHashScheme_collapsed_eq_one`:
  honest same-message aggregation verification and exact `= 1` forgery witnesses.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5.1 (pp. 627–629): background on BLS signatures and
  Coron's co-CDH reduction (formalized in `BLS.lean` and `BLSSecurity.lean`).
-/

public section

namespace Cslib.Crypto

open Probability
open scoped ENNReal NNReal

namespace PrimeOrderGroupFamily

/-- Recover asymptotic `F.CoCDH C setup` from any concrete `Game.SuccWithin` bound on
`F.coCdhGame C setup` along negligible schedules covering every uniform strict-PPT adversary.

Caveat (#5285): for computational security, instantiating `Within` with a time predicate must
bound encoded description size so that `(h, hsched, hneg)` is non-vacuously satisfiable. -/
theorem coCdh_of_succWithin {F : PrimeOrderGroupFamily} {C : F.Companion}
    {setup : ℕ → PMF F.Desc} {Resource : Type*}
    {Within : ℕ → Resource → F.CoCDHAdversary C → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.SuccWithin (F.coCdhGame C setup) Within ε)
    (hsched : ∀ A : F.CoCDHAdversary C, A.IsPPT →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    F.CoCDH C setup :=
  (h.indistinguishable_pure_false PolyResource hsched hneg).negligible_succProbability

end PrimeOrderGroupFamily

namespace PairingGroupFamily

open Protocols.ROMSignature

/-- Setup-lifted EUF-CMA game for the typed BLS scheme `P.blsTypedROMScheme`. -/
@[expose] noncomputable def blsTypedEufCmaGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) : Game :=
  (setup n).bind fun d => eufCmaGame (P.blsTypedROMScheme d) (A n d)

/-- Setup-lifted SUF-CMA game for the typed BLS scheme `P.blsTypedROMScheme`. -/
@[expose] noncomputable def blsTypedSufCmaGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) : Game :=
  (setup n).bind fun d => sufCmaGame (P.blsTypedROMScheme d) (A n d)

/-- Typed BLS SUF-CMA and EUF-CMA define identical games after setup. -/
theorem blsTypedSufCmaGame_eq_eufCmaGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) :
    P.blsTypedSufCmaGame setup A n = P.blsTypedEufCmaGame setup A n := by
  simp only [blsTypedSufCmaGame, blsTypedEufCmaGame,
    P.sufCmaGame_blsTypedROMScheme_eq_eufCmaGame]

/-- Concrete equivalence between typed BLS SUF-CMA and EUF-CMA over arbitrary `{Within}`. -/
theorem blsTyped_sufCma_succWithin_iff_eufCma_succWithin (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → (d : P.G₀.Desc) →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.SuccWithin (P.blsTypedSufCmaGame setup) Within ε ↔
      Game.SuccWithin (P.blsTypedEufCmaGame setup) Within ε := by
  simp only [Game.SuccWithin, P.blsTypedSufCmaGame_eq_eufCmaGame]

/-- Typed BLS forger whose private coins come from an explicit `ProbComp` sampler and whose signing
and random-oracle query caps `(Qs n, Qro n)` are tracked explicitly. -/
structure BLSTypedProbForger (P : PairingGroupFamily) where
  /-- The forger's private coin type. -/
  Coins : ℕ → P.G₀.Desc → Type
  /-- Private-coin `ProbComp` sampler (carries no efficiency certificate). -/
  coins : (n : ℕ) → (d : P.G₀.Desc) → ProbComp (Coins n d)
  /-- Forger oracle program taking `pk ∈ G₁` and private coins. -/
  forge : (n : ℕ) → (d : P.G₀.Desc) → P.G₁.Carrier d → Coins n d →
    OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d)
  /-- Signing query cap per security parameter. -/
  Qs : ℕ → ℕ
  /-- Random-oracle query cap per security parameter. -/
  Qro : ℕ → ℕ

/-- View a `BLSTypedProbForger` at `(n, d)` as a `Forger`. -/
@[expose] noncomputable def BLSTypedProbForger.toForger {P : PairingGroupFamily}
    (F : BLSTypedProbForger P) (n : ℕ) (d : P.G₀.Desc) :
    Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  Coins := F.Coins n d
  coins := ProbComp.eval (F.coins n d)
  forge := F.forge n d

/-- Explicit banked Coron co-CDH adversary induced by a general-`Qs` `BLSTypedProbForger`: samples
`K = F.Qs n + F.Qro n + 1` biased coins (`Pr[true] = 1 / (Qs + 1)`) and uniform exponents in
`ZMod (P.G₀.order d)`, runs `P.blsBankedReductionStep`, and finishes with
`P.blsBankedReductionFinish`. -/
@[expose] noncomputable def BLSTypedProbForger.toBankedCoCDHAdversary {P : PairingGroupFamily}
    (F : BLSTypedProbForger P) : P.G₀.CoCDHAdversary P.G₁ :=
  fun n d u₀ u₁ v₀ => do
    let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let K := F.Qs n + F.Qro n + 1
    let s ← F.coins n d
    let idx ← OracleComp.replicate K (ProbComp.uniform (Fin (F.Qs n + 1)))
    let rhos ← OracleComp.replicate K (ProbComp.uniform (ZMod (P.G₀.order d)))
    let samples := List.ofFn fun i : Fin K =>
      (decide ((idx.getD i.val ⟨0, Nat.succ_pos _⟩).val = 0), rhos.getD i.val 0)
    let res := (OracleComp.interpret (P.blsBankedReductionStep d u₀ v₀ samples)
      (F.forge n d u₁ s)).run ([], false, 0)
    return P.blsBankedReductionFinish d u₀ samples res.1 res.2

private theorem eval_toBankedCoCDHAdversary_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    (F : BLSTypedProbForger P) (n : ℕ)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) :
    ProbComp.eval (F.toBankedCoCDHAdversary n d u₀ u₁ v₀) =
      P.blsBankedReduction d (F.toForger n d) (F.Qs n + F.Qro n + 1)
        ((PMF.uniformOfFintype (Fin (F.Qs n + 1))).map fun i => decide (i.val = 0))
        u₀ u₁ v₀ := by
  let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let K := F.Qs n + F.Qro n + 1
  have hiid : PMF.iid ((PMF.uniformOfFintype (Fin (F.Qs n + 1))).map fun i => decide (i.val = 0))
      K = (PMF.iid (PMF.uniformOfFintype (Fin (F.Qs n + 1))) K).map
        fun idx i => decide ((idx i).val = 0) := by
    rw [← PMF.piFin_const,
      PMF.piFin_map (fun _ : Fin K => PMF.uniformOfFintype (Fin (F.Qs n + 1)))
        (fun _ i => decide (i.val = 0)),
      PMF.piFin_const]
  dsimp only [BLSTypedProbForger.toBankedCoCDHAdversary, blsBankedReduction,
    BLSTypedProbForger.toForger]
  rw [hiid]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_iid,
    ProbComp.eval_uniform, PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun s _ =>
    PMF.bind_congr_on_support _ _ _ fun idx _ =>
      PMF.bind_congr_on_support _ _ _ fun rhos _ => ?_
  have hsamp : (List.ofFn fun i : Fin (F.Qs n + F.Qro n + 1) =>
      (decide (((List.ofFn idx).getD i.val ⟨0, Nat.succ_pos _⟩).val = 0),
        (List.ofFn rhos).getD i.val 0)) =
      List.ofFn fun i : Fin (F.Qs n + F.Qro n + 1) => (decide ((idx i).val = 0), rhos i) := by
    congr 1
    funext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      Option.getD_some, Fin.eta]
  rw [hsamp]
  rfl

/-- Concrete general-`Qs` banked Coron co-CDH bound for `BLSTypedProbForger`: delegates to
`PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le` via `F.toForger` and
`eval_toBankedCoCDHAdversary_eq`. -/
theorem succProbability_blsTypedROMScheme_banked_le (P : PairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (F : BLSTypedProbForger P) (n : ℕ)
    (hcb : (F.toForger n d).CallBounded (F.Qs n) (F.Qro n)) :
    let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    Game.succProbability (eufCmaGame (P.blsTypedROMScheme d) (F.toForger n d)) ≤
      ((68 : ℝ≥0) / 25) * ((F.Qs n : ℝ≥0) + 1) *
        Game.succProbability (ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d)
          (P.G₁.generator d) (F.toBankedCoCDHAdversary n d))) := by
  let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hcoEq : ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d)
      (P.G₁.generator d) (F.toBankedCoCDHAdversary n d)) =
      (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d (F.toForger n d) (F.Qs n + F.Qro n + 1)
          ((PMF.uniformOfFintype (Fin (F.Qs n + 1))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) := by
    simp only [coCdhExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      eval_toBankedCoCDHAdversary_eq, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  have hcoron := P.succProbability_eufCmaGame_blsTypedROMScheme_le d (F.toForger n d) hcb
  rw [← hcoEq] at hcoron
  rw [← NNReal.coe_le_coe]
  simpa only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_ofNat, NNReal.coe_one, show (68 : ℝ) / 25 = 2.72 by norm_num] using hcoron

/-- Conditional concrete reduction step (not the cited [BonehShoup2023], Theorem 15.1 security
theorem; see #4088, #5285, #5293): wraps `succProbability_eufCmaGame_blsTypedROMScheme_le` through
`Game.SuccWithin.of_reduction` with explicit `mapRes` resource translation for general-`Qs` typed
BLS forgers.

`hred` includes a caller-supplied class-(iv) admissibility premise asserting that
`F.toBankedCoCDHAdversary` satisfies `WithinAdv` at `mapRes n r` (no runtime or encoded
description-size certificate is proved here); for computational security, `WithinAdv` must bound
encoded description size (#5285). -/
theorem blsTypedEufCma_succWithin_of_coCdh_reduction_within {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} [∀ d, Fintype (P.G₀.Carrier d)]
    {SourceResource TargetResource : Type*}
    {WithinAdv : ℕ → SourceResource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {WithinForger : ℕ → TargetResource → BLSTypedProbForger P → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (mapRes : ℕ → TargetResource → SourceResource)
    {maxQs : ℕ → TargetResource → ℕ}
    (hcoCdh : Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) WithinAdv ε)
    (hred : ∀ n r F, WithinForger n r F →
      F.Qs n ≤ maxQs n r ∧
        (∀ d ∈ (setup n).support, (F.toForger n d).CallBounded (F.Qs n) (F.Qro n)) ∧
        WithinAdv n (mapRes n r) F.toBankedCoCDHAdversary) :
    Game.SuccWithin (fun F n => P.blsTypedEufCmaGame setup (fun m d => F.toForger m d) n)
      WithinForger (fun n r => ((68 : ℝ≥0) / 25) * ((maxQs n r : ℝ≥0) + 1) * ε n (mapRes n r)) := by
  simpa only [add_zero] using Game.SuccWithin.of_reduction hcoCdh
    BLSTypedProbForger.toBankedCoCDHAdversary mapRes
    (fun n r => ((68 : ℝ≥0) / 25) * ((maxQs n r : ℝ≥0) + 1)) (fun _ _ => 0)
    (fun n r F hw => (hred n r F hw).2.2)
    fun n r F hw => by
      obtain ⟨hqs, hcb, _⟩ := hred n r F hw
      rw [add_zero]
      apply ENNReal.coe_le_coe.mp
      rw [ENNReal.coe_mul, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
        Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
      change (P.blsTypedEufCmaGame setup (fun m d => F.toForger m d) n) true ≤ _
      refine PMF.bind_apply_le_mul_bind_apply_on_support (setup n) fun d hd => ?_
      have hle := ENNReal.coe_le_coe.mpr
        (succProbability_blsTypedROMScheme_banked_le P d F n (hcb d hd))
      rw [ENNReal.coe_mul, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
        Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hle
      refine hle.trans ?_
      gcongr

/-- Conditional concrete reduction step (not the cited [BonehShoup2023], Theorem 15.1 security
theorem; see #4088, #5285, #5293): inherits the general-`Qs` banked Coron co-CDH bound for typed
BLS SUF-CMA via unique signatures (`blsTypedSufCmaGame_eq_eufCmaGame`), under the same class-(iv)
`WithinAdv` admissibility premise and `#5285` description-size caveat. -/
theorem blsTypedSufCma_succWithin_of_coCdh_reduction_within {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} [∀ d, Fintype (P.G₀.Carrier d)]
    {SourceResource TargetResource : Type*}
    {WithinAdv : ℕ → SourceResource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {WithinForger : ℕ → TargetResource → BLSTypedProbForger P → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (mapRes : ℕ → TargetResource → SourceResource)
    {maxQs : ℕ → TargetResource → ℕ}
    (hcoCdh : Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) WithinAdv ε)
    (hred : ∀ n r F, WithinForger n r F →
      F.Qs n ≤ maxQs n r ∧
        (∀ d ∈ (setup n).support, (F.toForger n d).CallBounded (F.Qs n) (F.Qro n)) ∧
        WithinAdv n (mapRes n r) F.toBankedCoCDHAdversary) :
    Game.SuccWithin (fun F n => P.blsTypedSufCmaGame setup (fun m d => F.toForger m d) n)
      WithinForger (fun n r => ((68 : ℝ≥0) / 25) * ((maxQs n r : ℝ≥0) + 1) * ε n (mapRes n r)) := by
  simpa only [blsTypedSufCmaGame_eq_eufCmaGame] using
    blsTypedEufCma_succWithin_of_coCdh_reduction_within mapRes hcoCdh hred

end PairingGroupFamily

namespace DecodablePairingGroupFamily

open PairingGroupFamily Protocols.ROMSignature

/-- Concrete equivalence between SUF-CMA and EUF-CMA for `blsNativeROMScheme` word forgers over
arbitrary resource predicates `{Within}`. -/
theorem blsNative_sufCma_succWithin_iff_eufCma_succWithin (P : DecodablePairingGroupFamily)
    (desc : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (desc n))]
    {Resource : Type*}
    (Within : ℕ → Resource → (List Bool → WordOracleComp Bool (List Bool × List Bool)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.SuccWithin (fun A n => wordSufCmaGame
        ⟨P.G₀.encode (desc n), P.G₀.encode_injective _⟩ (P.blsNativeROMScheme n (desc n)) A)
      Within ε ↔
    Game.SuccWithin (fun A n => wordEufCmaGame
        ⟨P.G₀.encode (desc n), P.G₀.encode_injective _⟩ (P.blsNativeROMScheme n (desc n)) A)
      Within ε := by
  simp only [Game.SuccWithin, P.wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame]

/-- Setup-lifted EUF-CMA game for the native word-level BLS scheme `P.blsNativeROMScheme`. -/
@[expose] noncomputable def blsNativeEufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) : Game :=
  (setup n).bind fun d => eufCmaGame (P.blsNativeROMScheme n d) (A n d)

/-- Setup-lifted SUF-CMA game for the native word-level BLS scheme `P.blsNativeROMScheme`. -/
@[expose] noncomputable def blsNativeSufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) : Game :=
  (setup n).bind fun d => sufCmaGame (P.blsNativeROMScheme n d) (A n d)

/-- Native BLS SUF-CMA and EUF-CMA `Forger` games define identical games after setup. -/
theorem blsNativeSufCmaGame_eq_eufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) :
    P.blsNativeSufCmaGame setup A n = P.blsNativeEufCmaGame setup A n := by
  simp only [blsNativeSufCmaGame, blsNativeEufCmaGame,
    P.sufCmaGame_blsNativeROMScheme_eq_eufCmaGame]

/-- Concrete equivalence between native BLS SUF-CMA and EUF-CMA `Forger` games over arbitrary
`{Within}`. -/
theorem blsNativeGame_sufCma_succWithin_iff_eufCma (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → (d : P.G₀.Desc) →
      Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.SuccWithin (P.blsNativeSufCmaGame setup) Within ε ↔
      Game.SuccWithin (P.blsNativeEufCmaGame setup) Within ε := by
  simp only [Game.SuccWithin, P.blsNativeSufCmaGame_eq_eufCmaGame]

/-- Conditional concrete reduction step (not the cited [BonehShoup2023], Theorem 15.1 security
theorem; see #4088, #5285, #5293): wraps `succProbability_eufCmaGame_blsNativeROMScheme_le` through
`Game.SuccWithin.of_reduction` with explicit `mapRes` resource translation, incurring `1 / 2 ^ n`
additive key-sampling loss (`closeTo_schnorrSigKeyGen`).

`hlift` is a caller-supplied class-(iv) admissibility premise asserting that the decoded forger
`blsDecodedForger` satisfies `WithinTyped` at `mapRes n r` (no runtime or encoded description-size
certificate is proved here); for computational security, `WithinTyped` must bound encoded
description size (#5285). -/
theorem blsNativeEufCma_succWithin_of_typed_reduction_within (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    {SourceResource TargetResource : Type*}
    {WithinNative : ℕ → TargetResource →
      (ℕ → (d : P.G₀.Desc) →
        Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) → Prop}
    {WithinTyped : ℕ → SourceResource →
      (ℕ → (d : P.G₀.Desc) →
        Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d)) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (mapRes : ℕ → TargetResource → SourceResource)
    (htyped : Game.SuccWithin (P.toPairingGroupFamily.blsTypedEufCmaGame setup) WithinTyped ε)
    (hlift : ∀ n r A, WithinNative n r A →
      WithinTyped n (mapRes n r) (fun m d => P.blsDecodedForger d (A m d))) :
    Game.SuccWithin (P.blsNativeEufCmaGame setup) WithinNative
      (fun n r => ε n (mapRes n r) + 1 / 2 ^ n) := by
  simpa only [one_mul] using Game.SuccWithin.of_reduction htyped
    (fun A m d => P.blsDecodedForger d (A m d)) mapRes
    (fun _ _ => 1) (fun n _ => 1 / 2 ^ n) hlift
    fun n r A _ => by
      rw [one_mul]
      apply ENNReal.coe_le_coe.mp
      rw [ENNReal.coe_add, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
        Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
      dsimp only [blsNativeEufCmaGame, blsTypedEufCmaGame]
      simpa only [one_mul] using PMF.bind_apply_le_mul_bind_apply_add_on_support (setup n)
        (c := 1) (ε := (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) fun d _ => by
          have hle := ENNReal.coe_le_coe.mpr
            (P.succProbability_eufCmaGame_blsNativeROMScheme_le n d (A n d))
          rw [ENNReal.coe_add, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
            Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hle
          simpa only [one_mul] using hle

/-- Conditional concrete reduction step (not the cited [BonehShoup2023], Theorem 15.1 security
theorem; see #4088, #5285, #5293): native-to-typed BLS SUF-CMA reduction with `mapRes` and
`1 / 2 ^ n` key-sampling loss, under the same class-(iv) `WithinTyped` premise and `#5285`
description-size caveat. -/
theorem blsNativeSufCma_succWithin_of_typed_reduction_within (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    {SourceResource TargetResource : Type*}
    {WithinNative : ℕ → TargetResource →
      (ℕ → (d : P.G₀.Desc) →
        Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) → Prop}
    {WithinTyped : ℕ → SourceResource →
      (ℕ → (d : P.G₀.Desc) →
        Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d)) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (mapRes : ℕ → TargetResource → SourceResource)
    (htyped : Game.SuccWithin (P.toPairingGroupFamily.blsTypedSufCmaGame setup) WithinTyped ε)
    (hlift : ∀ n r A, WithinNative n r A →
      WithinTyped n (mapRes n r) (fun m d => P.blsDecodedForger d (A m d))) :
    Game.SuccWithin (P.blsNativeSufCmaGame setup) WithinNative
      (fun n r => ε n (mapRes n r) + 1 / 2 ^ n) := by
  rw [blsNativeGame_sufCma_succWithin_iff_eufCma]
  rw [blsTyped_sufCma_succWithin_iff_eufCma_succWithin] at htyped
  exact blsNativeEufCma_succWithin_of_typed_reduction_within P setup mapRes htyped hlift

/-- Native word-level BLS forger whose private coins come from an explicit `ProbComp` sampler and
whose signing and random-oracle query caps `(Qs n, Qro n)` are tracked explicitly. -/
structure BLSNativeProbForger (P : DecodablePairingGroupFamily) where
  /-- The forger's private coin type. -/
  Coins : ℕ → P.G₀.Desc → Type
  /-- Private-coin `ProbComp` sampler (carries no efficiency certificate). -/
  coins : (n : ℕ) → (d : P.G₀.Desc) → ProbComp (Coins n d)
  /-- Forger oracle program taking `pkWords : List Bool` and private coins. -/
  forge : (n : ℕ) → (d : P.G₀.Desc) → List Bool → Coins n d →
    OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
      (List Bool × List Bool)
  /-- Signing query cap per security parameter. -/
  Qs : ℕ → ℕ
  /-- Random-oracle query cap per security parameter. -/
  Qro : ℕ → ℕ

/-- View a `BLSNativeProbForger` at `(n, d)` as a `Forger`. -/
@[expose] noncomputable def BLSNativeProbForger.toForger {P : DecodablePairingGroupFamily}
    (F : BLSNativeProbForger P) (n : ℕ) (d : P.G₀.Desc) :
    Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) where
  Coins := F.Coins n d
  coins := ProbComp.eval (F.coins n d)
  forge := F.forge n d

/-- Lift a `BLSNativeProbForger` to a `BLSTypedProbForger` via `blsDecodedForger`. -/
@[expose] noncomputable def BLSNativeProbForger.toTyped {P : DecodablePairingGroupFamily}
    (F : BLSNativeProbForger P) : BLSTypedProbForger P.toPairingGroupFamily where
  Coins := F.Coins
  coins := F.coins
  forge n d := (P.blsDecodedForger d (F.toForger n d)).forge
  Qs := F.Qs
  Qro := F.Qro

/-- Conditional concrete reduction step (not the cited [BonehShoup2023], Theorem 15.1 security
theorem; see #4088, #5285, #5293): composes `blsNativeEufCma_succWithin_of_typed_reduction_within`
and `blsTypedEufCma_succWithin_of_coCdh_reduction_within` with explicit `mapRes` for general-`Qs`
native BLS forgers, incurring `((68 / 25) * (maxQs n r + 1)) * ε n (mapRes n r) + 1 / 2 ^ n` loss.

`hred` carries the caller-supplied class-(iv) `WithinAdv` admissibility premise (no runtime or
encoded description-size certificate is proved here); for computational security, `WithinAdv` must
bound encoded description size (#5285). -/
theorem blsNativeEufCma_succWithin_of_coCdh_reduction_within {P : DecodablePairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} [∀ d, Fintype (P.G₀.Carrier d)]
    {SourceResource TargetResource : Type*}
    {WithinAdv : ℕ → SourceResource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {WithinForger : ℕ → TargetResource → BLSNativeProbForger P → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (mapRes : ℕ → TargetResource → SourceResource)
    {maxQs : ℕ → TargetResource → ℕ}
    (hcoCdh : Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) WithinAdv ε)
    (hred : ∀ n r F, WithinForger n r F →
      F.Qs n ≤ maxQs n r ∧
        (∀ d ∈ (setup n).support, (F.toForger n d).CallBounded (F.Qs n) (F.Qro n)) ∧
        WithinAdv n (mapRes n r) F.toTyped.toBankedCoCDHAdversary) :
    Game.SuccWithin (fun F n => P.blsNativeEufCmaGame setup (fun m d => F.toForger m d) n)
      WithinForger
      (fun n r => ((68 : ℝ≥0) / 25) * ((maxQs n r : ℝ≥0) + 1) * ε n (mapRes n r) + 1 / 2 ^ n) := by
  let WithinTyped : ℕ → TargetResource → BLSTypedProbForger P.toPairingGroupFamily → Prop :=
    fun n r G => ∃ F, WithinForger n r F ∧ G = F.toTyped
  have htyped := PairingGroupFamily.blsTypedEufCma_succWithin_of_coCdh_reduction_within mapRes
    hcoCdh (WithinForger := WithinTyped) (maxQs := maxQs) fun n r G ⟨F, hw, hG⟩ => by
      subst hG
      obtain ⟨hqs, hcb, hadv⟩ := hred n r F hw
      exact ⟨hqs, fun d hd => P.callBounded_blsDecodedForger d (hcb d hd), hadv⟩
  have hnat := blsNativeEufCma_succWithin_of_typed_reduction_within P setup
    (WithinNative := fun n r A => ∃ F, WithinForger n r F ∧ A = fun m d => F.toForger m d)
    (WithinTyped := fun n r A => ∃ G, WithinTyped n r G ∧ A = fun m d => G.toForger m d)
    (ε := fun n r => ((68 : ℝ≥0) / 25) * ((maxQs n r : ℝ≥0) + 1) * ε n (mapRes n r))
    (fun _ r => r)
    (fun n r _ ⟨G, hG, hA⟩ => by subst hA; exact htyped n r G hG)
    (fun n r _ ⟨F, hF, hA⟩ => ⟨F.toTyped, ⟨F, hF, rfl⟩, by subst hA; rfl⟩)
  exact fun n r F hw => hnat n r (fun m d => F.toForger m d) ⟨F, hw, rfl⟩

/-- Conditional concrete reduction step (not the cited [BonehShoup2023], Theorem 15.1 security
theorem; see #4088, #5285, #5293): inherits the general-`Qs` banked Coron co-CDH bound for native
BLS SUF-CMA via unique signatures (`blsNativeSufCmaGame_eq_eufCmaGame`), under the same class-(iv)
`WithinAdv` admissibility premise and `#5285` description-size caveat. -/
theorem blsNativeSufCma_succWithin_of_coCdh_reduction_within {P : DecodablePairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} [∀ d, Fintype (P.G₀.Carrier d)]
    {SourceResource TargetResource : Type*}
    {WithinAdv : ℕ → SourceResource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {WithinForger : ℕ → TargetResource → BLSNativeProbForger P → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (mapRes : ℕ → TargetResource → SourceResource)
    {maxQs : ℕ → TargetResource → ℕ}
    (hcoCdh : Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) WithinAdv ε)
    (hred : ∀ n r F, WithinForger n r F →
      F.Qs n ≤ maxQs n r ∧
        (∀ d ∈ (setup n).support, (F.toForger n d).CallBounded (F.Qs n) (F.Qro n)) ∧
        WithinAdv n (mapRes n r) F.toTyped.toBankedCoCDHAdversary) :
    Game.SuccWithin (fun F n => P.blsNativeSufCmaGame setup (fun m d => F.toForger m d) n)
      WithinForger
      (fun n r => ((68 : ℝ≥0) / 25) * ((maxQs n r : ℝ≥0) + 1) * ε n (mapRes n r) + 1 / 2 ^ n) := by
  simpa only [blsNativeSufCmaGame_eq_eufCmaGame] using
    blsNativeEufCma_succWithin_of_coCdh_reduction_within mapRes hcoCdh hred

/-- Recover asymptotic `EUFCMA` of `blsNativeROMScheme` directly from a concrete
`Game.SuccWithin` bound on `coCdhGame` (via `PrimeOrderGroupFamily.coCdh_of_succWithin` and
`CoCDH.eufCma_blsNativeROMScheme`).

Caveat (#5285): for computational security, instantiating `Within` with a time predicate must
bound encoded description size so that `(h, hsched, hneg)` is non-vacuously satisfiable. -/
theorem blsNative_eufCma_of_coCdh_succWithin (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {Resource : Type*}
    {Within : ℕ → Resource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n)) Within ε)
    (hsched : ∀ A : P.G₀.CoCDHAdversary P.G₁, A.IsPPT →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    EUFCMA
      (fun n => ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n => P.blsNativeROMScheme n (description n)) :=
  PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme P
    (PrimeOrderGroupFamily.coCdh_of_succWithin PolyResource h hsched hneg) hdescription

/-- Recover asymptotic `SUFCMA` of `blsNativeROMScheme` directly from a concrete
`Game.SuccWithin` bound on `coCdhGame` (via `PrimeOrderGroupFamily.coCdh_of_succWithin` and
`CoCDH.sufCma_blsNativeROMScheme`).

Caveat (#5285): for computational security, instantiating `Within` with a time predicate must
bound encoded description size so that `(h, hsched, hneg)` is non-vacuously satisfiable. -/
theorem blsNative_sufCma_of_coCdh_succWithin (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {Resource : Type*}
    {Within : ℕ → Resource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n)) Within ε)
    (hsched : ∀ A : P.G₀.CoCDHAdversary P.G₁, A.IsPPT →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    SUFCMA
      (fun n => ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n => P.blsNativeROMScheme n (description n)) :=
  PrimeOrderGroupFamily.CoCDH.sufCma_blsNativeROMScheme P
    (PrimeOrderGroupFamily.coCdh_of_succWithin PolyResource h hsched hneg) hdescription

end DecodablePairingGroupFamily

namespace PairingGroupFamily

open Protocols.ROMSignature

/-! ### Exact `0`-query win probability and internal `= 1` forgery witnesses -/

/-- The `0`-query dummy forger outputting `(mStar, 0)` on every public key. -/
@[expose] noncomputable def blsZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc)
    (mStar : List Bool) :
    Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := pure (mStar, 0)

/-- `blsZeroSigForger` makes zero signing and zero random-oracle queries. -/
theorem callBounded_blsZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc) (mStar : List Bool) :
    (P.blsZeroSigForger d mStar).CallBounded 0 0 := fun _ _ =>
  ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- Exact `0`-query win probability for `blsZeroSigForger` on `blsTypedROMScheme`: `(mStar, 0)`
verifies iff `α = 0 ∨ H(mStar) = 0`, which holds with exact probability `(2 * q - 1) / q ^ 2`
where `q = P.G₀.order d`. -/
theorem succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_eq (P : PairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (mStar : List Bool) :
    Game.succProbability (eufCmaGame (P.blsTypedROMScheme d) (P.blsZeroSigForger d mStar)) =
      ((2 * P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q : ℕ := P.G₀.order d
  have hq_ne : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (P.G₀.prime_order d).ne_zero
  have hq_top : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hq_ge : 1 ≤ q := (P.G₀.prime_order d).one_le
  let e₀ : ZMod q ≃ P.G₀.Carrier d := Equiv.ofBijective _ (P.G₀.smul_generator_bijective d)
  have hpair_iff (α γ : ZMod q) :
      P.pair d (e₀ γ) (α • P.G₁.generator d) = P.pair d 0 (P.G₁.generator d) ↔ α = 0 ∨ γ = 0 := by
    simp only [e₀, Equiv.ofBijective_apply, map_zero, LinearMap.zero_apply, map_smul,
      LinearMap.smul_apply, P.pair_generator, smul_smul]
    rw [← zero_smul (ZMod q) (P.GT.generator d),
      (P.GT.toFamily.smul_generator_injective d).eq_iff, mul_eq_zero]
  have heq : eufCmaGame (P.blsTypedROMScheme d) (P.blsZeroSigForger d mStar) =
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).map fun γ => decide (α = 0 ∨ γ = 0) := by
    simp only [eufCmaGame, blsTypedROMScheme, blsZeroSigForger, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def, PMF.pure_bind,
      OracleComp.interpret_pure, StateT.run_pure, OracleComp.interpret_map,
      OracleComp.interpret_query, StateT.run_map, run_oracle_of_lookup_eq_none List.lookup_nil,
      List.contains_nil, Bool.not_false, Bool.and_true]
    refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
    rw [← PMF.uniformOfFintype_map_equiv e₀]
    dsimp only [Functor.map, StateT.run]
    simp only [pmf_norm, hpair_iff]
    rfl
  have hinner (α : ZMod q) :
      ((PMF.uniformOfFintype (ZMod q)).map fun γ => decide (α = 0 ∨ γ = 0)) true =
        if α = 0 then 1 else (q : ℝ≥0∞)⁻¹ := by
    split_ifs with hα
    · subst hα
      simp [ENNReal.mul_inv_cancel hq_ne hq_top]
    · rw [PMF.map_apply, tsum_eq_single (0 : ZMod q)]
      · simp [PMF.uniformOfFintype_apply, ZMod.card]
      · intro γ hγ; simp [hγ, hα]
  have hprob : eufCmaGame (P.blsTypedROMScheme d) (P.blsZeroSigForger d mStar) true =
      ((2 * q - 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 2 := by
    rw [heq, PMF.bind_apply, tsum_fintype]
    simp_rw [hinner, PMF.uniformOfFintype_apply, ZMod.card]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
    simp only [↓reduceIte, mul_one]
    have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod q),
        (q : ℝ≥0∞)⁻¹ * (if x = 0 then (1 : ℝ≥0∞) else (q : ℝ≥0∞)⁻¹) =
        ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by
      rw [Finset.sum_congr rfl (g := fun _ => (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) fun x hx => by
          simp [(Finset.mem_erase.mp hx).1],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
    rw [hrest]
    nth_rw 1 [show (q : ℝ≥0∞)⁻¹ = (q : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hq_ne hq_top, one_mul]]
    rw [← add_mul, ← Nat.cast_add, show q + (q - 1) = 2 * q - 1 by omega,
      div_eq_mul_inv, sq, ENNReal.mul_inv (Or.inl hq_ne) (Or.inl hq_top)]
  apply ENNReal.coe_injective
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), hprob,
    ENNReal.coe_div (by exact_mod_cast pow_ne_zero 2 (P.G₀.prime_order d).ne_zero)]
  simp [q]

/-- Known/zero secret-key BLS EUF-CMA game (`sk = 0`, `pk = 0`). -/
noncomputable def blsZeroKeyEufCmaGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)]
    (A : Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d)) :
    Game :=
  let zeroScheme : Scheme (P.G₁.Carrier d) (ZMod (P.G₀.order d)) (List Bool)
      (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) :=
    { (P.blsTypedROMScheme d) with keyGen := PMF.pure (0, 0) }
  eufCmaGame zeroScheme A

/-- With `sk = 0`, `blsZeroSigForger` forges on `mStar` with exact probability `1`. -/
theorem succProbability_blsZeroKeyEufCmaGame_eq_one (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (mStar : List Bool) :
    Game.succProbability (P.blsZeroKeyEufCmaGame d (P.blsZeroSigForger d mStar)) = 1 := by
  have hgame : P.blsZeroKeyEufCmaGame d (P.blsZeroSigForger d mStar) = PMF.pure true := by
    simp only [blsZeroKeyEufCmaGame, eufCmaGame, blsTypedROMScheme, blsZeroSigForger,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure, PMF.pure_bind,
      OracleComp.interpret_pure, StateT.run_pure, OracleComp.interpret_map,
      OracleComp.interpret_query, StateT.run_map, run_oracle_of_lookup_eq_none List.lookup_nil,
      List.contains_nil, Bool.not_false, Bool.and_true, map_zero, LinearMap.zero_apply, decide_true]
    dsimp only [Functor.map, StateT.run]
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    exact PMF.bind_const _ (PMF.pure true)
  rw [hgame]
  simp [Game.succProbability]

/-- Naive **same-message** multi-signer BLS aggregate verification without proofs of possession:
checks `e(h, ∑ pks) = e(σ, g₁)` for a single shared message digest `h`. -/
@[expose] def blsNaiveAggregateVerify (P : PairingGroupFamily) (d : P.G₀.Desc)
    (pks : List (P.G₁.Carrier d)) (h σ : P.G₀.Carrier d) : Bool :=
  decide (P.pair d h pks.sum = P.pair d σ (P.G₁.generator d))

/-- Honest same-message aggregate signatures verify under `blsNaiveAggregateVerify`: for any list
of secret keys `sks`, summing individual signatures `α • h` verifies against `α • g₁`. -/
theorem blsNaiveAggregateVerify_honest_eq_true (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sks : List (ZMod (P.G₀.order d))) (h : P.G₀.Carrier d) :
    P.blsNaiveAggregateVerify d (sks.map (· • P.G₁.generator d)) h
      (sks.map (· • h)).sum = true := by
  simp only [blsNaiveAggregateVerify, decide_eq_true_eq]
  induction sks with
  | nil => simp
  | cons α tl ih => simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ih]

/-- Adversary interface against naive same-message aggregate BLS (`blsNaiveAggregateVerify`). -/
structure BLSRogueKeyAdversary (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Chooses rogue key and queries the hash oracle to produce `(pk₁, m, σ)`. -/
  attack : P.G₁.Carrier d →
    OracleComp (fun _ : List Bool => P.G₀.Carrier d)
      (P.G₁.Carrier d × List Bool × P.G₀.Carrier d)

/-- Internal rogue-key game for naive same-message aggregate BLS: honest signer `0` uses
`blsTypedROMScheme.keyGen`; the adversary gets `pk₀`, queries the shared random oracle `H`, outputs
`(pk₁, m, σ)`, and wins iff `blsNaiveAggregateVerify P d [pk₀, pk₁] H(m) σ = true`. -/
noncomputable def blsRogueKeyGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (A : BLSRogueKeyAdversary P d) : Game := do
  let (pk₀, _) ← (P.blsTypedROMScheme d).keyGen
  let ((pk₁, m, σ), cache) ← (OracleComp.interpret (oracle (P.G₀.Carrier d)) (A.attack pk₀)).run []
  let (h, _) ← (oracle (P.G₀.Carrier d) m).run cache
  return P.blsNaiveAggregateVerify d [pk₀, pk₁] h σ

/-- Concrete rogue-key adversary parameterized by `(mStar, β)`: registers `pk₁ = β • g₁ - pk₀` and
outputs the forged aggregate signature `β • H(mStar)`. -/
def blsRogueKeyAttack (P : PairingGroupFamily) (d : P.G₀.Desc) (mStar : List Bool)
    (β : ZMod (P.G₀.order d)) : BLSRogueKeyAdversary P d where
  attack pk₀ := do
    let h ← OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) mStar
    return (β • P.G₁.generator d - pk₀, mStar, β • h)

/-- Internal attack witness against naive same-message aggregate verification without proofs of
possession: `blsRogueKeyAttack P d mStar β` wins `blsRogueKeyGame` with exact probability `1` for
every `(mStar, β)` and every pairing group `P`. -/
theorem succProbability_blsRogueKeyGame_eq_one (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (mStar : List Bool) (β : ZMod (P.G₀.order d)) :
    Game.succProbability (P.blsRogueKeyGame d (P.blsRogueKeyAttack d mStar β)) = 1 := by
  let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hinner : ∀ (α : ZMod (P.G₀.order d)) (h : P.G₀.Carrier d),
      ((oracle (P.G₀.Carrier d) mStar).run [(mStar, h)]).bind (fun h' =>
        PMF.pure (P.blsNaiveAggregateVerify d
          [α • P.G₁.generator d, β • P.G₁.generator d - α • P.G₁.generator d]
          h'.fst (β • h))) = PMF.pure true := fun α h => by
    rw [run_oracle_of_lookup_eq_some (c := h) (by simp), PMF.pure_bind]
    simp [blsNaiveAggregateVerify, map_smul, LinearMap.smul_apply]
  have hgame : P.blsRogueKeyGame d (P.blsRogueKeyAttack d mStar β) = PMF.pure true := by
    simp only [blsRogueKeyGame, blsTypedROMScheme, blsRogueKeyAttack,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, run_oracle_of_lookup_eq_none List.lookup_nil]
    rw [PMF.bind_map]
    simp only [PMF.bind_bind, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun α _ => ?_).trans
      (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun h _ => ?_).trans
      (PMF.bind_const _ _)
    exact hinner α h
  rw [hgame]
  simp [Game.succProbability]

/-- Deterministic-hash BLS scheme using an arbitrary public hash `H : List Bool → G₀` in place of a
random oracle. -/
noncomputable def blsFixedHashScheme (P : PairingGroupFamily) (d : P.G₀.Desc)
    (H : List Bool → P.G₀.Carrier d) :
    Scheme (P.G₁.Carrier d) (ZMod (P.G₀.order d)) (List Bool)
      (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  keyGen := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun α => (α • P.G₁.generator d, α)
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign α msg _ := pure (α • H msg)
  verify u msg σ := pure (decide (P.pair d (H msg) u = P.pair d σ (P.G₁.generator d)))

/-- `1`-signing-query forger exploiting a hash collision `H m₀ = H m₁` (`m₀ ≠ m₁`). -/
noncomputable def blsCollapsedHashForger (P : PairingGroupFamily) (d : P.G₀.Desc)
    (m₀ m₁ : List Bool) :
    Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := do
    let σ ← OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
      (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inl m₀)
    return (m₁, σ)

/-- Internal attack witness when the hash collapses two distinct messages (`H m₀ = H m₁`): a
`1`-signing-query forger wins EUF-CMA against `blsFixedHashScheme P d H` with exact probability
`1`. -/
theorem succProbability_blsFixedHashScheme_collapsed_eq_one (P : PairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (H : List Bool → P.G₀.Carrier d)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (hcoll : H m₀ = H m₁) :
    Game.succProbability (eufCmaGame (P.blsFixedHashScheme d H)
      (P.blsCollapsedHashForger d m₀ m₁)) = 1 := by
  let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hgame : eufCmaGame (P.blsFixedHashScheme d H)
      (P.blsCollapsedHashForger d m₀ m₁) = PMF.pure true := by
    simp only [eufCmaGame, blsFixedHashScheme, blsCollapsedHashForger, handler,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure, PMF.bind_map,
      Function.comp_def, PMF.pure_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun α _ => ?_).trans
      (PMF.bind_const _ _)
    dsimp only [StateT.run]
    simp [PMF.pure_bind, hcoll, map_smul, hne.symm]
  rw [hgame]
  simp [Game.succProbability]

end PairingGroupFamily

end Cslib.Crypto
