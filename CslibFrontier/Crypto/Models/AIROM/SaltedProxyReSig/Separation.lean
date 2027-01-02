/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.DelegatorUnforge
public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.KeyPrivacy
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.KeyPrivacyAIROM
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith

/-!
# Unsalted Preprocessing Attacks and Salted Separations for Proxy Re-Signatures

Without a per-key public salt (`Salt = Unit`), offline preprocessing against the random oracle `H`
completely breaks both unforgeability/non-transferability and unknown-PK re-signing key-privacy
using zero online random-oracle queries (`T = 0`):

* `unsaltedDelegatorForgeAdversary`: stores `pkB |-> sign(skB, (), m0)` whenever
  `|PK -> X| <= 2 ^ S`, achieving exact probability `1` direct forgery with `T = 0, q = 0`.
* `unsaltedTransferForgeAdversary`: stores `pkB |-> reKeyGen(skB, (), pkC0)` whenever
  `|PK -> X| <= 2 ^ S`, achieving exact probability `1` non-transferability forgery with
  `T = 0, q = 0`.
* `unsaltedKeyPrivAdversary`: stores the re-signing key table
  `(v, h) |-> mask v h (H ((), tag v h))` whenever `|View x Hidden -> X| <= 2 ^ S`, achieving
  key-privacy distinguishing advantage at least `1 - |Hidden| / |X|` with `T = 0`.

In contrast, salting separates both properties concretely:

* `salted_vs_unsalted_delegator_separation`: `= 1` unsalted vs `< 1 / 8` salted on
  `X = BitString 8`, `Salt = BitString 16`, `S = 8`, `q = 1`, `T = 0`.
* `salted_vs_unsalted_keyPriv_separation`: `>= 7 / 8` unsalted vs `< 1 / 4` salted on
  `SK = PK = Fin 2`, `X = BitString 4`, `Salt = BitString 24`, `S = 16`, `T = 0`.
-/

namespace Cslib.Crypto.AIROM.SaltedProxyReSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Zero-Query Forgery and Non-Transferability Attacks -/

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) delegator direct
unforgeability: whenever `|PK -> X| <= 2 ^ S`, `preprocess H` encodes the honest direct signature
on `m0` for every public key `pk`, and `online` outputs it with zero RO and zero signing queries. -/
public noncomputable def unsaltedDelegatorForgeAdversary {SK PK M X GT State : Type}
    [AddCommGroup X] [AddCommGroup GT] [Nonempty SK]
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X]
    (G : PrsPairing SK PK X GT) (m0 : M) {S : ℕ} (hS : Fintype.card (PK → X) ≤ 2 ^ S) :
    AIROMAdversary (ReSigDomain Unit PK M) X S (DelegatorChallenge PK Unit X State)
      (DelegatorQuery PK M Unit X State) where
  preprocess H := BitString.fintypeEncodingOfCardLe _ hS fun pk =>
    G.sgn (Function.invFun G.pkOf pk) (H ((), tagSign (pk, m0)))
  online σ c :=
    pure (.forgeDirect m0 ⟨(), Function.invFun (BitString.fintypeEncodingOfCardLe _ hS) σ c.pkB⟩)

/-- Zero-RO-query preprocessing adversary breaking unsalted (`Salt = Unit`) non-transferability:
whenever `|PK -> X| <= 2 ^ S`, `preprocess H` encodes `reKeyGen` for a fixed delegatee `pkC0` and
every delegator `pkB`, and `online` outputs it with zero RO and zero signing queries. -/
public noncomputable def unsaltedTransferForgeAdversary {SK PK M X GT State : Type}
    [AddCommGroup X] [AddCommGroup GT] [Nonempty SK]
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X]
    (G : PrsPairing SK PK X GT) (pkC0 : PK) {S : ℕ} (hS : Fintype.card (PK → X) ≤ 2 ^ S) :
    AIROMAdversary (ReSigDomain Unit PK M) X S (DelegatorChallenge PK Unit X State)
      (DelegatorQuery PK M Unit X State) where
  preprocess H := BitString.fintypeEncodingOfCardLe _ hS fun pk =>
    G.sgn (Function.invFun G.pkOf pk) (H ((), tagDeleg (pkC0, pk)))
  online σ c :=
    pure (.forgeTransfer pkC0 (Function.invFun (BitString.fintypeEncodingOfCardLe _ hS) σ c.pkB))

/-- `unsaltedDelegatorForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedDelegatorForgeAdversary {SK PK M X GT State : Type}
    [AddCommGroup X] [AddCommGroup GT] [Nonempty SK]
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X]
    (G : PrsPairing SK PK X GT) (m0 : M) {S : ℕ} (hS : Fintype.card (PK → X) ≤ 2 ^ S) :
    (unsaltedDelegatorForgeAdversary (State := State) G m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- `unsaltedTransferForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedTransferForgeAdversary {SK PK M X GT State : Type}
    [AddCommGroup X] [AddCommGroup GT] [Nonempty SK]
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X]
    (G : PrsPairing SK PK X GT) (pkC0 : PK) {S : ℕ} (hS : Fintype.card (PK → X) ≤ 2 ^ S) :
    (unsaltedTransferForgeAdversary (M := M) (State := State) G pkC0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem pairGen_sgn_invFun {SK PK X GT : Type} [AddCommGroup X] [AddCommGroup GT]
    [Nonempty SK] (G : PrsPairing SK PK X GT) (sk : SK) (y : X) :
    G.pairGen (G.sgn (Function.invFun G.pkOf (G.pkOf sk)) y) = G.pair y (G.pkOf sk) := by
  rw [← G.pair_pkOf, Function.invFun_eq (f := G.pkOf) ⟨sk, rfl⟩]

/-- **Unsalted Direct Forgery Break.** Without salt (`Salt = Unit`), whenever `|PK -> X| <= 2 ^ S`,
`unsaltedDelegatorForgeAdversary` forges with exact probability `1` using zero online RO queries. -/
public theorem succProbability_unsaltedDelegatorForgeAdversary_eq_one {SK PK M X GT State : Type}
    [AddCommGroup X] [AddCommGroup GT] [Fintype SK] [Nonempty SK]
    [Fintype PK] [DecidableEq PK] [Fintype M] [DecidableEq M]
    [Fintype X] [Nonempty X] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (q : ℕ) (m0 : M) {S : ℕ} (hS : Fintype.card (PK → X) ≤ 2 ^ S) :
    Game.succProbability (delegatorGame (Salt := Unit) G q
      (unsaltedDelegatorForgeAdversary (State := State) G m0 hS)) = 1 := by
  have hgame : delegatorGame (Salt := Unit) G q
      (unsaltedDelegatorForgeAdversary (State := State) G m0 hS) = PMF.pure true := by
    unfold delegatorGame airomGame delegatorExp unsaltedDelegatorForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    rw [delegatorLoop]
    simp only [run_bind, run_pure, run_query, pure_bind, ProbComp.eval_pure]
    rw [Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (PK → X) hS).injective,
      pairGen_sgn_invFun]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-- **Unsalted Non-Transferability Break.** Without salt (`Salt = Unit`), whenever
`|PK -> X| <= 2 ^ S`, `unsaltedTransferForgeAdversary` forges an unauthorized re-signing key with
exact probability `1` using zero online RO queries. -/
public theorem succProbability_unsaltedTransferForgeAdversary_eq_one {SK PK M X GT State : Type}
    [AddCommGroup X] [AddCommGroup GT] [Fintype SK] [Nonempty SK]
    [Fintype PK] [DecidableEq PK] [Fintype M] [DecidableEq M]
    [Fintype X] [Nonempty X] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (q : ℕ) (pkC0 : PK) {S : ℕ} (hS : Fintype.card (PK → X) ≤ 2 ^ S) :
    Game.succProbability (delegatorGame (Salt := Unit) G q
      (unsaltedTransferForgeAdversary (M := M) (State := State) G pkC0 hS)) = 1 := by
  have hgame : delegatorGame (Salt := Unit) G q
      (unsaltedTransferForgeAdversary (M := M) (State := State) G pkC0 hS) = PMF.pure true := by
    unfold delegatorGame airomGame delegatorExp unsaltedTransferForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    rw [delegatorLoop]
    simp only [run_bind, run_pure, run_query, pure_bind, ProbComp.eval_pure]
    rw [Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (PK → X) hS).injective,
      pairGen_sgn_invFun]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-! ### Unsalted Zero-Query Key-Privacy Attack -/

/-- Zero-RO-query preprocessing distinguisher breaking unsalted (`Salt = Unit`) unknown-PK
re-signing key-privacy whenever `|View x Hidden -> X| <= 2 ^ S`: `preprocess H` stores the full
lookup table `(v, h) |-> spec.mask v h (H ((), spec.tag v h))`, and `online` tests membership in
the image. -/
public noncomputable def unsaltedKeyPrivAdversary {PK M X View Hidden : Type}
    [Fintype View] [DecidableEq View] [Fintype Hidden] [DecidableEq Hidden]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (spec : KeyPrivSpec PK M X View Hidden) {S : ℕ}
    (hS : Fintype.card (View × Hidden → X) ≤ 2 ^ S) :
    AIROMAdversary (ReSigDomain Unit PK M) X S (Unit × View × X) Bool where
  preprocess H := BitString.fintypeEncodingOfCardLe _ hS fun p =>
    spec.mask p.1 p.2 (H ((), spec.tag p.1 p.2))
  online σ := fun (_, v, rk) =>
    pure (decide (∃ h : Hidden,
      Function.invFun (BitString.fintypeEncodingOfCardLe _ hS) σ (v, h) = rk))

/-- `unsaltedKeyPrivAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedKeyPrivAdversary {PK M X View Hidden : Type}
    [Fintype View] [DecidableEq View] [Fintype Hidden] [DecidableEq Hidden]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (spec : KeyPrivSpec PK M X View Hidden) {S : ℕ}
    (hS : Fintype.card (View × Hidden → X) ≤ 2 ^ S) :
    (unsaltedKeyPrivAdversary spec hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- In the real unsalted (`Salt = Unit`) key-privacy game, `unsaltedKeyPrivAdversary` outputs
`true` with exact probability `1`. -/
public theorem succProbability_unsaltedKeyPrivAdversary_real_eq_one {PK M X View Hidden : Type}
    [Fintype PK] [DecidableEq PK] [Fintype M] [DecidableEq M]
    [Fintype View] [Nonempty View] [DecidableEq View]
    [Fintype Hidden] [Nonempty Hidden] [DecidableEq Hidden]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (spec : KeyPrivSpec PK M X View Hidden) {S : ℕ}
    (hS : Fintype.card (View × Hidden → X) ≤ 2 ^ S) :
    Game.succProbability (keyPrivRealGame (Salt := Unit) spec
      (unsaltedKeyPrivAdversary spec hS)) = 1 := by
  have hreal : keyPrivRealGame (Salt := Unit) spec (unsaltedKeyPrivAdversary spec hS) =
      PMF.pure true := by
    unfold keyPrivRealGame airomGame keyPrivRealExp unsaltedKeyPrivAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun v _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun h _ => ?_).trans
      (PMF.bind_const _ _)
    rw [Function.leftInverse_invFun
      (BitString.fintypeEncodingOfCardLe (View × Hidden → X) hS).injective]
    have hex : ∃ h' : Hidden, spec.mask v h' (H ((), spec.tag v h')) =
        spec.mask v h (H ((), spec.tag v h)) := ⟨h, rfl⟩
    simp [hex]
  rw [hreal]
  simp [Game.succProbability]

/-- In the ideal unsalted (`Salt = Unit`) key-privacy game, `unsaltedKeyPrivAdversary` outputs
`true` with probability at most `|Hidden| / |X|`. -/
public theorem succProbability_unsaltedKeyPrivAdversary_ideal_le {PK M X View Hidden : Type}
    [Fintype PK] [DecidableEq PK] [Fintype M] [DecidableEq M]
    [Fintype View] [Nonempty View] [DecidableEq View]
    [Fintype Hidden] [DecidableEq Hidden]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (spec : KeyPrivSpec PK M X View Hidden) {S : ℕ}
    (hS : Fintype.card (View × Hidden → X) ≤ 2 ^ S) :
    (Game.succProbability (keyPrivIdealGame (Salt := Unit)
      (unsaltedKeyPrivAdversary spec hS)) : ℝ) ≤
      (Fintype.card Hidden : ℝ) / (Fintype.card X : ℝ) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hView : (0 : ℝ) < Fintype.card View := by exact_mod_cast Fintype.card_pos (α := View)
  rw [Game.coe_succProbability]
  simp only [keyPrivIdealGame, airomGame, keyPrivIdealExp, unsaltedKeyPrivAdversary,
    Probability.PMF.bind_apply_toReal, run_bind, run_sample, run_pure, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  refine (Finset.sum_le_sum fun H _ =>
      mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  simp only [Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
    Finset.sum_singleton]
  have hv (v : View) :
      (Fintype.card X : ℝ)⁻¹ * ∑ rk : X, Pr[(pure (decide (∃ h : Hidden,
        Function.invFun (BitString.fintypeEncodingOfCardLe (View × Hidden → X) hS)
          (BitString.fintypeEncodingOfCardLe (View × Hidden → X) hS
            fun p => spec.mask p.1 p.2 (H ((), spec.tag p.1 p.2)))
          (v, h) = rk)) : ProbComp Bool)] ≤
        (Fintype.card Hidden : ℝ) / (Fintype.card X : ℝ) := by
    let f : Hidden → X := fun h => spec.mask v h (H ((), spec.tag v h))
    have hcard : (Finset.univ.filter fun rk : X => ∃ h : Hidden, f h = rk).card ≤
        Fintype.card Hidden :=
      (Finset.card_le_card fun rk hrk => by
        rcases (Finset.mem_filter.mp hrk).2 with ⟨h, hh⟩
        exact Finset.mem_image.mpr ⟨h, Finset.mem_univ h, hh⟩).trans Finset.card_image_le
    rw [Function.leftInverse_invFun
      (BitString.fintypeEncodingOfCardLe (View × Hidden → X) hS).injective, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have heq (rk : X) : Pr[(pure (decide (∃ h : Hidden, f h = rk)) : ProbComp Bool)] =
        if ∃ h : Hidden, f h = rk then (1 : ℝ) else 0 := by
      by_cases hrk : ∃ h : Hidden, f h = rk
      · simp [hrk]
      · simp [hrk]
    change ∑ rk : X, Pr[(pure (decide (∃ h : Hidden, f h = rk)) : ProbComp Bool)] ≤ _
    simp_rw [heq, Finset.sum_boole]
    exact_mod_cast hcard
  calc (Fintype.card View : ℝ)⁻¹ * ∑ v : View, (Fintype.card X : ℝ)⁻¹ * ∑ rk : X,
          Pr[(pure (decide (∃ h : Hidden,
            Function.invFun (BitString.fintypeEncodingOfCardLe (View × Hidden → X) hS)
              (BitString.fintypeEncodingOfCardLe (View × Hidden → X) hS
                fun p => spec.mask p.1 p.2 (H ((), spec.tag p.1 p.2)))
              (v, h) = rk)) : ProbComp Bool)]
      ≤ (Fintype.card View : ℝ)⁻¹ * ∑ _v : View,
          (Fintype.card Hidden : ℝ) / (Fintype.card X : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hv v) (by positivity)
    _ = (Fintype.card Hidden : ℝ) / (Fintype.card X : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hView.ne']
    _ = (Fintype.card X : ℝ)⁻¹ * (Fintype.card Hidden : ℝ) := div_eq_inv_mul _ _

/-- **Unsalted Key-Privacy Break.** Without salt (`Salt = Unit`), whenever
`|View x Hidden -> X| <= 2 ^ S`, `unsaltedKeyPrivAdversary` achieves distinguishing advantage at
least `1 - |Hidden| / |X|` with zero online RO queries. -/
public theorem advantage_unsaltedKeyPrivAdversary_ge {PK M X View Hidden : Type}
    [Fintype PK] [DecidableEq PK] [Fintype M] [DecidableEq M]
    [Fintype View] [Nonempty View] [DecidableEq View]
    [Fintype Hidden] [Nonempty Hidden] [DecidableEq Hidden]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (spec : KeyPrivSpec PK M X View Hidden) {S : ℕ}
    (hS : Fintype.card (View × Hidden → X) ≤ 2 ^ S) :
    1 - (Fintype.card Hidden : ℝ) / (Fintype.card X : ℝ) ≤
      (Game.advantage (keyPrivRealGame (Salt := Unit) spec (unsaltedKeyPrivAdversary spec hS))
        (keyPrivIdealGame (Salt := Unit) (unsaltedKeyPrivAdversary spec hS)) : ℝ) := by
  have hreal := succProbability_unsaltedKeyPrivAdversary_real_eq_one spec hS
  have hideal := succProbability_unsaltedKeyPrivAdversary_ideal_le spec hS
  rw [Game.coe_advantage, hreal, NNReal.coe_one]
  exact (le_abs_self _).trans' (by linarith)

/-! ### Concrete Salted-vs-Unsalted Separation Witnesses -/

/-- **Salted vs. Unsalted Delegator Unforgeability Separation.** On `X = BitString 8`,
`M = BitString 8`, `S = 8`, `q = 1`, `T = 0`: unsalted (`Salt = Unit`) proxy re-signatures are
forged with probability `1` by `unsaltedDelegatorForgeAdversary`, whereas every `(8, 0)`-`AI-ROM`
adversary against salted (`Salt = BitString 16`) proxy re-signatures achieves forgery probability
strictly below `1 / 8`. -/
public theorem salted_vs_unsalted_delegator_separation :
    let G := PrsPairing.identity (BitString 8)
    (∃ (hS : Fintype.card (Unit → BitString 8) ≤ 2 ^ 8),
      (unsaltedDelegatorForgeAdversary (M := BitString 8) (State := Unit) G
        (fun _ => false) hS).IsQueryBounded 0 ∧
      Game.succProbability (delegatorGame (Salt := Unit) G 1
        (unsaltedDelegatorForgeAdversary (M := BitString 8) (State := Unit) G
          (fun _ => false) hS)) = 1) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (ReSigDomain (BitString 16) Unit (BitString 8)) (BitString 8) 8
        (DelegatorChallenge Unit (BitString 16) (BitString 8) State)
        (DelegatorQuery Unit (BitString 8) (BitString 16) (BitString 8) State)),
      A.IsQueryBounded 0 →
      (Game.succProbability (delegatorGame G 1 A) : ℝ) < 1 / 8) := by
  intro G
  constructor
  · have hS : Fintype.card (Unit → BitString 8) ≤ 2 ^ 8 := by simp [BitString]
    exact ⟨hS, isQueryBounded_unsaltedDelegatorForgeAdversary G (fun _ : Fin 8 => false) hS,
      succProbability_unsaltedDelegatorForgeAdversary_eq_one G 1 (fun _ : Fin 8 => false) hS⟩
  · intro State A hA
    have h := airom_delegatorUnforge_le_two_of_coCdh_le (q := 1) (T := 0) (P := 24) (slack := 4)
      (eps_inv := 0) G A hA (by norm_num) (by norm_num) fun O σ => by simp [Game.succProbability]
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have hX : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hX, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-- **Salted vs. Unsalted Key-Privacy Separation.** On `SK = PK = Fin 2`, `X = BitString 4`,
`S = 16`, `T = 0`: unsalted (`Salt = Unit`) delegatee key-privacy is broken with advantage at least
`7 / 8` by `unsaltedKeyPrivAdversary`, whereas every `(16, 0)`-`AI-ROM` distinguisher against
salted (`Salt = BitString 24`) delegatee key-privacy has advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_keyPriv_separation :
    let G := PrsPairing.constKeys (Fin 2) (BitString 4)
    let spec := delegateeKeyPrivSpec (M := Unit) G (pkOf_injective_constKeys (Fin 2) (BitString 4))
    (∃ (hS : Fintype.card (Fin 2 × Fin 2 → BitString 4) ≤ 2 ^ 16),
      (unsaltedKeyPrivAdversary spec hS).IsQueryBounded 0 ∧
      (7 : ℝ) / 8 ≤
        (Game.advantage (keyPrivRealGame (Salt := Unit) spec (unsaltedKeyPrivAdversary spec hS))
          (keyPrivIdealGame (Salt := Unit) (unsaltedKeyPrivAdversary spec hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (ReSigDomain (BitString 24) (Fin 2) Unit) (BitString 4) 16
        (BitString 24 × Fin 2 × BitString 4) Bool),
      A.IsQueryBounded 0 →
      (Game.advantage (keyPrivRealGame spec A) (keyPrivIdealGame A) : ℝ) < 1 / 4) := by
  intro G spec
  constructor
  · have hS : Fintype.card (Fin 2 × Fin 2 → BitString 4) ≤ 2 ^ 16 := by simp [BitString]
    refine ⟨hS, isQueryBounded_unsaltedKeyPrivAdversary spec hS, ?_⟩
    have hge := advantage_unsaltedKeyPrivAdversary_ge spec hS
    have hSK : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    have hX : (Fintype.card (BitString 4) : ℝ) = 16 := by simp [BitString]
    rw [hSK, hX] at hge
    linarith
  · intro A hA
    have h := airom_keyPriv_le spec A hA (P := 256) (by norm_num) (slack := 4) (by norm_num)
    have hSalt : (Fintype.card (BitString 24) : ℝ) = 16777216 := by simp [BitString]
    have hSK : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hSK, h2pow] at h
    have hterm : 2 * Real.log 2 * ((16 : ℝ) + 4) * ((0 + 1 : ℕ) : ℝ) / (256 : ℝ) ≤ 5 / 32 := by
      have : 2 * Real.log 2 * ((16 : ℝ) + 4) * ((0 + 1 : ℕ) : ℝ) / (256 : ℝ) =
          (5 / 32) * Real.log 2 := by
        norm_num
        ring
      linarith
    linarith

end Cslib.Crypto.AIROM.SaltedProxyReSig
