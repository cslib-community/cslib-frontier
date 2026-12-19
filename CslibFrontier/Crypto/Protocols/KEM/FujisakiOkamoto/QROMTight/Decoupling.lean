/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight.Core
import CslibFrontier.Crypto.Quantum.QROM.O2H
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.SqrtExpect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Decoupling Hops (Hops 1–3) for Tight `FO-notbot` QROM IND-CCA Security

This internal submodule proves the first three game hops of the tight `FO-notbot` QROM IND-CCA
proof, removing `dk.fallback` and `sk` from the coherent `(G, H, Decaps_≠c*)` oracle:

1. **Hop 1 (`advantage_foQrom_real_fb_le`)**: replacing implicit-rejection keys `H(dk.fallback, c)`
   with an independent table `Hq(c)` costs at most `2 · q / √|M|` via `O2H.o2h_multi_target_hiding`.
2. **Hop 2 (`foQromFbGame_eq_coupled`)**: swapping `H(m', c)` with `Hq(c)` on all accepted
   ciphertexts `c ≠ c*` gives an exact `PMF` identity between `foQromFbGame` and
   `foQromCoupledGame`.
3. **Hop 3 (`advantage_foQrom_coupled_keyless_le`)**: decomposing `S.coinTable` via `PMF.filter` +
   `PMF.coin` into good vs. failing coins removes `sk` from the oracle at cost `4 · q · √δ` for any
   `δ`-correct PKE (`ExplicitCoinPKE.DeltaCorrect δ`).

## Main definitions

* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromFbGame`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromCoupledGame`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromKeylessGame`: the three intermediate hybrid
  games.

## Main results

* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.advantage_foQrom_real_fb_le`: Hop 1 bound.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromFbGame_eq_coupled`: Hop 2 identity.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.advantage_foQrom_coupled_keyless_le`: Hop 3 bound.
-/

public section

namespace Cslib.Crypto.Protocols.FujisakiOkamoto.QROM

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.QROM Cslib.Probability
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Section 1: Hybrid Games and Hops 1–2 -/

section Hop1And2

variable {PK SK M R CT K V W : Type} [Fintype M] [Fintype CT] [Fintype V] [Fintype W]

/-- Hybrid 1 game (`O_fb`): replaces `H(dk.fallback, c)` on rejected ciphertexts `c ≠ c*` with
an independent ciphertext-indexed key table `Hq : CT → K`. -/
@[expose] noncomputable def foQromFbGame [DecidableEq M] [DecidableEq CT] [DecidableEq V]
    [DecidableEq W] [Finite R] [Finite K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) : Game :=
  (ProbComp.eval S.pke.keyGen).bind fun ⟨pk, sk⟩ =>
    S.coinTable.bind fun G =>
      (S.keyTable (M × CT)).bind fun H =>
        (S.keyTable CT).bind fun Hq =>
          (ProbComp.eval S.sampleMsg).bind fun mStar =>
            (ProbComp.eval S.sampleKey).bind fun kRand =>
              let cStar := encT S.pke G pk mStar
              let kStar := if b then kRand else H (mStar, cStar)
              let ch : KEM.Challenge PK CT K := ⟨pk, cStar, kStar⟩
              quantumRunGame step (A.alg ch) (foFbOracle S pk sk cStar G H Hq) (A.acc ch)

/-- Hybrid 2 game (`O_coupled`): answers all `c ≠ c*` decapsulation queries from `Hq(c)` and
couples `H(m, c)` to `Hq(c)` when `c ≠ c*`, `Enc(pk, m; G(m)) = c`, and `Dec(sk, c) = some m`. -/
@[expose] noncomputable def foQromCoupledGame [DecidableEq M] [DecidableEq CT] [DecidableEq V]
    [DecidableEq W] [Finite R] [Finite K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) : Game :=
  (ProbComp.eval S.pke.keyGen).bind fun ⟨pk, sk⟩ =>
    S.coinTable.bind fun G =>
      (S.keyTable (M × CT)).bind fun H =>
        (S.keyTable CT).bind fun Hq =>
          (ProbComp.eval S.sampleMsg).bind fun mStar =>
            (ProbComp.eval S.sampleKey).bind fun kRand =>
              let cStar := encT S.pke G pk mStar
              let kStar := if b then kRand else H (mStar, cStar)
              let ch : KEM.Challenge PK CT K := ⟨pk, cStar, kStar⟩
              quantumRunGame step (A.alg ch) (foCoupledOracle S pk sk cStar G H Hq) (A.acc ch)

/-- Hybrid 3 game (`O_keyless`): completely independent of `sk` and `fallback`. -/
@[expose] noncomputable def foQromKeylessGame [DecidableEq M] [DecidableEq CT] [DecidableEq V]
    [DecidableEq W] [Finite R] [Finite K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) : Game :=
  (ProbComp.eval S.pke.keyGen).bind fun ⟨pk, _⟩ =>
    S.coinTable.bind fun G =>
      (S.keyTable (M × CT)).bind fun H =>
        (S.keyTable CT).bind fun Hq =>
          (ProbComp.eval S.sampleMsg).bind fun mStar =>
            (ProbComp.eval S.sampleKey).bind fun kRand =>
              let cStar := encT S.pke G pk mStar
              let kStar := if b then kRand else H (mStar, cStar)
              let ch : KEM.Challenge PK CT K := ⟨pk, cStar, kStar⟩
              quantumRunGame step (A.alg ch) (foKeylessOracle S pk cStar G H Hq) (A.acc ch)

private def foFbTargetSet [DecidableEq M] (fb : M) : Finset (FOQromQuery M CT) :=
  univ.filter fun q =>
    (match q with | .hashH m _ => decide (m = fb) | _ => false) = true

private theorem mem_foFbTargetSet [DecidableEq M] (fb : M) (q : FOQromQuery M CT) :
    q ∈ foFbTargetSet (CT := CT) fb ↔ ∃ c, q = .hashH fb c := by
  cases q with
  | hashG m => simp [foFbTargetSet]
  | decaps c => simp [foFbTargetSet]
  | hashH m c =>
    simp only [foFbTargetSet, mem_filter, mem_univ, true_and, decide_eq_true_eq]
    exact ⟨fun h => ⟨c, h ▸ rfl⟩, fun ⟨_, h⟩ => (FOQromQuery.hashH.inj h).1⟩

private theorem foRealOracle_swap_agree_fb [DecidableEq M] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (pk : PK) (sk : SK) (fb : M) (cStar : CT)
    (G : M → R) (H : M × CT → K) (Hq : CT → K) :
    let pred : CT → Bool := fun c => decide (c ≠ cStar ∧ decT S.pke G pk sk c = none)
    let p := swapKeyTables pred (fun _ => fb) (H, Hq)
    ∀ q ∉ foFbTargetSet (CT := CT) fb,
      foRealOracle S ⟨sk, pk, fb⟩ cStar G p.1 q = foFbOracle S pk sk cStar G H Hq q := by
  intro pred p q hq
  cases q with
  | hashG m => rfl
  | hashH m c =>
    have hm : m ≠ fb := fun h => hq ((mem_foFbTargetSet fb _).mpr ⟨c, h ▸ rfl⟩)
    simp [foRealOracle, foFbOracle, p, swapKeyTables, hm]
  | decaps c =>
    by_cases hc : c = cStar
    · simp [foRealOracle, foFbOracle, hc]
    · cases hdec : decT S.pke G pk sk c <;>
        simp [foRealOracle, foFbOracle, Scheme.decapsNotBot_eq, hc, hdec, p, swapKeyTables, pred]

private theorem advantage_quantumGame_le_of_marginal_hiding {Ω ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ = 1) (H : ι → α)
    (ν : PMF Ω) (G : Ω → ι → α) (S : Ω → Finset ι) {δ : ℝ} (q : ℕ) (hq : A.queries ≤ q)
    (hagree : ∀ ω ∈ ν.support, ∀ i ∉ S ω, G ω i = H i)
    (hmarg : ∀ i : ι, (∑ ω : Ω, if i ∈ S ω then (ν ω).toReal else 0) ≤ δ)
    (acc : Finset (ι × V × W)) :
    (Game.advantage
      (ν.bind fun ω => quantumRunGame step A (G ω) acc)
      (quantumRunGame step A H acc) : ℝ) ≤
      2 * (q : ℝ) * Real.sqrt δ := by
  have hconst : (ν.bind fun _ => quantumRunGame step A H acc) = quantumRunGame step A H acc :=
    PMF.bind_const ν _
  rw [← hconst]
  have ho2h := advantage_quantumGame_le_of_standard_o2h step ν G (fun _ => H) S (fun _ => ())
    (fun _ => A) (fun _ => acc) q (fun _ _ => hq) (fun _ _ => hinit) hagree
  have hextr := expected_extractProb_le_of_marginal step A hinit H ν S hmarg
  exact ho2h.trans (by gcongr)

private theorem advantage_foQrom_real_fb_pointwise [DecidableEq M] [DecidableEq CT]
    [DecidableEq V] [DecidableEq W] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool)
    (pk : PK) (sk : SK) (G : M → R) (H : M × CT → K) (Hq : CT → K) (mStar : M) (kRand : K) :
    let cStar := encT S.pke G pk mStar
    let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
    let pred : CT → Bool := fun c => decide (c ≠ cStar ∧ decT S.pke G pk sk c = none)
    (Game.advantage
      ((Cslib.Probability.PMF.uniformOfFintype M).bind fun fb =>
        quantumRunGame step (A.alg ch)
          (foRealOracle S ⟨sk, pk, fb⟩ cStar G (swapKeyTables pred (fun _ => fb) (H, Hq)).1)
          (A.acc ch))
      (quantumRunGame step (A.alg ch) (foFbOracle S pk sk cStar G H Hq) (A.acc ch)) : ℝ) ≤
      2 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) := by
  intro cStar ch pred
  let ν := Cslib.Probability.PMF.uniformOfFintype M
  have hmarg (q : FOQromQuery M CT) :
      (∑ fb : M, if q ∈ foFbTargetSet (CT := CT) fb then (ν fb).toReal else 0) ≤
        (Fintype.card M : ℝ)⁻¹ := by
    cases q with
    | hashG m =>
      have : ∀ fb : M, FOQromQuery.hashG m ∉ foFbTargetSet (CT := CT) fb := fun fb => by
        simp [mem_foFbTargetSet]
      simp [this]
    | decaps c =>
      have : ∀ fb : M, FOQromQuery.decaps c ∉ foFbTargetSet (CT := CT) fb := fun fb => by
        simp [mem_foFbTargetSet]
      simp [this]
    | hashH m c =>
      rw [sum_eq_single m (fun fb _ hne => by simp [mem_foFbTargetSet, hne.symm])
        (fun h => absurd (mem_univ m) h)]
      simp [mem_foFbTargetSet, ν, Cslib.Probability.PMF.uniformOfFintype_apply]
  have ho2h := advantage_quantumGame_le_of_marginal_hiding step (A.alg ch) (A.norm_init ch)
    (foFbOracle S pk sk cStar G H Hq) ν
    (fun fb => foRealOracle S ⟨sk, pk, fb⟩ cStar G (swapKeyTables pred (fun _ => fb) (H, Hq)).1)
    (fun fb => foFbTargetSet fb) A.queryBound (A.queries_le ch)
    (fun fb _ => foRealOracle_swap_agree_fb S pk sk fb cStar G H Hq) hmarg (A.acc ch)
  exact ho2h.trans_eq (by rw [Real.sqrt_inv, div_eq_mul_inv])

private theorem foQromGame_swap_inner [DecidableEq M] [DecidableEq CT]
    [DecidableEq V] [DecidableEq W] [Finite K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) (pk : PK) (sk : SK) (G : M → R) (fb : M) :
    (S.keyTable (M × CT)).bind (fun H =>
      (ProbComp.eval S.sampleMsg).bind fun mStar =>
        (ProbComp.eval S.sampleKey).bind fun kRand =>
          let cStar := encT S.pke G pk mStar
          let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
          quantumRunGame step (A.alg ch) (foRealOracle S ⟨sk, pk, fb⟩ cStar G H) (A.acc ch)) =
    (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
      (ProbComp.eval S.sampleMsg).bind fun mStar => (ProbComp.eval S.sampleKey).bind fun kRand =>
        let cStar := encT S.pke G pk mStar
        let pred : CT → Bool := fun c => decide (c ≠ cStar ∧ decT S.pke G pk sk c = none)
        let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
        quantumRunGame step (A.alg ch)
          (foRealOracle S ⟨sk, pk, fb⟩ cStar G (swapKeyTables pred (fun _ => fb) (H, Hq)).1)
          (A.acc ch) := by
  rw [PMF.bind_comm (S.keyTable (M × CT)) (ProbComp.eval S.sampleMsg)]
  conv_rhs =>
    rw [PMF.bind_comm (S.keyTable (M × CT)) (S.keyTable CT)]
    enter [2, Hq]
    rw [PMF.bind_comm (S.keyTable (M × CT)) (ProbComp.eval S.sampleMsg)]
  rw [PMF.bind_comm (S.keyTable CT) (ProbComp.eval S.sampleMsg)]
  refine congrArg (ProbComp.eval S.sampleMsg).bind (funext fun mStar => ?_)
  rw [PMF.bind_comm (S.keyTable (M × CT)) (ProbComp.eval S.sampleKey)]
  conv_rhs =>
    enter [2, Hq]
    rw [PMF.bind_comm (S.keyTable (M × CT)) (ProbComp.eval S.sampleKey)]
  rw [PMF.bind_comm (S.keyTable CT) (ProbComp.eval S.sampleKey)]
  refine congrArg (ProbComp.eval S.sampleKey).bind (funext fun kRand => ?_)
  rw [PMF.bind_comm (S.keyTable CT) (S.keyTable (M × CT))]
  have hconst : (S.keyTable (M × CT)).bind (fun H =>
      let cStar := encT S.pke G pk mStar
      let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
      quantumRunGame step (A.alg ch) (foRealOracle S ⟨sk, pk, fb⟩ cStar G H) (A.acc ch)) =
      (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun _ =>
        let cStar := encT S.pke G pk mStar
        let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
        quantumRunGame step (A.alg ch) (foRealOracle S ⟨sk, pk, fb⟩ cStar G H) (A.acc ch) := by
    simp only [PMF.bind_const]
  rw [hconst, bind_keyTable_swap S
    (fun c => decide (c ≠ encT S.pke G pk mStar ∧ decT S.pke G pk sk c = none)) (fun _ => fb)]
  refine congrArg (S.keyTable (M × CT)).bind (funext fun H =>
    congrArg (S.keyTable CT).bind (funext fun Hq => ?_))
  simp only [swapKeyTables, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true,
    ↓reduceIte]

private theorem foQromGame_eq_swapped_fb [DecidableEq M] [DecidableEq CT]
    [DecidableEq V] [DecidableEq W] [Finite R] [Finite K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) :
    foQromGame S step A b =
      (ProbComp.eval S.pke.keyGen).bind fun ⟨pk, sk⟩ =>
        S.coinTable.bind fun G => (S.keyTable (M × CT)).bind fun H =>
          (S.keyTable CT).bind fun Hq => (ProbComp.eval S.sampleMsg).bind fun mStar =>
            (ProbComp.eval S.sampleKey).bind fun kRand => (ProbComp.eval S.sampleMsg).bind fun fb =>
              let cStar := encT S.pke G pk mStar
              let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
              let pred : CT → Bool := fun c => decide (c ≠ cStar ∧ decT S.pke G pk sk c = none)
              quantumRunGame step (A.alg ch)
                (foRealOracle S ⟨sk, pk, fb⟩ cStar G (swapKeyTables pred (fun _ => fb) (H, Hq)).1)
                (A.acc ch) := by
  unfold foQromGame Scheme.keyGenNotBot
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (ProbComp.eval S.pke.keyGen).bind (funext fun ⟨pk, sk⟩ => ?_)
  rw [PMF.bind_comm (ProbComp.eval S.sampleMsg) S.coinTable]
  refine congrArg S.coinTable.bind (funext fun G => ?_)
  simp_rw [foQromGame_swap_inner S step A b pk sk G]
  rw [PMF.bind_comm (ProbComp.eval S.sampleMsg) (S.keyTable (M × CT))]
  refine congrArg (S.keyTable (M × CT)).bind (funext fun H => ?_)
  rw [PMF.bind_comm (ProbComp.eval S.sampleMsg) (S.keyTable CT)]
  refine congrArg (S.keyTable CT).bind (funext fun Hq => ?_)
  rw [PMF.bind_comm (ProbComp.eval S.sampleMsg) (ProbComp.eval S.sampleMsg)]
  refine congrArg (ProbComp.eval S.sampleMsg).bind (funext fun mStar => ?_)
  rw [PMF.bind_comm (ProbComp.eval S.sampleMsg) (ProbComp.eval S.sampleKey)]

/-- **Hop 1 (`foQromGame` → `foQromFbGame`)**: when `S.sampleMsg` is uniform on `M`, replacing
implicit-rejection keys `H(dk.fallback, c)` with `Hq(c)` costs at most `2 · q / √|M|`. -/
theorem advantage_foQrom_real_fb_le [DecidableEq M] [DecidableEq CT] [DecidableEq V]
    [DecidableEq W] [Nonempty M] [Finite R] [Finite K]
    (S : Scheme PK SK M R CT K)
    (hmsg : ProbComp.eval S.sampleMsg = Cslib.Probability.PMF.uniformOfFintype M)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) :
    (Game.advantage (foQromGame S step A b) (foQromFbGame S step A b) : ℝ) ≤
      2 * (A.queryBound : ℝ) / Real.sqrt (Fintype.card M) := by
  rw [foQromGame_eq_swapped_fb, foQromFbGame]
  refine Game.advantage_bind_le _ _ _ fun ⟨pk, sk⟩ =>
    Game.advantage_bind_le _ _ _ fun G =>
      Game.advantage_bind_le _ _ _ fun H =>
        Game.advantage_bind_le _ _ _ fun Hq =>
          Game.advantage_bind_le _ _ _ fun mStar =>
            Game.advantage_bind_le _ _ _ fun kRand => ?_
  rw [hmsg]
  exact advantage_foQrom_real_fb_pointwise S step A b pk sk G H Hq mStar kRand

omit [Fintype M] [Fintype CT] in
private theorem foFbOracle_swap_eq_coupled [DecidableEq M] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (pk : PK) (sk : SK) (cStar : CT)
    (G : M → R) (H : M × CT → K) (Hq : CT → K) (mDefault : M) :
    let pred : CT → Bool := fun c => decide (c ≠ cStar ∧ (decT S.pke G pk sk c).isSome)
    let mOf : CT → M := fun c => (decT S.pke G pk sk c).getD mDefault
    let p := swapKeyTables pred mOf (H, Hq)
    foFbOracle S pk sk cStar G p.1 p.2 = foCoupledOracle S pk sk cStar G H Hq := by
  intro pred mOf p
  funext q
  cases q with
  | hashG m => rfl
  | hashH m c =>
    dsimp only [foFbOracle, foCoupledOracle, p, swapKeyTables, pred, mOf]
    by_cases hcond : c ≠ cStar ∧ S.pke.encDet pk m (G m) = c ∧ S.pke.dec sk c = some m
    · rcases hcond with ⟨hc, henc, hdec⟩
      have hdecT : decT S.pke G pk sk c = some m := by simp [decT_eq, hdec, encT, henc]
      simp [hc, henc, hdec, hdecT]
    · have hnot : ¬ ((decide (c ≠ cStar ∧ (decT S.pke G pk sk c).isSome) = true) ∧
          m = (decT S.pke G pk sk c).getD mDefault) := by
        rintro ⟨h1, rfl⟩
        rw [decide_eq_true_eq] at h1
        rcases Option.isSome_iff_exists.mp h1.2 with ⟨m', hm'⟩
        have henc : S.pke.encDet pk m' (G m') = c := encT_of_decT_eq_some hm'
        have hdec : S.pke.dec sk c = some m' := by
          rw [decT_eq] at hm'
          cases h : S.pke.dec sk c with
          | none => simp [h] at hm'
          | some m₀ =>
            simp only [h] at hm'
            by_cases he : encT S.pke G pk m₀ = c
            · rw [ite_eq_left he] at hm'
              exact Option.some.inj hm' ▸ rfl
            · rw [ite_eq_right he] at hm'
              cases hm'
        simp only [hm', Option.getD_some] at hcond
        exact hcond ⟨h1.1, henc, hdec⟩
      rw [ite_eq_right hnot, ite_eq_right hcond]
  | decaps c =>
    by_cases hc : c = cStar
    · simp [foFbOracle, foCoupledOracle, hc]
    · dsimp only [foFbOracle, foCoupledOracle]
      rw [ite_eq_right hc, ite_eq_right hc]
      cases hdec : decT S.pke G pk sk c with
      | none => simp [p, swapKeyTables, pred, mOf, hc, hdec]
      | some m' => simp [p, swapKeyTables, pred, mOf, hc, hdec]

/-- **Hop 2 (`foQromFbGame = foQromCoupledGame`)**: exact `PMF` identity via `bind_keyTable_swap`
exchanging `H(m', c)` and `Hq(c)` on all accepted ciphertexts `c ≠ c*`. -/
theorem foQromFbGame_eq_coupled [DecidableEq M] [DecidableEq CT] [DecidableEq V]
    [DecidableEq W] [Nonempty M] [Finite R] [Finite K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) :
    foQromFbGame S step A b = foQromCoupledGame S step A b := by
  obtain ⟨mDefault⟩ := ‹Nonempty M›
  unfold foQromFbGame foQromCoupledGame
  refine congrArg (ProbComp.eval S.pke.keyGen).bind (funext fun ⟨pk, sk⟩ =>
    congrArg S.coinTable.bind (funext fun G => ?_))
  rw [PMF.bind_comm (S.keyTable (M × CT)) (S.keyTable CT)]
  conv_lhs =>
    enter [2, Hq]
    rw [PMF.bind_comm (S.keyTable (M × CT)) (ProbComp.eval S.sampleMsg)]
  rw [PMF.bind_comm (S.keyTable CT) (ProbComp.eval S.sampleMsg)]
  conv_rhs =>
    rw [PMF.bind_comm (S.keyTable (M × CT)) (S.keyTable CT)]
    enter [2, Hq]
    rw [PMF.bind_comm (S.keyTable (M × CT)) (ProbComp.eval S.sampleMsg)]
  rw [PMF.bind_comm (S.keyTable CT) (ProbComp.eval S.sampleMsg)]
  refine congrArg (ProbComp.eval S.sampleMsg).bind (funext fun mStar => ?_)
  conv_lhs =>
    enter [2, Hq]
    rw [PMF.bind_comm (S.keyTable (M × CT)) (ProbComp.eval S.sampleKey)]
  rw [PMF.bind_comm (S.keyTable CT) (ProbComp.eval S.sampleKey)]
  conv_rhs =>
    enter [2, Hq]
    rw [PMF.bind_comm (S.keyTable (M × CT)) (ProbComp.eval S.sampleKey)]
  rw [PMF.bind_comm (S.keyTable CT) (ProbComp.eval S.sampleKey)]
  refine congrArg (ProbComp.eval S.sampleKey).bind (funext fun kRand => ?_)
  rw [PMF.bind_comm (S.keyTable CT) (S.keyTable (M × CT)),
    PMF.bind_comm (S.keyTable CT) (S.keyTable (M × CT))]
  let cStar := encT S.pke G pk mStar
  let pred : CT → Bool := fun c => decide (c ≠ cStar ∧ (decT S.pke G pk sk c).isSome)
  let mOf : CT → M := fun c => (decT S.pke G pk sk c).getD mDefault
  rw [bind_keyTable_swap S pred mOf]
  refine congrArg (S.keyTable (M × CT)).bind (funext fun H =>
    congrArg (S.keyTable CT).bind (funext fun Hq => ?_))
  have hkey : (swapKeyTables pred mOf (H, Hq)).1 (mStar, cStar) = H (mStar, cStar) := by
    simp [swapKeyTables, pred]
  dsimp only
  rw [hkey, foFbOracle_swap_eq_coupled S pk sk cStar G H Hq mDefault]

end Hop1And2

/-! ### Section 2: Hop 3 (`foCoupledOracle` → `foKeylessOracle`, Decryption-Failure Decoupling) -/

section Hop3

variable {PK SK M R CT K V W : Type}

private theorem goodEvent_pos_of_fail_lt_one (P : ExplicitCoinPKE PK SK M R CT)
    (pk : PK) (sk : SK) (m : M) (h : P.msgFailProb pk sk m < 1) :
    ∃ r ∈ {r | P.dec sk (P.encDet pk m r) = some m}, r ∈ (ProbComp.eval P.sampleCoins).support := by
  let μ := ProbComp.eval P.sampleCoins
  let Good : Set R := {r | P.dec sk (P.encDet pk m r) = some m}
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Good
  have hbad : (μ.toOuterMeasure Goodᶜ).toReal = P.msgFailProb pk sk m := rfl
  exact (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff μ Good).mp (by linarith)

private theorem sampleCoins_goodBad_coupling (P : ExplicitCoinPKE PK SK M R CT)
    (pk : PK) (sk : SK) (m : M) (h : P.msgFailProb pk sk m < 1) :
    let μ := ProbComp.eval P.sampleCoins
    let Good : Set R := {r | P.dec sk (P.encDet pk m r) = some m}
    let Bad : Set R := {r | P.dec sk (P.encDet pk m r) ≠ some m}
    let μGood := μ.filter Good (goodEvent_pos_of_fail_lt_one P pk sk m h)
    let μBad :=
      open Classical in
      if hb : ∃ r ∈ Bad, r ∈ μ.support then μ.filter Bad hb else μGood
    let p : I := ⟨P.msgFailProb pk sk m, P.msgFailProb_nonneg pk sk m, P.msgFailProb_le_one pk sk m⟩
    μ = (Cslib.Probability.PMF.coin p).bind fun flag => if flag then μBad else μGood := by
  classical
  intro μ Good Bad μGood μBad p
  have hGne : μ.toOuterMeasure Good ≠ 0 := by
    have hpos := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff μ Good).mpr
      (goodEvent_pos_of_fail_lt_one P pk sk m h)
    intro h0
    simp [h0] at hpos
  have hGeq : ENNReal.ofReal (1 - (p : ℝ)) = μ.toOuterMeasure Good := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Good
    have hbad : (μ.toOuterMeasure Goodᶜ).toReal = (p : ℝ) := rfl
    rw [show 1 - (p : ℝ) = (μ.toOuterMeasure Good).toReal by linarith,
      ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top μ Good)]
  have hBeq : ENNReal.ofReal (p : ℝ) = μ.toOuterMeasure Bad := P.ofReal_msgFailProb pk sk m
  ext r
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [Cslib.Probability.PMF.coin_apply, Bool.false_eq_true, ↓reduceIte, hGeq, hBeq]
  by_cases hr : r ∈ Good
  · have htermG : μ.toOuterMeasure Good * μGood r = μ r := by
      simp only [μGood, PMF.filter_apply, ← PMF.toOuterMeasure_apply, Set.indicator_of_mem hr]
      rw [← mul_assoc, mul_comm (μ.toOuterMeasure Good), mul_assoc,
        ENNReal.mul_inv_cancel hGne (Cslib.Probability.PMF.toOuterMeasure_ne_top μ Good), mul_one]
    have htermB : μ.toOuterMeasure Bad * μBad r = 0 := by
      by_cases hb : ∃ r' ∈ Bad, r' ∈ μ.support
      · have hrB : r ∉ Bad := fun h => h hr
        simp only [μBad, dite_eq_left_of_eq_true (eq_true hb), PMF.filter_apply,
          Set.indicator_of_notMem hrB, zero_mul, mul_zero]
      · have hB0 : μ.toOuterMeasure Bad = 0 := by
          rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
          intro x hx hxB
          exact hb ⟨x, hxB, hx⟩
        simp [hB0]
    rw [htermB, htermG, zero_add]
  · have htermG : μ.toOuterMeasure Good * μGood r = 0 := by
      simp [μGood, PMF.filter_apply, Set.indicator_of_notMem hr]
    have htermB : μ.toOuterMeasure Bad * μBad r = μ r := by
      by_cases hb : ∃ r' ∈ Bad, r' ∈ μ.support
      · have hBne : μ.toOuterMeasure Bad ≠ 0 := by
          rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
          obtain ⟨x, hxB, hx⟩ := hb
          exact ⟨x, hx, hxB⟩
        simp only [μBad, dite_eq_left_of_eq_true (eq_true hb), PMF.filter_apply,
          ← PMF.toOuterMeasure_apply, Set.indicator_of_mem (show r ∈ Bad from hr)]
        rw [← mul_assoc, mul_comm (μ.toOuterMeasure Bad), mul_assoc,
          ENNReal.mul_inv_cancel hBne (Cslib.Probability.PMF.toOuterMeasure_ne_top μ Bad), mul_one]
      · have hμ0 : μ r = 0 := (PMF.apply_eq_zero_iff μ r).mpr fun hsupp => hb ⟨r, hr, hsupp⟩
        have hB0 : μ.toOuterMeasure Bad = 0 := by
          rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
          intro x hx hxB
          exact hb ⟨x, hxB, hx⟩
        rw [hμ0, hB0, zero_mul]
    rw [htermB, htermG, add_zero]

private structure CoinMixTriple (R : Type*) where
  good : R
  bad : R
  flag : Bool

private def coinMixTripleEquiv (R : Type*) : CoinMixTriple R ≃ (R × R) × Bool where
  toFun t := ((t.good, t.bad), t.flag)
  invFun
    | ((g, b), f) => ⟨g, b, f⟩
  left_inv _ := rfl
  right_inv
    | ((_, _), _) => rfl

private instance [Fintype R] : Fintype (CoinMixTriple R) :=
  Fintype.ofEquiv _ (coinMixTripleEquiv R).symm

private theorem pi_coin_mix_coord [Fintype R] [DecidableEq R]
    (μGood μBad : PMF R) (p : I) (r : R) :
    (∑ flag : Bool, Cslib.Probability.PMF.coin p flag *
        (if flag then μBad else μGood) r) =
      ∑ t : CoinMixTriple R,
        μGood t.good * (μBad t.bad * (Cslib.Probability.PMF.coin p t.flag *
          if (if t.flag then t.bad else t.good) = r then 1 else 0)) := by
  have hG1 : ∑ g : R, μGood g = 1 := by simpa [tsum_fintype] using μGood.tsum_coe
  have hB1 : ∑ b : R, μBad b = 1 := by simpa [tsum_fintype] using μBad.tsum_coe
  rw [← Equiv.sum_comp (coinMixTripleEquiv R).symm, Fintype.sum_bool, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [coinMixTripleEquiv, Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  · calc Cslib.Probability.PMF.coin p true * μBad r
        = (∑ g : R, μGood g) *
            (∑ b : R, μBad b * (Cslib.Probability.PMF.coin p true * if b = r then 1 else 0)) := by
          rw [hG1, one_mul, Finset.sum_eq_single r
            (fun b _ hb => by simp [hb]) (fun h => absurd (mem_univ _) h)]
          simp [mul_comm]
      _ = _ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
  · calc Cslib.Probability.PMF.coin p false * μGood r
        = ∑ g : R, μGood g * (Cslib.Probability.PMF.coin p false * if g = r then 1 else 0) := by
          rw [Finset.sum_eq_single r
            (fun g _ hg => by simp [hg]) (fun h => absurd (mem_univ _) h)]
          simp [mul_comm]
      _ = ∑ g : R, μGood g *
            ((∑ b : R, μBad b) *
              (Cslib.Probability.PMF.coin p false * if g = r then 1 else 0)) := by
          simp_rw [hB1, one_mul]
      _ = _ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]

private theorem pi_coin_mix [Fintype M] [Finite R]
    (μGood μBad : M → PMF R) (p : M → I) :
    PMF.pi (fun m => (Cslib.Probability.PMF.coin (p m)).bind fun f =>
        if f then μBad m else μGood m) =
      (PMF.pi μGood).bind fun Gg => (PMF.pi μBad).bind fun Gb =>
        (PMF.pi fun m => Cslib.Probability.PMF.coin (p m)).bind fun flag =>
          PMF.pure (fun m => if flag m then Gb m else Gg m) := by
  classical
  have : Fintype R := Fintype.ofFinite R
  ext G
  simp only [Cslib.Probability.PMF.pi_apply, PMF.bind_apply, PMF.pure_apply, tsum_fintype]
  have hlhs :
      ∏ m : M, ∑ flag : Bool, Cslib.Probability.PMF.coin (p m) flag *
          (if flag then μBad m else μGood m) (G m) =
        ∏ m : M, ∑ t : CoinMixTriple R,
          μGood m t.good * (μBad m t.bad * (Cslib.Probability.PMF.coin (p m) t.flag *
            if (if t.flag then t.bad else t.good) = G m then 1 else 0)) :=
    Finset.prod_congr rfl fun m _ => pi_coin_mix_coord (μGood m) (μBad m) (p m) (G m)
  rw [hlhs, Fintype.prod_sum]
  let e : (M → CoinMixTriple R) ≃ ((M → R) × (M → R)) × (M → Bool) :=
    { toFun := fun f => ((fun m => (f m).good, fun m => (f m).bad), fun m => (f m).flag)
      invFun := fun
        | ((Gg, Gb), flag) => fun m => ⟨Gg m, Gb m, flag m⟩
      left_inv := fun _ => rfl
      right_inv := fun
        | ((_, _), _) => rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Gg _ => Finset.sum_congr rfl fun Gb _ =>
    Finset.sum_congr rfl fun flag _ => ?_
  simp only [e, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib]
  by_cases heq : G = fun m => if flag m then Gb m else Gg m
  · subst heq
    simp
  · have hne : ∃ m, (if flag m then Gb m else Gg m) ≠ G m := by
      by_contra hall
      push Not at hall
      exact heq (funext fun m => (hall m).symm)
    obtain ⟨m₀, hm₀⟩ := hne
    have h0 : (∏ m : M, if (if flag m then Gb m else Gg m) = G m then (1 : ℝ≥0∞) else 0) = 0 :=
      Finset.prod_eq_zero (mem_univ m₀) (by simp [hm₀])
    simp [heq, h0]

private theorem foCoupled_eq_foKeyless_on_good [DecidableEq M] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (pk : PK) (sk : SK) (mStar : M) (rStar : R)
    (Gg : M → R) (hGg : ∀ m, S.pke.dec sk (S.pke.encDet pk m (Gg m)) = some m)
    (H : M × CT → K) (Hq : CT → K) :
    let cStar := S.pke.encDet pk mStar rStar
    let G0 := Function.update Gg mStar rStar
    foCoupledOracle S pk sk cStar G0 H Hq = foKeylessOracle S pk cStar G0 H Hq := by
  intro cStar G0
  funext q
  cases q with
  | hashG m => rfl
  | decaps c => rfl
  | hashH m c =>
    dsimp only [foCoupledOracle, foKeylessOracle]
    by_cases hm : m = mStar
    · subst hm
      have h1 : ¬ (c ≠ cStar ∧ S.pke.encDet pk m (G0 m) = c) := by
        rintro ⟨hne, henc⟩
        exact hne (by simpa [G0, cStar] using henc.symm)
      have h2 : ¬ (c ≠ cStar ∧ S.pke.encDet pk m (G0 m) = c ∧ S.pke.dec sk c = some m) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, h2]
    · have hiff : (c ≠ cStar ∧ S.pke.encDet pk m (G0 m) = c ∧ S.pke.dec sk c = some m) ↔
          (c ≠ cStar ∧ S.pke.encDet pk m (G0 m) = c) :=
        ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, by
          rw [← b]
          simp only [G0, Function.update_of_ne hm]
          exact hGg m⟩⟩
      simp [hiff]

private def foBadFlagSet [Fintype M] [Fintype CT] (flag : M → Bool) : Finset (FOQromQuery M CT) :=
  univ.filter fun q =>
    (match q with | .hashG m => flag m | .hashH m _ => flag m | .decaps _ => false) = true

private theorem foBadFlagSet_marginal [Fintype M] [Fintype CT] [DecidableEq M] [DecidableEq CT]
    [Nonempty M] (P : ExplicitCoinPKE PK SK M R CT) (pk : PK) (sk : SK) (q : FOQromQuery M CT) :
    let p : M → I := fun m =>
      ⟨P.msgFailProb pk sk m, P.msgFailProb_nonneg pk sk m, P.msgFailProb_le_one pk sk m⟩
    let ν := PMF.pi fun m => Cslib.Probability.PMF.coin (p m)
    (∑ flag : M → Bool, if q ∈ foBadFlagSet (CT := CT) flag then (ν flag).toReal else 0) ≤
      P.keyPairMaxFailProb pk sk := by
  intro p ν
  have heval (m : M) : (∑ flag : M → Bool, if flag m = true then (ν flag).toReal else 0) =
      P.msgFailProb pk sk m := by
    have hmap := congrArg (fun d => (d true).toReal)
      (Cslib.Probability.PMF.pi_map_eval (fun m => Cslib.Probability.PMF.coin (p m)) m)
    rw [Cslib.Probability.PMF.coin_apply_toReal, ite_eq_left rfl, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])] at hmap
    change _ = (p m : ℝ)
    rw [← hmap]
    refine Finset.sum_congr rfl fun flag _ => ?_
    by_cases hf : flag m = true
    · rw [ite_eq_left hf, ite_eq_left hf.symm]
    · rw [ite_eq_right hf, ite_eq_right (Ne.symm hf), ENNReal.toReal_zero]
  cases q with
  | decaps c =>
    have : ∀ flag : M → Bool, (FOQromQuery.decaps c : FOQromQuery M CT) ∉ foBadFlagSet flag := by
      intro flag
      simp [foBadFlagSet]
    simp [this, ExplicitCoinPKE.keyPairMaxFailProb_nonneg]
  | hashG m =>
    have hm (flag : M → Bool) : (FOQromQuery.hashG m : FOQromQuery M CT) ∈ foBadFlagSet flag ↔
        flag m = true := by simp [foBadFlagSet]
    simp_rw [hm]
    rw [heval m]
    exact Finset.le_sup' (fun m => P.msgFailProb pk sk m) (mem_univ m)
  | hashH m c =>
    have hm (flag : M → Bool) : (FOQromQuery.hashH m c : FOQromQuery M CT) ∈ foBadFlagSet flag ↔
        flag m = true := by simp [foBadFlagSet]
    simp_rw [hm]
    rw [heval m]
    exact Finset.le_sup' (fun m => P.msgFailProb pk sk m) (mem_univ m)

private theorem advantage_coupled_keyless_flag_pair [Fintype M] [Fintype CT] [Fintype V]
    [Fintype W] [DecidableEq M] [DecidableEq CT] [DecidableEq V] [DecidableEq W] [Nonempty M]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool)
    (pk : PK) (sk : SK) (mStar : M) (rStar : R) (H : M × CT → K) (Hq : CT → K) (kRand : K)
    (Gg Gb : M → R) (hGg : ∀ m, S.pke.dec sk (S.pke.encDet pk m (Gg m)) = some m) :
    let cStar := S.pke.encDet pk mStar rStar
    let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
    let p : M → I := fun m =>
      ⟨S.pke.msgFailProb pk sk m, S.pke.msgFailProb_nonneg pk sk m,
        S.pke.msgFailProb_le_one pk sk m⟩
    let ν := PMF.pi fun m => Cslib.Probability.PMF.coin (p m)
    let Gof (flag : M → Bool) :=
      Function.update (fun m => if flag m then Gb m else Gg m) mStar rStar
    (Game.advantage
      (ν.bind fun flag =>
        quantumRunGame step (A.alg ch) (foCoupledOracle S pk sk cStar (Gof flag) H Hq) (A.acc ch))
      (ν.bind fun flag =>
        quantumRunGame step (A.alg ch) (foKeylessOracle S pk cStar (Gof flag) H Hq) (A.acc ch)) :
      ℝ) ≤ 4 * (A.queryBound : ℝ) * Real.sqrt (S.pke.keyPairMaxFailProb pk sk) := by
  intro cStar ch p ν Gof
  let G0 := Function.update Gg mStar rStar
  have hGeq (flag : M → Bool) (m : M) (hf : flag m = false) : Gof flag m = G0 m := by
    by_cases hm : m = mStar <;> simp [Gof, G0, hm, hf]
  have hf_false (flag : M → Bool) (m : M)
      (h1 : FOQromQuery.hashG m ∉ foBadFlagSet (CT := CT) flag) :
      flag m = false := by
    cases h : flag m with | false => rfl | true => exact absurd (by simp [foBadFlagSet, h]) h1
  have hf_falseH (flag : M → Bool) (m : M) (c : CT)
      (h1 : FOQromQuery.hashH m c ∉ foBadFlagSet flag) : flag m = false := by
    cases h : flag m with | false => rfl | true => exact absurd (by simp [foBadFlagSet, h]) h1
  have h1 := advantage_quantumGame_le_of_marginal_hiding step (A.alg ch) (A.norm_init ch)
    (foCoupledOracle S pk sk cStar G0 H Hq) ν
    (fun flag => foCoupledOracle S pk sk cStar (Gof flag) H Hq) foBadFlagSet
    A.queryBound (A.queries_le ch)
    (fun flag _ q hq => by
      cases q with
      | decaps c => rfl
      | hashG m => simp [foCoupledOracle, hGeq flag m (hf_false flag m hq)]
      | hashH m c => simp [foCoupledOracle, hGeq flag m (hf_falseH flag m c hq)])
    (foBadFlagSet_marginal S.pke pk sk) (A.acc ch)
  have h2 := advantage_quantumGame_le_of_marginal_hiding step (A.alg ch) (A.norm_init ch)
    (foKeylessOracle S pk cStar G0 H Hq) ν
    (fun flag => foKeylessOracle S pk cStar (Gof flag) H Hq) foBadFlagSet
    A.queryBound (A.queries_le ch)
    (fun flag _ q hq => by
      cases q with
      | decaps c => rfl
      | hashG m => simp [foKeylessOracle, hGeq flag m (hf_false flag m hq)]
      | hashH m c => simp [foKeylessOracle, hGeq flag m (hf_falseH flag m c hq)])
    (foBadFlagSet_marginal S.pke pk sk) (A.acc ch)
  rw [foCoupled_eq_foKeyless_on_good S pk sk mStar rStar Gg hGg H Hq] at h1
  have htri :
      (Game.advantage
        (ν.bind fun flag =>
          quantumRunGame step (A.alg ch) (foCoupledOracle S pk sk cStar (Gof flag) H Hq) (A.acc ch))
        (ν.bind fun flag =>
          quantumRunGame step (A.alg ch)
            (foKeylessOracle S pk cStar (Gof flag) H Hq) (A.acc ch)) : ℝ) ≤
      (Game.advantage
        (ν.bind fun flag =>
          quantumRunGame step (A.alg ch) (foCoupledOracle S pk sk cStar (Gof flag) H Hq) (A.acc ch))
        (quantumRunGame step (A.alg ch) (foKeylessOracle S pk cStar G0 H Hq) (A.acc ch)) : ℝ) +
      (Game.advantage
        (ν.bind fun flag =>
          quantumRunGame step (A.alg ch) (foKeylessOracle S pk cStar (Gof flag) H Hq) (A.acc ch))
        (quantumRunGame step (A.alg ch) (foKeylessOracle S pk cStar G0 H Hq) (A.acc ch)) : ℝ) := by
    rw [Game.advantage_comm (ν.bind fun flag =>
      quantumRunGame step (A.alg ch) (foKeylessOracle S pk cStar (Gof flag) H Hq) (A.acc ch))]
    exact_mod_cast Game.advantage_triangle
      (ν.bind fun flag =>
        quantumRunGame step (A.alg ch) (foCoupledOracle S pk sk cStar (Gof flag) H Hq) (A.acc ch))
      (quantumRunGame step (A.alg ch) (foKeylessOracle S pk cStar G0 H Hq) (A.acc ch))
      (ν.bind fun flag =>
        quantumRunGame step (A.alg ch) (foKeylessOracle S pk cStar (Gof flag) H Hq) (A.acc ch))
  linarith

private theorem fo_coinTable_resample_mix [Fintype M] [Fintype CT] [Fintype V] [Fintype W]
    [DecidableEq M] [DecidableEq CT] [DecidableEq V] [DecidableEq W] [Finite R] [Finite K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) (pk : PK)
    (μGood μBad : M → PMF R) (p : M → I)
    (hcoin : S.coinTable = (PMF.pi μGood).bind fun Gg => (PMF.pi μBad).bind fun Gb =>
      (PMF.pi fun m => Cslib.Probability.PMF.coin (p m)).bind fun flag =>
        PMF.pure (fun m => if flag m then Gb m else Gg m))
    (mk : CT → (M → R) → (M × CT → K) → (CT → K) → FOQromQuery M CT → FOQromResp R K) :
    (S.coinTable.bind fun G => (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
      (ProbComp.eval S.sampleMsg).bind fun mStar => (ProbComp.eval S.sampleKey).bind fun kRand =>
        let cStar := encT S.pke G pk mStar
        let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
        quantumRunGame step (A.alg ch) (mk cStar G H Hq) (A.acc ch)) =
    (ProbComp.eval S.sampleMsg).bind fun mStar =>
      (ProbComp.eval S.pke.sampleCoins).bind fun rStar =>
      (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
        (ProbComp.eval S.sampleKey).bind fun kRand => (PMF.pi μGood).bind fun Gg =>
          (PMF.pi μBad).bind fun Gb =>
            (PMF.pi fun m => Cslib.Probability.PMF.coin (p m)).bind fun flag =>
              let cStar := S.pke.encDet pk mStar rStar
              let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
              let G := Function.update (fun m => if flag m then Gb m else Gg m) mStar rStar
              quantumRunGame step (A.alg ch) (mk cStar G H Hq) (A.acc ch) := by
  rw [PMF.bind_comm S.coinTable (S.keyTable (M × CT))]
  conv_lhs =>
    enter [2, H]
    rw [PMF.bind_comm S.coinTable (S.keyTable CT)]
    enter [2, Hq]
    rw [PMF.bind_comm S.coinTable (ProbComp.eval S.sampleMsg)]
  rw [PMF.bind_comm (S.keyTable (M × CT)) (S.keyTable CT)]
  conv_lhs =>
    enter [2, Hq]
    rw [PMF.bind_comm (S.keyTable (M × CT)) (ProbComp.eval S.sampleMsg)]
  rw [PMF.bind_comm (S.keyTable CT) (ProbComp.eval S.sampleMsg)]
  refine congrArg (ProbComp.eval S.sampleMsg).bind (funext fun mStar => ?_)
  rw [PMF.bind_comm (S.keyTable CT) (S.keyTable (M × CT))]
  conv_lhs =>
    enter [2, H, 2, Hq]
    simp only [encT]
    rw [bind_coinTable_update S mStar (fun G rStar =>
      (ProbComp.eval S.sampleKey).bind fun kRand =>
        let cStar := S.pke.encDet pk mStar rStar
        let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
        quantumRunGame step (A.alg ch) (mk cStar G H Hq) (A.acc ch))]
  conv_lhs =>
    enter [2, H]
    rw [PMF.bind_comm (S.keyTable CT) (ProbComp.eval S.pke.sampleCoins)]
  rw [PMF.bind_comm (S.keyTable (M × CT)) (ProbComp.eval S.pke.sampleCoins)]
  refine congrArg (ProbComp.eval S.pke.sampleCoins).bind (funext fun rStar =>
    congrArg (S.keyTable (M × CT)).bind (funext fun H =>
      congrArg (S.keyTable CT).bind (funext fun Hq => ?_)))
  rw [PMF.bind_comm S.coinTable (ProbComp.eval S.sampleKey)]
  refine congrArg (ProbComp.eval S.sampleKey).bind (funext fun kRand => ?_)
  rw [hcoin]
  simp only [PMF.bind_bind, PMF.pure_bind]

private theorem advantage_coupled_keyless_fixed_keys [Fintype M] [Fintype CT] [Fintype V]
    [Fintype W] [DecidableEq M] [DecidableEq CT] [DecidableEq V] [DecidableEq W] [Nonempty M]
    [Finite R] [Finite K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) (pk : PK) (sk : SK) :
    (Game.advantage
      (S.coinTable.bind fun G => (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
        (ProbComp.eval S.sampleMsg).bind fun mStar => (ProbComp.eval S.sampleKey).bind fun kRand =>
          let cStar := encT S.pke G pk mStar
          let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
          quantumRunGame step (A.alg ch) (foCoupledOracle S pk sk cStar G H Hq) (A.acc ch))
      (S.coinTable.bind fun G => (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
        (ProbComp.eval S.sampleMsg).bind fun mStar => (ProbComp.eval S.sampleKey).bind fun kRand =>
          let cStar := encT S.pke G pk mStar
          let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
          quantumRunGame step (A.alg ch) (foKeylessOracle S pk cStar G H Hq) (A.acc ch)) : ℝ) ≤
      4 * (A.queryBound : ℝ) * Real.sqrt (S.pke.keyPairMaxFailProb pk sk) := by
  classical
  by_cases hgood : ∀ m : M, S.pke.msgFailProb pk sk m < 1
  · let μ := ProbComp.eval S.pke.sampleCoins
    let Good (m : M) : Set R := {r | S.pke.dec sk (S.pke.encDet pk m r) = some m}
    let Bad (m : M) : Set R := {r | S.pke.dec sk (S.pke.encDet pk m r) ≠ some m}
    let μGood (m : M) := μ.filter (Good m) (goodEvent_pos_of_fail_lt_one S.pke pk sk m (hgood m))
    let μBad (m : M) :=
      if hb : ∃ r ∈ Bad m, r ∈ μ.support then μ.filter (Bad m) hb else μGood m
    let p (m : M) : I :=
      ⟨S.pke.msgFailProb pk sk m, S.pke.msgFailProb_nonneg pk sk m,
        S.pke.msgFailProb_le_one pk sk m⟩
    have hcoin : S.coinTable = (PMF.pi μGood).bind fun Gg => (PMF.pi μBad).bind fun Gb =>
        (PMF.pi fun m => Cslib.Probability.PMF.coin (p m)).bind fun flag =>
          PMF.pure (fun m => if flag m then Gb m else Gg m) := by
      rw [← pi_coin_mix μGood μBad p]
      exact congrArg PMF.pi (funext fun m => sampleCoins_goodBad_coupling S.pke pk sk m (hgood m))
    rw [fo_coinTable_resample_mix S step A b pk μGood μBad p hcoin
          (fun cStar G H Hq => foCoupledOracle S pk sk cStar G H Hq),
        fo_coinTable_resample_mix S step A b pk μGood μBad p hcoin
          (fun cStar G H Hq => foKeylessOracle S pk cStar G H Hq)]
    refine Game.advantage_bind_le _ _ _ fun mStar =>
      Game.advantage_bind_le _ _ _ fun rStar =>
        Game.advantage_bind_le _ _ _ fun H =>
          Game.advantage_bind_le _ _ _ fun Hq =>
            Game.advantage_bind_le _ _ _ fun kRand => ?_
    have hnn : 0 ≤ 4 * (A.queryBound : ℝ) * Real.sqrt (S.pke.keyPairMaxFailProb pk sk) := by
      positivity
    refine NNReal.coe_le_coe.mpr (Game.advantage_bind_le_of_support (PMF.pi μGood) _ _
      (ε := ⟨4 * (A.queryBound : ℝ) * Real.sqrt (S.pke.keyPairMaxFailProb pk sk), hnn⟩)
      fun Gg hmem => NNReal.coe_le_coe.mp (Game.advantage_bind_le _ _ _ fun Gb =>
        advantage_coupled_keyless_flag_pair S step A b pk sk mStar rStar H Hq kRand Gg Gb
          fun m => by
            rw [PMF.mem_support_iff, Cslib.Probability.PMF.pi_apply] at hmem
            by_contra hnot
            exact hmem (Finset.prod_eq_zero (mem_univ m) (by
              simp [μGood, PMF.filter_apply,
                Set.indicator_of_notMem (show Gg m ∉ Good m from hnot)]))))
  · push Not at hgood
    obtain ⟨m₀, hm₀⟩ := hgood
    have hmax1 : 1 ≤ S.pke.keyPairMaxFailProb pk sk :=
      hm₀.trans (Finset.le_sup' (fun m => S.pke.msgFailProb pk sk m) (mem_univ m₀))
    by_cases hq : A.queryBound = 0
    · have heq : ∀ G H Hq mStar kRand,
          let cStar := encT S.pke G pk mStar
          let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
          quantumRunGame step (A.alg ch) (foCoupledOracle S pk sk cStar G H Hq) (A.acc ch) =
            quantumRunGame step (A.alg ch) (foKeylessOracle S pk cStar G H Hq) (A.acc ch) :=
        fun G H Hq mStar kRand => quantumRunGame_eq_of_queries_zero step _
          (Nat.eq_zero_of_le_zero (hq ▸ A.queries_le _)) _ _ _
      simp_rw [heq]
      simp only [Game.advantage_self, NNReal.coe_zero]
      positivity
    · have h1 : (1 : ℝ) ≤ A.queryBound := by exact_mod_cast Nat.pos_of_ne_zero hq
      have hsqrt1 : 1 ≤ Real.sqrt (S.pke.keyPairMaxFailProb pk sk) :=
        Real.sqrt_one ▸ Real.sqrt_le_sqrt hmax1
      refine (NNReal.coe_le_coe.mpr (Game.advantage_le_one _ _)).trans ?_
      rw [NNReal.coe_one]
      nlinarith

/-- **Hop 3 (`foQromCoupledGame` → `foQromKeylessGame`)**: decoupling the secret key `sk` from
the coupled oracle costs at most `4 · q · √δ` for any `δ`-correct PKE. -/
theorem advantage_foQrom_coupled_keyless_le [Fintype M] [Fintype CT] [Fintype V] [Fintype W]
    [DecidableEq M] [DecidableEq CT] [DecidableEq V] [DecidableEq W] [Nonempty M]
    [Finite R] [Finite K] [Finite PK] [Finite SK]
    (S : Scheme PK SK M R CT K) {δ : ℝ} (hδ : S.pke.DeltaCorrect δ)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) :
    (Game.advantage (foQromCoupledGame S step A b) (foQromKeylessGame S step A b) : ℝ) ≤
      4 * (A.queryBound : ℝ) * Real.sqrt δ := by
  have : Fintype PK := Fintype.ofFinite PK
  have : Fintype SK := Fintype.ofFinite SK
  have havg : (Game.advantage (foQromCoupledGame S step A b) (foQromKeylessGame S step A b) : ℝ) ≤
      ∑ keys : PK × SK, (ProbComp.eval S.pke.keyGen keys).toReal *
        (4 * (A.queryBound : ℝ) * Real.sqrt (S.pke.keyPairMaxFailProb keys.1 keys.2)) := by
    unfold foQromCoupledGame foQromKeylessGame
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.bind_apply_toReal,
      ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun keys _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simpa only [Game.coe_advantage, Game.coe_succProbability] using
      advantage_coupled_keyless_fixed_keys S step A b keys.1 keys.2
  have hjen := Cslib.Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum (ProbComp.eval S.pke.keyGen)
    (f := fun keys => S.pke.keyPairMaxFailProb keys.1 keys.2) (1 : ℝ)
    (fun keys => S.pke.keyPairMaxFailProb_nonneg keys.1 keys.2)
    (fun keys => S.pke.keyPairMaxFailProb_le_one keys.1 keys.2)
  rw [tsum_fintype, tsum_fintype] at hjen
  have hδsum : (∑ keys : PK × SK, (ProbComp.eval S.pke.keyGen keys).toReal *
      S.pke.keyPairMaxFailProb keys.1 keys.2) ≤ δ := by
    have heq : (∑ keys : PK × SK, (ProbComp.eval S.pke.keyGen keys).toReal *
        S.pke.keyPairMaxFailProb keys.1 keys.2) =
        (S.pke.keyGen.expect fun keys =>
          ENNReal.ofReal (S.pke.keyPairMaxFailProb keys.1 keys.2)).toReal := by
      rw [ProbComp.expect, tsum_fintype, ENNReal.toReal_sum (fun keys _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top)]
      refine sum_congr rfl fun keys _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (S.pke.keyPairMaxFailProb_nonneg ..)]
    exact heq.trans_le hδ
  calc _ ≤ 4 * (A.queryBound : ℝ) * ∑ keys : PK × SK,
            (ProbComp.eval S.pke.keyGen keys).toReal *
              Real.sqrt (S.pke.keyPairMaxFailProb keys.1 keys.2) := by
          refine havg.trans_eq ?_
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
    _ ≤ 4 * (A.queryBound : ℝ) * Real.sqrt (∑ keys : PK × SK,
          (ProbComp.eval S.pke.keyGen keys).toReal * S.pke.keyPairMaxFailProb keys.1 keys.2) := by
          gcongr
    _ ≤ 4 * (A.queryBound : ℝ) * Real.sqrt δ := by gcongr

end Hop3

end Cslib.Crypto.Protocols.FujisakiOkamoto.QROM
