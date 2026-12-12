/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Encoding
import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.Mixture
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Yao's protocol in the plain model: empty coalition and corrupted garbler security

This module is a step towards the plain-model statement of Theorem 7 of Lindell and Pinkas
[LindellPinkas2009] (#6045, criterion 2), not the full two-party theorem. It fixes how machines get
the function descriptions of the plain-model family `Yao.kdfDDHProbFamily Gs F H c`, proves the
asymptotic statistical bound for a corrupted garbler, and combines it with the uniform strict-PPT
certificate `Yao.isPPT_kdfDDHProbSim_garbler` (`Simulators.lean`) to establish
`ProtocolFamily.SemiHonestSecure` for both the empty coalition `∅` and a corrupted garbler `{0}`.
**Case 2 (corrupted evaluator `{1}`) remains open under #6045**: no reduction PPT certificate is
proved here and no hardness assumption is applied.

## How machines get the circuit

The family takes the function descriptions as a parameter `c : ℕ → Yao.Params Gs`. Its public
parameters are the group descriptions of `F` only, and `Yao.kdfDDHProbEncoding` writes no function
description. Efficiency statements about the family use one convention: **the family of function
descriptions is uniform**, that is

`ComputableInPolyTime c encUnary (Yao.encParams encFn)`,

together with `ComputableInPolyTime Gs.inLen encFn encUnary`, the hypothesis of the hybrid-model
theorems of `CslibFrontier/Crypto/Protocols/MPC/Yao/Security.lean`. Every simulator, environment
and reduction reads `1ⁿ` and computes `c n` from it. The public parameters of the family are not
changed, so the definitions of the earlier steps stand as they are.

This differs from `Yao.family`, whose public parameters are the function description, drawn by a
setup law and given to the environment. A uniform family is the case of a deterministic sampler
there (`fun n => pure (c n)`); a randomized choice of the function is not covered here. How either
form compares with the statement of [LindellPinkas2009] was not checked against the source in this
step.

`Yao.encParams_evaluatorLen_polyTime` (`CslibFrontier/Crypto/Protocols/MPC/Yao/Family.lean`) is
the first consequence: the number of transfers `(c n).evaluatorLen` is computed in polynomial time,
so it is polynomially bounded (`ComputableInPolyTime.polynomiallyBounded`), and so is the number
`Nat.log 2 k + 1` of fair coins that draw a transfer below a power of two above `k` transfers, with
`2 ^ (Nat.log 2 k + 1) ≤ 2 * k + 2`.

## What is proved

* `Yao.negligible_advantage_kdfDDHProbFamily_garbler` (corrupted garbler): when the number of
  transfers is polynomially bounded, the advantage of **every** environment, efficient or not,
  between the real game and the ideal game with the composed simulator family `Yao.kdfDDHProbSim`
  is negligible. It is the asymptotic form of the statistical bound
  `Yao.advantage_idealGame_realGame_kdfDDHProbFamily_garbler_le`.
* `Yao.kdfDDHProbFamily_semiHonestSecure_empty` (empty coalition `∅`): `Yao.kdfDDHProbFamily` is
  semi-honest secure against `∅` for every encoding with exact `0` advantage for all `n ≥ 1`, with
  no hardness assumption and no polynomial bound on `(c n).evaluatorLen`.
* `Yao.kdfDDHProbFamily_semiHonestSecure_garbler` (Case 1, corrupted garbler `{0}`): under the
  uniform circuit-family convention and polynomial-time coin counts of `Gs`, `Yao.kdfDDHProbFamily`
  satisfies `ProtocolFamily.SemiHonestSecure` at `{0}` for `Yao.kdfDDHProbEncoding Gs F H c`,
  witnessed by the composed simulator certified uniform strict PPT in
  `Yao.isPPT_kdfDDHProbSim_garbler`. Security is unconditional (statistical) and requires no
  hardness assumption; the key length `msgLen n` may grow with `n`.

## What is not proved

* **Case 2 (corrupted evaluator `{1}`) has no `ProtocolFamily.SemiHonestSecure` theorem yet.**
  The finite bound `Yao.advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul`
  (`DrawnTransfer.lean`) now asks the derived key length `msgLen n` only on the support of
  `ProbComp.eval (setup n)`, and the composed evaluator simulator is certified PPT in
  `Yao.isPPT_kdfDDHProbSim_evaluator` (`Simulators.lean`). Turning the finite bound into
  `ProtocolFamily.SemiHonestSecure` at `{1}` still requires PPT certificates for the three
  reductions (`Yao.kdfDDHProbEnvToPrvSim`, `PrimeOrderGroupFamily.roundEnvToKDFDistinguisher` and
  `PrimeOrderGroupFamily.roundEnvToDDHDistinguisher`) and applying `prv.sim`, `F.SecureKDF` and
  `F.DDH` (#6045).

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.negligible_advantage_kdfDDHProbFamily_garbler`
* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_semiHonestSecure_empty`
* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_semiHonestSecure_garbler`

## References

* [Y. Lindell and B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Garbling Turing.MultiTapeTM
open scoped NNReal

variable {Fn : Type} {Gs : Scheme Fn}

/-- Step towards [LindellPinkas2009], Theorem 7 for a corrupted garbler, not the full two-party
theorem (#6045): this lemma proves the statistical bound over arbitrary environments;
`Yao.kdfDDHProbFamily_semiHonestSecure_garbler` pairs it with `Yao.isPPT_kdfDDHProbSim_garbler` to
establish `ProtocolFamily.SemiHonestSecure` at `{0}`, while Case 2 (corrupted evaluator `{1}`)
remains open under #6045.

Let the group description be drawn from any setup law, and let `Z` be **any** environment, efficient
or not, against the plain-model family `Yao.kdfDDHProbFamily Gs F H c` with a corrupted garbler.
Suppose that

* the garbling scheme `Gs` is correct with a projective encoding and tokens of length `msgLen n`
  (`Gs.HasTokenLength`),
* every derived key `H (d, F.encode d r)` has length `msgLen n` for every group description `d`
  that the setup law can draw at `n`,
* the simulators at the coalition `{0}` are `Yao.garblerSim Gs n (c n)` for Yao's protocol,
  `maskedOTSenderSim` with the fair-coin pads for the masked transfer and
  `F.ddhOTSenderSimProb n d` for the DDH transfer, and
* the number of transfers `(c n).evaluatorLen` is polynomially bounded.

Then the advantage of `Z` between `ProtocolFamily.realGame` and `ProtocolFamily.idealGame` with the
composed simulator family `Yao.kdfDDHProbSim` is negligible: it is at most
`(c n).evaluatorLen * (2 / 2 ^ n)` from `n = 1` on
(`Yao.advantage_idealGame_realGame_kdfDDHProbFamily_garbler_le`). No hardness assumption is
involved. The key length `msgLen n` may grow with `n`. -/
theorem negligible_advantage_kdfDDHProbFamily_garbler
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (T₁ : (n : ℕ) → (I : Finset (Fin 2)) →
      CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {0})
    (hT₁ : ∀ n, T₁ n {0} = garblerSim Gs n (c n))
    (hSm : ∀ n d, Sm n d {0} = maskedOTSenderSim (F.kdfPadsProb n d))
    (hS₂ : ∀ n d, S₂ n d {0} = F.ddhOTSenderSimProb n d)
    (hH : ∀ n, ∀ d ∈ (setup n).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n))
    (hk : PolynomiallyBounded fun n => (c n).evaluatorLen) :
    Negligible fun n => Game.advantage
      ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld) setup {0} Z n)
      ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n)) setup {0}
        (kdfDDHProbSim F H c T₁ Sm S₂ {0}) Z n) := by
  have hle : ∀ᶠ n in Filter.atTop, Game.advantage
      ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld) setup {0} Z n)
      ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n)) setup {0}
        (kdfDDHProbSim F H c T₁ Sm S₂ {0}) Z n) ≤
      ((c n).evaluatorLen : ℝ≥0) * (2 / (2 : ℝ≥0) ^ n) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [Game.advantage_comm]
    simpa only [Nat.cast_ofNat] using
      advantage_idealGame_realGame_kdfDDHProbFamily_garbler_le hproj hcorrect F setup H msgLen c
        T₁ Sm S₂ Z hn (hT₁ n) (hSm n) (hS₂ n) (hH n) (hlabel n)
  negligible eventually hle

/-- Closed default simulator family for `Yao.protocol` equal to `garblerSim` at `{0}`. -/
private noncomputable def garblerT₁ (c : ℕ → Params Gs) (n : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (schedule (c n)) (Input (c n)) Coins (fun _ => List Bool) I :=
  if h : I = {0} then h ▸ garblerSim Gs n (c n)
  else fun xI _ => pure fun i =>
    match i.val, xI i with
    | 0, x₀ => garblerView (c n) x₀ [] []
    | 1, x₁ => evaluatorView (c n) x₁ ⟨[], [], []⟩ fun _ => []

/-- Closed default simulator family for `maskedOT` equal to `maskedOTSenderSim` at `{0}`. -/
private noncomputable def garblerSm (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) :
    CoalitionSimulator (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J :=
  if h : J = {0} then h ▸ maskedOTSenderSim (F.kdfPadsProb n d)
  else fun xI _ => pure fun i =>
    match i.val, xI i with
    | 0, m => maskedOTSenderView m (F.generator d, F.generator d)
    | 1, σ => maskedOTReceiverView σ (F.generator d) ([], [])

/-- Closed default simulator family for `ddhOTProtocolWith` equal to `F.ddhOTSenderSimProb` at
`{0}`. -/
private noncomputable def garblerS₂ (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) :
    CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J :=
  if h : J = {0} then h ▸ F.ddhOTSenderSimProb n d
  else fun xI _ => pure fun i =>
    match i.val, xI i with
    | 0, m => ddhOTSenderViewWith m ⟨[], [], [], [], []⟩ (F.generator d, F.generator d)
    | 1, σ => ddhOTReceiverViewWith σ [] (F.generator d)
      ((F.generator d, F.generator d), (F.generator d, F.generator d))

/-- Any `PMF` over a `Unique` type equals `PMF.pure default`. -/
private theorem pmf_eq_pure_of_unique {α : Type} [Unique α] (p : PMF α) :
    p = PMF.pure default := by
  ext x
  rcases Subsingleton.elim x default with rfl
  simp only [PMF.pure_apply, ↓reduceIte]
  simpa [tsum_eq_single default fun y hy => False.elim (hy (Subsingleton.elim y default))] using
    p.tsum_coe

/-- Projecting a `{0}` (or any `J`) `idealJoint = realJoint` equality to `∅` gives exact equality
at `∅` for every empty-coalition simulator `S₀`. -/
private theorem idealJoint_empty_of_eq {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} {f : Functionality m In Out}
    {P : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {J : Finset (Fin m)} {SJ : CoalitionSimulator sc In Coins Out J}
    (S₀ : CoalitionSimulator sc In Coins Out ∅) {x : (i : Fin m) → In i}
    (hJ : (idealJoint f J SJ x).eval = P.realJoint W J x) :
    (idealJoint f ∅ S₀ x).eval = P.realJoint W ∅ x := by
  have hmap := congrArg (PMF.map (Prod.map (fun _ => (default : (i : (∅ : Finset (Fin m))) →
      PartyView In Coins sc i.val)) id)) hJ
  have hlhs : (idealJoint f J SJ x).eval.map (Prod.map (fun _ =>
      (default : (i : (∅ : Finset (Fin m))) → PartyView In Coins sc i.val)) id) =
      (idealJoint f ∅ S₀ x).eval := by
    simp only [idealJoint, pmf_norm]
    refine congrArg ((f x).eval.bind ·) (funext fun a => ?_)
    dsimp only [Prod.map, id_eq]
    rw [PMF.bind_const, pmf_eq_pure_of_unique (S₀ ((∅ : Finset (Fin m)).restrict x)
      ((∅ : Finset (Fin m)).restrict a)).eval, PMF.pure_bind]
  have hrhs : (P.realJoint W J x).map (Prod.map (fun _ =>
      (default : (i : (∅ : Finset (Fin m))) → PartyView In Coins sc i.val)) id) =
      P.realJoint W ∅ x := by
    simp only [Protocol.realJoint, pmf_norm]
    exact congrArg (PMF.map · (P.evalWith W x))
      (funext fun _ => Prod.ext (Subsingleton.elim _ _) rfl)
  exact hlhs.symm.trans (hmap.trans hrhs)

/-- Any two empty-coalition simulators induce the same `idealJoint` distribution. -/
private theorem idealJoint_empty_congr {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (f : Functionality m In Out)
    (S₁ S₂ : CoalitionSimulator sc In Coins Out ∅) (x : (i : Fin m) → In i) :
    (idealJoint f ∅ S₁ x).eval = (idealJoint f ∅ S₂ x).eval := by
  simp only [idealJoint, pmf_norm]
  refine congrArg ((f x).eval.bind ·) (funext fun a => ?_)
  rw [pmf_eq_pure_of_unique (S₁ ((∅ : Finset (Fin m)).restrict x)
    ((∅ : Finset (Fin m)).restrict a)).eval,
    pmf_eq_pure_of_unique (S₂ ((∅ : Finset (Fin m)).restrict x)
    ((∅ : Finset (Fin m)).restrict a)).eval]

/-- Each inner `ddhOTProbProtocol` hop in `composeRoundEnv` over `∅` has zero advantage. -/
private theorem advantage_ddhOTProb_roundGame_empty_nonpos
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (n : ℕ) (d : F.Desc)
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator (ddhOTSchedule (F.Carrier d))
      (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (OTOut (F.Carrier d)) J)
    (hS₂ : S₂ ∅ = SimulatorFamily.empty F.ddhOTProbFamily n d)
    (q₀ : (i : Fin 2) → OTIn (List Bool) i)
    (guess₀ : ((i : (∅ : Finset (Fin 2))) → PartyView (OTIn (List Bool))
      (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (MaskedOTCoins (F.Carrier d)) (maskedOTSchedule (F.Carrier d) (List Bool)))
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))) i.val) ×
      ((i : Fin 2) → OTOut (List Bool) i) → ProbComp Bool) :
    Game.advantage
      ((composeRoundEnv (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
          (fun _ => S₂) ∅ q₀ guess₀ 0).bind
        (Composition.roundGame fun op J q =>
          (idealJoint (otWorld (F.Carrier d) op) J (S₂ J) q).eval))
      ((composeRoundEnv (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
          (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol n d)
          (fun _ => S₂) ∅ q₀ guess₀ 0).bind
        (Composition.roundGame fun _ J q =>
          (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q)) ≤
      0 := by
  refine Game.advantage_bind_le_of_support _ _ _ fun x' hx' => ?_
  rcases x' with b | c₂
  · exact Game.advantage_self _ |>.le
  · have hJ0 : c₂.coalition = ∅ :=
      Composition.ForallChallenge.of_mem_support_composeRoundEnv (Q := fun _ J _ => J = ∅)
        _ _ _ _ _ _ _ _ _ (fun _ _ => by
          refine ⟨Finset.ext fun _ => Composition.mem_subCoalition, fun _ => trivial⟩) hx'
    rcases c₂ with ⟨⟨⟩, J, q, _⟩
    dsimp only at hJ0
    have hddh : (idealJoint (otWorld (F.Carrier d) ()) J (S₂ J) q).eval =
        (F.ddhOTProbProtocol n d).realJoint noOracleWorld J q := by
      rw [hJ0, hS₂]; exact F.idealJoint_ddhOTProb_empty n d q
    simp only [Composition.roundGame, Sum.elim_inr, hddh, Game.advantage_self, le_rfl]

/-- Any masked-DDH-OT transfer on an input whose chosen string has length `msgLen` has zero
advantage at `∅`. -/
private theorem advantage_maskedOT_empty_nonpos
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen n : ℕ)
    (d : F.Desc) (hHd : ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen)
    (Sm : (J : Finset (Fin 2)) → CoalitionSimulator (maskedOTSchedule (F.Carrier d) (List Bool))
      (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (q : (i : Fin 2) → OTIn (List Bool) i) (hq : (otOutputs q 1).length = msgLen)
    (guess : _ → ProbComp Bool) :
    Game.advantage ((idealJoint (otFunctionality (List Bool)) ∅ (Sm ∅) q).eval.bind
        fun r => (guess r).eval)
      (((maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d)).realJoint
          (otWorld (F.Carrier d)) ∅ q).bind
        fun r => (guess r).eval) ≤ 0 := by
  have hm := idealJoint_empty_of_eq (Sm ∅)
    (idealJoint_maskedOT_sender (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d) q
      fun r => F.kdfMask_kdfMask H d r (by rw [hHd r]; exact hq))
  rw [hm, Game.advantage_self]

/-- Step towards [LindellPinkas2009], Theorem 7 for the empty coalition `∅`, not the full
two-party theorem (Case 2, corrupted evaluator `{1}`, remains open under #6045).

Under any setup law, projective and correct garbling with tokens of length `msgLen n`, and derived
keys of length `msgLen n` on the support of `setup n`, the plain-model family
`Yao.kdfDDHProbFamily Gs F H c` is semi-honest secure against `∅` for every encoding `E` with exact
`0` advantage at all `n ≥ 1`. No hardness assumption and no polynomial bound on `(c n).evaluatorLen`
are required, and `msgLen n` may grow with `n`. -/
theorem kdfDDHProbFamily_semiHonestSecure_empty
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (hH : ∀ n, ∀ d ∈ (setup n).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n))
    (E : (kdfDDHProbFamily Gs F H c).Encoding) :
    (kdfDDHProbFamily Gs F H c).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun n _ => functionality Gs (c n)) setup ∅ E := by
  refine ProtocolFamily.SemiHonestSecure.empty_of_forall_negligible
    (I := ∅) (S := SimulatorFamily.empty (kdfDDHProbFamily Gs F H c)) (fun Z => ?_) E
  have hzero : ∀ᶠ n in Filter.atTop,
      ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld) setup ∅ Z n).advantage
        ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n)) setup ∅
          (SimulatorFamily.empty (kdfDDHProbFamily Gs F H c)) Z n) ≤ (0 : ℝ≥0) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame, pmf_norm]
    peel_binds d ch
    rw [Game.advantage_comm]
    let S₂ : (J : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ J := fun J =>
      if h : J = ∅ then h ▸ SimulatorFamily.empty F.ddhOTProbFamily n d else garblerS₂ F n d J
    rw [idealJoint_empty_congr (Yao.functionality Gs (c n))
      (SimulatorFamily.empty (kdfDDHProbFamily Gs F H c) n d)
      (composeSim (protocol Gs n (c n)) (garblerT₁ c n ∅) fun _ J =>
        composeSim (seqBatchOT (c n).evaluatorLen (List Bool))
          (seqBatchOTSim (c n).evaluatorLen (List Bool) J) fun _ J =>
          composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
            (garblerSm F n d J) fun _ => S₂) ch.inputs]
    have hmix := advantage_bind_compose_seqBatchOT_maskedOT_le_sum_roundGame
      (m := fun _ : Unit => 2) (spec₂ := fun _ : Unit => noOracleSpec)
      (sc₂ := fun _ : Unit => ddhOTSchedule (F.Carrier d))
      (Coins₂ := fun _ : Unit => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (G := fun _ : Unit => F.Carrier d) (M := List Bool) (p := PMF.pure (Sum.inr ()))
      (k := (c n).evaluatorLen) (sc₁ := fun _ => schedule (c n)) (In := fun _ => Input (c n))
      (Coins₁ := fun _ => Coins) (Out := fun _ _ => List Bool) (fun () => protocol Gs n (c n))
      (fun () => F.kdfMask H d) (fun () => F.kdfMask H d) (fun () => F.kdfPadsProb n d)
      (fun () => noOracleWorld) (fun () => F.ddhOTProbProtocol n d) (fun () => garblerSm F n d)
      (fun () => S₂) (fun () => Yao.functionality Gs (c n)) (fun () => garblerT₁ c n)
      (fun () => ∅) (fun () => ch.inputs) (fun () r => Z.guess n d ch.state r) 1 fun () => le_rfl
    simp only [pmf_norm, Sum.elim_inr] at hmix
    refine hmix.trans ?_
    rw [idealJoint_empty_of_eq _ (Yao.idealJoint_garblerSim hproj hcorrect hn (c n) ch.inputs),
      Game.advantage_self, zero_add]
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    have hE c_op c_coal c_q c_guess (hc' : Sum.inr ⟨c_op, c_coal, c_q, c_guess⟩ ∈
        (composeSeqBatchOTRoundEnv (c n).evaluatorLen (List Bool) (protocol Gs n (c n))
          noOracleWorld ((maskedOT (F.kdfMask H d) (F.kdfMask H d)
            (F.kdfPadsProb n d)).compose fun _ => F.ddhOTProbProtocol n d)
          (fun J => composeSim (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
            (garblerSm F n d J) fun _ => S₂) ∅ ch.inputs
          (fun r => Z.guess n d ch.state r) i j).support) :=
      coalition_length_of_mem_support_composeSeqBatchOTRoundEnv _ _ _ _ _ _ _ _ _ _ ∅ (msgLen n)
        (fun r hr => (forallChallenge_protocol_iff n (c n) ∅ _ ch.inputs r).mpr
          ⟨Finset.ext fun _ => Composition.mem_subCoalition,
            length_transferQueries_garbler (hlabel n) ch.inputs r hr⟩) hc'
    refine add_nonpos ?_ ?_
    · refine Game.advantage_bind_le_of_support _ _ _ fun c' hc' => ?_
      rcases c' with b | ⟨c_op, c_coal, c_q, c_guess⟩
      · exact (Game.advantage_self _).le
      · obtain ⟨rfl, hq⟩ := hE c_op c_coal c_q c_guess hc'
        exact advantage_maskedOT_empty_nonpos F H (msgLen n) n d (hH n d d_mem)
          (garblerSm F n d) c_q hq _
    · refine Game.advantage_bind_le_of_support _ _ _ fun c' hc' => ?_
      rcases c' with b | ⟨c_op, c_coal, c_q, c_guess⟩
      · exact (Game.advantage_self _).le
      · obtain ⟨rfl, _⟩ := hE c_op c_coal c_q c_guess hc'
        exact advantage_ddhOTProb_roundGame_empty_nonpos F H n d S₂ (dite_eq_left rfl)
          c_q c_guess
  negligible eventually hzero

/-- Step towards [LindellPinkas2009], Theorem 7, Case 1 (corrupted garbler `{0}`), not the full
two-party theorem (Case 2, corrupted evaluator `{1}`, remains open under #6045).

Under any setup law, a uniform polynomial-time circuit family `c`, a projective and correct
garbling scheme `Gs` with polynomial-time `inLen` and `coins` and tokens of length `msgLen n`, and
derived keys `H (d, F.encode d r)` of length `msgLen n` on the support of `setup n`, the
plain-model family `Yao.kdfDDHProbFamily Gs F H c` satisfies `ProtocolFamily.SemiHonestSecure`
against a corrupted garbler `{0}` for `Yao.kdfDDHProbEncoding Gs F H c`. Security is unconditional
(statistical) and requires no hardness assumption; the composed simulator is certified uniform
strict PPT by `Yao.isPPT_kdfDDHProbSim_garbler`, and `msgLen n` may grow with `n`. -/
theorem kdfDDHProbFamily_semiHonestSecure_garbler
    {encFn : Fn ↪ List Bool}
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f)
      (encProd encUnary encFn) encUnary)
    (hH : ∀ n, ∀ d ∈ (setup n).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n)) :
    (kdfDDHProbFamily Gs F H c).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun n _ => functionality Gs (c n)) setup {0} (kdfDDHProbEncoding Gs F H c) :=
  ⟨kdfDDHProbSim F H c (garblerT₁ c) (garblerSm F) (garblerS₂ F) {0},
    isPPT_kdfDDHProbSim_garbler F H c (garblerT₁ c) (garblerSm F) (garblerS₂ F)
      hc hinLen hcoins
      (fun _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl),
    fun Z _ => negligible_advantage_kdfDDHProbFamily_garbler hproj hcorrect F setup H msgLen c
      (garblerT₁ c) (garblerSm F) (garblerS₂ F) Z
      (fun _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl) (fun _ _ => dite_eq_left rfl)
      hH hlabel (encParams_evaluatorLen_polyTime hc hinLen).polynomiallyBounded⟩

end Cslib.Crypto.Protocols.MPC.Yao
