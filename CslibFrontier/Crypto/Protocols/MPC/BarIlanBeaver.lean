/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Crypto.Protocols.MPC.SharedMul
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Bar-Ilan–Beaver Multi-Party Secure Field Inversion Step

This module formalizes an intermediate `MPC.Basic` field-inversion protocol step toward #5829,
following the random-unit masking idea of Bar-Ilan and Beaver (STOC 1989):

1. **Local Share Scaling (`invLocalShare`, `sum_invLocalShare_eq_inv`):** given the opened nonzero
   product `u = (∑ i, x_i) * r` and additive shares `r_i` summing to `r ∈ Fˣ`, locally computing
   `u⁻¹ * r_i` yields additive shares of `(∑ i, x_i)⁻¹`.
2. **Multi-Party Inversion Protocol (`InvOp`, `invHybridSpec`, `invWorld`, `invSchedule`,
   `invProtocol`, `invFunctionality`, `invSim`, `sum_output_invProtocol`,
   `idealJoint_eq_realJoint_invProtocol`):** an `m`-party protocol in the random-unit-mask plus
   shared-multiplication hybrid model computing additive shares of `(∑ i, x_i)⁻¹` whenever
   `∑ i, x i ≠ 0`, proved output-correct and perfectly semi-honest private against every static
   coalition `I : Finset (Fin m)`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invLocalShare`: local scaling `u⁻¹ * r_i`.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.InvOp`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invHybridSpec`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.sampleUnitMask`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invWorld`: hybrid oracle operations, specification,
  and memoryless world.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invSchedule`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invProtocol`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invFunctionality`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invSim`: inversion protocol, functionality, and
  static-coalition simulator.

## Main results

* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.sum_invLocalShare_eq_inv`: additive-share correctness
  of `invLocalShare`.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.sum_output_invProtocol`: output shares of
  `invProtocol` sum to `(∑ i, x_i)⁻¹` whenever `∑ i, x_i ≠ 0`.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.idealJoint_eq_realJoint_invProtocol`: exact joint
  view-and-output equality between `idealJoint` and `realJoint` for every static coalition `I`
  when `∑ i, x_i ≠ 0`.

## Scope

* Intermediate building block toward #5829 (`MPC.Basic` semi-honest inversion in a 2-oracle
  hybrid world); constant-round fault tolerance, prefix-product protocols, SPDZ `MACCheck`, and
  PPT efficiency certificates (#5293) are out of scope.
* `invSim` is an unrestricted `ProbComp` simulator under passive/semi-honest static corruptions.
* `idealJoint_eq_realJoint_invProtocol` requires `∑ i, x_i ≠ 0` (unlike
  `PerfectSemiHonestPrivateProper`, which would fail on zero-sum inputs because opening `u = 0`
  reveals `∑ i, x_i = 0`).
* No primary-source section/theorem locators of Bar-Ilan and Beaver (STOC 1989) or
  `CslibFrontierResults/` registrations are claimed here.

## References

* Judit Bar-Ilan and Donald Beaver, "Non-Cryptographic Fault-Tolerant Computing in a Constant
  Number of Rounds of Interaction", STOC 1989.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.BarIlanBeaver

open Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC

/-- Local share scaling for Bar-Ilan–Beaver inversion: given opened nonzero product `u = x * r`
and party `i`'s share `r_i` of `r`, return `u⁻¹ * r_i`. -/
@[expose] def invLocalShare {F : Type*} [DivisionRing F] (u r_i : F) : F :=
  u⁻¹ * r_i

/-- Additive-share correctness for Bar-Ilan–Beaver inversion: if `∑ i, r_i = (r : F)` with
`r : Fˣ` and `∑ i, x_i ≠ 0`, then `∑ i, invLocalShare ((∑ i, x_i) * r) (r_i) = (∑ i, x_i)⁻¹`. -/
theorem sum_invLocalShare_eq_inv {F : Type*} [Field F] {m : ℕ}
    (x rShares : Fin m → F) (r : Fˣ) (hx : ∑ i : Fin m, x i ≠ 0)
    (hr : ∑ i : Fin m, rShares i = (r : F)) :
    ∑ i : Fin m, invLocalShare ((∑ j : Fin m, x j) * (r : F)) (rShares i) =
      (∑ j : Fin m, x j)⁻¹ := by
  simp only [invLocalShare, ← Finset.mul_sum, hr]
  field_simp [hx, r.ne_zero]

/-- Oracle operations for the Bar-Ilan–Beaver inversion hybrid model:
* `sampleMask`: samples uniform `r ∈ Fˣ` and returns uniform additive shares summing to `(r : F)`.
* `sharedMul`: `m`-party shared multiplication returning additive shares of
  `(∑ i, (q i).fst) * (∑ i, (q i).snd)`. -/
inductive InvOp where
  | sampleMask
  | sharedMul
  deriving DecidableEq, Repr

/-- Hybrid oracle specification for `m`-party Bar-Ilan–Beaver inversion over `F`. -/
@[expose, reducible] def invHybridSpec (F : Type) (m : ℕ) : MultiOracleSpec where
  Op := InvOp
  arity _ := m
  Query op _ := match op with
    | .sampleMask => Unit
    | .sharedMul => F × F
  Answer _ _ := F

/-- Sample `m` uniform additive shares of a uniformly random invertible field element `r ∈ Fˣ`. -/
noncomputable def sampleUnitMask (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    ProbComp (Fin m → F) := do
  let r ← ProbComp.uniform Fˣ
  ProbComp.sampleAdditiveShares m (r : F)

/-- Ideal memoryless world for `invHybridSpec F m`, answering `.sampleMask` via
`sampleUnitMask F m` and `.sharedMul` via `sharedMulFunctionality m`. -/
noncomputable def invWorld (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    MultiOracleWorld (invHybridSpec F m) :=
  fun op q => match op with
    | .sampleMask => sampleUnitMask F m
    | .sharedMul => sharedMulFunctionality m q

/-- Schedule for `invProtocol F m`: `.sampleMask` oracle, `.sharedMul` oracle, and one all-to-all
broadcast round in `F`. -/
@[expose, reducible] def invSchedule (F : Type) (m : ℕ) : Schedule m (invHybridSpec F m) :=
  .oracle .sampleMask (Function.Embedding.refl (Fin m)) ::
    .oracle .sharedMul (Function.Embedding.refl (Fin m)) ::
    allToAllSchedule m (spec := invHybridSpec F m) F

/-- `m`-party Bar-Ilan–Beaver secure inversion protocol over `F` in `invWorld F m`:
1. Query `.sampleMask` for additive shares `r_i` of random unit `r ∈ Fˣ`.
2. Query `.sharedMul` on `(x_i, r_i)` for additive shares `w_i` of `(∑ j, x_j) * r`.
3. Broadcast `w_i`, reconstruct `u = ∑ j, w_j`, and output `invLocalShare u r_i = u⁻¹ * r_i`. -/
@[expose] def invProtocol (F : Type) [Field F] (m : ℕ) :
    Protocol m (invHybridSpec F m) (invSchedule F m)
      (fun _ => F) (fun _ => Unit) (fun _ => F) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := m) (spec := invHybridSpec F m)
      (State := fun _ => F × Unit)
      (Out := fun _ => F)
      (op := .sampleMask) (parties := Function.Embedding.refl (Fin m))
      (sc := .oracle .sharedMul (Function.Embedding.refl (Fin m)) ::
        allToAllSchedule m (spec := invHybridSpec F m) F)
      (fun _ _ => ())
      (Steps.oracle (m := m) (spec := invHybridSpec F m)
        (State := fun i => (F × Unit) ×
          (Round.oracle (spec := invHybridSpec F m) .sampleMask
            (Function.Embedding.refl (Fin m))).Received i)
        (Out := fun _ => F)
        (op := .sharedMul) (parties := Function.Embedding.refl (Fin m))
        (sc := allToAllSchedule m (spec := invHybridSpec F m) F)
        (fun i ((x_i, _), recvMask) => (x_i, recvMask i rfl))
        (broadcastSteps m (spec := invHybridSpec F m)
          (Msg := F)
          (State := fun i => ((F × Unit) ×
              (Round.oracle (spec := invHybridSpec F m) .sampleMask
                (Function.Embedding.refl (Fin m))).Received i) ×
            (Round.oracle (spec := invHybridSpec F m) .sharedMul
              (Function.Embedding.refl (Fin m))).Received i)
          (Out := fun _ => F)
          (fun i (_, recvMul) => recvMul i rfl)
          (fun i ((_, recvMask), _) msgs =>
            invLocalShare (∑ j : Fin m, msgs j) (recvMask i rfl))))

private def receivedMask {F : Type} {m : ℕ} (i : Fin m) (r_i : F) :
    (Round.oracle (spec := invHybridSpec F m) .sampleMask
      (Function.Embedding.refl (Fin m))).Received i :=
  fun _ _ => r_i

private def receivedSharedMul {F : Type} {m : ℕ} (i : Fin m) (w_i : F) :
    (Round.oracle (spec := invHybridSpec F m) .sharedMul
      (Function.Embedding.refl (Fin m))).Received i :=
  fun _ _ => w_i

private theorem deliverOracle_mask_eq {F : Type} {m : ℕ} (rShares : Fin m → F) (i : Fin m) :
    Round.deliverOracle (spec := invHybridSpec F m) (op := .sampleMask)
      (Function.Embedding.refl (Fin m)) rShares i = receivedMask i (rShares i) :=
  Round.received_oracle_ext fun _ hs => congrArg rShares hs

private theorem deliverOracle_mul_eq {F : Type} {m : ℕ} (wShares : Fin m → F) (i : Fin m) :
    Round.deliverOracle (spec := invHybridSpec F m) (op := .sharedMul)
      (Function.Embedding.refl (Fin m)) wShares i = receivedSharedMul i (wShares i) :=
  Round.received_oracle_ext fun _ hs => congrArg wShares hs

private def invViewOf {F : Type} {m : ℕ} (i : Fin m) (x_i r_i w_i : F) (msgs : Fin m → F) :
    PartyView (fun _ => F) (fun _ => Unit) (invSchedule F m) i where
  input := x_i
  coins := ()
  received := (receivedMask i r_i,
    (receivedSharedMul i w_i,
     receivedScheduleOfInbox (spec := invHybridSpec F m) i msgs (allPairs m)))

private theorem evalWith_invProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (x : Fin m → F) :
    (invProtocol F m).evalWith (invWorld F m) x =
      (ProbComp.eval (sampleUnitMask F m)).bind fun rShares =>
        (ProbComp.eval (sharedMulFunctionality m (fun j => (x j, rShares j)))).map
          fun wShares =>
            let u : F := ∑ j : Fin m, wShares j
            (fun i => invViewOf i (x i) (rShares i) (wShares i) wShares,
             fun i => invLocalShare u (rShares i)) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin m => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [invProtocol, invWorld, Steps.evalWith_oracle, evalWith_broadcastSteps,
    PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind (ProbComp.eval (sampleUnitMask F m))) (funext fun rShares => ?_)
  have hq :
      (fun s : Fin m =>
        (x (Function.Embedding.refl (Fin m) s),
          Round.deliverOracle (spec := invHybridSpec F m) (op := .sampleMask)
            (Function.Embedding.refl (Fin m)) rShares (Function.Embedding.refl (Fin m) s) s
            rfl)) =
        fun s : Fin m => (x s, rShares s) := by
    ext s <;> rfl
  rw [hq]
  simp only [PMF.map]
  refine congrArg (PMF.bind (ProbComp.eval (sharedMulFunctionality m
      (fun j => (x j, rShares j))))) (funext fun wShares => congrArg PMF.pure ?_)
  have hm : ∀ s : Fin m,
      Round.deliverOracle (spec := invHybridSpec F m) (op := .sharedMul)
        (Function.Embedding.refl (Fin m)) wShares s = receivedSharedMul s (wShares s) :=
    deliverOracle_mul_eq wShares
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact PartyView.ext rfl rfl (Prod.ext (deliverOracle_mask_eq rShares i)
      (Prod.ext (hm i) rfl))
  · simp only [Protocol.outputOfView, Steps.outputAt, outputAt_broadcastSteps,
      deliverOracle_mask_eq, hm]
    rfl

/-- Output correctness of `invProtocol`: whenever `∑ i, x i ≠ 0`, every supported execution
outputs additive shares summing to `(∑ i, x i)⁻¹`. -/
theorem sum_output_invProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (x : Fin m → F) (hx : ∑ i : Fin m, x i ≠ 0)
    {res : ((i : Fin m) → PartyView (fun _ => F) (fun _ => Unit) (invSchedule F m) i) ×
      ((i : Fin m) → F)}
    (hres : res ∈ ((invProtocol F m).evalWith (invWorld F m) x).support) :
    (∑ i : Fin m, res.snd i) = (∑ i : Fin m, x i)⁻¹ := by
  have : NeZero m := ⟨by rintro rfl; simp at hx⟩
  rw [evalWith_invProtocol, PMF.mem_support_bind_iff] at hres
  obtain ⟨rShares, hrShares, hres⟩ := hres
  rw [PMF.mem_support_map_iff] at hres
  obtain ⟨wShares, hwShares, rfl⟩ := hres
  simp only [sampleUnitMask, pmf_norm, PMF.mem_support_bind_iff] at hrShares
  obtain ⟨r, _, hrShares⟩ := hrShares
  have hsumR : ∑ i : Fin m, rShares i = (r : F) :=
    ProbComp.sum_sampleAdditiveShares (r : F) hrShares
  have hsumW : ∑ j : Fin m, wShares j = (∑ i : Fin m, x i) * (r : F) := by
    have hs := ProbComp.sum_sampleAdditiveShares
      ((∑ i : Fin m, (x i, rShares i).fst) * ∑ i : Fin m, (x i, rShares i).snd) hwShares
    simpa [hsumR] using hs
  change ∑ i : Fin m, invLocalShare (∑ j : Fin m, wShares j) (rShares i) = _
  rw [hsumW]
  exact sum_invLocalShare_eq_inv x rShares r hx hsumR

/-- Ideal randomized inversion functionality: outputs uniform additive shares summing to
`(∑ i, x i)⁻¹`. -/
noncomputable def invFunctionality (F : Type) [Field F] [Fintype F] (m : ℕ) :
    Functionality m (fun _ => F) (fun _ => F) :=
  fun x => ProbComp.sampleAdditiveShares m (∑ i : Fin m, x i)⁻¹

/-- Static-coalition simulator for `invProtocol` in `invWorld F m`: samples a uniform nonzero
opened product `u : Fˣ` and uniform additive shares `w` of `(u : F)`, and sets each corrupted
party `i ∈ I`'s mask share to `(u : F) * outI i`. -/
noncomputable def invSim (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (I : Finset (Fin m)) :
    CoalitionSimulator (invSchedule F m) (fun _ => F) (fun _ => Unit) (fun _ => F) I :=
  fun xI outI => do
    let u ← ProbComp.uniform Fˣ
    let w ← ProbComp.sampleAdditiveShares m (u : F)
    return fun i => invViewOf i.val (xI i) ((u : F) * outI i) (w i.val) w

private theorem completeSharesErase_invLocalShare {F : Type} [Field F] {m : ℕ}
    (jSim : Fin m) (x : Fin m → F) (X r : Fˣ) (hX : (X : F) = ∑ i : Fin m, x i)
    (rE : ↥(Finset.univ.erase jSim) → F) :
    ProbComp.completeSharesErase jSim (∑ i : Fin m, x i)⁻¹
        (fun k => ((X * r : Fˣ) : F)⁻¹ * rE k) =
      fun i => invLocalShare ((X * r : Fˣ) : F)
        (ProbComp.completeSharesErase jSim (r : F) rE i) := by
  ext i
  dsimp only [ProbComp.completeSharesErase, invLocalShare]
  have hXinv : (∑ j : Fin m, x j)⁻¹ = ((X * r : Fˣ) : F)⁻¹ * (r : F) := by
    rw [← hX, Units.val_mul]
    field_simp [X.ne_zero, r.ne_zero]
  by_cases hi : i = jSim
  · simp only [hi, ↓reduceDIte, hXinv, ← Finset.mul_sum, ← mul_sub]
  · simp [hi]

private theorem realJoint_invProtocol_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} [NeZero m] (I : Finset (Fin m)) (x : Fin m → F) (jSim : Fin m) (X : Fˣ)
    (hX : (X : F) = ∑ i : Fin m, x i) :
    (invProtocol F m).realJoint (invWorld F m) I x =
      (PMF.uniformOfFintype (Fˣ × (↥(Finset.univ.erase jSim) → F))).bind
        fun ⟨r, rE⟩ =>
          let rShares := ProbComp.completeSharesErase jSim (r : F) rE
          let u : Fˣ := X * r
          (ProbComp.eval (ProbComp.sampleAdditiveShares m (u : F))).map fun w =>
            (fun i : I => invViewOf i.val (x i.val) (rShares i.val) (w i.val) w,
             fun i : Fin m => invLocalShare (u : F) (rShares i)) := by
  simp only [Protocol.realJoint, evalWith_invProtocol, sampleUnitMask, ProbComp.eval_uniform,
    pmf_norm, PMF.map_bind, PMF.bind_bind]
  trans (PMF.uniformOfFintype Fˣ).bind fun r =>
      (PMF.uniformOfFintype (↥(Finset.univ.erase jSim) → F)).bind fun rE =>
        let rShares := ProbComp.completeSharesErase jSim (r : F) rE
        let u : Fˣ := X * r
        (ProbComp.eval (ProbComp.sampleAdditiveShares m (u : F))).map fun w =>
          (fun i : I => invViewOf i.val (x i.val) (rShares i.val) (w i.val) w,
           fun i : Fin m => invLocalShare (u : F) (rShares i))
  · refine congrArg (PMF.bind (PMF.uniformOfFintype Fˣ)) (funext fun r => ?_)
    rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase jSim (r : F), PMF.bind_map]
    refine congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun rE => ?_)
    have hsum : (∑ i : Fin m, (x i, ProbComp.completeSharesErase jSim (r : F) rE i).fst) *
        ∑ i : Fin m, (x i, ProbComp.completeSharesErase jSim (r : F) rE i).snd =
          ((X * r : Fˣ) : F) := by
      dsimp only
      rw [ProbComp.sum_completeSharesErase, ← hX, Units.val_mul]
    simp only [sharedMulFunctionality, hsum, Function.comp_def, Prod.map]
    refine PMF.map_congr_on_support _ _ _ fun w hw => ?_
    rw [ProbComp.sum_sampleAdditiveShares _ hw]
    rfl
  · simp only [← PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- Exact joint view-and-output equality for `invProtocol` in `invWorld F m`: for every static
coalition `I : Finset (Fin m)` and every nonzero-sum input tuple `x : Fin m → F` (`∑ i, x i ≠ 0`),
the ideal joint distribution under `invFunctionality` and `invSim` equals `realJoint`. -/
theorem idealJoint_eq_realJoint_invProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (I : Finset (Fin m)) (x : Fin m → F) (hx : ∑ i : Fin m, x i ≠ 0) :
    ProbComp.eval (idealJoint (invFunctionality F m) I (invSim F m I) x) =
      (invProtocol F m).realJoint (invWorld F m) I x := by
  have hm : m ≠ 0 := by rintro rfl; simp at hx
  have : NeZero m := ⟨hm⟩
  let jSim : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  let E : Finset (Fin m) := Finset.univ.erase jSim
  let X : Fˣ := Units.mk0 (∑ i : Fin m, x i) hx
  let equiv : (Fˣ × (E → F)) ≃ ((E → F) × Fˣ) :=
    { toFun := fun ⟨r, rE⟩ => (fun k => ((X * r : Fˣ) : F)⁻¹ * rE k, X * r)
      invFun := fun ⟨zE, u⟩ => (X⁻¹ * u, fun k => (u : F) * zE k)
      left_inv := fun ⟨r, rE⟩ => Prod.ext (by simp) (funext fun k => by
        dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (X * r).ne_zero, one_mul])
      right_inv := fun ⟨zE, u⟩ => Prod.ext (funext fun k => by
        dsimp only; rw [mul_inv_cancel_left, ← mul_assoc, inv_mul_cancel₀ u.ne_zero, one_mul])
        (by simp) }
  have hideal :
      ProbComp.eval (idealJoint (invFunctionality F m) I (invSim F m I) x) =
        (PMF.uniformOfFintype ((E → F) × Fˣ)).bind fun ⟨zE, u⟩ =>
          let z := ProbComp.completeSharesErase jSim (∑ i : Fin m, x i)⁻¹ zE
          (ProbComp.eval (ProbComp.sampleAdditiveShares m (u : F))).map fun w =>
            (fun i : I => invViewOf i.val (x i.val) ((u : F) * z i.val) (w i.val) w, z) := by
    rw [eval_idealJoint]
    simp only [invFunctionality, invSim, Finset.restrict, ProbComp.eval_uniform,
      ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase jSim (∑ i : Fin m, x i)⁻¹,
      pmf_norm, PMF.bind_map, Function.comp_def]
    rw [← PMF.uniformOfFintype_prod]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    simp only [PMF.map, Function.comp_def]
    rfl
  rw [hideal, realJoint_invProtocol_eq I x jSim X rfl]
  refine (PMF.uniformOfFintype_bind_bijective equiv.bijective fun ⟨r, rE⟩ => ?_).symm
  refine congrArg (PMF.map · _) (funext fun w => ?_)
  rw [completeSharesErase_invLocalShare jSim x X r rfl rE]
  refine Prod.ext (funext fun i => congrArg (fun a => invViewOf i.val (x i.val) a _ _) ?_) rfl
  dsimp only [invLocalShare]
  rw [← mul_assoc, mul_inv_cancel₀ (X * r).ne_zero, one_mul]

end Cslib.Crypto.Protocols.MPC.BarIlanBeaver
