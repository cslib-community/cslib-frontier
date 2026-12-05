/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Crypto.Protocols.MPC.Composition
public import CslibFrontier.Crypto.Protocols.MPC.SharedMul
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Bar-Ilan–Beaver Multi-Party Field Inversion and Secure Field Division

This module formalizes an `MPC.Basic` field-inversion protocol step after the random-unit masking
idea of Bar-Ilan and Beaver (PODC 1989, §3, Lemma 6 and its protocol; PDF page 5 in Beaver's copy),
together with a consuming `MPC.Basic` secure field-division protocol built by composing inversion
with shared multiplication:

1. **Multi-Party Field Inversion (`InvOp`, `invHybridSpec`, `invWorld`, `invSchedule`,
   `invProtocol`, `invFunctionality`, `invSim`, `sum_output_invProtocol`,
   `idealJoint_eq_realJoint_invProtocol`):** an `m`-party protocol in the random-unit-mask plus
   shared-multiplication hybrid model (`invWorld`) computing additive shares of `(∑ i, x_i)⁻¹`.
   Output correctness (`sum_output_invProtocol`) holds unconditionally for all `m` and all
   `x : Fin m → F` (including zero input sum and `m = 0`), while exact joint view-and-output
   privacy (`idealJoint_eq_realJoint_invProtocol`) holds against every static coalition
   `I : Finset (Fin m)` whenever `∑ i, x i ≠ 0`.
2. **Secure Field Division Consumer (`divSchedule`, `divCoins`, `divFunctionality`, `divProtocol`,
   `divSim`, `sum_output_divProtocol`, `idealJoint_eq_realJoint_divProtocol`):** composes
   `invProtocol` on denominator shares `b_i` with `.sharedMul` on `(a_i, y_i)` in `invWorld F m`
   via `Protocol.compose` to compute additive shares of `(∑ i, a_i) / (∑ i, b_i)`, proving
   unconditional output correctness (`sum_output_divProtocol`) and exact joint privacy against every
   proper static coalition `I ≠ Finset.univ` whenever `∑ i, b_i ≠ 0`
   (`idealJoint_eq_realJoint_divProtocol`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.InvOp`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invHybridSpec`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invWorld`: hybrid oracle operations, specification,
  and memoryless world.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invSchedule`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invProtocol`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invFunctionality`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invSim`: inversion protocol, functionality, and
  static-coalition simulator.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divSchedule`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divCoins`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divFunctionality`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divProtocol`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divSim`: composed secure field-division consumer of
  `invProtocol` in `invWorld`.

## Main results

* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.sum_output_invProtocol`: output shares of
  `invProtocol` sum to `(∑ i, x_i)⁻¹` for every `x : Fin m → F`.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.idealJoint_eq_realJoint_invProtocol`: exact joint
  view-and-output equality between `idealJoint` and `realJoint` of `invProtocol` for every static
  coalition `I` when `∑ i, x_i ≠ 0`.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.sum_output_divProtocol`: output shares of
  `divProtocol` sum to `(∑ i, (ab i).1) / (∑ i, (ab i).2)` for every `ab : Fin m → F × F`.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.idealJoint_eq_realJoint_divProtocol`: exact joint
  view-and-output equality between `idealJoint` and `realJoint` of `divProtocol` for every proper
  static coalition `I ≠ Finset.univ` when `∑ i, (ab i).2 ≠ 0`.

## Scope

* Bar-Ilan and Beaver (PODC 1989, §3, Lemma 6 and its protocol; PDF page 5 in Beaver's copy) use
  left masking in an arbitrary group and analyze communication and round complexity for secret
  multiplication and random group-element generation. This module formalizes additive shares over
  a commutative field and two ideal oracles in the passive static model; constant-round fault
  tolerance, prefix-product protocols, and PPT efficiency certificates are out of scope.
* The paper's §8.2 protocol for extending inversion through zero is different: here, on zero input
  sum `∑ i, x_i = 0`, `invProtocol` opens `0` and every party outputs `0` (matching `(0 : F)⁻¹ = 0`
  in Lean's `Field`), and for `m = 0` both sums are empty (`0`).
* `invSchedule` consists of two oracle rounds (`.sampleMask` and `.sharedMul`) followed by an
  all-to-all broadcast phase; `allToAllSchedule` expands that phase to `m²` point-to-point rounds
  including self-pairs.
* `invSim` and `divSim` are unrestricted `ProbComp` simulators under passive/semi-honest static
  corruptions. Privacy requires nonzero denominator/input sum (`∑ i, x_i ≠ 0` for `invProtocol`,
  and `∑ i, (ab i).2 ≠ 0` with `I ≠ Finset.univ` for `divProtocol`) because opening `u = 0`
  reveals zero input sum.
* No `CslibFrontierResults/` registration is claimed here.

## References

* Judit Bar-Ilan and Donald Beaver, "Non-Cryptographic Fault-Tolerant Computing in a Constant
  Number of Rounds of Interaction", Proceedings of the Eighth Annual ACM Symposium on Principles
  of Distributed Computing (PODC 1989), pp. 201–209, DOI `10.1145/72981.72995` (§3, Lemma 6 and
  its protocol; PDF page 5 in Beaver's copy).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.BarIlanBeaver

open Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC

private def invLocalShare {F : Type*} [DivisionRing F] (u r_i : F) : F :=
  u⁻¹ * r_i

private theorem sum_invLocalShare_eq_inv {F : Type*} [Field F] {m : ℕ}
    (x rShares : Fin m → F) (r : Fˣ) (hr : ∑ i : Fin m, rShares i = (r : F)) :
    ∑ i : Fin m, invLocalShare ((∑ j : Fin m, x j) * (r : F)) (rShares i) =
      (∑ j : Fin m, x j)⁻¹ := by
  simp only [invLocalShare, ← Finset.mul_sum, hr, mul_inv]
  exact inv_mul_cancel_right₀ r.ne_zero (∑ j : Fin m, x j)⁻¹

/-- Oracle operations for the Bar-Ilan–Beaver inversion hybrid model:
* `sampleMask`: samples uniform `r ∈ Fˣ` and returns uniform additive shares (summing to `(r : F)`
  when `m > 0`, and returning the empty tuple when `m = 0`).
* `sharedMul`: `m`-party shared multiplication returning additive shares (summing to
  `(∑ i, (q i).fst) * (∑ i, (q i).snd)` when `m > 0`). -/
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

/-- Sample `m` uniform additive shares of a uniformly random invertible field element `r ∈ Fˣ`
(summing to `(r : F)` when `m > 0`, and returning the empty tuple when `m = 0`). -/
private noncomputable def sampleUnitMask (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) : ProbComp (Fin m → F) := do
  let r ← ProbComp.uniform Fˣ
  ProbComp.sampleAdditiveShares m (r : F)

/-- Ideal memoryless world for `invHybridSpec F m`, answering `.sampleMask` via a uniform unit
mask sharing and `.sharedMul` via `sharedMulFunctionality m`. -/
noncomputable def invWorld (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    MultiOracleWorld (invHybridSpec F m) :=
  fun op q => match op with
    | .sampleMask => sampleUnitMask F m
    | .sharedMul => sharedMulFunctionality m q

/-- Schedule for `invProtocol F m`: two oracle rounds (`.sampleMask`, `.sharedMul`) followed by an
all-to-all broadcast phase in `F` (`allToAllSchedule` expands that phase to `m²` point-to-point
rounds including self-pairs). -/
@[expose, reducible] def invSchedule (F : Type) (m : ℕ) : Schedule m (invHybridSpec F m) :=
  .oracle .sampleMask (Function.Embedding.refl (Fin m)) ::
    .oracle .sharedMul (Function.Embedding.refl (Fin m)) ::
    allToAllSchedule m (spec := invHybridSpec F m) F

/-- `m`-party Bar-Ilan–Beaver secure inversion protocol over `F` in `invWorld F m`:
1. Query `.sampleMask` for additive shares `r_i` of random unit `r ∈ Fˣ`.
2. Query `.sharedMul` on `(x_i, r_i)` for additive shares `w_i` of `(∑ j, x_j) * r`.
3. Run an all-to-all broadcast phase on `w_i`, reconstruct `u = ∑ j, w_j`, and output
   `u⁻¹ * r_i`. -/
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
            (∑ j : Fin m, msgs j)⁻¹ * recvMask i rfl)))

private def invViewOf {F : Type} {m : ℕ} (i : Fin m) (x_i r_i w_i : F) (msgs : Fin m → F) :
    PartyView (fun _ => F) (fun _ => Unit) (invSchedule F m) i where
  input := x_i
  coins := ()
  received := (Round.receivedOracleRefl (spec := invHybridSpec F m) (op := .sampleMask) i r_i,
    (Round.receivedOracleRefl (spec := invHybridSpec F m) (op := .sharedMul) i w_i,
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
  have hmask := Round.deliverOracle_refl_eq (spec := invHybridSpec F m) (op := .sampleMask) rShares
  have hmul := Round.deliverOracle_refl_eq (spec := invHybridSpec F m) (op := .sharedMul) wShares
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact PartyView.ext rfl rfl (Prod.ext (hmask i) (Prod.ext (hmul i) rfl))
  · simp only [Protocol.outputOfView, Steps.outputAt, outputAt_broadcastSteps, hmask, hmul,
      invLocalShare, Round.receivedOracleRefl_apply]

/-- Output correctness of `invProtocol`: for every `m` and every `x : Fin m → F` (including zero
input sum and `m = 0`), every supported execution outputs additive shares summing to
`(∑ i, x i)⁻¹`. -/
theorem sum_output_invProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (x : Fin m → F)
    {res : ((i : Fin m) → PartyView (fun _ => F) (fun _ => Unit) (invSchedule F m) i) ×
      ((i : Fin m) → F)}
    (hres : res ∈ ((invProtocol F m).evalWith (invWorld F m) x).support) :
    (∑ i : Fin m, res.snd i) = (∑ i : Fin m, x i)⁻¹ := by
  by_cases hm : m = 0
  · subst hm; simp
  · have : NeZero m := ⟨hm⟩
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
    exact sum_invLocalShare_eq_inv x rShares r hsumR

/-- Ideal randomized inversion functionality: outputs uniform additive shares summing to
`(∑ i, x i)⁻¹` (when `m > 0`). -/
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
  · simp only [← PMF.uniformOfFintype_prod, pmf_norm, Function.comp_def]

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
    simp only [pmf_norm, PMF.map, Function.comp_def]
    rfl
  rw [hideal, realJoint_invProtocol_eq I x jSim X rfl]
  refine (PMF.uniformOfFintype_bind_bijective equiv.bijective fun ⟨r, rE⟩ => ?_).symm
  refine congrArg (PMF.map · _) (funext fun w => ?_)
  rw [completeSharesErase_invLocalShare jSim x X r rfl rE]
  refine Prod.ext (funext fun i => congrArg (fun a => invViewOf i.val (x i.val) a _ _) ?_) rfl
  dsimp only [invLocalShare]
  rw [← mul_assoc, mul_inv_cancel₀ (X * r).ne_zero, one_mul]

/-! ### Consuming protocol: secure field division via `invProtocol` and `.sharedMul` -/

private inductive DivOp where
  | inv
  | sharedMul
  deriving DecidableEq, Repr

@[reducible] private def divHybridSpec (F : Type) (m : ℕ) : MultiOracleSpec where
  Op := DivOp
  arity _ := m
  Query op _ := match op with
    | .inv => F
    | .sharedMul => F × F
  Answer _ _ := F

private noncomputable def divHybridWorld (F : Type) [Field F] [Fintype F] (m : ℕ) :
    MultiOracleWorld (divHybridSpec F m) :=
  fun op q => match op with
    | .inv => invFunctionality F m q
    | .sharedMul => sharedMulFunctionality m q

@[reducible] private def divHybridSchedule (F : Type) (m : ℕ) : Schedule m (divHybridSpec F m) :=
  [.oracle .inv (Function.Embedding.refl (Fin m)),
   .oracle .sharedMul (Function.Embedding.refl (Fin m))]

@[reducible] private def divSubSchedule (F : Type) (m : ℕ) :
    (op : (divHybridSpec F m).Op) → Schedule ((divHybridSpec F m).arity op) (invHybridSpec F m)
  | .inv => invSchedule F m
  | .sharedMul => [.oracle .sharedMul (Function.Embedding.refl (Fin m))]

@[reducible] private def divSubCoins (F : Type) (m : ℕ) :
    (op : (divHybridSpec F m).Op) → Fin ((divHybridSpec F m).arity op) → Type :=
  fun _ _ => Unit

/-- Composed schedule for `divProtocol F m` in `invHybridSpec F m`: runs `invSchedule F m` to
invert the denominator shares and then invokes `.sharedMul` once on numerator and inverse shares. -/
@[expose, reducible] def divSchedule (F : Type) (m : ℕ) : Schedule m (invHybridSpec F m) :=
  (invSchedule F m).map (Round.embed (Function.Embedding.refl (Fin m))) ++
    ([Round.oracle (spec := invHybridSpec F m) .sharedMul
      (Function.Embedding.refl (Fin m))].map (Round.embed (Function.Embedding.refl (Fin m))) ++ [])

/-- Per-party composed coin type for `divProtocol F m` (every component is `Unit`). -/
@[expose, reducible] def divCoins (m : ℕ) (i : Fin m) : Type :=
  Unit ×
    (((s : Fin m) → Function.Embedding.refl (Fin m) s = i → Unit) ×
      (((s : Fin m) → Function.Embedding.refl (Fin m) s = i → Unit) × Unit))

private def divHybridProtocol (F : Type) (m : ℕ) :
    Protocol m (divHybridSpec F m) (divHybridSchedule F m)
      (fun _ => F × F) (fun _ => Unit) (fun _ => F) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := m) (spec := divHybridSpec F m)
      (State := fun _ => (F × F) × Unit)
      (Out := fun _ => F)
      (op := .inv) (parties := Function.Embedding.refl (Fin m))
      (sc := [.oracle .sharedMul (Function.Embedding.refl (Fin m))])
      (fun _ ((_, b_i), _) => b_i)
      (Steps.oracle (m := m) (spec := divHybridSpec F m)
        (State := fun i => ((F × F) × Unit) ×
          (Round.oracle (spec := divHybridSpec F m) .inv
            (Function.Embedding.refl (Fin m))).Received i)
        (Out := fun _ => F)
        (op := .sharedMul) (parties := Function.Embedding.refl (Fin m))
        (sc := [])
        (fun i (((a_i, _), _), recvInv) => (a_i, recvInv i rfl))
        (Steps.done fun i (_, recvMul) => recvMul i rfl))

private def sharedMulOracleProtocol (F : Type) (m : ℕ) :
    Protocol m (invHybridSpec F m) [.oracle .sharedMul (Function.Embedding.refl (Fin m))]
      (fun _ => F × F) (fun _ => Unit) (fun _ => F) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := m) (spec := invHybridSpec F m)
      (State := fun _ => (F × F) × Unit)
      (Out := fun _ => F)
      (op := .sharedMul) (parties := Function.Embedding.refl (Fin m))
      (sc := [])
      (fun _ (xy_i, _) => xy_i)
      (Steps.done fun i (_, recvMul) => recvMul i rfl)

private def sharedMulOracleSim (F : Type) (m : ℕ) (I : Finset (Fin m)) :
    CoalitionSimulator [.oracle (spec := invHybridSpec F m) .sharedMul
      (Function.Embedding.refl (Fin m))] (fun _ => F × F) (fun _ => Unit) (fun _ => F) I :=
  fun xyI zI =>
    pure fun i =>
      ⟨xyI i, (),
        (Round.receivedOracleRefl (spec := invHybridSpec F m) (op := .sharedMul) i.val (zI i), ())⟩

private theorem idealJoint_eq_realJoint_sharedMulOracle {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (I : Finset (Fin m)) (xy : Fin m → F × F) :
    ProbComp.eval (idealJoint (sharedMulFunctionality m) I (sharedMulOracleSim F m I) xy) =
      (sharedMulOracleProtocol F m).realJoint (invWorld F m) I xy := by
  rw [eval_idealJoint, Protocol.realJoint, Protocol.evalWith_eq]
  change (ProbComp.eval (sharedMulFunctionality m xy)).bind _ =
    ((ProbComp.eval (OracleComp.pi (fun _ : Fin m => (pure () : ProbComp Unit)))).bind _).map _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [sharedMulOracleProtocol, sharedMulOracleSim, invWorld, Steps.evalWith_oracle,
    Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt, pmf_norm,
    PMF.map_bind, PMF.pure_map, Prod.map, Finset.restrict_def]
  refine congrArg (PMF.bind (ProbComp.eval (sharedMulFunctionality m xy))) (funext fun z => ?_)
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
  exact PartyView.ext rfl rfl (Prod.ext
    (Round.deliverOracle_refl_eq (spec := invHybridSpec F m) (op := .sharedMul) z i.val).symm rfl)

private def divSub (F : Type) [Field F] (m : ℕ) :
    (op : (divHybridSpec F m).Op) →
      Protocol ((divHybridSpec F m).arity op) (invHybridSpec F m) (divSubSchedule F m op)
        ((divHybridSpec F m).Query op) (divSubCoins F m op) ((divHybridSpec F m).Answer op)
  | .inv => invProtocol F m
  | .sharedMul => sharedMulOracleProtocol F m

private noncomputable def divSubSim (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    (op : (divHybridSpec F m).Op) → (J : Finset (Fin ((divHybridSpec F m).arity op))) →
      CoalitionSimulator (divSubSchedule F m op) ((divHybridSpec F m).Query op)
        (divSubCoins F m op) ((divHybridSpec F m).Answer op) J
  | .inv, J => invSim F m J
  | .sharedMul, J => sharedMulOracleSim F m J

/-- Ideal randomized field-division functionality: outputs uniform additive shares summing to
`(∑ i, (ab i).1) / (∑ i, (ab i).2)` (when `m > 0`). -/
noncomputable def divFunctionality (F : Type) [Field F] [Fintype F] (m : ℕ) :
    Functionality m (fun _ => F × F) (fun _ => F) :=
  fun ab => ProbComp.sampleAdditiveShares m ((∑ i : Fin m, (ab i).1) / (∑ i : Fin m, (ab i).2))

private noncomputable def divHybridSim (F : Type) [Field F] [Fintype F] (m : ℕ)
    (I : Finset (Fin m)) :
    CoalitionSimulator (divHybridSchedule F m) (fun _ => F × F) (fun _ => Unit) (fun _ => F) I :=
  fun abI zI => do
    let yI ← ProbComp.uniform (I → F)
    return fun i =>
      ⟨abI i, (),
        (Round.receivedOracleRefl (spec := divHybridSpec F m) (op := .inv) i.val (yI i),
         (Round.receivedOracleRefl (spec := divHybridSpec F m) (op := .sharedMul) i.val (zI i),
          ()))⟩

private theorem idealJoint_eq_realJoint_divHybridProtocol {F : Type} [Field F] [Fintype F] {m : ℕ}
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (ab : Fin m → F × F) :
    ProbComp.eval (idealJoint (divFunctionality F m) I (divHybridSim F m I) ab) =
      (divHybridProtocol F m).realJoint (divHybridWorld F m) I ab := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact hI (Finset.eq_univ_of_forall fun i => Fin.elim0 i)
  have : NeZero m := ⟨hm⟩
  rw [eval_idealJoint, Protocol.realJoint, Protocol.evalWith_eq]
  change (ProbComp.eval (divFunctionality F m ab)).bind _ =
    ((ProbComp.eval (OracleComp.pi (fun _ : Fin m => (pure () : ProbComp Unit)))).bind _).map _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [divHybridProtocol, divHybridWorld, divHybridSim, divFunctionality, invFunctionality,
    Steps.evalWith_oracle, Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt,
    ProbComp.eval_uniform, Function.Embedding.refl_apply, Round.deliverOracle_apply, id_eq,
    pmf_norm, PMF.map_bind, PMF.pure_map, Prod.map, Finset.restrict_def]
  have hreal :
      ((ProbComp.eval (ProbComp.sampleAdditiveShares m (∑ i : Fin m, (ab i).2)⁻¹)).bind fun y =>
        (ProbComp.eval (sharedMulFunctionality m (fun s => ((ab s).1, y s)))).bind fun z =>
          PMF.pure
            (fun i : I =>
              (⟨ab i.val, (),
                (Round.deliverOracle (spec := divHybridSpec F m) (op := .inv)
                  (Function.Embedding.refl (Fin m)) y i.val,
                 (Round.deliverOracle (spec := divHybridSpec F m) (op := .sharedMul)
                  (Function.Embedding.refl (Fin m)) z i.val, ()))⟩ :
                PartyView (fun _ => F × F) (fun _ => Unit) (divHybridSchedule F m) i.val), z)) =
      ((ProbComp.eval (ProbComp.sampleAdditiveShares m (∑ i : Fin m, (ab i).2)⁻¹)).bind fun y =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m
            ((∑ i : Fin m, (ab i).1) / (∑ i : Fin m, (ab i).2)))).bind fun z =>
          PMF.pure
            (fun i : I =>
              (⟨ab i.val, (),
                (Round.receivedOracleRefl (spec := divHybridSpec F m) (op := .inv) i.val (y i.val),
                 (Round.receivedOracleRefl (spec := divHybridSpec F m) (op := .sharedMul) i.val
                  (z i.val), ()))⟩ :
                PartyView (fun _ => F × F) (fun _ => Unit) (divHybridSchedule F m) i.val), z)) := by
    refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    have hsum : (∑ i : Fin m, (ab i).1) * (∑ i : Fin m, y i) =
        (∑ i : Fin m, (ab i).1) / (∑ i : Fin m, (ab i).2) := by
      rw [ProbComp.sum_sampleAdditiveShares _ hy, div_eq_mul_inv]
    simp only [sharedMulFunctionality, hsum]
    refine congrArg (PMF.bind _) (funext fun z => congrArg PMF.pure (Prod.ext (funext fun i => ?_)
      rfl))
    exact PartyView.ext rfl rfl
      (Prod.ext (Round.deliverOracle_refl_eq (spec := divHybridSpec F m) (op := .inv) y i.val)
        (Prod.ext
          (Round.deliverOracle_refl_eq (spec := divHybridSpec F m) (op := .sharedMul) z i.val)
          rfl))
  refine Eq.trans ?_ hreal.symm
  symm
  pmf_swap
  have hmarg := ProbComp.eval_restrict_sampleAdditiveShares (I := I) hI (∑ i : Fin m, (ab i).2)⁻¹
  rw [← hmarg, PMF.bind_map]
  rfl

/-- Composed `m`-party secure field-division protocol in `invWorld F m`, built via
`Protocol.compose` from `invProtocol` (on denominator shares) and `.sharedMul`. -/
noncomputable def divProtocol (F : Type) [Field F] (m : ℕ) :
    Protocol m (invHybridSpec F m) (divSchedule F m)
      (fun _ => F × F) (divCoins m) (fun _ => F) :=
  (divHybridProtocol F m).compose (divSub F m)

/-- Composed static-coalition simulator for `divProtocol F m` in `invWorld F m`. -/
noncomputable def divSim (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (I : Finset (Fin m)) :
    CoalitionSimulator (divSchedule F m) (fun _ => F × F) (divCoins m) (fun _ => F) I :=
  composeSim (divHybridProtocol F m) (divHybridSim F m I) (divSubSim F m)

/-- Output correctness of `divProtocol`: for every `m` and every `ab : Fin m → F × F` (including
zero denominator sum and `m = 0`), every supported execution outputs additive shares summing to
`(∑ i, (ab i).1) / (∑ i, (ab i).2)`. -/
theorem sum_output_divProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (ab : Fin m → F × F)
    {res : ((i : Fin m) → PartyView (fun _ => F × F) (divCoins m) (divSchedule F m) i) ×
      ((i : Fin m) → F)}
    (hres : res ∈ ((divProtocol F m).evalWith (invWorld F m) ab).support) :
    (∑ i : Fin m, res.snd i) = (∑ i : Fin m, (ab i).1) / (∑ i : Fin m, (ab i).2) := by
  by_cases hm : m = 0
  · subst hm; simp
  · have : NeZero m := ⟨hm⟩
    have hrj : ((∅ : Finset (Fin m)).restrict res.1, res.2) ∈
        ((divProtocol F m).realJoint (invWorld F m) ∅ ab).support := by
      rw [Protocol.realJoint, PMF.mem_support_map_iff]
      exact ⟨res, hres, rfl⟩
    rw [divProtocol, Protocol.realJoint_compose_eq_kernelRun] at hrj
    change _ ∈ ((ProbComp.eval (OracleComp.pi (fun _ : Fin m => (pure () : ProbComp Unit)))).bind
      _).support at hrj
    rw [ProbComp.eval_pi_pure, PMF.pure_bind] at hrj
    simp only [divHybridProtocol, divSub, Composition.kernelRun, Function.Embedding.refl_apply,
      Round.deliverOracle_apply, PMF.mem_support_map_iff, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hrj
    obtain ⟨w1, ⟨⟨_, y⟩, hy, ⟨w2, ⟨⟨_, z⟩, hz, ⟨_, rfl, hzEq⟩⟩, hyEq⟩⟩, hEq⟩ := hrj
    have hz_eq : res.2 = z := by
      have h1 : w1.2 = res.2 := (Prod.mk.inj hEq).2
      have h2 : w2.2 = w1.2 := (Prod.mk.inj hyEq).2
      have h3 : z = w2.2 := (Prod.mk.inj hzEq).2
      rw [← h1, ← h2, ← h3]
    rw [Protocol.realJoint, PMF.mem_support_map_iff] at hy
    obtain ⟨resInv, hresInv, hInvEq⟩ := hy
    have hy_sum : ∑ i : Fin m, y i = (∑ i : Fin m, (ab i).2)⁻¹ := by
      rw [← (Prod.mk.inj hInvEq).2]
      exact sum_output_invProtocol (fun i => (ab i).2) hresInv
    rw [← idealJoint_eq_realJoint_sharedMulOracle, eval_idealJoint, PMF.mem_support_bind_iff] at hz
    obtain ⟨z', hz', hz'Eq⟩ := hz
    rw [PMF.mem_support_map_iff] at hz'Eq
    obtain ⟨_, _, hz'Eq⟩ := hz'Eq
    rw [hz_eq, ← (Prod.mk.inj hz'Eq).2]
    have hmul := ProbComp.sum_sampleAdditiveShares
      ((∑ i : Fin m, ((ab i).1, y i).1) * ∑ i : Fin m, ((ab i).1, y i).2) hz'
    simpa [hy_sum, div_eq_mul_inv] using hmul

/-- Exact joint view-and-output equality for `divProtocol` in `invWorld F m`: for every proper
static coalition `I ≠ Finset.univ` and every `ab : Fin m → F × F` with nonzero denominator sum
`∑ i, (ab i).2 ≠ 0`, the ideal joint distribution under `divFunctionality` and `divSim` equals
`realJoint`. -/
theorem idealJoint_eq_realJoint_divProtocol {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (ab : Fin m → F × F)
    (hb : ∑ i : Fin m, (ab i).2 ≠ 0) :
    ProbComp.eval (idealJoint (divFunctionality F m) I (divSim F m I) ab) =
      (divProtocol F m).realJoint (invWorld F m) I ab := by
  have hker : ∀ c₁ : (i : Fin m) → Unit,
      Composition.kernelRun
        (fun op J q => (divSub F m op).realJoint (invWorld F m) J q)
        I (divHybridProtocol F m).steps (fun i => (ab i, c₁ i)) =
      Composition.kernelRun
        (fun op J q => ProbComp.eval (idealJoint (divHybridWorld F m op) J (divSubSim F m op J) q))
        I (divHybridProtocol F m).steps (fun i => (ab i, c₁ i)) := by
    intro c₁
    simp only [divHybridProtocol, divSub, divSubSim, Composition.kernelRun,
      Function.Embedding.refl_apply]
    change ((invProtocol F m).realJoint (invWorld F m) _ (fun s => (ab s).2)).bind _ =
      (ProbComp.eval (idealJoint (invFunctionality F m) _ (invSim F m _)
        (fun s => (ab s).2))).bind _
    rw [← idealJoint_eq_realJoint_invProtocol _ (fun i => (ab i).2) hb]
    refine congrArg (PMF.bind _) (funext fun ⟨_, y⟩ => congrArg (PMF.map _) ?_)
    change ((sharedMulOracleProtocol F m).realJoint (invWorld F m) _ _).bind _ =
      (ProbComp.eval (idealJoint (sharedMulFunctionality m) _ (sharedMulOracleSim F m _) _)).bind _
    rw [← idealJoint_eq_realJoint_sharedMulOracle]
  rw [divProtocol, Protocol.realJoint_compose_eq_kernelRun]
  simp_rw [hker]
  rw [← Protocol.realJoint_bind_expandSimSteps_eq_kernelRun
    (divHybridProtocol F m) (divHybridWorld F m) (divSubSim F m) I ab,
    ← idealJoint_eq_realJoint_divHybridProtocol I hI ab]
  simp [divSim, idealJoint, composeSim, PMF.bind_bind, PMF.bind_map, Function.comp_def]

end Cslib.Crypto.Protocols.MPC.BarIlanBeaver
