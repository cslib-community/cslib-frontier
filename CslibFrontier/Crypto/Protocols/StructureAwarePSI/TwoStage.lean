/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.LowDensityFPSI.ConflictColoring
public import CslibFrontier.Crypto.Protocols.VOLE.PSI.SlackOPRF

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.NormNum.Prime

/-!
# Two-stage spatial-hashing fuzzy PSI without `3δ` leakage

In fuzzy PSI over the integer lattice, a receiver holding points `Y` learns which of them lie within
`L_∞` distance `δ` of some sender center in `X`. Garimella, Rosulek and Singh
[GarimellaRosulekSingh2022] reduce this to comparing *cells*: the sender hashes each center to its
grid cell of width `2δ + 1`, and the receiver queries the at most `2 ^ d` cells covering the
`δ`-ball of each of its points. Comparing cells alone reveals too much: a receiver point at
distance up to `3δ` can share a cell with a center (`cellInter_ne_fuzzyInter`, sharp by
`distLinf_le_three_mul_of_mem_cellCoverLinf`).

This file analyzes a two-stage protocol that reveals exactly the fuzzy intersection. Stage 1 uses
the VOLE-based OPRF over a slack OKVS (`slackOPRFExecDist`) and an outer random function `H₂` to
give the parties additive shares of `(x, 0)` whenever the receiver queries the cell of center `x`,
and of a random-looking value otherwise. Stage 2 is an ideal functionality that checks, on the
shares, that the authentication component is `0` and that the point component is in the modular
`δ`-ball of the receiver's point, and reveals one bit per receiver point. The analysis is
**original**, in the ideal-VOLE, random-function and ideal-stage-2 hybrid, after
[GarimellaRosulekSingh2022]; it is not a statement of that paper's theorems.

## Main definitions

* `linfDist`: `distLinf` as a `SymmDist`, so `fuzzyInter linfDist δ X Ys` is the ideal output.
* `cellInter`: the receiver points that share a cell cover with some center.
* `spatialQueryKeys`, `embedMod`, `inBallMod`: query enumeration and the modular ball check.
* `TwoStageSenderView`, `TwoStageReceiverView`: the parties' complete views.
* `twoStageExecDist`, `twoStageOutput`, `twoStageSim`: execution, receiver output, simulator.

## Main results

* `cellInter_ne_fuzzyInter`: comparing cells leaks non-matches at distance `3δ`.
* `twoStage_fuzzyInter_subset_output`: no false negatives.
* `twoStage_output_ne_prob_le`: the output differs from the fuzzy intersection with probability at
  most `2 * nX * nY * 2 ^ d / |F|`.
* `twoStage_receiver_private`: the sender's view is exactly uniform.
* `twoStage_sender_sim_le`: the receiver's view is within `2 * nX * nY * 2 ^ d / |F|` of a
  simulator that sees only `Y` and the fuzzy intersection.

## References

* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRosulekSingh2022]
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
-/

public section

open Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Crypto.Protocols.VOLE.PSI
open Cslib.Probability
open Cslib.Crypto.Protocols.LowDensityFPSI (SymmDist fuzzyInter)
open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Protocols.StructureAwarePSI

variable {d nX nY : ℕ}

/-! ### 1. The ideal output, cell candidates, and `3δ` leakage -/

/-- The `L_∞` distance `distLinf` as a `SymmDist`. -/
@[expose] def linfDist : SymmDist (Fin d → ℤ) where
  toFun := distLinf
  self_zero' x := by simp [distLinf]
  symm' := distLinf_comm
  triangle' := distLinf_triangle

@[simp] theorem linfDist_apply (x y : Fin d → ℤ) : linfDist x y = distLinf x y := rfl

/-- The receiver points whose cell cover contains the cell of some sender center: what a protocol
comparing cells alone reveals. -/
@[expose] def cellInter (δ : ℕ) (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  (Finset.univ.image Y).filter fun y => ∃ a, gridCell δ (X a) ∈ cellCoverLinf δ y

/-- Integers in the same width-`(2δ + 1)` bucket as `b ± δ` are within `3δ` of `b`. -/
private theorem natAbs_sub_le_three_mul {δ : ℕ} {a b c : ℤ} (hc : c = b - δ ∨ c = b + δ)
    (h : a / ((2 * δ + 1 : ℕ) : ℤ) = c / ((2 * δ + 1 : ℕ) : ℤ)) : (a - b).natAbs ≤ 3 * δ := by
  set w : ℤ := ((2 * δ + 1 : ℕ) : ℤ)
  have hw : 0 < w := Int.natCast_pos.mpr (Nat.succ_pos _)
  have hw_eq : w = 2 * (δ : ℤ) + 1 := by omega
  have hmul : w * (a / w) = w * (c / w) := congrArg (w * ·) h
  have ha := Int.mul_ediv_add_emod a w
  have hc' := Int.mul_ediv_add_emod c w
  have ha0 := Int.emod_nonneg a hw.ne'
  have hc0 := Int.emod_nonneg c hw.ne'
  have haw := Int.emod_lt_of_pos a hw
  have hcw := Int.emod_lt_of_pos c hw
  omega

/-- A center whose cell lies in the cover of `y` is within `L_∞` distance `3δ` of `y`. -/
theorem distLinf_le_three_mul_of_mem_cellCoverLinf {δ : ℕ} {x y : Fin d → ℤ}
    (h : gridCell δ x ∈ cellCoverLinf δ y) : distLinf x y ≤ 3 * δ :=
  distLinf_le_iff.mpr fun i => (mem_cellCoverLinf_iff.mp h i).elim
    (natAbs_sub_le_three_mul (Or.inl rfl)) (natAbs_sub_le_three_mul (Or.inr rfl))

/-- **Comparing cells alone leaks at distance `3δ`.** For `d ≥ 1` and `δ ≥ 1`, the center `0` and
the receiver point `(3δ, …, 3δ)` are at `L_∞` distance `3δ > δ`, so the point is not in the fuzzy
intersection, yet it shares a cell cover with the center. The distance `3δ` is the worst case by
`distLinf_le_three_mul_of_mem_cellCoverLinf`. -/
theorem cellInter_ne_fuzzyInter (hd : 0 < d) {δ : ℕ} (hδ : 0 < δ) :
    let X : Fin 1 → Fin d → ℤ := fun _ _ => 0
    let Y : Fin 1 → Fin d → ℤ := fun _ _ => 3 * δ
    distLinf (X 0) (Y 0) = 3 * δ ∧ Y 0 ∉ fuzzyInter linfDist δ X (Finset.univ.image Y) ∧
      Y 0 ∈ cellInter δ X Y := by
  intro X Y
  have hdist : distLinf (X 0) (Y 0) = 3 * δ := by
    refine le_antisymm (distLinf_le_iff.mpr fun _ => ?_) ?_
    · simp only [X, Y]
      omega
    calc 3 * δ = (X 0 ⟨0, hd⟩ - Y 0 ⟨0, hd⟩).natAbs := by
          simp only [X, Y]
          omega
      _ ≤ _ := distLinf_le_iff.mp le_rfl _
  refine ⟨hdist, fun hmem => ?_, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Y
    (Finset.mem_univ 0), 0, mem_cellCoverLinf_iff.mpr fun _ => Or.inl ?_⟩⟩
  · obtain ⟨-, k, hk⟩ := Finset.mem_filter.mp hmem
    rw [linfDist_apply, distLinf_comm, Subsingleton.elim k 0, hdist] at hk
    omega
  · simp only [X, Y, gridCell, Int.zero_ediv]
    refine (Int.ediv_eq_zero_of_lt (by omega) ?_).symm
    push_cast
    omega

/-! ### 2. Query enumeration and the modular ball check -/

/-- The receiver's query cells `queryCells δ Y`, enumerated: the keys its OKVS encodes. -/
noncomputable def spatialQueryKeys (δ : ℕ) (Y : Fin nY → Fin d → ℤ) :
    Fin (queryCells δ Y).card → Fin d → ℤ :=
  fun q => ((queryCells δ Y).equivFin.symm q).val

theorem spatialQueryKeys_injective (δ : ℕ) (Y : Fin nY → Fin d → ℤ) :
    Function.Injective (spatialQueryKeys δ Y) :=
  fun _ _ h => (queryCells δ Y).equivFin.symm.injective (Subtype.ext h)

theorem exists_spatialQueryKeys_eq_iff {δ : ℕ} {Y : Fin nY → Fin d → ℤ} {z : Fin d → ℤ} :
    (∃ q, spatialQueryKeys δ Y q = z) ↔ z ∈ queryCells δ Y :=
  ⟨fun ⟨q, h⟩ => h ▸ ((queryCells δ Y).equivFin.symm q).property,
    fun hz => ⟨(queryCells δ Y).equivFin ⟨z, hz⟩, by simp [spatialQueryKeys]⟩⟩

/-- Coordinate-wise reduction of a lattice point modulo `M`. -/
@[expose] def embedMod (M : ℕ) (x : Fin d → ℤ) : Fin d → ZMod M := fun r => (x r : ZMod M)

/-- `z` lies in the modular `L_∞` ball of radius `δ` around `y` in `(ZMod M) ^ d`. -/
@[expose] def inBallMod (M δ : ℕ) (y : Fin d → ℤ) (z : Fin d → ZMod M) : Prop :=
  ∀ r, ∃ t ∈ Finset.Icc (-(δ : ℤ)) δ, z r = ((y r + t : ℤ) : ZMod M)

instance (M δ : ℕ) (y : Fin d → ℤ) (z : Fin d → ZMod M) : Decidable (inBallMod M δ y z) := by
  unfold inBallMod
  infer_instance

/-- Every point within `L_∞` distance `δ` of `y` passes the modular ball check. -/
theorem inBallMod_of_distLinf_le {M δ : ℕ} {x y : Fin d → ℤ} (h : distLinf x y ≤ δ) :
    inBallMod M δ y (embedMod M x) := fun r => by
  have hr := distLinf_le_iff.mp h r
  exact ⟨x r - y r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [embedMod]⟩

/-- **No wraparound on the cell cover.** If `4δ < M` and the cell of `x` is in the cover of `y`,
the modular ball check is exact. -/
theorem distLinf_le_of_inBallMod {M δ : ℕ} (hM : 4 * δ < M) {x y : Fin d → ℤ}
    (hcell : gridCell δ x ∈ cellCoverLinf δ y) (hball : inBallMod M δ y (embedMod M x)) :
    distLinf x y ≤ δ := by
  have h3 := distLinf_le_three_mul_of_mem_cellCoverLinf hcell
  refine distLinf_le_iff.mpr fun r => ?_
  have h3r := distLinf_le_iff.mp h3 r
  obtain ⟨t, ht, heq⟩ := hball r
  rw [Finset.mem_Icc] at ht
  have hdvd : M ∣ ((y r + t) - x r).natAbs :=
    Int.ofNat_dvd_left.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub (x r) (y r + t) M).mp heq)
  have hzero := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-! ### 3. The protocol -/

variable {F : Type*} [Field F] {m : ℕ}

/-- The sender's complete view: its VOLE share `(Δ, w)` and the receiver's message `A = P - u`. -/
@[ext] structure TwoStageSenderView (F : Type*) (m : ℕ) where
  /-- The sender's VOLE key `Δ`. -/
  delta : F
  /-- The sender's VOLE tags `w = u * Δ + v`. -/
  tagVec : Fin m → F
  /-- The receiver's masked store `A = P - u`. -/
  msgA : Fin m → F
  deriving DecidableEq, Fintype

instance {G : Type*} [Nonempty G] {m : ℕ} : Nonempty (TwoStageSenderView G m) :=
  ⟨⟨Classical.arbitrary G, fun _ => Classical.arbitrary G, fun _ => Classical.arbitrary G⟩⟩

/-- The receiver's complete view: store, VOLE vectors, outgoing message, random-function replies
on its query cells, the sender's stage-1 table, and the stage-2 output bits. -/
@[ext] structure TwoStageReceiverView (F : Type*) (d m nQ nX nY M : ℕ) where
  /-- The OKVS store `P`. -/
  storeP : Fin m → F
  /-- The VOLE vector `u`. -/
  voleU : Fin m → F
  /-- The VOLE vector `v`. -/
  voleV : Fin m → F
  /-- The outgoing message `A = P - u`. -/
  msgA : Fin m → F
  /-- The random-function values `H₂ (receiverOPRF c (keys q))` on the query cells. -/
  oracleOnY : Fin nQ → (Fin d → ZMod M) × F
  /-- The sender's stage-1 table, one entry per center. -/
  stage1Msg : Fin nX → (Fin d → ZMod M) × F
  /-- The stage-2 output bit of each receiver point. -/
  stage2Out : Fin nY → Bool

instance [Fintype F] [DecidableEq F] {d m nQ nX nY M : ℕ} [NeZero M] :
    Fintype (TwoStageReceiverView F d m nQ nX nY M) :=
  Fintype.ofEquiv ((Fin m → F) × (Fin m → F) × (Fin m → F) × (Fin m → F) ×
      (Fin nQ → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F) × (Fin nY → Bool))
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
      invFun := fun r => (r.storeP, r.voleU, r.voleV, r.msgA, r.oracleOnY, r.stage1Msg, r.stage2Out)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- One run: the receiver's store and the VOLE correlation (`slackOPRFExecDist` on its query
cells), a uniform random function `H₂ : F → (Fin d → ZMod M) × F`, and the sender's uniform
stage-1 shares `sS`. -/
@[expose] noncomputable def twoStageExecDist [Fintype F] [DecidableEq F]
    (O : LinearOKVS (Fin d → ℤ) F m)
    (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M] (Y : Fin nY → Fin d → ℤ)
    (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F) (nX : ℕ) :
    PMF ((Fin m → F) × VOLECorrelation F m ×
      (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F)) :=
  (slackOPRFExecDist O H (spatialQueryKeys δ Y) R).bind fun pc =>
    (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).bind fun H₂ =>
      (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map fun sS => (pc.1, pc.2, H₂, sS)

/-- The sender's stage-1 table: `(embedMod M (X a), 0) - sS a`, masked by `H₂` of its OPRF output
on the cell of `X a`. -/
@[expose] def twoStageStage1Msg (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ)
    (X : Fin nX → Fin d → ℤ) (c : VOLECorrelation F m) (P : Fin m → F)
    (H₂ : F → (Fin d → ZMod M) × F) (sS : Fin nX → (Fin d → ZMod M) × F) :
    Fin nX → (Fin d → ZMod M) × F :=
  fun a => ((embedMod M (X a), 0) - sS a) + H₂ (senderOPRF O H c P (gridCell δ (X a)))

/-- The receiver's share for center `a` and query cell `q`: unmask with its own OPRF output. -/
@[expose] noncomputable def twoStageReceiverShare (O : LinearOKVS (Fin d → ℤ) F m) (δ M : ℕ)
    (Y : Fin nY → Fin d → ℤ) (c : VOLECorrelation F m) (H₂ : F → (Fin d → ZMod M) × F)
    (msg : Fin nX → (Fin d → ZMod M) × F) (a : Fin nX) (q : Fin (queryCells δ Y).card) :
    (Fin d → ZMod M) × F :=
  msg a - H₂ (receiverOPRF O c (spatialQueryKeys δ Y q))

/-- The receiver's output, computed by the ideal stage 2: the points `y` with some center `a` and
query cell `q` covering `y` whose shares sum to an authenticated point in the modular ball. -/
@[expose] noncomputable def twoStageOutput [DecidableEq F] (O : LinearOKVS (Fin d → ℤ) F m)
    (H : (Fin d → ℤ) → F)
    (δ M : ℕ) (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) (c : VOLECorrelation F m)
    (P : Fin m → F) (H₂ : F → (Fin d → ZMod M) × F) (sS : Fin nX → (Fin d → ZMod M) × F) :
    Finset (Fin d → ℤ) :=
  (Finset.univ.image Y).filter fun y => ∃ a q, spatialQueryKeys δ Y q ∈ cellCoverLinf δ y ∧
    let s := sS a + twoStageReceiverShare O δ M Y c H₂ (twoStageStage1Msg O H δ M X c P H₂ sS) a q
    s.2 = 0 ∧ inBallMod M δ y s.1

/-- The shares of center `a` and cell `q` sum to `(embedMod M (X a), 0)` plus the difference of
`H₂` on the two OPRF outputs, whatever `sS` is. -/
theorem twoStage_share_add_eq (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F) (δ M : ℕ)
    (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) (c : VOLECorrelation F m) (P : Fin m → F)
    (H₂ : F → (Fin d → ZMod M) × F) (sS : Fin nX → (Fin d → ZMod M) × F) (a : Fin nX)
    (q : Fin (queryCells δ Y).card) :
    sS a + twoStageReceiverShare O δ M Y c H₂ (twoStageStage1Msg O H δ M X c P H₂ sS) a q =
      (embedMod M (X a), 0) + (H₂ (senderOPRF O H c P (gridCell δ (X a))) -
        H₂ (receiverOPRF O c (spatialQueryKeys δ Y q))) := by
  simp only [twoStageReceiverShare, twoStageStage1Msg]
  abel

/-- The output does not depend on the sender's shares. -/
private theorem twoStageOutput_eq_zero [DecidableEq F] (O : LinearOKVS (Fin d → ℤ) F m)
    (H : (Fin d → ℤ) → F)
    (δ M : ℕ) (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ) (c : VOLECorrelation F m)
    (P : Fin m → F) (H₂ : F → (Fin d → ZMod M) × F) (sS : Fin nX → (Fin d → ZMod M) × F) :
    twoStageOutput O H δ M X Y c P H₂ sS = twoStageOutput O H δ M X Y c P H₂ 0 := by
  simp only [twoStageOutput, twoStage_share_add_eq]

/-- The sender's view of a run. -/
@[expose] noncomputable def twoStageSenderViewDist [Fintype F] [DecidableEq F]
    (O : LinearOKVS (Fin d → ℤ) F m)
    (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M] (Y : Fin nY → Fin d → ℤ)
    (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F) (nX : ℕ) : PMF (TwoStageSenderView F m) :=
  (twoStageExecDist O H δ M Y R nX).map fun e =>
    ⟨e.2.1.delta, e.2.1.w, voleReceiverMessage e.2.1 e.1⟩

/-- The receiver's view of a run. -/
@[expose] noncomputable def twoStageReceiverViewDist [Fintype F] [DecidableEq F]
    (O : LinearOKVS (Fin d → ℤ) F m)
    (H : (Fin d → ℤ) → F) (δ M : ℕ) [NeZero M] (X : Fin nX → Fin d → ℤ) (Y : Fin nY → Fin d → ℤ)
    (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F) :
    PMF (TwoStageReceiverView F d m (queryCells δ Y).card nX nY M) :=
  (twoStageExecDist O H δ M Y R nX).map fun e =>
    ⟨e.1, e.2.1.u, e.2.1.v, voleReceiverMessage e.2.1 e.1,
      fun q => e.2.2.1 (receiverOPRF O e.2.1 (spatialQueryKeys δ Y q)),
      twoStageStage1Msg O H δ M X e.2.1 e.1 e.2.2.1 e.2.2.2,
      fun b => decide (Y b ∈ twoStageOutput O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2)⟩

/-- The receiver-view simulator: it sees `Y`, the number of centers `nX` and an output set, never
`X`; the stage-1 table is uniform. -/
@[expose] noncomputable def twoStageSim [Fintype F] [DecidableEq F]
    (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F)
    (δ M : ℕ) [NeZero M] (Y : Fin nY → Fin d → ℤ)
    (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F) (nX : ℕ) (out : Finset (Fin d → ℤ)) :
    PMF (TwoStageReceiverView F d m (queryCells δ Y).card nX nY M) :=
  (encodeDist (O.rowMatrix (spatialQueryKeys δ Y)) R (H ∘ spatialQueryKeys δ Y)).bind fun P =>
    (PMF.uniformOfFintype (Fin m → F)).bind fun u =>
      (PMF.uniformOfFintype (Fin m → F)).bind fun v =>
        (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).bind fun H₂ =>
          (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map fun msg =>
            ⟨P, u, v, P - u, fun q => H₂ (O.decode v (spatialQueryKeys δ Y q)), msg,
              fun b => decide (Y b ∈ out)⟩

/-! ### 4. Correctness and privacy -/

variable [Fintype F] [DecidableEq F] {O : LinearOKVS (Fin d → ℤ) F m} {H : (Fin d → ℤ) → F}
  {δ M : ℕ} [NeZero M] {X : Fin nX → Fin d → ℤ} {Y : Fin nY → Fin d → ℤ}
  {R : Matrix (Fin m) (Fin (queryCells δ Y).card) F}

private theorem twoStageExecDist_support (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    {e : (Fin m → F) × VOLECorrelation F m ×
      (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F)}
    (he : e ∈ (twoStageExecDist O H δ M Y R nX).support) :
    (∀ q, O.decode e.1 (spatialQueryKeys δ Y q) = H (spatialQueryKeys δ Y q)) ∧ e.2.1.Valid := by
  supp_cases he [twoStageExecDist, slackOPRFExecDist] with ⟨-, ⟨P, hP, c, hc, rfl⟩, H₂, sS, rfl⟩
  exact ⟨encodeDist_correct O _ hR _ _ hP, valid_of_mem_support_voleIdealDist hc⟩

/-- **No false negatives.** In every run, the output contains the fuzzy intersection. -/
theorem twoStage_fuzzyInter_subset_output (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    {e : (Fin m → F) × VOLECorrelation F m ×
      (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F)}
    (he : e ∈ (twoStageExecDist O H δ M Y R nX).support) :
    fuzzyInter linfDist δ X (Finset.univ.image Y) ⊆
      twoStageOutput O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2 := by
  obtain ⟨hP, hvalid⟩ := twoStageExecDist_support hR he
  intro y hy
  obtain ⟨hyY, a, ha⟩ := Finset.mem_filter.mp hy
  rw [linfDist_apply, distLinf_comm] at ha
  have hcell := mem_cellCoverLinf_of_distLinf_le ha
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hyY
  obtain ⟨q, hq⟩ := exists_spatialQueryKeys_eq_iff.mpr (mem_queryCells_iff.mpr ⟨b, hcell⟩)
  refine Finset.mem_filter.mpr ⟨hyY, a, q, hq ▸ hcell, ?_⟩
  simp only [twoStage_share_add_eq, ← hq, voleOPRF_eq_of_decode_eq O H hvalid (hP q), sub_self,
    add_zero]
  exact ⟨trivial, inBallMod_of_distLinf_le ha⟩

omit [Fintype F] [DecidableEq F] in
/-- An unencoded key outside the span, or a different encoded key, has a different row. -/
private theorem row_ne (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1) {x : Fin d → ℤ}
    (hspan : x ∉ Set.range (spatialQueryKeys δ Y) → O.RowOutsideSpan (spatialQueryKeys δ Y) x)
    {q : Fin (queryCells δ Y).card} (hne : x ≠ spatialQueryKeys δ Y q) :
    O.row x ≠ O.row (spatialQueryKeys δ Y q) := by
  intro hrow
  by_cases hmem : x ∈ Set.range (spatialQueryKeys δ Y)
  · obtain ⟨q', rfl⟩ := hmem
    have hqq : q' ≠ q := fun h => hne (h ▸ rfl)
    have h1 := congrFun (congrFun hR q') q'
    have h0 := congrFun (congrFun hR q) q'
    simp only [Matrix.mul_apply, LinearOKVS.rowMatrix_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne hqq.symm, hrow] at h1 h0
    exact zero_ne_one (h0.symm.trans h1)
  · exact hspan hmem (hrow ▸ Submodule.subset_span ⟨q, rfl⟩)

/-- The authentication components of a uniform random function differ by `0` at two distinct
points with probability `1 / |F|`. -/
private theorem uniform_auth_collision {u v : F} (huv : u ≠ v) :
    (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).toOuterMeasure
      {H₂ | (H₂ u - H₂ v).2 = 0} = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let φ : (F → (Fin d → ZMod M) × F) →+ F :=
    { toFun := fun H₂ => (H₂ u).2 - (H₂ v).2
      map_zero' := by simp
      map_add' := fun _ _ => by
        simp only [Pi.add_apply, Prod.snd_add]
        abel }
  have hsurj : Function.Surjective φ := fun t => ⟨Pi.single u (0, t), by simp [φ, huv.symm]⟩
  rw [show {H₂ : F → (Fin d → ZMod M) × F | (H₂ u - H₂ v).2 = 0} = φ ⁻¹' {0} from
      Set.ext fun _ => by simp [φ, sub_eq_zero], ← PMF.toOuterMeasure_map_apply,
    PMF.uniformOfFintype_map_addHom φ hsurj, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply]

/-- For keys with distinct rows, the authentication components of the two masks agree with
probability at most `2 / |F|`: an OPRF collision or a random-function collision. -/
private theorem twoStage_tag_collision_le {g k : Fin d → ℤ} (hrow : O.row g ≠ O.row k) :
    (twoStageExecDist O H δ M Y R nX).toOuterMeasure
        {e | (e.2.2.1 (senderOPRF O H e.2.1 e.1 g) - e.2.2.1 (receiverOPRF O e.2.1 k)).2 = 0} ≤
      2 * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  rw [twoStageExecDist, two_mul]
  refine (PMF.toOuterMeasure_bind_failure_le _ _
    {pc | senderOPRF O H pc.2 pc.1 g ≠ receiverOPRF O pc.2 k} _ _ fun pc _ hpc => ?_).trans
    (add_le_add ?_ le_rfl)
  · have hmap : ((PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).bind fun H₂ =>
        (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map
          fun sS => (pc.1, pc.2, H₂, sS)).map (fun e => e.2.2.1) =
        PMF.uniformOfFintype (F → (Fin d → ZMod M) × F) := by
      have hc : ∀ a : F → (Fin d → ZMod M) × F,
          (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map (fun _ => a) = PMF.pure a :=
        fun a => PMF.map_const _ a
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, hc, PMF.bind_pure]
    rw [PMF.toOuterMeasure_congr_on_support _ (t := (fun e => e.2.2.1) ⁻¹'
        {H₂ | (H₂ (senderOPRF O H pc.2 pc.1 g) - H₂ (receiverOPRF O pc.2 k)).2 = 0}) ?_,
      ← PMF.toOuterMeasure_map_apply, hmap, uniform_auth_collision hpc]
    intro e he
    supp_cases he with ⟨H₂, -, sS, -, rfl⟩
    rfl
  · rw [slackOPRFExecDist]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun P => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact ((voleIdealDist F m).toOuterMeasure.mono fun c hc => not_not.mp hc).trans
      (voleIdealDist_senderOPRF_eq_receiverOPRF_prob O H (Or.inr hrow)).le

/-- In a run whose output differs from the fuzzy intersection, some center and query cell with
different cells have masks whose authentication components agree. -/
private theorem twoStage_exists_tag_collision (hM : 4 * δ < M)
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    {e : (Fin m → F) × VOLECorrelation F m ×
      (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F)}
    (he : e ∈ (twoStageExecDist O H δ M Y R nX).support)
    (hne : twoStageOutput O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2 ≠
      fuzzyInter linfDist δ X (Finset.univ.image Y)) :
    ∃ p : Fin nX × Fin (queryCells δ Y).card, gridCell δ (X p.1) ≠ spatialQueryKeys δ Y p.2 ∧
      (e.2.2.1 (senderOPRF O H e.2.1 e.1 (gridCell δ (X p.1))) -
        e.2.2.1 (receiverOPRF O e.2.1 (spatialQueryKeys δ Y p.2))).2 = 0 := by
  obtain ⟨y, hy, hyn⟩ := Finset.exists_of_ssubset
    ((twoStage_fuzzyInter_subset_output hR he).lt_of_ne (Ne.symm hne))
  obtain ⟨hyY, a, q, hqy, hhit⟩ := Finset.mem_filter.mp hy
  simp only [twoStage_share_add_eq] at hhit
  refine ⟨(a, q), fun hcell => hyn ?_, by simpa using hhit.1⟩
  obtain ⟨hP, hvalid⟩ := twoStageExecDist_support hR he
  rw [hcell, voleOPRF_eq_of_decode_eq O H hvalid (hP q), sub_self, add_zero] at hhit
  refine Finset.mem_filter.mpr ⟨hyY, a, ?_⟩
  rw [linfDist_apply, distLinf_comm]
  exact distLinf_le_of_inBallMod hM (hcell ▸ hqy) hhit.2

/-- **Error bound.** If `4δ < M`, `R` is a right inverse, and every center's cell that the receiver
does not query has its row outside the span, then the output differs from the fuzzy intersection
with probability at most `2 * nX * nY * 2 ^ d / |F|`. -/
theorem twoStage_output_ne_prob_le (hM : 4 * δ < M)
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    (hspan : ∀ a, gridCell δ (X a) ∉ Set.range (spatialQueryKeys δ Y) →
      O.RowOutsideSpan (spatialQueryKeys δ Y) (gridCell δ (X a))) :
    ((twoStageExecDist O H δ M Y R nX).toOuterMeasure
        {e | twoStageOutput O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2 ≠
          fuzzyInter linfDist δ X (Finset.univ.image Y)}).toReal ≤
      2 * nX * nY * 2 ^ d / Fintype.card F := by
  let μ := twoStageExecDist O H δ M Y R nX
  let B : Fin nX × Fin (queryCells δ Y).card → Set _ := fun p =>
    {e : (Fin m → F) × VOLECorrelation F m ×
        (F → (Fin d → ZMod M) × F) × (Fin nX → (Fin d → ZMod M) × F) |
      gridCell δ (X p.1) ≠ spatialQueryKeys δ Y p.2 ∧
        (e.2.2.1 (senderOPRF O H e.2.1 e.1 (gridCell δ (X p.1))) -
          e.2.2.1 (receiverOPRF O e.2.1 (spatialQueryKeys δ Y p.2))).2 = 0}
  have hB : ∀ p ∈ Finset.univ, (μ.toOuterMeasure (B p)).toReal ≤ 2 / Fintype.card F := by
    intro p _
    by_cases hc : gridCell δ (X p.1) = spatialQueryKeys δ Y p.2
    · have hemp : B p = ∅ := Set.eq_empty_of_forall_notMem fun e he => he.1 hc
      rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
    · have h := (μ.toOuterMeasure.mono fun e (he : e ∈ B p) => he.2).trans
        (twoStage_tag_collision_le (O := O) (H := H) (R := R) (nX := nX)
          (row_ne hR (hspan p.1) hc))
      ennreal_to_real at h
      simpa [div_eq_mul_inv] using h
  have hcard : ((queryCells δ Y).card : ℝ) ≤ nY * 2 ^ d := by
    exact_mod_cast card_queryCells_le δ Y
  calc _ ≤ (μ.toOuterMeasure (⋃ p ∈ Finset.univ, B p)).toReal :=
        PMF.toOuterMeasure_toReal_mono_on_support μ fun e he hne => by
          obtain ⟨p, hp⟩ := twoStage_exists_tag_collision hM hR he hne
          exact Set.mem_biUnion (Finset.mem_univ p) hp
    _ ≤ (Finset.univ : Finset (Fin nX × Fin (queryCells δ Y).card)).card *
          (2 / Fintype.card F) :=
        PMF.toOuterMeasure_toReal_le_card_mul μ _ B (fun e he => by simpa using he) hB
    _ ≤ _ := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          mul_div_assoc', div_le_div_iff_of_pos_right (by exact_mod_cast Fintype.card_pos)]
        cast_nlinarith [Nat.cast_nonneg (α := ℝ) nX]

private def senderViewEquiv (F : Type*) (m : ℕ) :
    TwoStageSenderView F m ≃ (F × (Fin m → F)) × (Fin m → F) where
  toFun s := ((s.delta, s.tagVec), s.msgA)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Receiver privacy.** The sender's complete view is exactly uniform, whatever `Y` is. -/
theorem twoStage_receiver_private (O : LinearOKVS (Fin d → ℤ) F m) (H : (Fin d → ℤ) → F)
    (δ M : ℕ) [NeZero M] (Y : Fin nY → Fin d → ℤ)
    (R : Matrix (Fin m) (Fin (queryCells δ Y).card) F) (nX : ℕ) :
    twoStageSenderViewDist O H δ M Y R nX = PMF.uniformOfFintype (TwoStageSenderView F m) := by
  have hproj : twoStageSenderViewDist O H δ M Y R nX =
      ((encodeDist (O.rowMatrix (spatialQueryKeys δ Y)) R (H ∘ spatialQueryKeys δ Y)).bind fun P =>
        (voleIdealDist F m).map fun c => (c.receiverView, voleReceiverMessage c P)).map
        (senderViewEquiv F m).symm := by
    simp only [twoStageSenderViewDist, twoStageExecDist, slackOPRFExecDist, senderViewEquiv,
      pmf_norm, PMF.map, Function.comp_def, PMF.bind_const, VOLECorrelation.receiverView]
    rfl
  rw [hproj, volePSI_ideal_receiver_private, PMF.uniformOfFintype_map_equiv]

/-- **Sender privacy (simulation).** Under the hypotheses of `twoStage_output_ne_prob_le`, the
receiver's complete view is within `2 * nX * nY * 2 ^ d / |F|` of `twoStageSim` given only `Y`,
`nX` and the fuzzy intersection. -/
theorem twoStage_sender_sim_le (hM : 4 * δ < M)
    (hR : O.rowMatrix (spatialQueryKeys δ Y) * R = 1)
    (hspan : ∀ a, gridCell δ (X a) ∉ Set.range (spatialQueryKeys δ Y) →
      O.RowOutsideSpan (spatialQueryKeys δ Y) (gridCell δ (X a))) :
    dist (twoStageReceiverViewDist O H δ M X Y R)
        (twoStageSim O H δ M Y R nX (fuzzyInter linfDist δ X (Finset.univ.image Y))) ≤
      2 * nX * nY * 2 ^ d / Fintype.card F := by
  let base := (slackOPRFExecDist O H (spatialQueryKeys δ Y) R).bind fun pc =>
    (PMF.uniformOfFintype (F → (Fin d → ZMod M) × F)).bind fun H₂ =>
      (PMF.uniformOfFintype (Fin nX → (Fin d → ZMod M) × F)).map fun msg => (pc, H₂, msg)
  let mkView (t : ((Fin m → F) × VOLECorrelation F m) × (F → (Fin d → ZMod M) × F) ×
      (Fin nX → (Fin d → ZMod M) × F)) (out : Fin nY → Bool) :
      TwoStageReceiverView F d m (queryCells δ Y).card nX nY M :=
    ⟨t.1.1, t.1.2.u, t.1.2.v, voleReceiverMessage t.1.2 t.1.1,
      fun q => t.2.1 (receiverOPRF O t.1.2 (spatialQueryKeys δ Y q)), t.2.2, out⟩
  let realOut (t : ((Fin m → F) × VOLECorrelation F m) × (F → (Fin d → ZMod M) × F) ×
      (Fin nX → (Fin d → ZMod M) × F)) : Fin nY → Bool :=
    fun b => decide (Y b ∈ twoStageOutput O H δ M X Y t.1.2 t.1.1 t.2.1 0)
  let idealOut : Fin nY → Bool :=
    fun b => decide (Y b ∈ fuzzyInter linfDist δ X (Finset.univ.image Y))
  have hreal : twoStageReceiverViewDist O H δ M X Y R = base.map fun t => mkView t (realOut t) := by
    simp only [twoStageReceiverViewDist, twoStageExecDist, base, pmf_norm]
    refine congrArg _ (funext fun pc => congrArg _ (funext fun H₂ => ?_))
    let e := Equiv.subLeft fun a : Fin nX => (embedMod M (X a), (0 : F)) +
      H₂ (senderOPRF O H pc.2 pc.1 (gridCell δ (X a)))
    relabel_uniform e with sS
    have hmsg : twoStageStage1Msg O H δ M X pc.2 pc.1 H₂ sS = e sS := by
      funext a
      simp only [twoStageStage1Msg, e, Equiv.subLeft_apply, Pi.sub_apply]
      abel
    simp only [mkView, realOut, twoStageOutput_eq_zero O H δ M X Y pc.2 pc.1 H₂ sS, hmsg]
  have hsim : twoStageSim O H δ M Y R nX (fuzzyInter linfDist δ X (Finset.univ.image Y)) =
      base.map fun t => mkView t idealOut := by
    simp only [twoStageSim, base, slackOPRFExecDist, voleIdealDist, pmf_norm,
      voleReceiverMessage, voleCommitWitness, receiverOPRF, mkView, idealOut, voleSample_u,
      voleSample_v, PMF.bind_const]
  have hprob : (base.toOuterMeasure {t | realOut t ≠ idealOut}).toReal ≤
      ((twoStageExecDist O H δ M Y R nX).toOuterMeasure
        {e | twoStageOutput O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2 ≠
          fuzzyInter linfDist δ X (Finset.univ.image Y)}).toReal := by
    have hbase : base = (twoStageExecDist O H δ M Y R nX).map
        fun e => ((e.1, e.2.1), e.2.2.1, e.2.2.2) := by
      simp only [base, twoStageExecDist, pmf_norm]
    rw [hbase, PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_toReal_mono_on_support _ fun e _ he heq => he (funext fun b => ?_)
    simp only [realOut, idealOut, ← twoStageOutput_eq_zero O H δ M X Y e.2.1 e.1 e.2.2.1 e.2.2.2,
      heq]
  rw [hreal, hsim]
  refine (PMF.dist_map_map_le base _ _).trans ((PMF.toOuterMeasure_toReal_mono_on_support base
    fun t _ (ht : mkView t (realOut t) ≠ mkView t idealOut) (hout : realOut t = idealOut) =>
      ht (by rw [hout])).trans (hprob.trans ?_))
  exact twoStage_output_ne_prob_le hM hR hspan

/-- A concrete instance over `ZMod 17` in dimension `1` with `δ = 1` and `M = 5`: the center `0`
and the receiver point `3` share a cell cover at distance `3 > δ`, so `3` is a cell candidate but
not a fuzzy match, the hypotheses of `twoStage_output_ne_prob_le` hold, and its bound is
`4 / 17 < 1`. -/
private example :
    letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let X : Fin 1 → Fin 1 → ℤ := fun _ _ => 0
    let Y : Fin 1 → Fin 1 → ℤ := fun _ _ => 3
    let O : LinearOKVS (Fin 1 → ℤ) (ZMod 17) 4 :=
      ⟨fun z => (vandermondeOKVS (ZMod 17) 4).row (z 0)⟩
    Y 0 ∈ cellInter 1 X Y ∧ Y 0 ∉ fuzzyInter linfDist 1 X (Finset.univ.image Y) ∧
      ∃ R : Matrix (Fin 4) (Fin (queryCells 1 Y).card) (ZMod 17),
        ((twoStageExecDist O (fun z => (z 0 : ZMod 17)) 1 5 Y R 1).toOuterMeasure
          {e | twoStageOutput O (fun z => (z 0 : ZMod 17)) 1 5 X Y e.2.1 e.1 e.2.2.1 e.2.2.2 ≠
            fuzzyInter linfDist 1 X (Finset.univ.image Y)}).toReal ≤ 4 / 17 := by
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro X Y O
  obtain ⟨-, hnot, hcell⟩ := cellInter_ne_fuzzyInter (d := 1) one_pos one_pos
  simp only [Nat.cast_one, mul_one] at hnot hcell
  have hkey : ∀ q, spatialQueryKeys 1 Y q 0 = 0 ∨ spatialQueryKeys 1 Y q 0 = 1 := fun q => by
    obtain ⟨b, hb⟩ := mem_queryCells_iff.mp (exists_spatialQueryKeys_eq_iff.mp ⟨q, rfl⟩)
    rcases mem_cellCoverLinf_iff.mp hb 0 with h | h
    · exact Or.inl (h.trans (by decide))
    · exact Or.inr (h.trans (by decide))
  have hinj : Function.Injective fun q => ((spatialQueryKeys 1 Y q 0 : ℤ) : ZMod 17) := by
    intro i j hij
    refine spatialQueryKeys_injective 1 Y (funext fun r => ?_)
    rw [Subsingleton.elim r 0]
    rcases hkey i with hi | hi <;> rcases hkey j with hj | hj <;> simp only [hi, hj] at hij ⊢
    all_goals exact absurd hij (by decide)
  obtain ⟨R, hR⟩ := vandermondeOKVS_exists_rightInv (m := 4) hinj
    ((card_queryCells_le 1 Y).trans (by norm_num))
  have hspan : ∀ a, gridCell 1 (X a) ∉ Set.range (spatialQueryKeys 1 Y) →
      O.RowOutsideSpan (spatialQueryKeys 1 Y) (gridCell 1 (X a)) := fun a hnr => by
    refine absurd (exists_spatialQueryKeys_eq_iff.mpr (mem_queryCells_iff.mpr ⟨0,
      mem_cellCoverLinf_iff.mpr fun i => Or.inl ?_⟩)) hnr
    simp only [gridCell, X, Y]
    decide
  refine ⟨hcell, hnot, R, (twoStage_output_ne_prob_le (by norm_num) hR hspan).trans_eq ?_⟩
  rw [ZMod.card]
  norm_num

end Cslib.Crypto.Protocols.StructureAwarePSI
