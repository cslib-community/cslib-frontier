/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.StructureAwarePSI.SpatialHashing
public import CslibFrontier.Crypto.Protocols.VOLE.PSI
public import CslibFrontier.Languages.Probabilistic.Sharing
public import CslibFrontier.Probability.Product

import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Fuzzy PSI from VOLE: construction, `L_∞` correctness and sender privacy

Fuzzy private set intersection matches points of `ℤ^d` that are close rather than equal. Van
Baarsen and Pu [vanBaarsenPu2025] build fuzzy matching from a VOLE-based OPRF
[RindalSchoppmann2021]: the sender's points are hashed into grid cells of width `2 * δ + 1`
(`Cslib.Crypto.Protocols.StructureAwarePSI.gridCell`), every coordinate gets its own linear OKVS
and VOLE correlation, and the receiver turns the `2 * δ + 1` OPRF keys of each coordinate window
into an OKVS of additive shares of a per-query target. This module formalizes such a
construction in the ideal-VOLE hybrid (`Cslib.Crypto.Protocols.VOLE.voleIdealDist`).

For a receiver query `(y, g, target)` (query point `y`, grid cell `g`, target value `target`):

1. For each coordinate `j`, the sender encodes `H` on its cell-tagged keys
   `cellKey δ x j = (gridCell δ x, x j)` into a store `P_j`, and sends `A_j = P_j - u_j` for an
   ideal VOLE correlation `c_j` (the sender holds `(u_j, v_j)`, the receiver `(Δ_j, w_j)`).
2. The receiver samples additive shares `s` of `target` and, for each `j`, encodes the constant
   `s_j` at its `2 * δ + 1` OPRF keys `senderOPRF (g, y_j - δ + i)` into a store `Q_j`.
3. The sender evaluates `∑ j, decode Q_j (receiverOPRF (cellKey δ x j))` (`senderEval`).

Cell tags make the first-layer keys of distinct sender points distinct whenever the sender's set
is `2δ`-separated (`gridCell_injective_of_separated`). The sender's evaluation equals `target`
whenever `x` lies in cell `g` and within `L_∞` distance `δ` of `y`
(`senderEval_eq_of_mem_support`), and the receiver's whole view is exactly uniform
(`fuzzyVOLE_ideal_sender_private`). These are original analyses of a construction after
[vanBaarsenPu2025], not statements of the paper's theorems; in particular the cell-tagged keys and
the per-query cell `g` are this formalization's choices.

## Main definitions

* `Cslib.Crypto.Protocols.FuzzyVOLEPSI.cellKey`, `senderCellKeys`, `coordWindow`: first-layer keys
  and the receiver's coordinate windows.
* `senderOPRFKey`, `receiverOPRFKeys`: the two parties' VOLE-OPRF keys.
* `FuzzyVOLEExec`, `round1Dist`, `queryDist`, `execDist`: the execution record and its
  distribution.
* `senderEval`, `matchOutput`, `cellMatches`, `receiverRound1View`: outputs and views.

## Main results

* `senderEval_eq_of_mem_support`, `cellMatches_subset_matchOutput`: exact `L_∞` correctness and no
  false negatives on every supported execution.
* `fuzzyVOLE_ideal_sender_private`: in the ideal-VOLE hybrid, the receiver's view is exactly
  uniform.

## References

* [A. van Baarsen, S. Pu, *Fuzzy Private Set Intersection from VOLE*][vanBaarsenPu2025]
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
-/

public section

open Matrix Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Crypto.Protocols.VOLE.PSI
  Cslib.Crypto.Protocols.StructureAwarePSI Cslib.Probability

namespace Cslib.Crypto.Protocols.FuzzyVOLEPSI

/-! ### 1. Keys and windows -/

section Keys

variable {d nX : ℕ}

/-- A first-layer OKVS key: a grid cell paired with one coordinate value. -/
abbrev CellKey (d : ℕ) : Type := (Fin d → ℤ) × ℤ

/-- The cell-tagged key `(gridCell δ x, x j)` of the point `x` in coordinate `j`. -/
@[expose] def cellKey (δ : ℕ) (x : Fin d → ℤ) (j : Fin d) : CellKey d := (gridCell δ x, x j)

/-- The cell-tagged keys of all sender points in coordinate `j`. -/
@[expose] def senderCellKeys (δ : ℕ) (X : Fin nX → Fin d → ℤ) (j : Fin d) : Fin nX → CellKey d :=
  fun a ↦ cellKey δ (X a) j

/-- The `2 * δ + 1` integers `c - δ, …, c + δ`. -/
@[expose] def coordWindow (δ : ℕ) (c : ℤ) : Fin (2 * δ + 1) → ℤ := fun i ↦ c - δ + i

/-- The window `coordWindow δ c` enumerates exactly the integers within distance `δ` of `c`. -/
theorem exists_coordWindow_eq_iff (δ : ℕ) (c t : ℤ) :
    (∃ i, coordWindow δ c i = t) ↔ (t - c).natAbs ≤ δ := by
  constructor
  · rintro ⟨i, rfl⟩
    have hi := i.isLt
    simp only [coordWindow]
    omega
  · intro h
    refine ⟨⟨(t - c + δ).toNat, by omega⟩, ?_⟩
    simp only [coordWindow]
    omega

end Keys

/-! ### 2. The protocol -/

section Protocol

variable {F : Type} [Field F] {d mP mQ nX nY : ℕ}

/-- The sender's VOLE-OPRF key at point `x` in coordinate `j`. The sender holds `(u_j, v_j)` and
encodes the store, so it plays the role of `Cslib.Crypto.Protocols.VOLE.PSI.receiverOPRF`. -/
@[expose] def senderOPRFKey (O_P : LinearOKVS (CellKey d) F mP) (δ : ℕ) (c : VOLECorrelation F mP)
    (x : Fin d → ℤ) (j : Fin d) : F :=
  receiverOPRF O_P c (cellKey δ x j)

/-- The receiver's `2 * δ + 1` VOLE-OPRF keys at cell `g` around the coordinate value `t`. The
receiver holds `(Δ_j, w_j)` and the masked store, so it plays the role of
`Cslib.Crypto.Protocols.VOLE.PSI.senderOPRF`. -/
@[expose] def receiverOPRFKeys (O_P : LinearOKVS (CellKey d) F mP) (H : CellKey d → F) (δ : ℕ)
    (c : VOLECorrelation F mP) (P : Fin mP → F) (g : Fin d → ℤ) (t : ℤ) : Fin (2 * δ + 1) → F :=
  fun i ↦ senderOPRF O_P H c P (g, coordWindow δ t i)

/-- An execution of the protocol on `nY` receiver queries. -/
structure FuzzyVOLEExec (F : Type) (d mP mQ nY : ℕ) where
  /-- The sender's first-layer store `P_j` of each coordinate. -/
  storeP : Fin d → Fin mP → F
  /-- The ideal VOLE correlation `c_j` of each coordinate. -/
  vole : Fin d → VOLECorrelation F mP
  /-- The receiver's additive shares `s_{k, j}` of the target of query `k`. -/
  shares : Fin nY → Fin d → F
  /-- The receiver's second-layer store `Q_{k, j}` of query `k` and coordinate `j`. -/
  storeQ : Fin nY → Fin d → Fin mQ → F

variable [Fintype F]

/-- Round 1: in every coordinate `j` the sender encodes `H` on its cell-tagged keys, and the ideal
VOLE functionality draws an independent correlation. -/
@[expose] noncomputable def round1Dist (O_P : LinearOKVS (CellKey d) F mP) (H : CellKey d → F)
    (δ : ℕ) (X : Fin nX → Fin d → ℤ) :
    PMF ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) :=
  (PMF.pi fun j ↦
    let M := O_P.rowMatrix (senderCellKeys δ X j)
    encodeDist M (rightInvOrZero M) (H ∘ senderCellKeys δ X j)).bind fun P ↦
    (PMF.pi fun _ ↦ voleIdealDist F mP).map (P, ·)

/-- Round 2 for one receiver query `(y, g, target)`: the receiver samples additive shares `s` of
`target` and, in every coordinate `j`, encodes `s_j` at its OPRF keys `receiverOPRFKeys`. -/
@[expose] noncomputable def queryDist (O_P : LinearOKVS (CellKey d) F mP) (H : CellKey d → F)
    (O_Q : LinearOKVS F F mQ) (δ : ℕ) (y g : Fin d → ℤ) (target : F) (P : Fin d → Fin mP → F)
    (c : Fin d → VOLECorrelation F mP) : PMF ((Fin d → F) × (Fin d → Fin mQ → F)) :=
  (ProbComp.eval (ProbComp.sampleAdditiveShares d target)).bind fun s ↦
    (PMF.pi fun j ↦
      let M := O_Q.rowMatrix (receiverOPRFKeys O_P H δ (c j) (P j) g (y j))
      encodeDist M (rightInvOrZero M) fun _ ↦ s j).map (s, ·)

/-- The execution distribution in the ideal-VOLE hybrid: round 1, then round 2 independently for
every receiver query `(Y k, G k, targets k)`. -/
@[expose] noncomputable def execDist (O_P : LinearOKVS (CellKey d) F mP) (H : CellKey d → F)
    (O_Q : LinearOKVS F F mQ) (δ : ℕ) (X : Fin nX → Fin d → ℤ) (Y G : Fin nY → Fin d → ℤ)
    (targets : Fin nY → F) : PMF (FuzzyVOLEExec F d mP mQ nY) :=
  (round1Dist O_P H δ X).bind fun pc ↦
    (PMF.pi fun k ↦ queryDist O_P H O_Q δ (Y k) (G k) (targets k) pc.1 pc.2).map fun sq ↦
      ⟨pc.1, pc.2, fun k ↦ (sq k).1, fun k ↦ (sq k).2⟩

/-- The sender's evaluation of query `k` at its point `x`:
`∑ j, decode Q_{k, j} (senderOPRFKey x j)`. -/
@[expose] def senderEval (O_P : LinearOKVS (CellKey d) F mP) (O_Q : LinearOKVS F F mQ) (δ : ℕ)
    (e : FuzzyVOLEExec F d mP mQ nY) (x : Fin d → ℤ) (k : Fin nY) : F :=
  ∑ j, O_Q.decode (e.storeQ k j) (senderOPRFKey O_P δ (e.vole j) x j)

/-- The matched pairs: sender point `a` and query `k` whose evaluation equals the target. -/
@[expose] def matchOutput [DecidableEq F] (O_P : LinearOKVS (CellKey d) F mP)
    (O_Q : LinearOKVS F F mQ) (δ : ℕ) (e : FuzzyVOLEExec F d mP mQ nY) (X : Fin nX → Fin d → ℤ)
    (targets : Fin nY → F) : Finset (Fin nX × Fin nY) :=
  Finset.univ.filter fun p ↦ senderEval O_P O_Q δ e (X p.1) p.2 = targets p.2

/-- The true cell-aligned `L_∞` matches: `X a` lies in cell `G k` within distance `δ` of `Y k`. -/
@[expose] def cellMatches (δ : ℕ) (X : Fin nX → Fin d → ℤ) (Y G : Fin nY → Fin d → ℤ) :
    Finset (Fin nX × Fin nY) :=
  Finset.univ.filter fun p ↦ gridCell δ (X p.1) = G p.2 ∧ distLinf (X p.1) (Y p.2) ≤ δ

/-- The receiver's whole view: its VOLE share `(Δ_j, w_j)` and the masked store `A_j = P_j - u_j`
of every coordinate. -/
@[expose] def receiverRound1View (e : FuzzyVOLEExec F d mP mQ nY) :
    Fin d → (F × (Fin mP → F)) × (Fin mP → F) :=
  fun j ↦ ((e.vole j).receiverView, voleReceiverMessage (e.vole j) (e.storeP j))

end Protocol

/-! ### 3. Correctness and sender privacy -/

section Properties

variable {F : Type} [Field F] [Fintype F] {d mP mQ nX nY : ℕ}
  {O_P : LinearOKVS (CellKey d) F mP} {H : CellKey d → F} {O_Q : LinearOKVS F F mQ} {δ : ℕ}
  {X : Fin nX → Fin d → ℤ} {Y G : Fin nY → Fin d → ℤ} {targets : Fin nY → F}

/-- The invariants of every supported execution. -/
private theorem invariants_of_mem_support [NeZero d] {e : FuzzyVOLEExec F d mP mQ nY}
    (he : e ∈ (execDist O_P H O_Q δ X Y G targets).support) :
    (∀ j, e.storeP j ∈ (encodeDist (O_P.rowMatrix (senderCellKeys δ X j))
        (rightInvOrZero (O_P.rowMatrix (senderCellKeys δ X j)))
        (H ∘ senderCellKeys δ X j)).support) ∧
    (∀ j, (e.vole j).Valid) ∧ (∀ k, ∑ j, e.shares k j = targets k) ∧
    ∀ k j, e.storeQ k j ∈ (encodeDist
        (O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j)))
        (rightInvOrZero
          (O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j))))
        fun _ ↦ e.shares k j).support := by
  supp_cases he [execDist, round1Dist, queryDist, PMF.mem_support_pi_iff] with
    ⟨_, ⟨P, hP', c, hc', rfl⟩, sq, hsq, rfl⟩
  refine ⟨hP', fun j ↦ valid_of_mem_support_voleIdealDist (hc' j), fun k ↦ ?_, fun k j ↦ ?_⟩
  · obtain ⟨s, hs, Q, -, hsqk⟩ := hsq k
    dsimp only
    rw [← hsqk]
    exact ProbComp.sum_sampleAdditiveShares _ hs
  · obtain ⟨s, -, Q, hQ, hsqk⟩ := hsq k
    dsimp only
    rw [← hsqk]
    exact hQ j

/-- **Exact `L_∞` correctness.** On every supported execution in which both OKVS layers have
right inverses, a sender point `X a` in cell `G k` within `L_∞` distance `δ` of `Y k` evaluates
query `k` to exactly `targets k`. For the polynomial OKVS the second-layer hypothesis `hQ` holds
whenever the receiver's `2 * δ + 1` OPRF keys are distinct (`vandermondeOKVS_exists_rightInv`). -/
theorem senderEval_eq_of_mem_support [NeZero d] {e : FuzzyVOLEExec F d mP mQ nY}
    (he : e ∈ (execDist O_P H O_Q δ X Y G targets).support) {a : Fin nX} {k : Fin nY}
    (hcell : gridCell δ (X a) = G k) (hball : distLinf (X a) (Y k) ≤ δ)
    (hP : ∀ j, ∃ R : Matrix (Fin mP) (Fin nX) F, O_P.rowMatrix (senderCellKeys δ X j) * R = 1)
    (hQ : ∀ j, ∃ R : Matrix (Fin mQ) (Fin (2 * δ + 1)) F,
      O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j)) * R = 1) :
    senderEval O_P O_Q δ e (X a) k = targets k := by
  obtain ⟨hPs, hV, hS, hQs⟩ := invariants_of_mem_support he
  have hcoord (j : Fin d) :
      O_Q.decode (e.storeQ k j) (senderOPRFKey O_P δ (e.vole j) (X a) j) = e.shares k j := by
    obtain ⟨i, hi⟩ := (exists_coordWindow_eq_iff δ (Y k j) (X a j)).2 (distLinf_le_iff.1 hball j)
    have hdec : O_P.decode (e.storeP j) (cellKey δ (X a) j) = H (cellKey δ (X a) j) :=
      encodeDist_correct O_P _ (mul_rightInvOrZero (hP j)) _ _ (hPs j) a
    have hoprf : receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j) i =
        senderOPRFKey O_P δ (e.vole j) (X a) j := by
      simp only [receiverOPRFKeys, senderOPRFKey, hi, ← hcell]
      exact voleOPRF_eq_of_decode_eq O_P H (hV j) hdec
    rw [← hoprf]
    exact encodeDist_correct O_Q _ (mul_rightInvOrZero (hQ j)) _ _ (hQs k j) i
  rw [senderEval, Finset.sum_congr rfl fun j _ ↦ hcoord j, hS k]

/-- **No false negatives.** On every supported execution in which both OKVS layers have right
inverses, `matchOutput` contains every true cell-aligned `L_∞` match. -/
theorem cellMatches_subset_matchOutput [DecidableEq F] [NeZero d] {e : FuzzyVOLEExec F d mP mQ nY}
    (he : e ∈ (execDist O_P H O_Q δ X Y G targets).support)
    (hP : ∀ j, ∃ R : Matrix (Fin mP) (Fin nX) F, O_P.rowMatrix (senderCellKeys δ X j) * R = 1)
    (hQ : ∀ k j, ∃ R : Matrix (Fin mQ) (Fin (2 * δ + 1)) F,
      O_Q.rowMatrix (receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j)) * R = 1) :
    cellMatches δ X Y G ⊆ matchOutput O_P O_Q δ e X targets := by
  intro p hp
  simp only [cellMatches, matchOutput, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact senderEval_eq_of_mem_support he hp.1 hp.2 hP (hQ p.2)

/-- Projecting an execution to its round-1 state recovers `round1Dist`. -/
private theorem execDist_map_round1 :
    (execDist O_P H O_Q δ X Y G targets).map (fun e ↦ (e.storeP, e.vole)) =
      round1Dist O_P H δ X := by
  rw [execDist, PMF.map_bind]
  have hconst (pc : (Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) :
      ((PMF.pi fun k ↦ queryDist O_P H O_Q δ (Y k) (G k) (targets k) pc.1 pc.2).map
        fun sq ↦ (⟨pc.1, pc.2, fun k ↦ (sq k).1, fun k ↦ (sq k).2⟩ :
          FuzzyVOLEExec F d mP mQ nY)).map (fun e ↦ (e.storeP, e.vole)) = PMF.pure pc := by
    rw [PMF.map_comp]
    exact PMF.map_const _ pc
  simp only [hconst, PMF.bind_pure]

/-- **Exact sender privacy in the ideal-VOLE hybrid.** The receiver's whole view
`((Δ_j, w_j), P_j - u_j)_j` is exactly uniform, hence independent of the sender's points. -/
theorem fuzzyVOLE_ideal_sender_private (O_P : LinearOKVS (CellKey d) F mP) (H : CellKey d → F)
    (O_Q : LinearOKVS F F mQ) (δ : ℕ) (X : Fin nX → Fin d → ℤ) (Y G : Fin nY → Fin d → ℤ)
    (targets : Fin nY → F) :
    (execDist O_P H O_Q δ X Y G targets).map receiverRound1View =
      PMF.uniformOfFintype (Fin d → (F × (Fin mP → F)) × (Fin mP → F)) := by
  have hcomp : receiverRound1View = (fun (pc : (Fin d → Fin mP → F) ×
      (Fin d → VOLECorrelation F mP)) j ↦
        ((pc.2 j).receiverView, voleReceiverMessage (pc.2 j) (pc.1 j))) ∘
      fun e : FuzzyVOLEExec F d mP mQ nY ↦ (e.storeP, e.vole) := rfl
  rw [hcomp, ← PMF.map_comp, execDist_map_round1, round1Dist, PMF.map_bind]
  have hinner (P : Fin d → Fin mP → F) :
      ((PMF.pi fun _ ↦ voleIdealDist F mP).map (P, ·)).map (fun pc j ↦
        ((pc.2 j).receiverView, voleReceiverMessage (pc.2 j) (pc.1 j))) =
      PMF.uniformOfFintype (Fin d → (F × (Fin mP → F)) × (Fin mP → F)) := by
    rw [PMF.map_comp]
    refine (PMF.pi_map (fun _ ↦ voleIdealDist F mP)
      fun j c ↦ (c.receiverView, voleReceiverMessage c (P j))).symm.trans ?_
    simp_rw [voleIdealDist_map_psiSenderView]
    exact PMF.pi_uniformOfFintype
  simp only [hinner, PMF.bind_const]

end Properties

/-! ### 4. A concrete instance -/

section Witness

local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩

/-- A key hash into `ZMod 29` separating all keys of the instance below. -/
private def witnessHash (p : CellKey 2) : ZMod 29 := ((5 * p.1 0 + 11 * p.1 1 + p.2 : ℤ) : ZMod 29)

/-- The first-layer polynomial OKVS over `ZMod 29` with two slots, keyed through `witnessHash`. -/
private def witnessOP : LinearOKVS (CellKey 2) (ZMod 29) 2 where
  row p j := witnessHash p ^ (j : ℕ)

/-- Non-vacuity: for `d = 2`, `δ = 1` over `ZMod 29`, the `2δ`-separated sender points
`(0, 0), (4, 4)` and the queries `(1, 1), (2, 2)` (both in cell `(0, 0)`), some supported execution
has right inverses in both layers, so the first sender point evaluates the first query to its
target `7`; the only true match is that pair. -/
private example :
    ∃ e ∈ (execDist witnessOP (fun _ ↦ 1) (vandermondeOKVS (ZMod 29) 3) 1 ![![0, 0], ![4, 4]]
        ![![1, 1], ![2, 2]] ![0, 0] ![7, 13]).support,
      senderEval witnessOP (vandermondeOKVS (ZMod 29) 3) 1 e ![0, 0] 0 = 7 ∧
      cellMatches 1 ![![0, 0], ![4, 4]] ![![1, 1], ![2, 2]] ![0, 0] = {(0, 0)} := by
  set X : Fin 2 → Fin 2 → ℤ := ![![0, 0], ![4, 4]]
  set Y : Fin 2 → Fin 2 → ℤ := ![![1, 1], ![2, 2]]
  set G : Fin 2 → Fin 2 → ℤ := ![0, 0]
  have hP (j : Fin 2) :
      ∃ R : Matrix (Fin 2) (Fin 2) (ZMod 29), witnessOP.rowMatrix (senderCellKeys 1 X j) * R = 1 :=
    vandermondeOKVS_exists_rightInv (keys := witnessHash ∘ senderCellKeys 1 X j)
      (by fin_cases j <;> decide) le_rfl
  obtain ⟨P, hPs⟩ := (PMF.pi fun j ↦
    let M := witnessOP.rowMatrix (senderCellKeys 1 X j)
    encodeDist M (rightInvOrZero M) ((fun _ ↦ 1) ∘ senderCellKeys 1 X j)).support_nonempty
  let c : Fin 2 → VOLECorrelation (ZMod 29) 2 := fun _ ↦ voleSample 0 ![0, 1] 0
  have hc : c ∈ (PMF.pi fun _ ↦ voleIdealDist (ZMod 29) 2).support :=
    (PMF.mem_support_pi_iff _ _).2 fun _ ↦
      (mem_support_voleIdealDist_iff _).2 (valid_voleSample _ _ _)
  obtain ⟨sq, hsq⟩ := (PMF.pi fun k ↦ queryDist witnessOP (fun _ ↦ 1)
    (vandermondeOKVS (ZMod 29) 3) 1 (Y k) (G k) (![7, 13] k) P c).support_nonempty
  let e : FuzzyVOLEExec (ZMod 29) 2 2 3 2 := ⟨P, c, fun k ↦ (sq k).1, fun k ↦ (sq k).2⟩
  have he : e ∈ (execDist witnessOP (fun _ ↦ 1) (vandermondeOKVS (ZMod 29) 3) 1 X Y G
      ![7, 13]).support :=
    (PMF.mem_support_bind_iff _ _ _).2 ⟨(P, c), (PMF.mem_support_bind_iff _ _ _).2
      ⟨P, hPs, (PMF.mem_support_map_iff _ _ _).2 ⟨c, hc, rfl⟩⟩,
      (PMF.mem_support_map_iff _ _ _).2 ⟨sq, hsq, rfl⟩⟩
  have hQ (j : Fin 2) : ∃ R : Matrix (Fin 3) (Fin 3) (ZMod 29),
      (vandermondeOKVS (ZMod 29) 3).rowMatrix
      (receiverOPRFKeys witnessOP (fun _ ↦ 1) 1 (e.vole j) (e.storeP j) (G 0) (Y 0 j)) * R = 1 := by
    have hkeys : receiverOPRFKeys witnessOP (fun _ ↦ 1) 1 (e.vole j) (e.storeP j) (G 0) (Y 0 j) =
        fun i ↦ witnessHash (G 0, coordWindow 1 (Y 0 j) i) := by
      funext i
      simp [e, c, receiverOPRFKeys, senderOPRF_eq _ _ (valid_voleSample _ _ _), receiverOPRF,
        LinearOKVS.decode, witnessOP, dotProduct, Fin.sum_univ_two]
    rw [hkeys]
    exact vandermondeOKVS_exists_rightInv (by fin_cases j <;> decide) le_rfl
  exact ⟨e, he, senderEval_eq_of_mem_support (a := 0) he (by decide) (by decide) hP hQ,
    by decide⟩

end Witness

end Cslib.Crypto.Protocols.FuzzyVOLEPSI
