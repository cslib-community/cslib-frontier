/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.ResumpPresample
public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.OracleBridge
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Slice Isolation and Blind Nonce Simulation for Cross-Session Resumption

This module isolates the `(a, rms_j)`-slice of `ResKdfDomain` (`resumpResLoop` + query bounds)
and constructs the blind `RNonce x RNonce` simulation loop `resumpBlindLoop` used by
`ResumpHybrid` to apply `SaltedSlice.bfrom_slice_avg_diff_le`, `Latch.abs_run_agree_sub_le`,
and `cylinderAcc` induction.
-/

namespace Cslib.Crypto.AIROM.SaltedSessionResump

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section SliceAndBlind

variable {Salt K N RNonce State : Type} {n : ℕ}

/-- Slot tag for entries in the `j`-th hybrid table. -/
public inductive HybSlot (n : ℕ) : Type where
  /-- Already idealized entry (`k < j`). -/
  | ideal
  /-- Active hybrid target entry (`k = j`). -/
  | target
  /-- Real entry with fixed `rms` (`k > j`). -/
  | fixed (rms : BitString n)

/-- Assign the slot tag for issue index `k` in the `j`-th hybrid. -/
@[expose] public def slotOfIdx (j q : ℕ) (rmsVec0 : Fin q → BitString n) (k : ℕ) :
    HybSlot n :=
  if k < j then .ideal
  else if k = j then .target
  else if hk : k < q then .fixed (rmsVec0 ⟨k, hk⟩)
  else .ideal

/-- Map a slot tag to an `Option (BitString n)` given `useReal` and `rms_j`. -/
@[expose] public def slotToOpt (useReal : Bool) (rms_j : BitString n) :
    HybSlot n → Option (BitString n)
  | .ideal => none
  | .target => if useReal then some rms_j else none
  | .fixed rms => some rms

private theorem slotToOpt_slotOfIdx (useReal : Bool) (j q : ℕ)
    (rmsVec0 : Fin q → BitString n) (idx : Fin q) (hidx : idx.val = j)
    (rms_j : BitString n) (k : ℕ) :
    slotToOpt useReal rms_j (slotOfIdx j q rmsVec0 k) =
      if k < (if useReal then j else j + 1) then none
      else if hk : k < q then
        some ((if useReal then Function.update rmsVec0 idx rms_j else rmsVec0) ⟨k, hk⟩)
      else none := by
  unfold slotOfIdx
  cases useReal
  · by_cases h1 : k < j
    · simp [h1, show k < j + 1 by omega, slotToOpt]
    · by_cases h2 : k = j <;> by_cases h3 : k < q <;>
        simp [h1, h2, h3, slotToOpt, show k < j + 1 ↔ k < j ∨ k = j by omega]
  · by_cases h1 : k < j
    · simp [h1, slotToOpt]
    · by_cases h2 : k = j
      · subst h2
        simp [show k < q by omega, show (⟨k, by omega⟩ : Fin q) = idx from Fin.ext hidx.symm,
          slotToOpt]
      · by_cases h3 : k < q
        · simp [h1, h2, h3,
            show (⟨k, h3⟩ : Fin q) ≠ idx from fun h => h2 ((congrArg Fin.val h).trans hidx),
            slotToOpt]
        · simp [h1, h2, h3, slotToOpt]

/-- `ResKdfDomain`-only loop for the `j`-th hybrid, answering `.target` from `f` when
`useReal = true` and querying `ResKdfDomain` only for `B` and `.fixed` entries. -/
@[expose] public noncomputable def resumpResLoop [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce]
    (useReal : Bool) (j q : ℕ) (rmsVec0 : Fin q → BitString n)
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (a : Salt) (B : ResumpOnline Salt K N RNonce State n)
    (f : RNonce × RNonce → BitString n) :
    ℕ → ℕ → List (SessionTicket N n × HybSlot n) →
      Option (State × ResumpReply N RNonce n) →
      ProbOracleComp (fun _ : ResKdfDomain Salt RNonce n => BitString n) Bool
  | 0, _, _, st => do
    match ← ProbOracleComp.simulate (resSimHandler H_ae) (B (a, st)) with
    | .done b => pure b
    | .query _ _ => pure false
  | r' + 1, k, table, st => do
    match ← ProbOracleComp.simulate (resSimHandler H_ae) (B (a, st)) with
    | .done b => pure b
    | .query .issue st' =>
      let tk ← ProbOracleComp.sample ($ᵗ SessionTicket N n)
      resumpResLoop useReal j q rmsVec0 H_ae a B f r' (k + 1)
        ((tk, slotOfIdx j q rmsVec0 k) :: table) (some (st', .issue tk))
    | .query (.resume tk n_c) st' =>
      match lookupOpt table tk with
      | none => resumpResLoop useReal j q rmsVec0 H_ae a B f r' k table (some (st', .resume none))
      | some .ideal =>
        let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
        let sk ← ProbOracleComp.sample ($ᵗ BitString n)
        resumpResLoop useReal j q rmsVec0 H_ae a B f r' k table
          (some (st', .resume (some ⟨n_s, sk⟩)))
      | some .target =>
        let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
        let sk ← if useReal then pure (f (n_c, n_s))
          else ProbOracleComp.sample ($ᵗ BitString n)
        resumpResLoop useReal j q rmsVec0 H_ae a B f r' k table
          (some (st', .resume (some ⟨n_s, sk⟩)))
      | some (.fixed rms) =>
        let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
        let sk ← ProbOracleComp.query (a, rms, n_c, n_s)
        resumpResLoop useReal j q rmsVec0 H_ae a B f r' k table
          (some (st', .resume (some ⟨n_s, sk⟩)))

/-- `resumpResLoop` makes at most `(r + 1) * (T + 1)` queries to `ResKdfDomain`. -/
public theorem isQueryBounded_resumpResLoop [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce] {T : ℕ}
    (useReal : Bool) (j q : ℕ) (rmsVec0 : Fin q → BitString n)
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (a : Salt) {B : ResumpOnline Salt K N RNonce State n} (hB : ∀ c, (B c).IsQueryBounded T)
    (f : RNonce × RNonce → BitString n) :
    ∀ (r k : ℕ) (table : List (SessionTicket N n × HybSlot n))
      (st : Option (State × ResumpReply N RNonce n)),
      (resumpResLoop useReal j q rmsVec0 H_ae a B f r k table st).IsQueryBounded
        ((r + 1) * (T + 1))
  | 0, _, _, st => by
    unfold resumpResLoop
    refine ((IsQueryBounded.simulate (isQueryBounded_resSimHandler H_ae)
      (hB (a, st))).bind (m := 1) fun resp => ?_).mono (by simp)
    cases resp with
    | done b => exact (OracleComp.IsCostBounded.pure b 0).mono (Nat.zero_le 1)
    | query _ _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le 1)
  | r' + 1, k, table, st => by
    unfold resumpResLoop
    have heq : T + (1 + (r' + 1) * (T + 1)) = (r' + 2) * (T + 1) := by ring
    have ih (k' t' s') :=
      isQueryBounded_resumpResLoop useReal j q rmsVec0 H_ae a hB f r' k' t' s'
    have h0 : 0 + (r' + 1) * (T + 1) ≤ (r' + 1) * (T + 1) := by omega
    have h1 : 0 + (r' + 1) * (T + 1) ≤ 1 + (r' + 1) * (T + 1) := by omega
    refine ((IsQueryBounded.simulate (isQueryBounded_resSimHandler H_ae)
      (hB (a, st))).bind (m := 1 + (r' + 1) * (T + 1)) fun resp => ?_).mono heq.le
    cases resp with
    | done b => exact OracleComp.IsCostBounded.pure b _
    | query qry st' => cases qry with
      | issue =>
        exact ((IsQueryBounded.sample ($ᵗ SessionTicket N n)).bind fun _ => ih (k + 1) _ _).mono h1
      | resume tk n_c =>
        dsimp only
        cases lookupOpt table tk with
        | none => exact (ih k table _).mono (by omega)
        | some slot => cases slot with
          | ideal =>
            exact ((IsQueryBounded.sample ($ᵗ RNonce)).bind fun _ =>
              ((IsQueryBounded.sample ($ᵗ BitString n)).bind fun _ => ih k table _).mono h0).mono h1
          | target =>
            refine ((IsQueryBounded.sample ($ᵗ RNonce)).bind fun n_s => ?_).mono h1
            cases useReal with
            | false =>
              exact ((IsQueryBounded.sample ($ᵗ BitString n)).bind fun _ => ih k table _).mono h0
            | true => exact ih k table _
          | fixed rms =>
            exact ((IsQueryBounded.sample ($ᵗ RNonce)).bind fun n_s =>
              (IsQueryBounded.query (a, rms, n_c, n_s)).bind fun _ => ih k table _).mono
              (by omega)

/-- Running `resumpPreLoop` against `combineOracle H_ae (plantOracle a rms_j H_res f)` matches
running `resumpResLoop` against `plantOracle a rms_j H_res f`. -/
public theorem run_resumpPreLoop_eq_resumpResLoop [DecidableEq Salt] [Fintype N] [Nonempty N]
    [DecidableEq N] [Fintype RNonce] [Nonempty RNonce]
    (useReal : Bool) (j q : ℕ) (rmsVec0 : Fin q → BitString n) (idx : Fin q) (hidx : idx.val = j)
    (rms_j : BitString n) (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (a : Salt)
    (B : ResumpOnline Salt K N RNonce State n) (f : RNonce × RNonce → BitString n) :
    ∀ (r k : ℕ) (table : List (SessionTicket N n × HybSlot n))
      (st : Option (State × ResumpReply N RNonce n)),
      (resumpPreLoop (if useReal then j else j + 1) q
        (if useReal then Function.update rmsVec0 idx rms_j else rmsVec0) a B r k
        (table.map fun p => (p.1, slotToOpt useReal rms_j p.2)) st).run
          (fun d => pure (combineOracle H_ae (plantOracle a rms_j H_res f) d)) =
        (resumpResLoop useReal j q rmsVec0 H_ae a B f r k table st).run
          (fun y => pure (plantOracle a rms_j H_res f y))
  | 0, _, _, st => by
    unfold resumpPreLoop resumpResLoop
    simp only [run_bind, run_simulate_resSimHandler]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp <;> simp
  | r' + 1, k, table, st => by
    unfold resumpPreLoop resumpResLoop
    simp only [run_bind, run_simulate_resSimHandler]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    have ih (k' t' s') :=
      run_resumpPreLoop_eq_resumpResLoop useReal j q rmsVec0 idx hidx rms_j H_ae H_res a B f
        r' k' t' s'
    cases resp with
    | done b => simp
    | query qry st' => cases qry with
      | issue =>
        simp only [run_bind, run_sample]
        refine congrArg (Bind.bind ($ᵗ SessionTicket N n)) (funext fun tk => ?_)
        simpa only [List.map_cons, ← slotToOpt_slotOfIdx useReal j q rmsVec0 idx hidx rms_j k] using
          ih (k + 1) ((tk, slotOfIdx j q rmsVec0 k) :: table) (some (st', .issue tk))
      | resume tk n_c =>
        dsimp only
        rw [lookupOpt_map (slotToOpt useReal rms_j) table tk]
        cases lookupOpt table tk with
        | none => exact ih k table _
        | some slot => cases slot with
          | ideal =>
            simp only [slotToOpt, Option.map_some, run_bind, run_sample]
            exact congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ =>
              congrArg (Bind.bind ($ᵗ BitString n)) (funext fun _ => ih k table _))
          | target =>
            cases useReal with
            | false =>
              simp only [slotToOpt, Bool.false_eq_true, ↓reduceIte, Option.map_some, run_bind,
                run_sample]
              exact congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ =>
                congrArg (Bind.bind ($ᵗ BitString n)) (funext fun _ => ih k table _))
            | true =>
              simp only [slotToOpt, ↓reduceIte, Option.map_some, run_bind, run_sample,
                run_deriveResumpKeyM, pure_bind]
              refine congrArg (Bind.bind ($ᵗ RNonce)) (funext fun n_s => ?_)
              rw [show deriveResumpKey a (combineOracle H_ae (plantOracle a rms_j H_res f))
                  rms_j n_c n_s = f (n_c, n_s) by
                simp [deriveResumpKey, combineOracle, resumpDomEquiv, plantOracle]]
              exact ih k table _
          | fixed rms =>
            simp only [slotToOpt, Option.map_some, run_bind, run_sample, run_deriveResumpKeyM,
              run_query, pure_bind]
            exact congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ => ih k table _)

/-- Blind loop over the target slice oracle `f : RNonce x RNonce -> BitString n`, with `H_ae`
and `H_res` fixed. -/
@[expose] public noncomputable def resumpBlindLoop [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce]
    (useReal : Bool) (j q : ℕ) (rmsVec0 : Fin q → BitString n)
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (a : Salt) (B : ResumpOnline Salt K N RNonce State n) :
    ℕ → ℕ → List (SessionTicket N n × HybSlot n) →
      Option (State × ResumpReply N RNonce n) →
      ProbOracleComp (fun _ : RNonce × RNonce => BitString n) Bool
  | 0, _, _, st => do
    match ← ProbOracleComp.sample
        ((ProbOracleComp.simulate (resSimHandler H_ae) (B (a, st))).run
          fun y => pure (H_res y)) with
    | .done b => pure b
    | .query _ _ => pure false
  | r' + 1, k, table, st => do
    match ← ProbOracleComp.sample
        ((ProbOracleComp.simulate (resSimHandler H_ae) (B (a, st))).run
          fun y => pure (H_res y)) with
    | .done b => pure b
    | .query .issue st' =>
      let tk ← ProbOracleComp.sample ($ᵗ SessionTicket N n)
      resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B r' (k + 1)
        ((tk, slotOfIdx j q rmsVec0 k) :: table) (some (st', .issue tk))
    | .query (.resume tk n_c) st' =>
      match lookupOpt table tk with
      | none =>
        resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B r' k table (some (st', .resume none))
      | some .ideal =>
        let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
        let sk ← ProbOracleComp.sample ($ᵗ BitString n)
        resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B r' k table
          (some (st', .resume (some ⟨n_s, sk⟩)))
      | some .target =>
        let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
        let sk ← if useReal then ProbOracleComp.query (n_c, n_s)
          else ProbOracleComp.sample ($ᵗ BitString n)
        resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B r' k table
          (some (st', .resume (some ⟨n_s, sk⟩)))
      | some (.fixed rms) =>
        let n_s ← ProbOracleComp.sample ($ᵗ RNonce)
        let sk := H_res (a, rms, n_c, n_s)
        resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B r' k table
          (some (st', .resume (some ⟨n_s, sk⟩)))

/-- Running `resumpResLoop` against `H_res` matches `resumpBlindLoop` against `f`. -/
public theorem run_resumpResLoop_eq_resumpBlindLoop [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce]
    (useReal : Bool) (j q : ℕ) (rmsVec0 : Fin q → BitString n)
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (a : Salt) (B : ResumpOnline Salt K N RNonce State n)
    (f : RNonce × RNonce → BitString n) :
    ∀ (r k : ℕ) (table : List (SessionTicket N n × HybSlot n))
      (st : Option (State × ResumpReply N RNonce n)),
      (resumpResLoop useReal j q rmsVec0 H_ae a B f r k table st).run (fun y => pure (H_res y)) =
        (resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B r k table st).run fun p => pure (f p)
  | 0, _, _, st => by
    simp only [resumpResLoop, resumpBlindLoop, run_bind, run_sample]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp <;> simp
  | r' + 1, k, table, st => by
    simp only [resumpResLoop, resumpBlindLoop, run_bind, run_sample]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    have ih (k' t' s') :=
      run_resumpResLoop_eq_resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B f r' k' t' s'
    cases resp with
    | done b => simp
    | query qry st' => cases qry with
      | issue =>
        simp only [run_bind, run_sample]
        exact congrArg (Bind.bind ($ᵗ SessionTicket N n)) (funext fun _ => ih (k + 1) _ _)
      | resume tk n_c =>
        dsimp only
        cases lookupOpt table tk with
        | none => exact ih k table _
        | some slot => cases slot with
          | ideal =>
            simp only [run_bind, run_sample]
            exact congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ =>
              congrArg (Bind.bind ($ᵗ BitString n)) (funext fun _ => ih k table _))
          | target =>
            cases useReal with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, run_bind, run_sample]
              exact congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ =>
                congrArg (Bind.bind ($ᵗ BitString n)) (funext fun _ => ih k table _))
            | true =>
              simp only [↓reduceIte, run_bind, run_sample, run_query, pure_bind]
              exact congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ => ih k table _)
          | fixed rms =>
            simp only [run_bind, run_sample, run_query, pure_bind]
            exact congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ => ih k table _)

/-- `resumpBlindLoop false` is independent of the target slice function `f`. -/
public theorem resumpBlindLoop_false_indep [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce]
    (j q : ℕ) (rmsVec0 : Fin q → BitString n)
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (a : Salt) (B : ResumpOnline Salt K N RNonce State n)
    (f g : RNonce × RNonce → BitString n) :
    ∀ (r k : ℕ) (table : List (SessionTicket N n × HybSlot n))
      (st : Option (State × ResumpReply N RNonce n)),
      (resumpBlindLoop false j q rmsVec0 H_ae H_res a B r k table st).run (fun p => pure (f p)) =
        (resumpBlindLoop false j q rmsVec0 H_ae H_res a B r k table st).run fun p => pure (g p)
  | 0, _, _, st => by
    simp only [resumpBlindLoop, run_bind, run_sample]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | done b => simp
    | query _ _ => simp
  | r' + 1, k, table, st => by
    simp only [resumpBlindLoop, run_bind, run_sample]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | done b => simp
    | query qry st' => cases qry with
      | issue =>
        dsimp only
        simp only [run_bind, run_sample]
        refine congrArg (Bind.bind ($ᵗ SessionTicket N n)) (funext fun tk => ?_)
        exact resumpBlindLoop_false_indep j q rmsVec0 H_ae H_res a B f g r' (k + 1) _ _
      | resume tk n_c =>
        dsimp only
        cases lookupOpt table tk with
        | none =>
          exact resumpBlindLoop_false_indep j q rmsVec0 H_ae H_res a B f g r' k table _
        | some slot => cases slot with
          | ideal =>
            dsimp only
            simp only [run_bind, run_sample]
            refine congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ =>
              congrArg (Bind.bind ($ᵗ BitString n)) (funext fun _ => ?_))
            exact resumpBlindLoop_false_indep j q rmsVec0 H_ae H_res a B f g r' k table _
          | target =>
            dsimp only
            simp only [Bool.false_eq_true, ↓reduceIte, run_bind, run_sample]
            refine congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ =>
              congrArg (Bind.bind ($ᵗ BitString n)) (funext fun _ => ?_))
            exact resumpBlindLoop_false_indep j q rmsVec0 H_ae H_res a B f g r' k table _
          | fixed rms =>
            dsimp only
            simp only [run_bind, run_sample]
            refine congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ => ?_)
            exact resumpBlindLoop_false_indep j q rmsVec0 H_ae H_res a B f g r' k table _

end SliceAndBlind

section FreshNonceStep

private theorem abs_cylinderAcc_blindQuery_unif_le {RNonce : Type} {n : ℕ}
    [Fintype RNonce] [DecidableEq RNonce]
    (J : Finset (RNonce × RNonce)) (z : RNonce × RNonce → BitString n)
    {x : RNonce × RNonce} (hx : x ∉ J)
    (p : BitString n → ProbOracleComp (fun _ : RNonce × RNonce => BitString n) Bool)
    (q : BitString n → ProbComp Bool) {B : ℝ}
    (h : ∀ u, |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) (insert x J)
        (Function.update z x u) (p u) - (1 / (2 ^ n : ℝ) ^ (J.card + 1)) * Pr[q u]| ≤
        B / (2 ^ n : ℝ) ^ (J.card + 1)) :
    |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z
        (ProbOracleComp.query x >>= p) -
      (1 / (2 ^ n : ℝ) ^ J.card) * Pr[($ᵗ BitString n) >>= q]| ≤ B / (2 ^ n : ℝ) ^ J.card := by
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ) := by simp [BitString]
  change |cylinderAcc _ J z (OracleComp.query (Sum.inr x) >>= p) - _| ≤ _
  rw [cylinderAcc_split_coord _ z hx, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hcard, Finset.sum_div, Finset.mul_sum,
    show ∑ u, (1 / (2 ^ n : ℝ) ^ J.card) * (Pr[q u] / (2 ^ n : ℝ)) =
      ∑ u, (1 / (2 ^ n : ℝ) ^ (J.card + 1)) * Pr[q u] from Finset.sum_congr rfl fun u _ => by
        rw [pow_succ]
        ring,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul Finset.univ _ _ fun u _ => h u).trans_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul, hcard, pow_succ]
  field_simp [(by positivity : (0 : ℝ) < (2 ^ n : ℝ)).ne']

/-- Exact `cylinderAcc` cancellation for a pure Boolean computation under `uniformOracle`. -/
public theorem abs_cylinderAcc_blindPure_bool {RNonce : Type} {n : ℕ}
    [Fintype RNonce] [DecidableEq RNonce]
    (J : Finset (RNonce × RNonce)) (z : RNonce × RNonce → BitString n) (b : Bool) :
    |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z (pure b) -
      (1 / (2 ^ n : ℝ) ^ J.card) * Pr[pure b]| = 0 := by
  cases b with
  | false => simp [cylinderAcc_pure_false]
  | true =>
    rw [cylinderAcc_pure_true, uniformOracle_cylinder_toReal]
    simp [BitString, ProbComp.eval_pure]

/-- One-step `cylinderAcc` fresh-nonce coupling bound for `RNonce x RNonce` blind queries. -/
public theorem abs_cylinderAcc_freshNonce_step_le {RNonce : Type} {n : ℕ}
    [Fintype RNonce] [Nonempty RNonce] [DecidableEq RNonce]
    (r' : ℕ) (n_c : RNonce) (J : Finset (RNonce × RNonce)) (z : RNonce × RNonce → BitString n)
    (F : RNonce → BitString n → ProbOracleComp (fun _ : RNonce × RNonce => BitString n) Bool)
    (G : RNonce → BitString n → ProbComp Bool)
    (hF : ∀ n_s sk, (n_c, n_s) ∉ J →
      |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n))
          (insert (n_c, n_s) J) (Function.update z (n_c, n_s) sk) (F n_s sk) -
        (1 / (2 ^ n : ℝ) ^ (insert (n_c, n_s) J).card) * Pr[G n_s sk]| ≤
        (((insert (n_c, n_s) J).card * r' + r'.choose 2 : ℕ) : ℝ) /
          ((Fintype.card RNonce : ℝ) * (2 ^ n : ℝ) ^ (insert (n_c, n_s) J).card)) :
    |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z
        (ProbOracleComp.sample ($ᵗ RNonce) >>= fun n_s =>
          ProbOracleComp.query (n_c, n_s) >>= F n_s) -
      (1 / (2 ^ n : ℝ) ^ J.card) *
        Pr[($ᵗ RNonce) >>= fun n_s => ($ᵗ BitString n) >>= G n_s]| ≤
      ((J.card * (r' + 1) + (r' + 1).choose 2 : ℕ) : ℝ) /
        ((Fintype.card RNonce : ℝ) * (2 ^ n : ℝ) ^ J.card) := by
  let B0 : ℝ := (((J.card + 1) * r' + r'.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ)
  rw [cylinderAcc_sample_unif_eq, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul (∑ _, _),
    mul_left_comm (1 / (2 ^ n : ℝ) ^ J.card), Finset.mul_sum (s := Finset.univ)
      (a := 1 / (2 ^ n : ℝ) ^ J.card), ← mul_sub, abs_mul, abs_of_nonneg (by positivity),
    ← Finset.sum_sub_distrib]
  have hcard_le : (Finset.univ.filter fun n_s : RNonce => (n_c, n_s) ∈ J).card ≤ J.card :=
    Finset.card_le_card_of_injOn (Prod.mk n_c) (fun _ hn => (Finset.mem_filter.mp hn).2)
      fun _ _ _ _ h => (Prod.mk.inj h).2
  have hsum_le : ∑ n_s : RNonce, (if (n_c, n_s) ∈ J then (1 : ℝ) else 0) ≤ J.card := by
    simpa [Finset.sum_boole] using (Nat.cast_le (α := ℝ)).mpr hcard_le
  have hsum : (∑ n_s : RNonce, ((if (n_c, n_s) ∈ J then (1 : ℝ) else 0) + B0) /
      (2 ^ n : ℝ) ^ J.card) ≤
      ((J.card : ℝ) + (Fintype.card RNonce : ℝ) * B0) / (2 ^ n : ℝ) ^ J.card := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun n_s _ => ?_).trans hsum) (by positivity)).trans_eq ?_
  · by_cases hm : (n_c, n_s) ∈ J
    · simp only [hm, ite_true]
      have h1 : cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z
          (ProbOracleComp.query (n_c, n_s) >>= F n_s) ≤ 1 / (2 ^ n : ℝ) ^ J.card := by
        simpa [BitString] using (cylinderAcc_le_cylinder _ J z _).trans_eq
          (uniformOracle_cylinder_toReal J z)
      have h2 : (1 / (2 ^ n : ℝ) ^ J.card) * Pr[($ᵗ BitString n) >>= G n_s] ≤
          1 / (2 ^ n : ℝ) ^ J.card :=
        mul_le_of_le_one_right (by positivity) (Probability.PMF.toReal_apply_le_one _ _)
      have h0 : 0 ≤ cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z
          (ProbOracleComp.query (n_c, n_s) >>= F n_s) := cylinderAcc_nonneg _ J z _
      have h0' : 0 ≤ (1 / (2 ^ n : ℝ) ^ J.card) * Pr[($ᵗ BitString n) >>= G n_s] := by positivity
      have hused : |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z
          (ProbOracleComp.query (n_c, n_s) >>= F n_s) -
          (1 / (2 ^ n : ℝ) ^ J.card) * Pr[($ᵗ BitString n) >>= G n_s]| ≤
          1 / (2 ^ n : ℝ) ^ J.card :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      exact hused.trans (div_le_div_of_nonneg_right (by linarith [show 0 ≤ B0 by positivity])
        (by positivity))
    · simpa [hm] using abs_cylinderAcc_blindQuery_unif_le J z hm (F n_s) (G n_s) (B := B0)
        (fun sk => by
          simpa [Finset.card_insert_of_notMem hm, B0, div_div,
            mul_comm (Fintype.card RNonce : ℝ)] using hF n_s sk hm)
  · have hch : J.card + ((J.card + 1) * r' + r'.choose 2) =
        J.card * (r' + 1) + (r' + 1).choose 2 := by
      nlinarith [Nat.choose_succ_succ r' 1, Nat.choose_one_right r']
    simp only [← hch, Nat.cast_add, Nat.cast_mul, B0]
    field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := RNonce)),
      pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)]

end FreshNonceStep

end Cslib.Crypto.AIROM.SaltedSessionResump
