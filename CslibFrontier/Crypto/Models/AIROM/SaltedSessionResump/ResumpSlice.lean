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

/-!
# Slice Isolation and Blind Nonce Simulation for Cross-Session Resumption

This module isolates the `(a, rms_j)`-slice of `ResKdfDomain` (`resumpResLoop` + query bounds)
and constructs the blind `RNonce x RNonce` simulation loop `resumpBlindLoop` used by
`ResumpHybrid` to apply `SaltedSlice.bfrom_slice_avg_diff_le`, `Latch.abs_run_agree_sub_le`,
and `cylinderAcc` induction.
-/

namespace Cslib.Crypto.AIROM.SaltedSessionResump

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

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
@[expose] public noncomputable def slotOfIdx (j q : ℕ) (rmsVec0 : Fin q → BitString n) (k : ℕ) :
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

private theorem slotToOpt_slotOfIdx_true (j q : ℕ) (rmsVec0 : Fin q → BitString n)
    (idx : Fin q) (hidx : idx.val = j) (rms_j : BitString n) (k : ℕ) :
    slotToOpt true rms_j (slotOfIdx j q rmsVec0 k) =
      if k < j then none else if hk : k < q then
        some ((Function.update rmsVec0 idx rms_j) ⟨k, hk⟩) else none := by
  unfold slotOfIdx
  by_cases h1 : k < j
  · simp [h1, slotToOpt]
  · by_cases h2 : k = j
    · subst h2
      have hk : k < q := by omega
      have hki : (⟨k, hk⟩ : Fin q) = idx := Fin.ext hidx.symm
      simp [hk, hki, slotToOpt]
    · by_cases h3 : k < q
      · have hne : (⟨k, h3⟩ : Fin q) ≠ idx := by
          intro h
          have hv : k = idx.val := congrArg Fin.val h
          omega
        simp [h1, h2, h3, hne, slotToOpt]
      · simp [h1, h2, h3, slotToOpt]

private theorem slotToOpt_slotOfIdx_false (j q : ℕ) (rmsVec0 : Fin q → BitString n)
    (rms_j : BitString n) (k : ℕ) :
    slotToOpt false rms_j (slotOfIdx j q rmsVec0 k) =
      if k < j + 1 then none else if hk : k < q then some (rmsVec0 ⟨k, hk⟩) else none := by
  unfold slotOfIdx
  by_cases h1 : k < j
  · have : k < j + 1 := by omega
    simp [h1, this, slotToOpt]
  · by_cases h2 : k = j
    · subst h2
      simp [slotToOpt]
    · have hge : ¬ k < j + 1 := by omega
      by_cases h3 : k < q
      · simp [h1, h2, hge, h3, slotToOpt]
      · simp [h1, h2, hge, h3, slotToOpt]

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
    refine ((IsQueryBounded.simulate (isQueryBounded_resSimHandler H_ae)
      (hB (a, st))).bind (m := 1 + (r' + 1) * (T + 1)) fun resp => ?_).mono heq.le
    cases resp with
    | done b => exact OracleComp.IsCostBounded.pure b _
    | query qry st' => cases qry with
      | issue =>
        exact ((IsQueryBounded.sample ($ᵗ SessionTicket N n)).bind
          (m := (r' + 1) * (T + 1)) fun tk =>
            isQueryBounded_resumpResLoop useReal j q rmsVec0 H_ae a hB f r' (k + 1) _ _).mono
          (by omega)
      | resume tk n_c =>
        dsimp only
        cases lookupOpt table tk with
        | none =>
          exact (isQueryBounded_resumpResLoop useReal j q rmsVec0 H_ae a hB f r' k table _).mono
            (by omega)
        | some slot => cases slot with
          | ideal =>
            have hsub0 : 0 + (r' + 1) * (T + 1) ≤ (r' + 1) * (T + 1) := by omega
            have hsub1 : 0 + (r' + 1) * (T + 1) ≤ 1 + (r' + 1) * (T + 1) := by omega
            exact ((IsQueryBounded.sample ($ᵗ RNonce)).bind (m := (r' + 1) * (T + 1)) fun _ =>
              ((IsQueryBounded.sample ($ᵗ BitString n)).bind (m := (r' + 1) * (T + 1)) fun _ =>
                isQueryBounded_resumpResLoop useReal j q rmsVec0 H_ae a hB f r' k table _).mono
                hsub0).mono hsub1
          | target =>
            have hsub1 : 0 + (r' + 1) * (T + 1) ≤ 1 + (r' + 1) * (T + 1) := by omega
            refine ((IsQueryBounded.sample ($ᵗ RNonce)).bind
              (m := (r' + 1) * (T + 1)) fun n_s => ?_).mono hsub1
            cases useReal with
            | false =>
              have hsub0 : 0 + (r' + 1) * (T + 1) ≤ (r' + 1) * (T + 1) := by omega
              exact ((IsQueryBounded.sample ($ᵗ BitString n)).bind
                (m := (r' + 1) * (T + 1)) fun _ =>
                  isQueryBounded_resumpResLoop false j q rmsVec0 H_ae a hB f r' k table _).mono
                hsub0
            | true =>
              exact isQueryBounded_resumpResLoop true j q rmsVec0 H_ae a hB f r' k table _
          | fixed rms =>
            have hsub1 : 0 + (1 + (r' + 1) * (T + 1)) ≤ 1 + (r' + 1) * (T + 1) := by omega
            exact ((IsQueryBounded.sample ($ᵗ RNonce)).bind (m := 1 + (r' + 1) * (T + 1)) fun n_s =>
              (IsQueryBounded.query (a, rms, n_c, n_s)).bind fun sk =>
                isQueryBounded_resumpResLoop useReal j q rmsVec0 H_ae a hB f r' k table _).mono
              hsub1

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
    cases resp with
    | done b => simp
    | query _ _ => simp
  | r' + 1, k, table, st => by
    unfold resumpPreLoop resumpResLoop
    simp only [run_bind, run_simulate_resSimHandler]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    have ih (k' : ℕ) (t' : List (SessionTicket N n × HybSlot n))
        (s' : Option (State × ResumpReply N RNonce n)) :=
      run_resumpPreLoop_eq_resumpResLoop useReal j q rmsVec0 idx hidx rms_j H_ae H_res a B f
        r' k' t' s'
    cases resp with
    | done b => simp
    | query qry st' => cases qry with
      | issue =>
        dsimp only
        simp only [run_bind, run_sample]
        refine congrArg (Bind.bind ($ᵗ SessionTicket N n)) (funext fun tk => ?_)
        have ih' := ih (k + 1) ((tk, slotOfIdx j q rmsVec0 k) :: table) (some (st', .issue tk))
        cases useReal with
        | false =>
          simpa only [Bool.false_eq_true, ↓reduceIte, List.map_cons,
            ← slotToOpt_slotOfIdx_false j q rmsVec0 rms_j k] using ih'
        | true =>
          simpa only [↓reduceIte, List.map_cons,
            ← slotToOpt_slotOfIdx_true j q rmsVec0 idx hidx rms_j k] using ih'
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
              have hval : deriveResumpKey a (combineOracle H_ae (plantOracle a rms_j H_res f))
                  rms_j n_c n_s = f (n_c, n_s) := by
                simp [deriveResumpKey, combineOracle, resumpDomEquiv, plantOracle]
              rw [hval]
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
    cases resp with
    | done b => simp
    | query _ _ => simp
  | r' + 1, k, table, st => by
    simp only [resumpResLoop, resumpBlindLoop, run_bind, run_sample]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | done b => simp
    | query qry st' => cases qry with
      | issue =>
        dsimp only
        simp only [run_bind, run_sample]
        refine congrArg (Bind.bind ($ᵗ SessionTicket N n)) (funext fun tk => ?_)
        exact run_resumpResLoop_eq_resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B f r'
          (k + 1) _ _
      | resume tk n_c =>
        dsimp only
        cases lookupOpt table tk with
        | none =>
          exact run_resumpResLoop_eq_resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B f r'
            k table _
        | some slot => cases slot with
          | ideal =>
            dsimp only
            simp only [run_bind, run_sample]
            refine congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ =>
              congrArg (Bind.bind ($ᵗ BitString n)) (funext fun _ => ?_))
            exact run_resumpResLoop_eq_resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B f r'
              k table _
          | target =>
            cases useReal with
            | false =>
              dsimp only
              simp only [Bool.false_eq_true, ↓reduceIte, run_bind, run_sample]
              refine congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ =>
                congrArg (Bind.bind ($ᵗ BitString n)) (funext fun _ => ?_))
              exact run_resumpResLoop_eq_resumpBlindLoop false j q rmsVec0 H_ae H_res a B f r'
                k table _
            | true =>
              dsimp only
              simp only [↓reduceIte, run_bind, run_sample, run_query, pure_bind]
              refine congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ => ?_)
              exact run_resumpResLoop_eq_resumpBlindLoop true j q rmsVec0 H_ae H_res a B f r'
                k table _
          | fixed rms =>
            dsimp only
            simp only [run_bind, run_sample, run_query, pure_bind]
            refine congrArg (Bind.bind ($ᵗ RNonce)) (funext fun _ => ?_)
            exact run_resumpResLoop_eq_resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B f r'
              k table _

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

end Cslib.Crypto.AIROM.SaltedSessionResump
