/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.FirstWriteTable
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete UC Security, Query-Budget Bounds, and Overwrite Separations for `insertTableIfAbsent`

This module provides **original library characterizations** (no cited theorem) over
`Game.SuccWithin`, `Game.IndistinguishableWithin`, and `ProbOracleComp.IsQueryBounded` for the
first-write-wins association table `insertTableIfAbsent`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/FirstWriteTable.lean`, authored by Karn Seth),
in the **statistical, unbounded-local-computation, call-bounded UC port model**
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, `#6043`):

1. **Multi-step table laws (`insertTableAll`):** off-key preservation, distinct-key lookup
   commutativity, and multi-step immutability and linear length growth across arbitrary write
   sequences.
2. **Ideal first-write-wins table functionality & query-budget table growth (`fwt`):** an `n`-party
   ideal functionality exposing `FwtQuery.write` and `FwtQuery.read` on both party and backdoor
   ports, with a concrete `sP.table.length ≤ s.table.length + q` table-size bound for every
   `q`-query environment against `dummyAdversary` across all `n : ℕ` and `C : Finset (Fin n)`.
3. **First-write binding / immutability (`fwtBind`, `fwtBindGame`, `fwtBind_succWithin`):** passive
   monitoring of `fwt` against a first-write snapshot proves `Game.SuccWithin` error `0` across all
   `n : ℕ`, static corruption sets `C : Finset (Fin n)`, adversaries, `{Resource : Type*}`, and
   `Within`, whereas switching to mutable overwrite (`overwrite = true`) is broken with probability
   `1` by the `2`-query attack `fwtOverwriteBindAttack`.
4. **Key-isolation non-interference (`fwtPreloaded`, `fwtKeyIsoGame`):**
   pre-binding a protected key `kStar` to `v₀` vs `v₁` while masking only `read kStar` (and leaving
   every `write`, including colliding writes to `kStar`, handled verbatim by `insertTableIfAbsent`)
   yields identical executions and `Game.IndistinguishableWithin` error `0` across all `n`, `C`,
   `A`, `{Resource : Type*}`, and `Within`; removing the mask gives exact advantage `1` via the
   `1`-query reader `fwtReadKeyAttack` whenever `v₀ ≠ v₁`.
5. **Sharp `q ≤ 1` vs `q = 2` first-write vs mutable-overwrite threshold (`fwtModeGame`):** from an
   empty table, first-write-wins (`overwrite = false`) and mutable overwrite (`overwrite = true`)
   are `0`-error indistinguishable against every `≤ 1`-query environment behind `dummyAdversary`
   across all `n` and `C` (`fwtMode_oneQuery_indistinguishableWithin`), while the `2`-query
   distinguisher `fwtOverwriteDistinguishAttack` achieves exact advantage `1`
   (`advantage_fwtOverwriteDistinguishAttack_eq_one`), combinable with
   `Game.IndistinguishableWithin.not_of_lt`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.insertTableAll`: fold of `insertTableIfAbsent` over a list of entries.
* `Cslib.Crypto.Protocols.UC.FwtQuery`, `Cslib.Crypto.Protocols.UC.FwtReply`,
  `Cslib.Crypto.Protocols.UC.FwtState`, `Cslib.Crypto.Protocols.UC.FwtState.step`,
  `Cslib.Crypto.Protocols.UC.fwt`: ideal `n`-party first-write-wins (and mutable overwrite) table
  functionality.
* `Cslib.Crypto.Protocols.UC.FwtBindState`, `Cslib.Crypto.Protocols.UC.FwtBindState.step`,
  `Cslib.Crypto.Protocols.UC.fwtBind`, `Cslib.Crypto.Protocols.UC.FwtExecInstance`,
  `Cslib.Crypto.Protocols.UC.fwtBindGame`: monitored binding/immutability functionality and game.
* `Cslib.Crypto.Protocols.UC.FwtState.maskedStep`, `Cslib.Crypto.Protocols.UC.fwtPreloaded`,
  `Cslib.Crypto.Protocols.UC.fwtKeyIsoGame`, `Cslib.Crypto.Protocols.UC.fwtModeGame`: key-isolation
  and mode-comparison games.
* `Cslib.Crypto.Protocols.UC.fwtOverwriteBindAttack`,
  `Cslib.Crypto.Protocols.UC.fwtReadKeyAttack`,
  `Cslib.Crypto.Protocols.UC.fwtOverwriteDistinguishAttack`: explicit `1`- and `2`-query sharpness
  witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.lookup_insertTableIfAbsent_ne`,
  `Cslib.Crypto.Protocols.UC.length_insertTableIfAbsent_le`,
  `Cslib.Crypto.Protocols.UC.lookup_insertTableIfAbsent_comm_of_ne`,
  `Cslib.Crypto.Protocols.UC.lookup_insertTableAll_of_some`,
  `Cslib.Crypto.Protocols.UC.length_insertTableAll_le`: structural, commutativity, and multi-step
  immutability/size laws for `insertTableIfAbsent`.
* `Cslib.Crypto.Protocols.UC.fwt_table_length_le_of_isQueryBounded`: concrete `q`-query table
  growth bound for `fwt`.
* `Cslib.Crypto.Protocols.UC.fwtBindGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fwtBind_succWithin`,
  `Cslib.Crypto.Protocols.UC.fwtOverwriteBindAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_fwtOverwriteBindAttack_eq_one`: unconditional
  `0`-error first-write immutability and `2`-query mutable-overwrite break.
* `Cslib.Crypto.Protocols.UC.fwtKeyIsoGame_eq`,
  `Cslib.Crypto.Protocols.UC.fwtKeyIso_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.fwtReadKeyAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.advantage_fwtReadKeyAttack_eq_one`: unconditional `0`-error key
  isolation and `1`-query unmasked separation.
* `Cslib.Crypto.Protocols.UC.fwtModeGame_oneQuery_eq`,
  `Cslib.Crypto.Protocols.UC.fwtMode_oneQuery_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.fwtOverwriteDistinguishAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.advantage_fwtOverwriteDistinguishAttack_eq_one`: sharp `q ≤ 1` vs
  `q = 2` first-write-wins vs mutable-overwrite separation.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions (all concrete bounds and breaks below are original to this library).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Structural and multi-step laws for `insertTableIfAbsent` -/

/-- Apply `insertTableIfAbsent` sequentially over a list of `(key, val)` entries. -/
@[expose] def insertTableAll (table : List (List Bool × List Bool))
    (entries : List (List Bool × List Bool)) : List (List Bool × List Bool) :=
  entries.foldl (fun t p => insertTableIfAbsent t p.1 p.2) table

/-- Inserting at `c` leaves lookups at every distinct key `c' ≠ c` unchanged. -/
theorem lookup_insertTableIfAbsent_ne (table : List (List Bool × List Bool)) {c c' : List Bool}
    (h : c' ≠ c) (m : List Bool) :
    (insertTableIfAbsent table c m).lookup c' = table.lookup c' := by
  rw [lookup_insertTableIfAbsent]
  simp [h]

/-- Each `insertTableIfAbsent` adds at most one entry to the association list. -/
theorem length_insertTableIfAbsent_le (table : List (List Bool × List Bool)) (c m : List Bool) :
    (insertTableIfAbsent table c m).length ≤ table.length + 1 := by
  unfold insertTableIfAbsent
  split_ifs
  · exact Nat.le_succ _
  · exact Nat.le_refl _

/-- Insertions at distinct keys `c₁ ≠ c₂` commute at every lookup key `c'`. -/
theorem lookup_insertTableIfAbsent_comm_of_ne (table : List (List Bool × List Bool))
    {c₁ c₂ : List Bool} (hne : c₁ ≠ c₂) (m₁ m₂ c' : List Bool) :
    (insertTableIfAbsent (insertTableIfAbsent table c₁ m₁) c₂ m₂).lookup c' =
      (insertTableIfAbsent (insertTableIfAbsent table c₂ m₂) c₁ m₁).lookup c' := by
  by_cases h1 : c' = c₁
  · subst h1
    rw [lookup_insertTableIfAbsent_ne _ hne, lookup_insertTableIfAbsent, lookup_insertTableIfAbsent,
      lookup_insertTableIfAbsent_ne _ hne]
  · by_cases h2 : c' = c₂
    · subst h2
      rw [lookup_insertTableIfAbsent, lookup_insertTableIfAbsent_ne _ (Ne.symm hne),
        lookup_insertTableIfAbsent_ne _ (Ne.symm hne), lookup_insertTableIfAbsent]
    · rw [lookup_insertTableIfAbsent_ne _ h2, lookup_insertTableIfAbsent_ne _ h1,
        lookup_insertTableIfAbsent_ne _ h1, lookup_insertTableIfAbsent_ne _ h2]

/-- Any binding `table.lookup c = some m` survives an arbitrary sequence of `insertTableIfAbsent`
writes (`insertTableAll`). -/
theorem lookup_insertTableAll_of_some {table : List (List Bool × List Bool)} {c m : List Bool}
    (h : table.lookup c = some m) (entries : List (List Bool × List Bool)) :
    (insertTableAll table entries).lookup c = some m := by
  induction entries generalizing table with
  | nil => exact h
  | cons e es ih => exact ih (lookup_insertTableIfAbsent_of_some h e.1 e.2)

/-- Applying `entries` via `insertTableAll` grows the table by at most `entries.length`. -/
theorem length_insertTableAll_le (table : List (List Bool × List Bool))
    (entries : List (List Bool × List Bool)) :
    (insertTableAll table entries).length ≤ table.length + entries.length := by
  induction entries generalizing table with
  | nil => simp [insertTableAll]
  | cons e es ih =>
    calc (insertTableAll (insertTableIfAbsent table e.1 e.2) es).length
        ≤ (insertTableIfAbsent table e.1 e.2).length + es.length := ih _
      _ ≤ (table.length + 1) + es.length :=
        Nat.add_le_add_right (length_insertTableIfAbsent_le table e.1 e.2) _
      _ = table.length + (es.length + 1) := by omega

/-! ### 2. Ideal first-write-wins table functionality `fwt` and query-budget growth -/

/-- Query to the first-write-wins table functionality: attempt to bind `key` to `val`, or look up
`key`. -/
inductive FwtQuery : Type
  /-- Attempt to bind `key` to `val`. -/
  | write (key val : List Bool)
  /-- Look up the current binding of `key`. -/
  | read (key : List Bool)
  deriving DecidableEq, Repr

/-- Reply from the first-write-wins table functionality. -/
inductive FwtReply : Type
  /-- Whether a `write` query was accepted (`true` on first write or in mutable overwrite mode). -/
  | wrote (accepted : Bool)
  /-- Result of a `read` query. -/
  | value (v? : Option (List Bool))
  deriving DecidableEq, Repr

/-- State of `fwt`: the association table of `(key, val)` pairs. -/
structure FwtState : Type where
  /-- Current association table. -/
  table : List (List Bool × List Bool) := []
  deriving DecidableEq, Repr

/-- Deterministic transition of `fwt`: `overwrite = false` enforces first-write-wins via
`insertTableIfAbsent`, whereas `overwrite = true` prepends unconditionally. -/
@[expose] def FwtState.step (overwrite : Bool) (q : FwtQuery) (s : FwtState) :
    FwtReply × FwtState :=
  match q with
  | .write k v =>
    if overwrite then (.wrote true, { table := (k, v) :: s.table })
    else (.wrote (s.table.lookup k).isNone, { table := insertTableIfAbsent s.table k v })
  | .read k => (.value (s.table.lookup k), s)

/-- `n`-party ideal first-write-wins table functionality (`overwrite = false`) or its mutable
overwrite variant (`overwrite = true`). -/
@[expose] def fwt (n : ℕ) (overwrite : Bool := false) :
    IdealFunctionality n FwtQuery FwtReply FwtQuery FwtReply where
  State := FwtState
  init _ _ := pure {}
  onInput _ q s :=
    let p := FwtState.step overwrite q s
    pure (some p.1, p.2)
  onBackdoor q s := pure (FwtState.step overwrite q s)

private theorem fwtState_step_length_le (overwrite : Bool) (q : FwtQuery) (s : FwtState) :
    (FwtState.step overwrite q s).2.table.length ≤ s.table.length + 1 := by
  cases q with
  | write k v =>
    cases overwrite
    · exact length_insertTableIfAbsent_le s.table k v
    · exact Nat.le_refl _
  | read k => exact Nat.le_succ _

private def fwtDummyStep {n : ℕ} (overwrite : Bool) (C : Finset (Fin n))
    (q : (Fin n × FwtQuery) ⊕ RoutedNetQ n FwtQuery FwtQuery) (s : FwtState) :
    execSpec n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) q × FwtState :=
  match q with
  | .inl (i, fq) =>
    if i ∈ C then (none, s)
    else
      let p := FwtState.step overwrite fq s
      (some p.1, p.2)
  | .inr (.inl (i, fq)) =>
    if i ∈ C then
      let p := FwtState.step overwrite fq s
      (.inl (some p.1), p.2)
    else (.inl none, s)
  | .inr (.inr bq) =>
    let p := FwtState.step overwrite bq s
    (.inr p.1, p.2)

private theorem execMachine_fwt_dummy_handle_run (n : ℕ) (overwrite : Bool) (κ : ℕ)
    (C : Finset (Fin n))
    (q : (Fin n × FwtQuery) ⊕ RoutedNetQ n FwtQuery FwtQuery) (s : FwtState) :
    ((execMachine (fwt n overwrite).toProtocol (dummyAdversary n _ _) κ C).handle q).run
        (PUnit.unit, s) =
      pure ((fwtDummyStep overwrite C q s).1, (PUnit.unit, (fwtDummyStep overwrite C q s).2)) := by
  rcases q with ⟨i, fq⟩ | ⟨⟨i, fq⟩ | bq⟩
  · by_cases hi : i ∈ C
    · erw [execMachine_handle_inl_of_mem _ _ κ C hi]
      simp only [fwtDummyStep, hi, ↓reduceIte]
      rfl
    · erw [execMachine_handle_inl_of_notMem _ _ κ C hi]
      simp only [fwt, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
        fwtDummyStep, hi, ↓reduceIte, map_pure]
      rfl
  · by_cases hi : i ∈ C
    · erw [execMachine_handle_inr,
        runFrom_liftNet_bind_of_pure _ _
          (by
            erw [Machine.runFrom_query, corruptRouter_handle_inr_inl_of_mem C _ hi, StateT.run_map]
            simp only [fwt, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure]
            rfl)]
      simp only [fwtDummyStep, hi, ↓reduceIte]
      rfl
    · erw [execMachine_handle_inr,
        runFrom_liftNet_bind_of_pure _ _
          (by
            erw [Machine.runFrom_query, corruptRouter_handle_inr_inl_of_notMem C _ hi]
            rfl)]
      simp only [fwtDummyStep, hi, ↓reduceIte]
      rfl
  · erw [execMachine_handle_inr,
      runFrom_liftNet_bind_of_pure _ _
        (by
          erw [Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
          simp only [fwt, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure]
          rfl)]
    simp only [fwtDummyStep]
    rfl

private theorem fwtDummyStep_length_le {n : ℕ} (overwrite : Bool) (C : Finset (Fin n))
    (q : (Fin n × FwtQuery) ⊕ RoutedNetQ n FwtQuery FwtQuery) (s : FwtState) :
    (fwtDummyStep overwrite C q s).2.table.length ≤ s.table.length + 1 := by
  rcases q with ⟨i, fq⟩ | ⟨⟨i, fq⟩ | bq⟩
  · by_cases hi : i ∈ C <;> simp [fwtDummyStep, hi, fwtState_step_length_le]
  · by_cases hi : i ∈ C <;> simp [fwtDummyStep, hi, fwtState_step_length_le]
  · exact fwtState_step_length_le overwrite bq s

/-- Concrete query-budget table growth bound: starting from `s`, every supported execution of a
`q`-query program against `fwt n overwrite` behind `dummyAdversary` produces a final table of
length at most `s.table.length + q`, for all `n : ℕ` and `C : Finset (Fin n)`. -/
theorem fwt_table_length_le_of_isQueryBounded {α : Type} (n : ℕ) (overwrite : Bool) (κ : ℕ)
    (C : Finset (Fin n)) (s : FwtState) {q : ℕ}
    {prog : ProbOracleComp (execSpec n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply)) α}
    (hq : prog.IsQueryBounded q)
    {a : α} {sA : PUnit} {sP : FwtState}
    (hres : (a, (sA, sP)) ∈ (Machine.closeEval
      ((execMachine (fwt n overwrite).toProtocol (dummyAdversary n _ _) κ C).runFrom
        prog (PUnit.unit, s))).support) :
    sP.table.length ≤ s.table.length + q := by
  induction hq generalizing s with
  | pure b m =>
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hres
    rcases Prod.mk.inj hres with ⟨_, hst⟩
    rcases Prod.mk.inj hst with ⟨_, rfl⟩
    exact Nat.le_add_right _ _
  | liftBind req cont m hcont ih =>
    erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hres
    obtain ⟨⟨r, st⟩, hstep, htail⟩ := hres
    rcases req with k | e
    · erw [Machine.runFrom_call] at hstep
      change (r, st) ∈ (Machine.closeEval
        ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run (PUnit.unit, s))).support
        at hstep
      simp only [StateT.run_lift] at hstep
      erw [Machine.closeEval_bind, PMF.mem_support_bind_iff] at hstep
      obtain ⟨_, _, hpair⟩ := hstep
      erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hpair
      rcases Prod.mk.inj hpair with ⟨_, rfl⟩
      simpa only [Sum.elim_inl, Nat.add_zero] using ih r s htail
    · erw [Machine.runFrom_call] at hstep
      change (r, st) ∈ (Machine.closeEval
        (((execMachine (fwt n overwrite).toProtocol (dummyAdversary n _ _) κ C).handle e).run
          (PUnit.unit, s))).support at hstep
      erw [execMachine_fwt_dummy_handle_run, Machine.closeEval_pure,
        PMF.mem_support_pure_iff] at hstep
      rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
      have hlen := fwtDummyStep_length_le overwrite C e s
      have hsub := ih _ _ htail
      simp only [Sum.elim_inr]
      omega

/-! ### 3. Monitored first-write immutability (`fwtBind`, `fwtBindGame`) -/

/-- State of `fwtBind`: the live table `table`, a first-write reference `snapshot`, and a sticky
fault flag `bad` raised whenever a write overwrites or a read contradicts an earlier binding. -/
structure FwtBindState : Type where
  /-- Live table maintained by the functionality under test. -/
  table : List (List Bool × List Bool) := []
  /-- Ground-truth first-write-wins snapshot recording the first value written to each key. -/
  snapshot : List (List Bool × List Bool) := []
  /-- Raised iff a previously bound key's lookup contradicts `snapshot`. -/
  bad : Bool := false
  deriving DecidableEq, Repr

/-- Monitored step of `fwtBind`: checks both write-time overwrites (`overwriteBad`) and read-time
contradictions (`readBad`) against the first-write `snapshot`. -/
@[expose] def FwtBindState.step (overwrite : Bool) (q : FwtQuery) (s : FwtBindState) :
    FwtReply × FwtBindState :=
  match q with
  | .write k v =>
    let newTable := if overwrite then (k, v) :: s.table else insertTableIfAbsent s.table k v
    let newSnap := insertTableIfAbsent s.snapshot k v
    let overwriteBad := match s.snapshot.lookup k, newTable.lookup k with
      | some v₀, some v₁ => decide (v₁ ≠ v₀)
      | some _, none => true
      | _, _ => false
    let accepted := if overwrite then true else (s.table.lookup k).isNone
    (.wrote accepted, { table := newTable, snapshot := newSnap, bad := s.bad || overwriteBad })
  | .read k =>
    let readBad := match s.snapshot.lookup k, s.table.lookup k with
      | some v₀, some v₁ => decide (v₁ ≠ v₀)
      | some _, none => true
      | _, _ => false
    (.value (s.table.lookup k), { s with bad := s.bad || readBad })

/-- Passively monitored first-write-wins (`overwrite = false`) or mutable (`overwrite = true`) table
functionality. -/
@[expose] def fwtBind (n : ℕ) (overwrite : Bool := false) :
    IdealFunctionality n FwtQuery FwtReply FwtQuery FwtReply where
  State := FwtBindState
  init _ _ := pure {}
  onInput _ q s :=
    let p := FwtBindState.step overwrite q s
    pure (some p.1, p.2)
  onBackdoor q s := pure (FwtBindState.step overwrite q s)

/-- Execution instance bundling an adversary `adv`, environment body `env`, and auxiliary input
`aux` against `fwtBind n overwrite`. -/
structure FwtExecInstance (n : ℕ) (AdvQ AdvR : Type) : Type 1 where
  /-- Protocol adversary interacting with `fwtBind` via the routed network port. -/
  adv : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR
  /-- Environment driving party and adversary ports. -/
  env : ℕ → List Bool → ProbOracleComp (execSpec n FwtQuery FwtReply AdvQ AdvR) Unit
  /-- Auxiliary input string supplied to `env`. -/
  aux : List Bool

/-- Concrete first-write binding/immutability game: outputs `true` iff any bound key's lookup
contradicted its first recorded value during the execution. -/
@[expose] noncomputable def fwtBindGame (n : ℕ) (overwrite : Bool) (C : Finset (Fin n))
    {AdvQ AdvR : Type} (cfg : FwtExecInstance n AdvQ AdvR) (κ : ℕ) : Game :=
  ProbComp.eval do
    let sP₀ ← (fwtBind n overwrite).init κ C
    let sA₀ ← (liftAdversary (cfg.adv κ C)).init
    let (_, _, sP) ← Machine.closeProgram
      ((execMachine (fwtBind n overwrite).toProtocol cfg.adv κ C).runFrom
        (cfg.env κ cfg.aux) (sA₀, sP₀))
    pure sP.bad

private def FwtBindInv (s : FwtBindState) : Prop :=
  s.table = s.snapshot ∧ s.bad = false

private theorem fwtBindInv_step (q : FwtQuery) {s : FwtBindState} (hs : FwtBindInv s) :
    FwtBindInv (FwtBindState.step false q s).2 := by
  obtain ⟨tbl, snap, bad⟩ := s
  obtain ⟨htbl, hbad⟩ := hs
  dsimp only at htbl hbad
  subst htbl
  subst hbad
  cases q with
  | write k v =>
    refine ⟨rfl, ?_⟩
    dsimp only [FwtBindState.step, Bool.false_eq_true, ↓reduceIte]
    cases hlu : tbl.lookup k with
    | none => simp
    | some v₀ => simp [lookup_insertTableIfAbsent_of_some hlu]
  | read k =>
    refine ⟨rfl, ?_⟩
    dsimp only [FwtBindState.step]
    cases hlu : tbl.lookup k <;> simp

/-- For every `n : ℕ`, static corruption set `C`, adversary, and environment, `fwtBindGame n false`
evaluates to `PMF.pure false`. -/
theorem fwtBindGame_eq_pure_false (n : ℕ) (C : Finset (Fin n)) {AdvQ AdvR : Type}
    (cfg : FwtExecInstance n AdvQ AdvR) (κ : ℕ) :
    fwtBindGame n false C cfg κ = PMF.pure false := by
  have hrun : ∀ sA₀ (res : Unit × (execMachine (fwtBind n false).toProtocol cfg.adv κ C).State),
      res ∈ (Machine.closeEval
        ((execMachine (fwtBind n false).toProtocol cfg.adv κ C).runFrom
          (cfg.env κ cfg.aux) (sA₀, ({} : FwtBindState)))).support →
      res.2.2.bad = false := by
    intro sA₀ res hres
    refine (execMachine_invariant_of_mem_support_runFrom (fwtBind n false).toProtocol cfg.adv κ C
      (fun a b => FwtBindInv a → FwtBindInv b) (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
      (fun q₀ s₀ r₀ hr₀ => ?_) (cfg.env κ cfg.aux) (sA₀, ({} : FwtBindState)) hres
      ⟨rfl, rfl⟩).2
    rcases q₀ with ⟨_, q⟩ | q <;>
      simp only [fwtBind, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
        Machine.closeEval_pure] at hr₀ <;>
      erw [PMF.mem_support_pure_iff] at hr₀ <;> cases hr₀ <;>
      exact fun h => fwtBindInv_step q h
  dsimp only [fwtBindGame, fwtBind]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun sA₀ _ => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun res hres => ?_
  have hbad := hrun sA₀ res hres
  rcases res with ⟨_, _, sP⟩
  exact congrArg PMF.pure hbad

/-- **Concrete `0`-error first-write immutability (`fwtBind`).** Holds for every `n : ℕ`, static
corruption set `C : Finset (Fin n)`, `{Resource : Type*}`, and `Within`. -/
theorem fwtBind_succWithin {Resource : Type*} (n : ℕ) (C : Finset (Fin n)) {AdvQ AdvR : Type}
    (Within : ℕ → Resource → FwtExecInstance n AdvQ AdvR → Prop) :
    Game.SuccWithin (fwtBindGame n false C) Within (fun _ _ => 0) :=
  fun κ _ cfg _ => by simp [fwtBindGame_eq_pure_false, Game.succProbability]

/-- `2`-query environment breaking `fwtBind n true` by writing `(k, v₀)` then `(k, v₁)` on the
backdoor port. -/
@[expose] def fwtOverwriteBindAttack (n : ℕ) (k v₀ v₁ : List Bool) :
    ℕ → List Bool →
      ProbOracleComp (execSpec n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply)) Unit :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.write k v₀))
    let _ ← queryAdv (.inr (.write k v₁))
    pure ()

/-- `fwtOverwriteBindAttack` makes at most `2` oracle queries. -/
theorem fwtOverwriteBindAttack_isQueryBounded (n : ℕ) (k v₀ v₁ : List Bool) (κ : ℕ)
    (aux : List Bool) :
    (fwtOverwriteBindAttack n k v₀ v₁ κ aux).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem closeEval_execMachine_dummy_backdoor {n : ℕ}
    (F : IdealFunctionality n FwtQuery FwtReply FwtQuery FwtReply)
    (onBack : FwtQuery → F.State → FwtReply × F.State)
    (hBack : ∀ q s, F.onBackdoor q s = pure (onBack q s))
    (κ : ℕ) (C : Finset (Fin n)) (q : FwtQuery) (s : F.State) {α : Type}
    (cont : RoutedNetR FwtReply FwtReply →
      ProbOracleComp (execSpec n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply)) α) :
    Machine.closeEval ((execMachine F.toProtocol (dummyAdversary n _ _) κ C).runFrom
        (queryAdv (.inr q) >>= cont) (PUnit.unit, s)) =
      Machine.closeEval ((execMachine F.toProtocol (dummyAdversary n _ _) κ C).runFrom
        (cont (.inr (onBack q s).1)) (PUnit.unit, (onBack q s).2)) := by
  let M := execMachine F.toProtocol (dummyAdversary n _ _) κ C
  change Machine.closeEval (M.runFrom (ProbOracleComp.query (.inr (.inr q)) >>= cont)
    (PUnit.unit, s)) = _
  refine Machine.closeEval_runFrom_query_pure M (.inr (.inr q)) (PUnit.unit, s)
    (.inr (onBack q s).1) (PUnit.unit, (onBack q s).2) cont ?_
  erw [execMachine_handle_inr]
  change Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C (F.toProtocol κ C)).runFrom
      (liftNet (do let r ← queryNet (.inr q); pure (r, PUnit.unit))) s) = _
  rw [Machine.closeEval_map]
  erw [runFrom_liftNet_bind_of_pure _ _
    (by
      erw [Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
      simp only [IdealFunctionality.toProtocol, StateT.run]
      erw [hBack q s, ProbOracleComp.sample_pure, map_pure]
      rfl)]
  simp only [Machine.liftRightProgram_pure]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- Against mutable overwrite (`fwtBind n true`), `fwtOverwriteBindAttack` raises `bad = true` with
exact probability `1` whenever `v₀ ≠ v₁`, for all `n : ℕ` and `C : Finset (Fin n)`. -/
theorem succProbability_fwtOverwriteBindAttack_eq_one (n : ℕ) (C : Finset (Fin n))
    {k v₀ v₁ : List Bool} (hne : v₀ ≠ v₁) (aux : List Bool) (κ : ℕ) :
    Game.succProbability (fwtBindGame n true C
      ⟨dummyAdversary n _ _, fwtOverwriteBindAttack n k v₀ v₁, aux⟩ κ) = 1 := by
  have hgame : fwtBindGame n true C
      ⟨dummyAdversary n _ _, fwtOverwriteBindAttack n k v₀ v₁, aux⟩ κ = PMF.pure true := by
    dsimp only [fwtBindGame, fwtBind, liftAdversary, Machine.liftRight, dummyAdversary, Machine.id]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    change (Machine.closeEval _).bind _ = PMF.pure true
    dsimp only [fwtOverwriteBindAttack]
    erw [closeEval_execMachine_dummy_backdoor (fwtBind n true) (FwtBindState.step true)
      (fun _ _ => rfl) κ C (.write k v₀) {}]
    erw [closeEval_execMachine_dummy_backdoor (fwtBind n true) (FwtBindState.step true)
      (fun _ _ => rfl) κ C (.write k v₁)]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
    simp [FwtBindState.step, insertTableIfAbsent, Ne.symm hne]
  rw [hgame, Game.succProbability]
  simp

/-! ### 4. Key-isolation non-interference (`fwtPreloaded`, `fwtKeyIsoGame`) -/

/-- Transition masking only `read kStar` to `.value none` while executing every `write` (including
colliding writes to `kStar`) verbatim via `insertTableIfAbsent`. -/
@[expose] def FwtState.maskedStep (kStar : List Bool) (q : FwtQuery) (s : FwtState) :
    FwtReply × FwtState :=
  match q with
  | .write k v => FwtState.step false (.write k v) s
  | .read k => (.value (if k = kStar then none else s.table.lookup k), s)

/-- Pre-populated `n`-party first-write-wins table initialized with `(kStar, v)`. When
`masked = true`, `read kStar` returns `.value none`; when `masked = false`, all reads are exposed.
-/
@[expose] def fwtPreloaded (n : ℕ) (masked : Bool) (kStar v : List Bool) :
    IdealFunctionality n FwtQuery FwtReply FwtQuery FwtReply where
  State := FwtState
  init _ _ := pure { table := [(kStar, v)] }
  onInput _ q s :=
    let p := if masked then FwtState.maskedStep kStar q s else FwtState.step false q s
    pure (some p.1, p.2)
  onBackdoor q s :=
    pure (if masked then FwtState.maskedStep kStar q s else FwtState.step false q s)

/-- Key-isolation challenge game: runs `fwtPreloaded n masked kStar (if b then v₁ else v₀)` against
arbitrary `A` and `Z` at any static corruption set `C : Finset (Fin n)`. -/
@[expose] noncomputable def fwtKeyIsoGame {n : ℕ} {AdvQ AdvR : Type} (masked : Bool)
    (kStar v₀ v₁ : List Bool) (b : Bool) (C : Finset (Fin n))
    (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR) (z : List Bool)
    (Z : Environment n FwtQuery FwtReply AdvQ AdvR) (κ : ℕ) : Game :=
  (exec (fwtPreloaded n masked kStar (if b then v₁ else v₀)).toProtocol A C Z κ z).eval

private def FwtKeyEquiv (kStar : List Bool) (s₁ s₂ : FwtState) : Prop :=
  (s₁.table.lookup kStar).isSome = (s₂.table.lookup kStar).isSome ∧
    ∀ k, k ≠ kStar → s₁.table.lookup k = s₂.table.lookup k

private theorem fwtKeyEquiv_maskedStep (kStar : List Bool) (q : FwtQuery) {s₁ s₂ : FwtState}
    (h : FwtKeyEquiv kStar s₁ s₂) :
    (FwtState.maskedStep kStar q s₁).1 = (FwtState.maskedStep kStar q s₂).1 ∧
      FwtKeyEquiv kStar (FwtState.maskedStep kStar q s₁).2 (FwtState.maskedStep kStar q s₂).2 := by
  obtain ⟨hstar, hne⟩ := h
  cases q with
  | write k v =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [FwtState.maskedStep, FwtState.step, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : k = kStar
      · subst hk
        cases h1 : s₁.table.lookup k <;> cases h2 : s₂.table.lookup k <;> simp_all
      · rw [hne k hk]
    · simp only [FwtState.maskedStep, FwtState.step, Bool.false_eq_true, ↓reduceIte,
        isSome_lookup_insertTableIfAbsent, hstar]
    · intro k' hk'
      simp only [FwtState.maskedStep, FwtState.step, Bool.false_eq_true, ↓reduceIte]
      by_cases hkk' : k' = k
      · subst hkk'
        rw [lookup_insertTableIfAbsent, lookup_insertTableIfAbsent, hne k' hk']
      · rw [lookup_insertTableIfAbsent_ne _ hkk', lookup_insertTableIfAbsent_ne _ hkk', hne k' hk']
  | read k =>
    refine ⟨?_, hstar, hne⟩
    dsimp only [FwtState.maskedStep]
    by_cases hk : k = kStar
    · simp [hk]
    · simp [hk, hne k hk]

private theorem corruptRouter_fwtMasked_intertwine {n : ℕ} {α β : Type} (kStar v₀ v₁ : List Bool)
    (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (protocolSpec n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply)) α)
    (s₁ s₂ : FwtState) (h : FwtKeyEquiv kStar s₁ s₂)
    (f g : α × FwtState → ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a a₁ a₂, FwtKeyEquiv kStar a₁ a₂ → f (a, a₁) = g (a, a₂)) :
    ((corruptRouter C ((fwtPreloaded n true kStar v₀).toProtocol κ C)).runFrom prog s₁ >>= f) =
      ((corruptRouter C ((fwtPreloaded n true kStar v₁).toProtocol κ C)).runFrom prog s₂
        >>= g) := by
  let step := FwtState.maskedStep kStar
  let onIn := fun (_ : Fin n) q s => (some (step q s).1, (step q s).2)
  have hl := fun v => (fwtPreloaded n true kStar v).corruptRouter_handle_inl_run_pure κ C
    (onIn := onIn) (fun _ _ _ => rfl)
  have hr := fun v => (fwtPreloaded n true kStar v).corruptRouter_handle_inr_run_pure κ C
    (onIn := onIn) (onBack := step) (fun _ _ _ => rfl) (fun _ _ => rfl)
  let M := fun v => corruptRouter C ((fwtPreloaded n true kStar v).toProtocol κ C)
  refine Machine.runFrom_intertwine (M v₀) (M v₁) (fun _ => True) (FwtKeyEquiv kStar) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    s₁ s₂ h f g hfg fun q a₁ a₂ _ _ _ ha hk => ?_
  rcases q with ⟨i, fq⟩ | ⟨⟨i, fq⟩ | bq⟩
  · erw [hl v₀ i fq a₁, hl v₁ i fq a₂, pure_bind, pure_bind]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact hk none a₁ a₂ ha
    · simp only [hi, ↓reduceIte, onIn]
      exact (fwtKeyEquiv_maskedStep kStar fq ha).1 ▸ hk _ _ _ (fwtKeyEquiv_maskedStep kStar fq ha).2
  · erw [hr v₀ (.inl (i, fq)) a₁, hr v₁ (.inl (i, fq)) a₂, pure_bind, pure_bind,
      routedPure_inl, routedPure_inl]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, onIn]
      exact (fwtKeyEquiv_maskedStep kStar fq ha).1 ▸ hk _ _ _ (fwtKeyEquiv_maskedStep kStar fq ha).2
    · simp only [hi, ↓reduceIte]
      exact hk (.inl none) a₁ a₂ ha
  · erw [hr v₀ (.inr bq) a₁, hr v₁ (.inr bq) a₂, pure_bind, pure_bind,
      routedPure_inr, routedPure_inr]
    exact (fwtKeyEquiv_maskedStep kStar bq ha).1 ▸ hk _ _ _ (fwtKeyEquiv_maskedStep kStar bq ha).2

/-- When `read kStar` is masked, pre-binding `kStar` to `v₀` vs `v₁` produces identical
distributions for every `n : ℕ`, static corruption set `C`, adversary `A`, and environment `Z`. -/
theorem fwtKeyIsoGame_eq {n : ℕ} {AdvQ AdvR : Type} (kStar v₀ v₁ : List Bool)
    (C : Finset (Fin n)) (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR)
    (z : List Bool)
    (Z : ℕ → List Bool → ProbOracleComp (execSpec n FwtQuery FwtReply AdvQ AdvR) Bool)
    (κ : ℕ) :
    fwtKeyIsoGame true kStar v₀ v₁ false C A z Z κ =
      fwtKeyIsoGame true kStar v₀ v₁ true C A z Z κ := by
  have heval : ∀ v : List Bool,
      (exec (fwtPreloaded n true kStar v).toProtocol A C Z κ z).eval =
        (liftAdversary (A κ C)).init.eval.bind fun sA₀ =>
          Machine.closeEval (Prod.fst <$>
            (execMachine (fwtPreloaded n true kStar v).toProtocol A κ C).runFrom
              (Z κ z) (sA₀, ({ table := [(kStar, v)] } : FwtState))) := by
    intro v
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    let M := execMachine (fwtPreloaded n true kStar v).toProtocol A κ C
    let g : M.State → PMF Bool := fun s => (Machine.closeEval (M.runFrom (Z κ z) s)).map Prod.fst
    have hinit : M.init.eval =
        (liftAdversary (A κ C)).init.eval.bind fun sA₀ =>
          PMF.pure (sA₀, ({ table := [(kStar, v)] } : FwtState)) := by
      simp only [M, execMachine, Machine.comp, corruptRouter, fwtPreloaded,
        IdealFunctionality.toProtocol, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    exact (congrArg (fun p => p.bind g) hinit).trans <|
      (PMF.bind_bind _ _ g).trans <|
        congrArg _ (funext fun sA₀ => (PMF.pure_bind _ g).trans (Machine.closeEval_map _ _).symm)
  dsimp only [fwtKeyIsoGame]
  simp only [Bool.false_eq_true, ↓reduceIte, heval]
  refine congrArg _ (funext fun sA₀ => congrArg Machine.closeEval ?_)
  dsimp only [execMachine]
  erw [Machine.runFrom_comp, Machine.runFrom_comp, Functor.map_map, Functor.map_map,
    ← bind_pure_comp, ← bind_pure_comp]
  refine corruptRouter_fwtMasked_intertwine kStar v₀ v₁ κ C
    ((liftAdversary (A κ C)).runFrom (Z κ z) sA₀)
    { table := [(kStar, v₀)] } { table := [(kStar, v₁)] } ?_
    (fun x => pure x.1.1) (fun x => pure x.1.1) (fun _ _ _ _ => rfl)
  refine ⟨by simp, fun k hk => ?_⟩
  simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hk]

/-- **Concrete `0`-error key-isolation non-interference (`fwtKeyIsoGame`).** Holds across all
`n : ℕ`, `C : Finset (Fin n)`, adversaries `A`, `{Resource : Type*}`, and `Within`. -/
theorem fwtKeyIso_indistinguishableWithin {Resource : Type*} {n : ℕ} {AdvQ AdvR : Type}
    (kStar v₀ v₁ : List Bool) (C : Finset (Fin n))
    (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR) (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (execSpec n FwtQuery FwtReply AdvQ AdvR) Bool) → Prop) :
    Game.IndistinguishableWithin
      (fwtKeyIsoGame true kStar v₀ v₁ false C A z)
      (fwtKeyIsoGame true kStar v₀ v₁ true C A z)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [fwtKeyIsoGame_eq kStar v₀ v₁ C A z Z κ, Game.advantage_self]

/-- `1`-query environment reading `kStar` via the backdoor and checking whether it equals `v₁`. -/
@[expose] def fwtReadKeyAttack (n : ℕ) (kStar v₁ : List Bool) :
    ℕ → List Bool →
      ProbOracleComp (execSpec n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply)) Bool :=
  fun _ _ => do
    let r ← queryAdv (.inr (.read kStar))
    pure (decide (r = .inr (.value (some v₁))))

/-- `fwtReadKeyAttack` makes at most `1` oracle query. -/
theorem fwtReadKeyAttack_isQueryBounded (n : ℕ) (kStar v₁ : List Bool) (κ : ℕ) (z : List Bool) :
    (fwtReadKeyAttack n kStar v₁ κ z).IsQueryBounded 1 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Without read masking (`masked = false`), `fwtReadKeyAttack` achieves exact advantage `1`
whenever `v₀ ≠ v₁`, for all `n : ℕ` and `C : Finset (Fin n)`. -/
theorem advantage_fwtReadKeyAttack_eq_one (n : ℕ) (C : Finset (Fin n)) {kStar v₀ v₁ : List Bool}
    (hne : v₀ ≠ v₁) (z : List Bool) (κ : ℕ) :
    Game.advantage
      (fwtKeyIsoGame false kStar v₀ v₁ false C (dummyAdversary n _ _) z
        (fwtReadKeyAttack n kStar v₁) κ)
      (fwtKeyIsoGame false kStar v₀ v₁ true C (dummyAdversary n _ _) z
        (fwtReadKeyAttack n kStar v₁) κ) = 1 := by
  have heval : ∀ b : Bool,
      fwtKeyIsoGame false kStar v₀ v₁ b C (dummyAdversary n _ _) z
        (fwtReadKeyAttack n kStar v₁) κ = PMF.pure b := by
    intro b
    dsimp only [fwtKeyIsoGame, exec]
    rw [Machine.eval_run_eq_bind_closeEval]
    dsimp only [execMachine, Machine.comp, corruptRouter, fwtPreloaded,
      IdealFunctionality.toProtocol, liftAdversary, Machine.liftRight, dummyAdversary, Machine.id]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    dsimp only [fwtReadKeyAttack]
    erw [closeEval_execMachine_dummy_backdoor
      (fwtPreloaded n false kStar (if b then v₁ else v₀)) (FwtState.step false)
      (fun _ _ => rfl) κ C (.read kStar) { table := [(kStar, if b then v₁ else v₀)] }]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    cases b <;> simp [FwtState.step, hne]
  rw [heval false, heval true]
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

/-! ### 5. Sharp `q ≤ 1` vs `q = 2` first-write-wins vs mutable-overwrite threshold -/

/-- Mode-comparison game starting from an empty table (`table = []`): compares first-write-wins
(`overwrite = false`) against mutable overwrite (`overwrite = true`). -/
@[expose] noncomputable def fwtModeGame (n : ℕ) (overwrite : Bool) (C : Finset (Fin n))
    {AdvQ AdvR : Type} (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR)
    (z : List Bool) (Z : Environment n FwtQuery FwtReply AdvQ AdvR) (κ : ℕ) : Game :=
  (exec (fwt n overwrite).toProtocol A C Z κ z).eval

private theorem runFrom_fst_eq_of_isQueryBounded_zero {ιE : Type} {E : ιE → Type} {α : Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (s₁ : M₁.State) (s₂ : M₂.State)
    {prog : ProbOracleComp E α} (h0 : prog.IsQueryBounded 0) :
    Prod.fst <$> M₁.runFrom prog s₁ = Prod.fst <$> M₂.runFrom prog s₂ := by
  generalize hq : (0 : ℕ) = q at h0
  induction h0 generalizing s₁ s₂ with
  | pure a m => rfl
  | liftBind req cont m hcont ih =>
    rcases req with k | e
    · simp only [Sum.elim_inl, Nat.add_zero] at hq
      rw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_call, Machine.runFrom_call]
      change Prod.fst <$>
          ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s₁ >>=
            fun x => M₁.runFrom (cont x.1) x.2) =
        Prod.fst <$>
          ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s₂ >>=
            fun x => M₂.runFrom (cont x.1) x.2)
      simp only [StateT.run_lift, map_bind, bind_assoc, pure_bind]
      exact bind_congr fun r => ih r s₁ s₂ hq
    · simp only [Sum.elim_inr] at hq
      omega

private theorem fwtState_step_empty_eq (q : FwtQuery) :
    FwtState.step false q {} = FwtState.step true q {} := by
  cases q <;> simp [FwtState.step, insertTableIfAbsent]

private theorem fwtDummyStep_empty_eq {n : ℕ} (C : Finset (Fin n))
    (q : (Fin n × FwtQuery) ⊕ RoutedNetQ n FwtQuery FwtQuery) :
    fwtDummyStep false C q {} = fwtDummyStep true C q {} := by
  rcases q with ⟨i, fq⟩ | ⟨⟨i, fq⟩ | bq⟩
  · by_cases hi : i ∈ C <;> simp [fwtDummyStep, hi, fwtState_step_empty_eq]
  · by_cases hi : i ∈ C <;> simp [fwtDummyStep, hi, fwtState_step_empty_eq]
  · simp [fwtDummyStep, fwtState_step_empty_eq]

private theorem execMachine_fwt_dummy_handle_empty_eq (n : ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × FwtQuery) ⊕ RoutedNetQ n FwtQuery FwtQuery) :
    ((execMachine (fwt n false).toProtocol (dummyAdversary n _ _) κ C).handle q).run
        (PUnit.unit, ({} : FwtState)) =
      ((execMachine (fwt n true).toProtocol (dummyAdversary n _ _) κ C).handle q).run
        (PUnit.unit, ({} : FwtState)) := by
  rw [execMachine_fwt_dummy_handle_run, execMachine_fwt_dummy_handle_run, fwtDummyStep_empty_eq]

private theorem runFrom_fwt_fst_eq_of_isQueryBounded_one {α : Type} (n : ℕ) (κ : ℕ)
    (C : Finset (Fin n))
    {prog : ProbOracleComp (execSpec n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply)) α}
    (h1 : prog.IsQueryBounded 1) :
    Prod.fst <$> (execMachine (fwt n false).toProtocol (dummyAdversary n _ _) κ C).runFrom
        prog (PUnit.unit, ({} : FwtState)) =
      Prod.fst <$> (execMachine (fwt n true).toProtocol (dummyAdversary n _ _) κ C).runFrom
        prog (PUnit.unit, ({} : FwtState)) := by
  generalize hq : (1 : ℕ) = q at h1
  induction h1 with
  | pure a m => rfl
  | liftBind req cont m hcont ih =>
    rcases req with k | e
    · simp only [Sum.elim_inl, Nat.add_zero] at hq
      erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_call]
      change Prod.fst <$>
          ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run
              (PUnit.unit, ({} : FwtState)) >>=
            fun x => _) =
        Prod.fst <$>
          ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run
              (PUnit.unit, ({} : FwtState)) >>=
            fun x => _)
      simp only [StateT.run_lift, map_bind, bind_assoc, pure_bind]
      exact bind_congr fun r => ih r hq
    · simp only [Sum.elim_inr] at hq
      have hm : m = 0 := by omega
      subst hm
      erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_call, Machine.runFrom_call,
        map_bind, map_bind]
      have hstep := execMachine_fwt_dummy_handle_empty_eq n κ C e
      change (((execMachine (fwt n false).toProtocol (dummyAdversary n _ _) κ C).handle e).run
          (PUnit.unit, ({} : FwtState)) >>= _) =
        (((execMachine (fwt n true).toProtocol (dummyAdversary n _ _) κ C).handle e).run
          (PUnit.unit, ({} : FwtState)) >>= _)
      rw [hstep]
      exact bind_congr fun x =>
        runFrom_fst_eq_of_isQueryBounded_zero
          (execMachine (fwt n false).toProtocol (dummyAdversary n _ _) κ C)
          (execMachine (fwt n true).toProtocol (dummyAdversary n _ _) κ C)
          x.2 x.2 (hcont x.1)

/-- Against any `≤ 1`-query environment behind `dummyAdversary`, first-write-wins (`overwrite =
false`) and mutable overwrite (`overwrite = true`) from an empty table have identical output
distributions, for all `n : ℕ` and `C : Finset (Fin n)`. -/
theorem fwtModeGame_oneQuery_eq (n : ℕ) (C : Finset (Fin n)) (z : List Bool)
    (Z : ℕ → List Bool → ProbOracleComp (execSpec n FwtQuery FwtReply
      (RoutedNetQ n FwtQuery FwtQuery) (RoutedNetR FwtReply FwtReply)) Bool)
    (κ : ℕ) (hOne : (Z κ z).IsQueryBounded 1) :
    fwtModeGame n false C (dummyAdversary n _ _) z Z κ =
      fwtModeGame n true C (dummyAdversary n _ _) z Z κ := by
  dsimp only [fwtModeGame, exec]
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  dsimp only [execMachine, Machine.comp, corruptRouter, fwt, IdealFunctionality.toProtocol,
    liftAdversary, Machine.liftRight, dummyAdversary, Machine.id]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  rw [← Machine.closeEval_map, ← Machine.closeEval_map]
  exact congrArg Machine.closeEval (runFrom_fwt_fst_eq_of_isQueryBounded_one n κ C hOne)

/-- **Concrete `0`-error `≤ 1`-query threshold (`fwtModeGame`).** Every resource predicate `Within`
whose admitted environments make at most `1` oracle query has distinguishing advantage `0` between
first-write-wins and mutable overwrite, across all `n : ℕ`, `C : Finset (Fin n)`, and
`{Resource : Type*}`. -/
theorem fwtMode_oneQuery_indistinguishableWithin {Resource : Type*} (n : ℕ) (C : Finset (Fin n))
    (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (execSpec n FwtQuery FwtReply
        (RoutedNetQ n FwtQuery FwtQuery) (RoutedNetR FwtReply FwtReply)) Bool) → Prop)
    (hOne : ∀ κ r Z, Within κ r Z → (Z κ z).IsQueryBounded 1) :
    Game.IndistinguishableWithin
      (fwtModeGame n false C (dummyAdversary n _ _) z)
      (fwtModeGame n true C (dummyAdversary n _ _) z)
      Within (fun _ _ => 0) :=
  fun κ r Z hZ => by
    dsimp only
    rw [fwtModeGame_oneQuery_eq n C z Z κ (hOne κ r Z hZ), Game.advantage_self]

/-- `2`-query distinguisher between first-write-wins and mutable overwrite: writes `(k, v₀)`, then
writes `(k, v₁)`, and outputs whether the second write was accepted. -/
@[expose] def fwtOverwriteDistinguishAttack (n : ℕ) (k v₀ v₁ : List Bool) :
    ℕ → List Bool →
      ProbOracleComp (execSpec n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply)) Bool :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.write k v₀))
    let r ← queryAdv (.inr (.write k v₁))
    pure (decide (r = .inr (.wrote true)))

/-- `fwtOverwriteDistinguishAttack` makes at most `2` oracle queries. -/
theorem fwtOverwriteDistinguishAttack_isQueryBounded (n : ℕ) (k v₀ v₁ : List Bool) (κ : ℕ)
    (z : List Bool) :
    (fwtOverwriteDistinguishAttack n k v₀ v₁ κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- At `2` queries, `fwtOverwriteDistinguishAttack` achieves exact advantage `1` between
first-write-wins (`overwrite = false`) and mutable overwrite (`overwrite = true`), for all `n : ℕ`,
`C : Finset (Fin n)`, and keys/values (combine with `Game.IndistinguishableWithin.not_of_lt` to
refute any bound `< 1`). -/
theorem advantage_fwtOverwriteDistinguishAttack_eq_one (n : ℕ) (C : Finset (Fin n))
    (k v₀ v₁ z : List Bool) (κ : ℕ) :
    Game.advantage
      (fwtModeGame n false C (dummyAdversary n _ _) z
        (fwtOverwriteDistinguishAttack n k v₀ v₁) κ)
      (fwtModeGame n true C (dummyAdversary n _ _) z
        (fwtOverwriteDistinguishAttack n k v₀ v₁) κ) = 1 := by
  have heval : ∀ b : Bool,
      fwtModeGame n b C (dummyAdversary n _ _) z
        (fwtOverwriteDistinguishAttack n k v₀ v₁) κ = PMF.pure b := by
    intro b
    dsimp only [fwtModeGame, exec]
    rw [Machine.eval_run_eq_bind_closeEval]
    dsimp only [execMachine, Machine.comp, corruptRouter, fwt, IdealFunctionality.toProtocol,
      liftAdversary, Machine.liftRight, dummyAdversary, Machine.id]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    dsimp only [fwtOverwriteDistinguishAttack]
    erw [closeEval_execMachine_dummy_backdoor (fwt n b) (FwtState.step b)
      (fun _ _ => rfl) κ C (.write k v₀) {}]
    erw [closeEval_execMachine_dummy_backdoor (fwt n b) (FwtState.step b)
      (fun _ _ => rfl) κ C (.write k v₁)]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    cases b <;> simp [FwtState.step, insertTableIfAbsent]
  rw [heval false, heval true]
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

end Cslib.Crypto.Protocols.UC
