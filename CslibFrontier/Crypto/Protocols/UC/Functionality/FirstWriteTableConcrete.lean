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
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete UC Security, Query-Budget Bounds, and Overwrite Separations for `insertTableIfAbsent`

This module provides **original library characterizations** (no cited theorem) over
`Game.SuccWithin`, `Game.IndistinguishableWithin`, and `ProbOracleComp.IsQueryBounded` for the
first-write-wins association table `insertTableIfAbsent`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/FirstWriteTable.lean`, authored by Karn Seth),
in the **statistical, unbounded-local-computation, call-bounded UC port model**
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, `#6043`, `#11047`):

1. **Multi-step table laws (`insertTableAll`):** off-key preservation, distinct-key lookup
   commutativity, and multi-step immutability and linear length growth across arbitrary write
   sequences.
2. **Ideal first-write-wins table functionality & query-budget table growth (`fwt`):** an `n`-party
   ideal functionality exposing `FwtQuery.write` and `FwtQuery.read` on both party and backdoor
   ports, with a concrete `s'.table.length ≤ s.table.length + q` table-size bound for every
   `q`-query program run against `corruptRouter C ((fwt n overwrite).toProtocol κ C)` across all
   `n : ℕ` and `C : Finset (Fin n)`.
3. **First-write binding / immutability (`fwtBind`, `fwtBindGame`, `fwtBind_succWithin`):** passive
   monitoring of `fwt` against a first-write snapshot proves `Game.SuccWithin` error `0` across all
   `n : ℕ`, static corruption sets `C : Finset (Fin n)`, adversaries `A`, `{Resource : Type*}`, and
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
   across all `n` and `C` (`fwtMode_oneQuery_indistinguishableWithin`)—necessarily restricted to
   `dummyAdversary`, since an adversary making two network calls per environment query separates the
   two modes in one environment query—while the `2`-query distinguisher
   `fwtOverwriteDistinguishAttack` achieves exact advantage `1`
   (`advantage_fwtOverwriteDistinguishAttack_eq_one`), combinable with
   `Game.IndistinguishableWithin.not_of_lt`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.insertTableAll`: fold of `insertTableIfAbsent` over a list of entries.
* `Cslib.Crypto.Protocols.UC.FwtQuery`, `Cslib.Crypto.Protocols.UC.FwtReply`,
  `Cslib.Crypto.Protocols.UC.FwtState`, `Cslib.Crypto.Protocols.UC.FwtState.step`,
  `Cslib.Crypto.Protocols.UC.fwt`: ideal `n`-party first-write-wins (and mutable overwrite) table
  functionality.
* `Cslib.Crypto.Protocols.UC.FwtBindState`, `Cslib.Crypto.Protocols.UC.FwtBindState.step`,
  `Cslib.Crypto.Protocols.UC.fwtBind`, `Cslib.Crypto.Protocols.UC.fwtBindGame`: monitored
  binding/immutability functionality and game.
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
open scoped NNReal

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

/-- Concrete query-budget table growth bound: starting from `s`, every supported execution of a
`q`-query program against `corruptRouter C ((fwt n overwrite).toProtocol κ C)` produces a final
table of length at most `s.table.length + q`, for all `n : ℕ` and `C : Finset (Fin n)`. -/
theorem fwt_table_length_le_of_isQueryBounded {α : Type} (n : ℕ) (overwrite : Bool) (κ : ℕ)
    (C : Finset (Fin n)) (s : FwtState) {q : ℕ}
    {prog : ProbOracleComp (execSpec n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply)) α}
    (hq : prog.IsQueryBounded q)
    {a : α} {s' : FwtState}
    (hres : (a, s') ∈ (Machine.closeEval
      ((corruptRouter C ((fwt n overwrite).toProtocol κ C)).runFrom prog s)).support) :
    s'.table.length ≤ s.table.length + q := by
  let M := corruptRouter C ((fwt n overwrite).toProtocol κ C)
  change (a, s') ∈ (Machine.closeEval (M.runFrom prog s)).support at hres
  induction hq generalizing s with
  | pure b m =>
    uc_norm at hres
    supp_cases hres
    exact Nat.le_add_right _ _
  | liftBind req cont m hcont ih =>
    rcases req with k | e
    · change (a, s') ∈ (Machine.closeEval
        (M.runFrom (OracleComp.query (.inl k) >>= cont) s)).support at hres
      rw [← ProbOracleComp.sample_unifFin k] at hres
      uc_norm at hres
      supp_cases hres with ⟨r, htail⟩
      simpa only [Sum.elim_inl, Nat.add_zero] using ih r s htail
    · change (a, s') ∈ (Machine.closeEval
        (M.runFrom (ProbOracleComp.query e >>= cont) s)).support at hres
      uc_norm at hres
      supp_cases hres with ⟨⟨r, st⟩, hstep, htail⟩
      have hl := (fwt n overwrite).corruptRouter_handle_inl_run_pure κ C
        (onIn := fun _ fq s =>
          (some (FwtState.step overwrite fq s).1, (FwtState.step overwrite fq s).2))
        (fun _ _ _ => rfl)
      have hr := (fwt n overwrite).corruptRouter_handle_inr_run_pure κ C
        (onIn := fun _ fq s =>
          (some (FwtState.step overwrite fq s).1, (FwtState.step overwrite fq s).2))
        (onBack := FwtState.step overwrite) (fun _ _ _ => rfl) (fun _ _ => rfl)
      have hr_inl := fun i fq (s : FwtState) =>
        (hr (.inl (i, fq)) s).trans (congrArg pure (routedPure_inl C _ _ i fq s))
      have hr_inr := fun bq (s : FwtState) =>
        (hr (.inr bq) s).trans (congrArg pure (routedPure_inr C _ _ bq s))
      have hfin : ∀ (p : protocolSpec n FwtQuery FwtReply
            (RoutedNetQ n FwtQuery FwtQuery) (RoutedNetR FwtReply FwtReply) e × FwtState),
          ((corruptRouter C ((fwt n overwrite).toProtocol κ C)).handle e).run s = pure p →
          p.2.table.length ≤ s.table.length + 1 → st.table.length ≤ s.table.length + 1 := by
        intro p hp hle
        dsimp only [M] at hstep
        rw [hp] at hstep
        uc_norm at hstep
        rw [show st = p.2 from congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hstep)]
        exact hle
      have hlen : st.table.length ≤ s.table.length + 1 := by
        rcases e with ⟨i, fq⟩ | ⟨⟨i, fq⟩ | bq⟩
        · by_cases hi : i ∈ C
          · refine hfin (none, s) ?_ (Nat.le_succ _)
            uc_norm [hl i fq s, hi, ite_true, ite_false]
          · refine hfin (some (FwtState.step overwrite fq s).1, (FwtState.step overwrite fq s).2)
              ?_ (fwtState_step_length_le overwrite fq s)
            uc_norm [hl i fq s, hi, ite_true, ite_false]
        · by_cases hi : i ∈ C
          · refine hfin (Sum.inl (some (FwtState.step overwrite fq s).1),
                (FwtState.step overwrite fq s).2) ?_ (fwtState_step_length_le overwrite fq s)
            uc_norm [hr_inl i fq s, hi, ite_true, ite_false]
          · refine hfin (Sum.inl none, s) ?_ (Nat.le_succ _)
            uc_norm [hr_inl i fq s, hi, ite_true, ite_false]
        · exact hfin (Sum.inr (FwtState.step overwrite bq s).1, (FwtState.step overwrite bq s).2)
            (hr_inr bq s) (fwtState_step_length_le overwrite bq s)
      have hsub := ih r st htail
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

/-- Concrete first-write binding/immutability game: outputs `true` iff any bound key's lookup
contradicted its first recorded value during the execution. -/
@[expose] noncomputable def fwtBindGame (n : ℕ) (overwrite : Bool) (C : Finset (Fin n))
    {AdvQ AdvR : Type} (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR)
    (z : List Bool) (Z : Environment n FwtQuery FwtReply AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine (fwtBind n overwrite).toProtocol A κ C
  ProbComp.eval do
    let st₀ ← M.init
    let res ← Machine.closeProgram (M.runFrom (Z κ z) st₀)
    pure ((FwtBindState.bad ∘ Prod.snd ∘ Prod.snd) res)

private def FwtBindInv (s : FwtBindState) : Prop :=
  s.table = s.snapshot ∧ s.bad = false

private theorem fwtBindInv_step (q : FwtQuery) {s : FwtBindState} (hs : FwtBindInv s) :
    FwtBindInv (FwtBindState.step false q s).2 := by
  obtain ⟨tbl, snap, bad⟩ := s
  obtain ⟨htbl, hbad⟩ := hs
  dsimp only at htbl hbad
  subst htbl hbad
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

/-- For every `n : ℕ`, static corruption set `C`, adversary `A`, auxiliary string `z`, and
environment `Z`, `fwtBindGame n false C A z Z κ` evaluates to `PMF.pure false`. -/
theorem fwtBindGame_eq_pure_false (n : ℕ) (C : Finset (Fin n)) {AdvQ AdvR : Type}
    (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR) (z : List Bool)
    (Z : Environment n FwtQuery FwtReply AdvQ AdvR) (κ : ℕ) :
    fwtBindGame n false C A z Z κ = PMF.pure false := by
  have hrun : ∀ sA₀ (res : Bool × (execMachine (fwtBind n false).toProtocol A κ C).State),
      res ∈ (Machine.closeEval
        ((execMachine (fwtBind n false).toProtocol A κ C).runFrom
          (Z κ z) (sA₀, ({} : FwtBindState)))).support →
      res.2.2.bad = false := by
    intro sA₀ res hres
    refine (execMachine_invariant_of_mem_support_runFrom (fwtBind n false).toProtocol A κ C
      (fun a b => FwtBindInv a → FwtBindInv b) (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
      (fun q₀ s₀ r₀ hr₀ => ?_) (Z κ z) (sA₀, ({} : FwtBindState)) hres
      ⟨rfl, rfl⟩).2
    rcases q₀ with ⟨_, q⟩ | q <;>
      uc_norm [fwtBind, IdealFunctionality.toProtocol, StateT.run] at hr₀ <;>
      supp_cases hr₀ <;>
      exact fun h => fwtBindInv_step q h
  uc_norm [fwtBindGame, execMachine, Machine.comp, corruptRouter, liftAdversary,
    Machine.liftRight, fwtBind, IdealFunctionality.toProtocol]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun sA₀ _ => ?_
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun res hres => ?_
  have hbad := hrun sA₀ res hres
  rcases res with ⟨_, _, sP⟩
  exact congrArg PMF.pure hbad

/-- **Concrete `0`-error first-write immutability (`fwtBind`).** Holds for every `n : ℕ`, static
corruption set `C : Finset (Fin n)`, adversary `A`, `z`, `{Resource : Type*}`, and `Within`. -/
theorem fwtBind_succWithin {Resource : Type*} (n : ℕ) (C : Finset (Fin n)) {AdvQ AdvR : Type}
    (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR) (z : List Bool)
    (Within : ℕ → Resource → Environment n FwtQuery FwtReply AdvQ AdvR → Prop) :
    Game.SuccWithin (fwtBindGame n false C A z) Within (fun _ _ => 0) :=
  fun κ _ Z _ => by simp [fwtBindGame_eq_pure_false, Game.succProbability]

/-- `2`-query environment breaking `fwtBind n true` by writing `(k, v₀)` then `(k, v₁)` on the
backdoor port. -/
@[expose] def fwtOverwriteBindAttack (n : ℕ) (k v₀ v₁ : List Bool) :
    Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.write k v₀))
    let _ ← queryAdv (.inr (.write k v₁))
    pure true

/-- `fwtOverwriteBindAttack` makes at most `2` oracle queries. -/
theorem fwtOverwriteBindAttack_isQueryBounded (n : ℕ) (k v₀ v₁ : List Bool) (κ : ℕ)
    (aux : List Bool) :
    (fwtOverwriteBindAttack n k v₀ v₁ κ aux).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Against mutable overwrite (`fwtBind n true`), `fwtOverwriteBindAttack` raises `bad = true` with
exact probability `1` whenever `v₀ ≠ v₁`, for all `n : ℕ` and `C : Finset (Fin n)`. -/
theorem succProbability_fwtOverwriteBindAttack_eq_one (n : ℕ) (C : Finset (Fin n))
    {k v₀ v₁ : List Bool} (hne : v₀ ≠ v₁) (z : List Bool) (κ : ℕ) :
    Game.succProbability (fwtBindGame n true C (dummyAdversary n _ _) z
      (fwtOverwriteBindAttack n k v₀ v₁) κ) = 1 := by
  let M := execMachine (fwtBind n true).toProtocol (dummyAdversary n _ _) κ C
  let s₀ : M.State := (PUnit.unit, {})
  let s₁ : M.State := (PUnit.unit, (FwtBindState.step true (.write k v₀) {}).2)
  let s₂ : M.State := (PUnit.unit, (FwtBindState.step true (.write k v₁) s₁.2).2)
  have hinit : M.init = pure s₀ := by
    simp [M, s₀, execMachine, Machine.comp, liftAdversary, Machine.liftRight, dummyAdversary,
      Machine.id, corruptRouter, fwtBind, IdealFunctionality.toProtocol]
  have hstep (q : FwtQuery) (s : FwtBindState) :
      (Machine.closeProgram ((M.handle (.inr (.inr q))).run (PUnit.unit, s))).eval =
        PMF.pure (.inr (FwtBindState.step true q s).1,
          (PUnit.unit, (FwtBindState.step true q s).2)) := by
    uc_norm [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, dummyAdversary,
      Machine.id, corruptRouter, routeNet, fwtBind, IdealFunctionality.toProtocol, StateT.lift,
      StateT.run, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  have hstep0 : (Machine.closeProgram ((M.handle (.inr (.inr (.write k v₀)))).run s₀)).eval =
      PMF.pure (.inr (FwtBindState.step true (.write k v₀) {}).1, s₁) := hstep (.write k v₀) {}
  have hstep1 : (Machine.closeProgram ((M.handle (.inr (.inr (.write k v₁)))).run s₁)).eval =
      PMF.pure (.inr (FwtBindState.step true (.write k v₁) s₁.2).1, s₂) :=
    hstep (.write k v₁) s₁.2
  have hgame : fwtBindGame n true C (dummyAdversary n _ _) z
      (fwtOverwriteBindAttack n k v₀ v₁) κ = PMF.pure true := by
    change ProbComp.eval (do
      let st₀ ← M.init
      let (_, _, sP) ← Machine.closeProgram
        (M.runFrom (fwtOverwriteBindAttack n k v₀ v₁ κ z) st₀)
      pure sP.bad) = PMF.pure true
    uc_norm [hinit, fwtOverwriteBindAttack, queryAdv]
    rw [hstep0, PMF.pure_bind]
    dsimp only
    rw [hstep1, PMF.pure_bind]
    simp [s₁, s₂, FwtBindState.step, insertTableIfAbsent, Ne.symm hne]
  simp [hgame, Game.succProbability]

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

/-- When `read kStar` is masked, pre-binding `kStar` to `v₀` vs `v₁` produces identical
distributions for every `n : ℕ`, static corruption set `C`, adversary `A`, and environment `Z`. -/
theorem fwtKeyIsoGame_eq {n : ℕ} {AdvQ AdvR : Type} (kStar v₀ v₁ : List Bool)
    (C : Finset (Fin n)) (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR)
    (z : List Bool) (Z : Environment n FwtQuery FwtReply AdvQ AdvR) (κ : ℕ) :
    fwtKeyIsoGame true kStar v₀ v₁ false C A z Z κ =
      fwtKeyIsoGame true kStar v₀ v₁ true C A z Z κ := by
  simp only [fwtKeyIsoGame, Bool.false_eq_true, ↓reduceIte]
  congr 1
  rw [exec_eq_exec_dummy (fwtPreloaded n true kStar v₀).toProtocol,
    exec_eq_exec_dummy (fwtPreloaded n true kStar v₁).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, fwtPreloaded,
    corruptRouter, ProbOracleComp.sample_pure, pure_bind]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  refine Machine.runFrom_intertwine
    (corruptRouter C ((fwtPreloaded n true kStar v₀).toProtocol κ C))
    (corruptRouter C ((fwtPreloaded n true kStar v₁).toProtocol κ C))
    (fun _ => True) (FwtKeyEquiv kStar) (absorbAdversary C A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (p := Sum.elim (fun _ => True) (fun _ => True))
      (fun q => by cases q <;> trivial) _)
    _ _ ⟨by simp, fun k hk => by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hk]⟩
    _ _ (fun _ _ _ _ => rfl) fun q a₁ a₂ k₀ k₁ _ ha hk => ?_
  have step : ∀ (m₀ : ProbOracleComp OracleSpec.empty _) (m₁ : ProbOracleComp OracleSpec.empty _)
      (p₀ p₁ : _ × FwtState), m₀ = pure p₀ → m₁ = pure p₁ →
      p₀.1 = p₁.1 ∧ FwtKeyEquiv kStar p₀.2 p₁.2 → (m₀ >>= k₀) = (m₁ >>= k₁) := by
    rintro _ _ ⟨r, a⟩ ⟨_, b⟩ rfl rfl ⟨rfl, hab⟩
    exact (pure_bind _ _).trans ((hk r a b hab).trans (pure_bind _ _).symm)
  have hl := fun v => (fwtPreloaded n true kStar v).corruptRouter_handle_inl_run_pure κ C
    (onIn := fun _ q s => Prod.map some id (FwtState.maskedStep kStar q s)) fun _ _ _ => rfl
  have hr := fun v => (fwtPreloaded n true kStar v).corruptRouter_handle_inr_run_pure κ C
    (onIn := fun _ q s => Prod.map some id (FwtState.maskedStep kStar q s))
    (onBack := FwtState.maskedStep kStar) (fun _ _ _ => rfl) fun _ _ => rfl
  rcases q with ⟨i, fq⟩ | ⟨⟨i, fq⟩ | bq⟩
  · refine step _ _ _ _ (hl v₀ i fq a₁) (hl v₁ i fq a₂) ?_
    by_cases hi : i ∈ C
    · simp [hi, ha]
    · simp only [hi, ↓reduceIte, Prod.map, id]
      have hm := fwtKeyEquiv_maskedStep kStar fq ha
      exact ⟨congrArg some hm.1, hm.2⟩
  · refine step _ _ _ _
      ((hr v₀ (.inl (i, fq)) a₁).trans (congrArg pure (routedPure_inl C _ _ i fq a₁)))
      ((hr v₁ (.inl (i, fq)) a₂).trans (congrArg pure (routedPure_inl C _ _ i fq a₂))) ?_
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, Prod.map, id, Sum.inl.injEq]
      have hm := fwtKeyEquiv_maskedStep kStar fq ha
      exact ⟨congrArg some hm.1, hm.2⟩
    · simp [hi, ha]
  · refine step _ _ _ _
      ((hr v₀ (.inr bq) a₁).trans (congrArg pure (routedPure_inr C _ _ bq a₁)))
      ((hr v₁ (.inr bq) a₂).trans (congrArg pure (routedPure_inr C _ _ bq a₂))) ?_
    have hm := fwtKeyEquiv_maskedStep kStar bq ha
    exact ⟨congrArg Sum.inr hm.1, hm.2⟩

/-- **Concrete `0`-error key-isolation non-interference (`fwtKeyIsoGame`).** Holds across all
`n : ℕ`, `C : Finset (Fin n)`, adversaries `A`, `{Resource : Type*}`, and `Within`. -/
theorem fwtKeyIso_indistinguishableWithin {Resource : Type*} {n : ℕ} {AdvQ AdvR : Type}
    (kStar v₀ v₁ : List Bool) (C : Finset (Fin n))
    (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR) (z : List Bool)
    (Within : ℕ → Resource → Environment n FwtQuery FwtReply AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fwtKeyIsoGame true kStar v₀ v₁ false C A z)
      (fwtKeyIsoGame true kStar v₀ v₁ true C A z)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [fwtKeyIsoGame_eq kStar v₀ v₁ C A z Z κ, Game.advantage_self]

/-- `1`-query environment reading `kStar` via the backdoor and checking whether it equals `v₁`. -/
@[expose] def fwtReadKeyAttack (n : ℕ) (kStar v₁ : List Bool) :
    Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) :=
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
    rw [fwtKeyIsoGame, exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [fwtReadKeyAttack, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol,
      fwtPreloaded, StateT.run, FwtState.step]
    cases b <;> simp [hne]
  rw [heval false, heval true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

/-! ### 5. Sharp `q ≤ 1` vs `q = 2` first-write-wins vs mutable-overwrite threshold -/

/-- Mode-comparison game starting from an empty table (`table = []`): compares first-write-wins
(`overwrite = false`) against mutable overwrite (`overwrite = true`). -/
@[expose] noncomputable def fwtModeGame (n : ℕ) (overwrite : Bool) (C : Finset (Fin n))
    {AdvQ AdvR : Type} (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR)
    (z : List Bool) (Z : Environment n FwtQuery FwtReply AdvQ AdvR) (κ : ℕ) : Game :=
  (exec (fwt n overwrite).toProtocol A C Z κ z).eval

private noncomputable def fwtCloseOracle (n : ℕ) (b : Bool) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × FwtQuery) ⊕ RoutedNetQ n FwtQuery FwtQuery) (t : FwtState) :
    PMF (execSpec n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) q × FwtState) :=
  Machine.closeEval (((corruptRouter C ((fwt n b).toProtocol κ C)).handle q).run t)

private theorem fwtCloseOracle_empty_eq (n κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × FwtQuery) ⊕ RoutedNetQ n FwtQuery FwtQuery) :
    fwtCloseOracle n false κ C q {} = fwtCloseOracle n true κ C q {} := by
  have hstep : ∀ fq : FwtQuery, FwtState.step false fq {} = FwtState.step true fq {} :=
    fun fq => by cases fq <;> simp [FwtState.step, insertTableIfAbsent]
  rcases q with ⟨i, fq⟩ | ⟨⟨i, fq⟩ | bq⟩
  · by_cases hi : i ∈ C <;>
      uc_norm [fwtCloseOracle, corruptRouter, IdealFunctionality.toProtocol, fwt, hi, hstep]
  · by_cases hi : i ∈ C <;>
      uc_norm [fwtCloseOracle, corruptRouter, routeNet, IdealFunctionality.toProtocol, fwt, hi,
        hstep]
  · uc_norm [fwtCloseOracle, corruptRouter, routeNet, IdealFunctionality.toProtocol, fwt, hstep]

private theorem runWith_fwtCloseOracle_fst_eq_of_isQueryBounded_one {α : Type} (n κ : ℕ)
    (C : Finset (Fin n))
    {prog : ProbOracleComp (execSpec n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply)) α}
    (h1 : prog.IsQueryBounded 1) :
    (ProbOracleComp.runWith (fwtCloseOracle n false κ C) prog {}).map Prod.fst =
      (ProbOracleComp.runWith (fwtCloseOracle n true κ C) prog {}).map Prod.fst := by
  generalize hq : (1 : ℕ) = q at h1
  induction h1 with
  | pure a m => simp
  | liftBind req cont m hcont ih =>
    rcases req with k | e
    · simp only [Sum.elim_inl, Nat.add_zero] at hq
      change (ProbOracleComp.runWith _ (OracleComp.query (.inl k) >>= cont) _).map Prod.fst = _
      rw [← ProbOracleComp.sample_unifFin k, ProbOracleComp.runWith_sample_bind,
        ProbOracleComp.runWith_sample_bind, PMF.map_bind, PMF.map_bind]
      exact bind_congr fun r => ih r hq
    · simp only [Sum.elim_inr] at hq
      have hm : m = 0 := by omega
      subst hm
      change (ProbOracleComp.runWith (fwtCloseOracle n false κ C)
        (ProbOracleComp.query (spec := execSpec n FwtQuery FwtReply
          (RoutedNetQ n FwtQuery FwtQuery) (RoutedNetR FwtReply FwtReply)) e >>= cont)
        {}).map Prod.fst =
        (ProbOracleComp.runWith (fwtCloseOracle n true κ C)
        (ProbOracleComp.query (spec := execSpec n FwtQuery FwtReply
          (RoutedNetQ n FwtQuery FwtQuery) (RoutedNetR FwtReply FwtReply)) e >>= cont)
        {}).map Prod.fst
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_query, PMF.map_bind, PMF.map_bind, fwtCloseOracle_empty_eq]
      exact bind_congr fun (x : execSpec n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
          (RoutedNetR FwtReply FwtReply) e × FwtState) =>
        ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero _ _ (hcont x.1) x.2 x.2

/-- Against any `≤ 1`-query environment behind `dummyAdversary`, first-write-wins (`overwrite =
false`) and mutable overwrite (`overwrite = true`) from an empty table have identical output
distributions, for all `n : ℕ` and `C : Finset (Fin n)`. Holds specifically for `dummyAdversary`
because an unconstrained adversary can issue two network calls per environment query. -/
theorem fwtModeGame_oneQuery_eq (n : ℕ) (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply))
    (κ : ℕ) (hOne : (Z κ z).IsQueryBounded 1) :
    fwtModeGame n false C (dummyAdversary n _ _) z Z κ =
      fwtModeGame n true C (dummyAdversary n _ _) z Z κ := by
  let Mfalse := corruptRouter C ((fwt n false).toProtocol κ C)
  let Mtrue := corruptRouter C ((fwt n true).toProtocol κ C)
  let s₁ : Mfalse.State := ({} : FwtState)
  let s₂ : Mtrue.State := ({} : FwtState)
  have hinitF : Mfalse.init.eval = PMF.pure s₁ := rfl
  have hinitT : Mtrue.init.eval = PMF.pure s₂ := rfl
  rw [fwtModeGame, fwtModeGame, exec_dummyAdversary, exec_dummyAdversary]
  change (Mfalse.run (Z κ z)).eval = (Mtrue.run (Z κ z)).eval
  rw [Machine.eval_run_of_init_pure _ _ hinitF, Machine.eval_run_of_init_pure _ _ hinitT,
    Machine.closeEval_runFrom, Machine.closeEval_runFrom]
  exact runWith_fwtCloseOracle_fst_eq_of_isQueryBounded_one n κ C hOne

/-- **Concrete `0`-error `≤ 1`-query threshold (`fwtModeGame`).** Every resource predicate `Within`
whose admitted environments make at most `1` oracle query has distinguishing advantage `0` between
first-write-wins and mutable overwrite behind `dummyAdversary`, across all `n : ℕ`,
`C : Finset (Fin n)`, and `{Resource : Type*}`. -/
theorem fwtMode_oneQuery_indistinguishableWithin {Resource : Type*} (n : ℕ) (C : Finset (Fin n))
    (z : List Bool)
    (Within : ℕ → Resource →
      Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply) → Prop)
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
    Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) :=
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
    rw [fwtModeGame, exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [fwtOverwriteDistinguishAttack, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fwt, StateT.run, FwtState.step, insertTableIfAbsent]
    cases b <;> simp
  rw [heval false, heval true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

end Cslib.Crypto.Protocols.UC
