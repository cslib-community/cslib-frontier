/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.FirstWriteTable
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Call Budgets, Strict-PPT Certificates, Monotonicity, and Separations

This module provides **original library characterizations** (no cited theorem) for the shared
first-write-wins association table `insertTableIfAbsent`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/FirstWriteTable.lean`) in the
static-corruption, fixed-`n`-party, pull-port UC model (`#6043`, `#11047`):

1. **Table encodings, polytime computability, commutativity, and `FirstWriteRel` monotonicity:**
   - `encFirstWriteTable`, `length_insertTableIfAbsent_le`,
     `length_encFirstWriteTable_insertTableIfAbsent_le`, `computableInPolyTime_insertTableIfAbsent`:
     list-length (`+ 1`), additive bit-length (`≤ 4 * c.length + 2 * m.length + 5`), and
     multi-tape PTM polynomial-time bounds for `insertTableIfAbsent`.
   - `lookup_insertTableIfAbsent_comm_of_ne`: distinct-key insertions commute at every lookup key.
   - `FirstWriteRel` and its `corruptRouter`, `execMachine`, and `UC.compose` lifting lemmas
     (`corruptRouter_firstWriteRel_of_handle`, `execMachine_firstWriteRel_of_handle`,
     `execMachine_compose_firstWriteRel_of_handle`): any protocol preserving `FirstWriteRel` on
     each activation preserves every recorded binding across arbitrary adversaries, corruptions, and
     outer hybrid protocols `ρ`.
2. **Ideal functionality `fwt`, call budgets, strict PPT, and query-budget/runtime growth:**
   - `fwt n overwrite` packages `FwtQuery`/`FwtReply` on both party and backdoor ports with
     first-write-wins (`overwrite = false`) or mutable overwrite (`overwrite = true`), total
     word ports (`fwtInputPort`, `fwtPartyPort`, `fwtBackPort`), `0`-call activation budget
     (`fwt_isBounded`), uniform strict-PPT certificate (`fwt_isPPT` via
     `IdealFunctionality.IsPPT`), table-size bounds (`fwt_table_length_le_of_isQueryBounded`,
     `fwt_execMachine_table_length_le`, `fwt_lowerWith_table_length_le_of_withinEnvControlTime`),
     and multi-step monotonicity (`fwt_execMachine_firstWriteRel`, `fwt_compose_firstWriteRel`).
3. **Concrete `0`-error security, UC composition, and `Within`/`RuntimeBudget` separations:**
   - `fwtBind`, `exec_fwtBind_eq_fwt`, `fwtBindGame`, `fwtBind_succWithin`: passive-monitor
     faithfulness and unconditional `0`-error binding immutability over arbitrary `A`, `C`,
     `{Resource}`, and `Within`, paired with `2`-query `IsPPT` attack `fwtOverwriteBindAttack`
     against `overwrite = true`.
   - `fwtPreloaded`, `fwtKeyIsoGame`, `fwtKeyIso_indistinguishableWithin`, `fwtKeyIso_compose_eq`,
     `fwtKeyIso_compose_indistinguishableWithin`: unconditional `0`-error key isolation under
     `masked = true` (preserved verbatim under arbitrary `UC.compose ρ _`), paired with `1`-query
     `IsPPT` attack `fwtReadKeyAttack` against `masked = false`.
   - `fwtModeGame`, `fwtMode_oneQuery_indistinguishableWithin`: `≤ 1`-query indistinguishability
     between `overwrite = false` and `overwrite = true` behind `dummyAdversary`, paired with both a
     `2`-query `IsPPT` dummy-adversary separation (`fwtOverwriteDistinguishAttack`, refuting tighter
     `Game.IndistinguishableWithin` bounds under `WithinRuntime` via `not_fwtMode_withinRuntime`)
     and a `1`-query environment + `2`-call adversary separation (`fwtDoubleWriteEnv`,
     `fwtDoubleWriteAdv`) showing necessity of the `dummyAdversary` restriction.

## Scope and model conventions

All UC execution statements operate in this library's static-corruption, fixed-`n`-party, pull-only
port model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`). Call budgets
(`Machine.IsBounded`, `ProbOracleComp.IsQueryBounded`) bound oracle/coin calls with unbounded local
computation, whereas `computableInPolyTime_insertTableIfAbsent`, `fwt_isPPT`, and the `IsPPT`
/ `RuntimeBudget` sharpness results hold in the multi-tape PTM word model
(`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, `RuntimeConcrete.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.encFirstWriteTable`: framed word encoding for association tables.
* `Cslib.Crypto.Protocols.UC.FirstWriteRel`: reflexive, transitive first-write extension relation.
* `Cslib.Crypto.Protocols.UC.FwtQuery`, `Cslib.Crypto.Protocols.UC.FwtReply`,
  `Cslib.Crypto.Protocols.UC.FwtState`, `Cslib.Crypto.Protocols.UC.FwtState.step`,
  `Cslib.Crypto.Protocols.UC.fwt`: ideal `n`-party first-write-wins (and mutable overwrite) table.
* `Cslib.Crypto.Protocols.UC.fwtInputPort`, `Cslib.Crypto.Protocols.UC.fwtPartyPort`,
  `Cslib.Crypto.Protocols.UC.fwtBackPort`, `Cslib.Crypto.Protocols.UC.fwtIdealNetPort`: total word
  ports for `fwt`.
* `Cslib.Crypto.Protocols.UC.FwtBindState`, `Cslib.Crypto.Protocols.UC.FwtBindState.step`,
  `Cslib.Crypto.Protocols.UC.fwtBind`, `Cslib.Crypto.Protocols.UC.fwtBindGame`: monitored
  binding/immutability functionality and game.
* `Cslib.Crypto.Protocols.UC.FwtState.maskedStep`, `Cslib.Crypto.Protocols.UC.fwtPreloaded`,
  `Cslib.Crypto.Protocols.UC.fwtKeyIsoGame`, `Cslib.Crypto.Protocols.UC.fwtModeGame`: key-isolation
  and mode-comparison games.
* `Cslib.Crypto.Protocols.UC.fwtOverwriteBindAttack`,
  `Cslib.Crypto.Protocols.UC.fwtReadKeyAttack`,
  `Cslib.Crypto.Protocols.UC.fwtOverwriteDistinguishAttack`,
  `Cslib.Crypto.Protocols.UC.fwtDoubleWriteAdv`,
  `Cslib.Crypto.Protocols.UC.fwtDoubleWriteEnv`: explicit attack witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.length_insertTableIfAbsent_le`,
  `Cslib.Crypto.Protocols.UC.length_encFirstWriteTable_insertTableIfAbsent_le`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_insertTableIfAbsent`,
  `Cslib.Crypto.Protocols.UC.lookup_insertTableIfAbsent_comm_of_ne`: size, bit-length, polytime,
  and commutativity laws for `insertTableIfAbsent`.
* `Cslib.Crypto.Protocols.UC.corruptRouter_firstWriteRel_of_handle`,
  `Cslib.Crypto.Protocols.UC.execMachine_firstWriteRel_of_handle`,
  `Cslib.Crypto.Protocols.UC.execMachine_compose_firstWriteRel_of_handle`: multi-step
  `FirstWriteRel` monotonicity and `UC.compose` preservation helpers.
* `Cslib.Crypto.Protocols.UC.fwt_isBounded`, `Cslib.Crypto.Protocols.UC.fwt_isPPT`,
  `Cslib.Crypto.Protocols.UC.fwt_table_length_le_of_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.fwt_execMachine_table_length_le`,
  `Cslib.Crypto.Protocols.UC.fwt_lowerWith_table_length_le_of_withinEnvControlTime`,
  `Cslib.Crypto.Protocols.UC.fwt_execMachine_firstWriteRel`,
  `Cslib.Crypto.Protocols.UC.fwt_compose_firstWriteRel`: call-budget, strict-PPT, growth, and
  monotonicity certificates for `fwt`.
* `Cslib.Crypto.Protocols.UC.exec_fwtBind_eq_fwt`,
  `Cslib.Crypto.Protocols.UC.fwtBindGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fwtBind_succWithin`: passive-monitor faithfulness and unconditional
  `0`-error first-write immutability.
* `Cslib.Crypto.Protocols.UC.fwtKeyIsoGame_eq`,
  `Cslib.Crypto.Protocols.UC.fwtKeyIso_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.fwtKeyIso_compose_eq`,
  `Cslib.Crypto.Protocols.UC.fwtKeyIso_compose_indistinguishableWithin`: `0`-error key isolation
  and `UC.compose` preservation.
* `Cslib.Crypto.Protocols.UC.fwtModeGame_oneQuery_eq`,
  `Cslib.Crypto.Protocols.UC.fwtMode_oneQuery_indistinguishableWithin`: `≤ 1`-query mode
  indistinguishability behind `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.succProbability_fwtOverwriteBindAttack_eq_one`,
  `Cslib.Crypto.Protocols.UC.advantage_fwtReadKeyAttack_eq_one`,
  `Cslib.Crypto.Protocols.UC.advantage_fwtOverwriteDistinguishAttack_eq_one`,
  `Cslib.Crypto.Protocols.UC.not_fwtMode_withinRuntime`,
  `Cslib.Crypto.Protocols.UC.advantage_fwtDoubleWriteAdv_eq_one`: exact probability `1`
  separations and `WithinRuntime` sharpness witnesses.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions (all concrete bounds and separations below are original to this library).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM Computational
open scoped NNReal

/-! ### 1. Encodings, polytime computability, structural laws, and `FirstWriteRel` -/

/-- Wire encoding of a `List (List Bool × List Bool)` association table as a framed list of
framed `(ciphertext, plaintext)` bit-string pairs. -/
abbrev encFirstWriteTable : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

private theorem lookup_insertTableIfAbsent_ne (table : List (List Bool × List Bool))
    {c c' : List Bool} (h : c' ≠ c) (m : List Bool) :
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

/-- Each `insertTableIfAbsent` increases the `encFirstWriteTable` bit length by at most
`4 * c.length + 2 * m.length + 5` bits. -/
theorem length_encFirstWriteTable_insertTableIfAbsent_le
    (table : List (List Bool × List Bool)) (c m : List Bool) :
    (encFirstWriteTable (insertTableIfAbsent table c m)).length ≤
      (encFirstWriteTable table).length + (4 * c.length + 2 * m.length + 5) := by
  unfold insertTableIfAbsent
  split_ifs
  · omega
  · enc_len [encFirstWriteTable]

/-- First-write-wins table insertion `insertTableIfAbsent` is computable in polynomial time under
`encFirstWriteTable`. -/
theorem computableInPolyTime_insertTableIfAbsent :
    ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × (List Bool × List Bool) =>
        insertTableIfAbsent p.1 p.2.1 p.2.2)
      (encProd encFirstWriteTable (encProd encBits encBits)) encFirstWriteTable := by
  have _ := ComputableInPolyTime.listLookup encBits encBits
  realize_ppt [insertTableIfAbsent]

/-- Insertions at distinct keys `c₁ ≠ c₂` commute at every lookup key `c'`. -/
theorem lookup_insertTableIfAbsent_comm_of_ne (table : List (List Bool × List Bool))
    {c₁ c₂ : List Bool} (hne : c₁ ≠ c₂) (m₁ m₂ c' : List Bool) :
    (insertTableIfAbsent (insertTableIfAbsent table c₁ m₁) c₂ m₂).lookup c' =
      (insertTableIfAbsent (insertTableIfAbsent table c₂ m₂) c₁ m₁).lookup c' := by
  by_cases h1 : c' = c₁
  · subst h1
    rw [lookup_insertTableIfAbsent_ne _ hne, lookup_insertTableIfAbsent,
      lookup_insertTableIfAbsent, lookup_insertTableIfAbsent_ne _ hne]
  · by_cases h2 : c' = c₂
    · subst h2
      rw [lookup_insertTableIfAbsent, lookup_insertTableIfAbsent_ne _ (Ne.symm hne),
        lookup_insertTableIfAbsent_ne _ (Ne.symm hne), lookup_insertTableIfAbsent]
    · rw [lookup_insertTableIfAbsent_ne _ h2, lookup_insertTableIfAbsent_ne _ h1,
        lookup_insertTableIfAbsent_ne _ h1, lookup_insertTableIfAbsent_ne _ h2]

/-- Monotone first-write extension relation on association tables: every key-value binding present
in `t₁` remains bound to the same value in `t₂`. -/
@[expose] def FirstWriteRel (t₁ t₂ : List (List Bool × List Bool)) : Prop :=
  ∀ c m, t₁.lookup c = some m → t₂.lookup c = some m

namespace FirstWriteRel

/-- `FirstWriteRel` is reflexive. -/
theorem refl (t : List (List Bool × List Bool)) : FirstWriteRel t t :=
  fun _ _ h => h

/-- `FirstWriteRel` is transitive. -/
theorem trans {t₁ t₂ t₃ : List (List Bool × List Bool)}
    (h₁₂ : FirstWriteRel t₁ t₂) (h₂₃ : FirstWriteRel t₂ t₃) : FirstWriteRel t₁ t₃ :=
  fun c m h => h₂₃ c m (h₁₂ c m h)

/-- Single-step `insertTableIfAbsent` extends a table monotonically under `FirstWriteRel`. -/
theorem insertTableIfAbsent (t : List (List Bool × List Bool)) (c m : List Bool) :
    FirstWriteRel t (UC.insertTableIfAbsent t c m) :=
  fun _ _ h => lookup_insertTableIfAbsent_of_some h c m

/-- Iterated `insertTableIfAbsent` steps preserve `FirstWriteRel`. -/
theorem foldl_insertTableIfAbsent (t : List (List Bool × List Bool))
    (entries : List (List Bool × List Bool)) :
    FirstWriteRel t (entries.foldl (fun acc p => UC.insertTableIfAbsent acc p.1 p.2) t) := by
  induction entries generalizing t with
  | nil => exact refl t
  | cons hd tl ih => exact (insertTableIfAbsent t hd.1 hd.2).trans (ih _)

end FirstWriteRel

/-- Lifting single-step `FirstWriteRel` preservation of `(π κ C).handle` across any program
executed against `corruptRouter C (π κ C)`. -/
theorem corruptRouter_firstWriteRel_of_handle {n : ℕ} {In Out NetQ NetR α : Type}
    (π : Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (getTable : (π κ C).State → List (List Bool × List Bool))
    (hstep : ∀ q s r, r ∈ (Machine.closeEval (((π κ C).handle q).run s)).support →
      FirstWriteRel (getTable s) (getTable r.2))
    (prog : ProbOracleComp (execSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) α)
    (s₀ : (π κ C).State) {a : α} {s₁ : (π κ C).State}
    (hres : (a, s₁) ∈ (Machine.closeEval ((corruptRouter C (π κ C)).runFrom prog s₀)).support) :
    FirstWriteRel (getTable s₀) (getTable s₁) := by
  refine corruptRouter_invariant_of_mem_support_runFrom C (π κ C)
    (fun s s' => FirstWriteRel (getTable s) (getTable s'))
    (fun s => FirstWriteRel.refl (getTable s))
    (fun h₁₂ h₂₃ => h₁₂.trans h₂₃) hstep prog s₀ hres

/-- Lifting single-step `FirstWriteRel` preservation of `(π κ C).handle` across arbitrary
`execMachine π A κ C` executions. -/
theorem execMachine_firstWriteRel_of_handle {n : ℕ} {In Out NetQ NetR AdvQ AdvR α : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    (getTable : (π κ C).State → List (List Bool × List Bool))
    (hstep : ∀ q s r, r ∈ (Machine.closeEval (((π κ C).handle q).run s)).support →
      FirstWriteRel (getTable s) (getTable r.2))
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (st₀ : (execMachine π A κ C).State) {a : α} {st₁ : (execMachine π A κ C).State}
    (hres : (a, st₁) ∈
      (Machine.closeEval ((execMachine π A κ C).runFrom prog st₀)).support) :
    FirstWriteRel (getTable st₀.2) (getTable st₁.2) :=
  execMachine_invariant_of_mem_support_runFrom π A κ C
    (fun s s' => FirstWriteRel (getTable s) (getTable s'))
    (fun s => FirstWriteRel.refl (getTable s))
    (fun h₁₂ h₂₃ => h₁₂.trans h₂₃) hstep prog st₀ hres

/-- Composition monotonicity helper: if subroutine `(π κ C).handle` preserves `FirstWriteRel` on
`getTable`, then any outer hybrid protocol `ρ` composed with `π` (`UC.compose ρ π`) preserves
`FirstWriteRel` on the subroutine table across arbitrary `execMachine` executions. -/
theorem execMachine_compose_firstWriteRel_of_handle
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR AdvQ AdvR α : Type}
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ NR)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (getTable : (π κ C).State → List (List Bool × List Bool))
    (hstep : ∀ q s r, r ∈ (Machine.closeEval (((π κ C).handle q).run s)).support →
      FirstWriteRel (getTable s) (getTable r.2))
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (sA₀ : (A κ C).State) (sρ₀ : (ρ κ C).State) (sπ₀ : (π κ C).State)
    {a : α} {sA₁ : (A κ C).State} {sρ₁ : (ρ κ C).State} {sπ₁ : (π κ C).State}
    (hres : (a, (sA₁, sρ₁, sπ₁)) ∈
      (Machine.closeEval ((execMachine (UC.compose ρ π) A κ C).runFrom prog
        (sA₀, sρ₀, sπ₀))).support) :
    FirstWriteRel (getTable sπ₀) (getTable sπ₁) := by
  refine execMachine_firstWriteRel_of_handle (UC.compose ρ π) A κ C (fun s => getTable s.2)
    (fun q s r hr => ?_) prog (sA₀, sρ₀, sπ₀) hres
  rcases r with ⟨rOut, rρ, rπ⟩
  rcases q with ⟨i, x⟩ | ⟨oq | sq⟩ <;>
  · dsimp only [UC.compose, Machine.comp, hybridWrap, hybridWrapWith, StateT.run, StateT.lift] at hr
    rw [Machine.closeEval_map] at hr
    supp_cases hr with ⟨⟨⟨out, sρ'⟩, sπ'⟩, hsub, heq⟩
    have hsπ : rπ = sπ' := congrArg (Prod.snd ∘ Prod.snd) heq.symm
    rw [hsπ]
    exact corruptRouter_firstWriteRel_of_handle π κ C getTable hstep _ s.2 hsub

/-! ### 2. Ideal table functionality `fwt`, word ports, `IsPPT`, and call budgets -/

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

/-- `fwt` is purely deterministic and makes zero oracle calls per activation. -/
theorem fwt_isBounded (n : ℕ) (overwrite : Bool) (κ : ℕ) (C : Finset (Fin n)) :
    ((fwt n overwrite).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  cases q <;> exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)

/-! #### Total `WordPort` codecs and strict-PPT certificate (`fwt_isPPT`) -/

/-- Right-nested sum encoding of `FwtQuery` in constructor order. -/
dec_inductive encFwtQuery decFwtQuery fwtQueryEquiv : FwtQuery where
  | write : Decoder.bits, Decoder.bits
  | read : Decoder.bits

/-- Right-nested sum encoding of `FwtReply` in constructor order. -/
dec_inductive encFwtReply decFwtReply fwtReplyEquiv : FwtReply where
  | wrote : Decoder.bool
  | value : (Decoder.option Decoder.bits)

/-- Total single-party word port for `FwtQuery` / `FwtReply`. -/
def fwtInputPort : WordPort FwtQuery FwtReply :=
  .ofDecoder decFwtQuery decFwtReply

/-- Total `n`-party word port for `fwt` (requires `NeZero n`). -/
abbrev fwtPartyPort (n : ℕ) [NeZero n] : WordPort (Fin n × FwtQuery) (Option FwtReply) :=
  WordPort.party fwtInputPort

/-- Total backdoor word port for `fwt` (identical wire codec to `fwtInputPort`). -/
abbrev fwtBackPort : WordPort FwtQuery FwtReply :=
  fwtInputPort

/-- Routed ideal network word port for `fwt`. -/
abbrev fwtIdealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n FwtQuery FwtQuery) (RoutedNetR FwtReply FwtReply) :=
  WordPort.sum (fwtPartyPort n) fwtBackPort

private dec_structure encFwtState fwtStateDecoder : FwtState where
  table : (Decoder.list (Decoder.pair Decoder.bits Decoder.bits))

private def fwtStateCodec : WordCodec FwtState :=
  .ofDecoder fwtStateDecoder

private theorem length_decFwtQuery_write (req k v : List Bool)
    (h : decFwtQuery.decode req = .write k v) :
    k.length ≤ req.length ∧ v.length ≤ req.length := by
  dsimp only [decFwtQuery, Decoder.mapEquiv, Decoder.map, Decoder.sum, Decoder.pair,
    Decoder.bits] at h
  rw [Equiv.symm_apply_eq] at h
  split_ifs at h with h1
  · cases h
  · simp only [fwtQueryEquiv, Equiv.coe_fn_mk, encFwtQuery_toSum] at h
    rcases h with ⟨rfl, rfl⟩
    have hlen := length_undelimit_add_dropDelimited_le req.tail
    simp only [List.length_tail] at hlen
    exact ⟨by simpa only [id_eq] using show (undelimit req.tail).length ≤ req.length from by omega,
      by simpa only [id_eq] using show (dropDelimited req.tail).length ≤ req.length from by omega⟩

private theorem length_fwtPartyPort_write {n : ℕ} [NeZero n] (req : List Bool) (i : Fin n)
    (k v : List Bool) (h : (fwtPartyPort n).queryDecoder.decode req = (i, .write k v)) :
    k.length ≤ req.length ∧ v.length ≤ req.length := by
  dsimp only [fwtPartyPort, WordPort.party, WordPort.ofDecoder, fwtInputPort,
    Decoder.pair] at h
  have hd : decFwtQuery.decode (dropDelimited req) = .write k v := congrArg Prod.snd h
  obtain ⟨hk, hv⟩ := length_decFwtQuery_write (dropDelimited req) k v hd
  have hdrop := length_dropDelimited_le req
  exact ⟨hk.trans hdrop, hv.trans hdrop⟩

private theorem length_fwtState_step_le (overwrite : Bool) (req k v : List Bool) (s : FwtState)
    (hk : k.length ≤ req.length) (hv : v.length ≤ req.length) :
    (encFwtState (FwtState.step overwrite (.write k v) s).2).length ≤
      (encFwtState s).length + (6 * req.length + 5) := by
  cases overwrite
  · have hlen := length_encFirstWriteTable_insertTableIfAbsent_le s.table k v
    simp only [FwtState.step, Bool.false_eq_true, ↓reduceIte, encFwtState_apply,
      encFwtStateFields]
    dsimp only [encFirstWriteTable] at hlen
    omega
  · simp only [FwtState.step, ↓reduceIte]
    enc_len [encFwtState_apply, encFwtStateFields, encFirstWriteTable]

private theorem fwtState_step_poly (overwrite : Bool) :
    ComputableInPolyTime
      (fun p : FwtQuery × FwtState => FwtState.step overwrite p.1 p.2)
      (encProd encFwtQuery encFwtState) (encProd encFwtReply encFwtState) := by
  have _ : ComputableInPolyTime fwtQueryEquiv encFwtQuery
      (encSum (encProd encBits encBits) encBits) := ComputableInPolyTime.of_eq fun _ => rfl
  have _ : ComputableInPolyTime FwtReply.wrote encBool encFwtReply :=
    (ComputableInPolyTime.sumInl encBool (encSilentOption encBits)).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime FwtReply.value (encSilentOption encBits) encFwtReply :=
    (ComputableInPolyTime.sumInr encBool (encSilentOption encBits)).of_enc_eq fun _ => rfl
  have _ := ComputableInPolyTime.listLookup encBits encBits
  have _ := computableInPolyTime_insertTableIfAbsent
  have hmatch : ComputableInPolyTime
      (fun p : FwtQuery × FwtState =>
        match fwtQueryEquiv p.1 with
        | .inl kv =>
          if overwrite then (FwtReply.wrote true, { table := (kv.1, kv.2) :: p.2.table })
          else (FwtReply.wrote (p.2.table.lookup kv.1).isNone,
            { table := insertTableIfAbsent p.2.table kv.1 kv.2 })
        | .inr k => (FwtReply.value (p.2.table.lookup k), p.2))
      (encProd encFwtQuery encFwtState) (encProd encFwtReply encFwtState) := by
    cases overwrite <;> realize_ppt
  exact hmatch.of_enc_eq fun ⟨q, s⟩ => by cases q <;> cases overwrite <;> rfl

/-- `fwt n overwrite` is uniform strict PPT over `fwtPartyPort n` and `fwtBackPort` for every
`[NeZero n]` and `overwrite : Bool`. -/
theorem fwt_isPPT (n : ℕ) [NeZero n] (overwrite : Bool) :
    (fwt n overwrite).IsPPT (fwtPartyPort n) fwtBackPort := by
  have hinit : ComputableInPolyTime
      (fun _ : ℕ × Finset (Fin n) => encFwtState ({} : FwtState))
      (encProd encUnary (encFinite (Finset (Fin n)))) encBits := by realize_ppt
  have _ := fwtState_step_poly overwrite
  have _ := fwtStateDecoder.computableInPolyTime
  have hBackPoly : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let r := FwtState.step overwrite (fwtBackPort.queryDecoder.decode p.1)
          (fwtStateCodec.decode p.2)
        (fwtBackPort.reply r.1, fwtStateCodec.enc r.2))
      (encProd encBits encBits) (encProd encBits encBits) := by
    have _ := fwtBackPort.queryDecoder.computableInPolyTime
    realize_ppt [fwtBackPort, fwtInputPort, fwtStateCodec]
  have hInPoly : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let q := (fwtPartyPort n).queryDecoder.decode p.1
        let r := FwtState.step overwrite q.2 (fwtStateCodec.decode p.2)
        ((fwtPartyPort n).reply (some r.1), fwtStateCodec.enc r.2))
      (encProd encBits encBits) (encProd encBits encBits) := by
    have _ := (fwtPartyPort n).queryDecoder.computableInPolyTime
    have _ : ComputableInPolyTime (fun r : FwtReply => (some r : Option FwtReply))
        encFwtReply (encSilentOption encFwtReply) := by realize_ppt
    realize_ppt [fwtPartyPort, fwtStateCodec]
  have hpres : ∀ (req : List Bool) (fq : FwtQuery) (s : FwtState),
      (∀ k v, fq = .write k v → k.length ≤ req.length ∧ v.length ≤ req.length) →
      (encFwtState (FwtState.step overwrite fq s).2).length ≤
        (encFwtState s).length + (6 * req.length + 5) := by
    intro req fq s hkv
    cases fq with
    | write k v =>
      obtain ⟨hk, hv⟩ := hkv k v rfl
      exact length_fwtState_step_le overwrite req k v s hk hv
    | read _ => dsimp only [FwtState.step]; omega
  refine ⟨{
    stateCodec := fwtStateCodec
    init := hinit.isPPTOn.congr fun _ => by simp only [fwt, fwtStateCodec, map_pure]; rfl
    onInput := hInPoly.isPPTOn.congr fun ⟨_, _⟩ => by
      simp only [IdealFunctionality.wordStep, fwt, StateT.run, map_pure]; rfl
    onBackdoor := hBackPoly.isPPTOn.congr fun ⟨_, _⟩ => by
      simp only [IdealFunctionality.wordStep, fwt, StateT.run, map_pure]; rfl
    normalize := fwtStateDecoder.computableInPolyTime.encoding_comp
    growth := fun req => 6 * req.length + 5
    growth_poly := PolyBounded.of_forall_le 11 1 fun req => by simp [pow_one]; omega
    preserve_onInput := fun req s result hres => by
      simp only [fwt, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hres
      exact hpres req ((fwtPartyPort n).queryDecoder.decode req).2 s fun k v hq =>
        length_fwtPartyPort_write req ((fwtPartyPort n).queryDecoder.decode req).1 k v
          (Prod.ext rfl hq)
    preserve_onBackdoor := fun req s result hres => by
      simp only [fwt, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hres
      exact hpres req (fwtBackPort.queryDecoder.decode req) s fun k v hq =>
        length_decFwtQuery_write req k v hq }⟩

/-! #### Query-budget table growth and `FirstWriteRel` monotonicity for `fwt` -/

private theorem fwtState_step_length_le (overwrite : Bool) (q : FwtQuery) (s : FwtState) :
    (FwtState.step overwrite q s).2.table.length ≤ s.table.length + 1 := by
  cases q with
  | write k v =>
    cases overwrite
    · exact length_insertTableIfAbsent_le s.table k v
    · exact Nat.le_refl _
  | read k => exact Nat.le_succ _

private theorem corruptRouter_fwt_step_length_le (n : ℕ) (overwrite : Bool) (κ : ℕ)
    (C : Finset (Fin n)) (q : (Fin n × FwtQuery) ⊕ RoutedNetQ n FwtQuery FwtQuery)
    (s : FwtState) {r}
    (hr : r ∈ (Machine.closeEval (((corruptRouter C ((fwt n overwrite).toProtocol κ C)).handle
      q).run s)).support) :
    r.2.table.length ≤ s.table.length + 1 := by
  have hl := (fwt n overwrite).corruptRouter_handle_inl_run_pure κ C
    (onIn := fun _ fq s =>
      (some (FwtState.step overwrite fq s).1, (FwtState.step overwrite fq s).2))
    (fun _ _ _ => rfl)
  have hr_inr := (fwt n overwrite).corruptRouter_handle_inr_run_pure κ C
    (onIn := fun _ fq s =>
      (some (FwtState.step overwrite fq s).1, (FwtState.step overwrite fq s).2))
    (onBack := FwtState.step overwrite) (fun _ _ _ => rfl) (fun _ _ => rfl)
  rcases q with ⟨i, fq⟩ | ⟨⟨i, fq⟩ | bq⟩
  · by_cases hi : i ∈ C <;> uc_norm [hl i fq s, hi, ite_true, ite_false] at hr <;>
      rw [show r.2 = _ from congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hr)]
    · exact Nat.le_succ _
    · exact fwtState_step_length_le overwrite fq s
  · by_cases hi : i ∈ C <;>
      uc_norm [(hr_inr (.inl (i, fq)) s).trans (congrArg pure (routedPure_inl C _ _ i fq s)),
        hi, ite_true, ite_false] at hr <;>
      rw [show r.2 = _ from congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hr)]
    · exact fwtState_step_length_le overwrite fq s
    · exact Nat.le_succ _
  · uc_norm [(hr_inr (.inr bq)) s |>.trans (congrArg pure (routedPure_inr C _ _ bq s))] at hr
    rw [show r.2 = _ from congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hr)]
    exact fwtState_step_length_le overwrite bq s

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
      have hlen := corruptRouter_fwt_step_length_le n overwrite κ C e s hstep
      dsimp only at hlen
      have hsub : s'.table.length ≤ st.table.length + m := ih r st htail
      rw [Sum.elim_inr]
      omega

/-- Concrete adversary-amplified table growth bound in `execMachine`: if adversary `A` makes at
most `qA` external network queries per activation and `prog` makes at most `qZ` external queries,
then every reachable `execMachine (fwt n overwrite).toProtocol A κ C` state satisfies
`st₁.2.table.length ≤ st₀.2.table.length + qZ * max 1 qA`. -/
theorem fwt_execMachine_table_length_le {n qA qZ : ℕ} {AdvQ AdvR α : Type}
    (overwrite : Bool) (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (hA : ∀ a sA, ProbOracleComp.IsQueryBounded (((A κ C).handle a).run sA) qA)
    {prog : ProbOracleComp (execSpec n FwtQuery FwtReply AdvQ AdvR) α}
    (hZ : prog.IsQueryBounded qZ)
    (st₀ : (execMachine (fwt n overwrite).toProtocol A κ C).State)
    {a : α} {st₁ : (execMachine (fwt n overwrite).toProtocol A κ C).State}
    (hres : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fwt n overwrite).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.table.length ≤ st₀.2.table.length + qZ * max 1 qA := by
  let M := execMachine (fwt n overwrite).toProtocol A κ C
  change (a, st₁) ∈ (Machine.closeEval (M.runFrom prog st₀)).support at hres
  induction hZ generalizing st₀ with
  | pure b m =>
    uc_norm at hres
    supp_cases hres
    exact Nat.le_add_right _ _
  | liftBind req cont m hcont ih =>
    rcases req with k | e
    · change (a, st₁) ∈ (Machine.closeEval
        (M.runFrom (OracleComp.query (.inl k) >>= cont) st₀)).support at hres
      rw [← ProbOracleComp.sample_unifFin k] at hres
      uc_norm at hres
      supp_cases hres with ⟨r, htail⟩
      simpa only [Sum.elim_inl, Nat.add_zero] using ih r st₀ htail
    · change (a, st₁) ∈ (Machine.closeEval
        (M.runFrom (ProbOracleComp.query e >>= cont) st₀)).support at hres
      uc_norm at hres
      supp_cases hres with ⟨⟨r, stMid⟩, hstep, htail⟩
      have hlen : stMid.2.table.length ≤ st₀.2.table.length + max 1 qA := by
        dsimp only [M] at hstep stMid
        rcases e with ⟨i, fq⟩ | advQ
        · by_cases hi : i ∈ C
          · rw [execMachine_handle_inl_of_mem _ A κ C hi] at hstep
            uc_norm at hstep
            supp_cases hstep
            exact Nat.le_add_right _ _
          · rw [execMachine_handle_inl_of_notMem _ A κ C hi] at hstep
            uc_norm [fwt, IdealFunctionality.toProtocol, StateT.run] at hstep
            supp_cases hstep
            exact (fwtState_step_length_le overwrite fq st₀.2).trans
              (Nat.add_le_add_left (le_max_left 1 qA) _)
        · rw [execMachine_handle_inr] at hstep
          uc_norm at hstep
          supp_cases hstep with ⟨⟨⟨_, _⟩, sF⟩, hrun, heq⟩
          have hst : stMid.2 = sF := congrArg (Prod.snd ∘ Prod.snd) heq.symm
          rw [hst]
          have hqLift : ProbOracleComp.IsQueryBounded
              (liftNet (n := n) (In := FwtQuery) (Out := FwtReply)
                (((A κ C).handle advQ).run st₀.1)) qA := by
            dsimp only [liftNet, Machine.liftRightProgram]
            refine (hA advQ st₀.1).interpret fun
              | Sum.inl k => OracleComp.IsCostBounded.query (Sum.inl k)
              | Sum.inr nq => OracleComp.IsCostBounded.query (Sum.inr (Sum.inr nq))
          have hsub := fwt_table_length_le_of_isQueryBounded n overwrite κ C st₀.2 hqLift hrun
          exact hsub.trans (Nat.add_le_add_left (le_max_right 1 qA) _)
      have htailLe : st₁.2.table.length ≤ stMid.2.table.length + m * max 1 qA := ih r stMid htail
      rw [Sum.elim_inr, Nat.add_mul, Nat.one_mul]
      omega

private theorem fwt_handle_firstWriteRel (n κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × FwtQuery) ⊕ FwtQuery) (s : FwtState) {r}
    (hr : r ∈ (Machine.closeEval ((((fwt n false).toProtocol κ C).handle q).run s)).support) :
    FirstWriteRel s.table r.2.table := by
  cases q with
  | inl iq =>
    uc_norm [fwt, IdealFunctionality.toProtocol, StateT.run] at hr
    supp_cases hr
    cases iq.2 with
    | write k v => exact FirstWriteRel.insertTableIfAbsent s.table k v
    | read _ => exact FirstWriteRel.refl s.table
  | inr bq =>
    uc_norm [fwt, IdealFunctionality.toProtocol, StateT.run] at hr
    supp_cases hr
    cases bq with
    | write k v => exact FirstWriteRel.insertTableIfAbsent s.table k v
    | read _ => exact FirstWriteRel.refl s.table

/-- Across arbitrary `execMachine` executions against `fwt n false`, every recorded table entry
persists monotonically (`FirstWriteRel`). -/
theorem fwt_execMachine_firstWriteRel {n : ℕ} {AdvQ AdvR α : Type}
    (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR) (κ : ℕ)
    (C : Finset (Fin n)) (prog : ProbOracleComp (execSpec n FwtQuery FwtReply AdvQ AdvR) α)
    (st₀ : (execMachine (fwt n false).toProtocol A κ C).State)
    {a : α} {st₁ : (execMachine (fwt n false).toProtocol A κ C).State}
    (hres : (a, st₁) ∈
      (Machine.closeEval ((execMachine (fwt n false).toProtocol A κ C).runFrom prog st₀)).support) :
    FirstWriteRel st₀.2.table st₁.2.table :=
  execMachine_firstWriteRel_of_handle (fwt n false).toProtocol A κ C FwtState.table
    (fwt_handle_firstWriteRel n κ C) prog st₀ hres

/-- Across arbitrary `UC.compose ρ (fwt n false).toProtocol` hybrid compositions, every recorded
subroutine table entry persists monotonically (`FirstWriteRel`). -/
theorem fwt_compose_firstWriteRel {n : ℕ} {In Out NetQ NetR AdvQ AdvR α : Type}
    (ρ : HybridProtocol n In Out NetQ NetR FwtQuery FwtReply)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n FwtQuery FwtQuery)
      (NetR ⊕ RoutedNetR FwtReply FwtReply) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (sA₀ : (A κ C).State) (sρ₀ : (ρ κ C).State) (sF₀ : FwtState)
    {a : α} {sA₁ : (A κ C).State} {sρ₁ : (ρ κ C).State} {sF₁ : FwtState}
    (hres : (a, (sA₁, sρ₁, sF₁)) ∈ (Machine.closeEval
      ((execMachine (UC.compose ρ (fwt n false).toProtocol) A κ C).runFrom prog
        (sA₀, sρ₀, sF₀))).support) :
    FirstWriteRel sF₀.table sF₁.table :=
  execMachine_compose_firstWriteRel_of_handle ρ (fwt n false).toProtocol A κ C FwtState.table
    (fwt_handle_firstWriteRel n κ C) prog sA₀ sρ₀ sF₀ hres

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

/-- `fwtBind n overwrite` is a strictly passive monitor: its observable execution distribution
equals that of `fwt n overwrite` for all `overwrite`, `A`, `C`, `Z`, `κ`, and `z`. -/
theorem exec_fwtBind_eq_fwt (n : ℕ) (overwrite : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n FwtQuery FwtReply AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fwtBind n overwrite).toProtocol A C Z κ z =
      exec (fwt n overwrite).toProtocol A C Z κ z := by
  let proj : FwtBindState → FwtState := fun s => { table := s.table }
  let PM := (fwtBind n overwrite).toProtocol κ C
  let P := (fwt n overwrite).toProtocol κ C
  rw [exec_eq_exec_dummy (fwtBind n overwrite).toProtocol,
    exec_eq_exec_dummy (fwt n overwrite).toProtocol, exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, corruptRouter, IdealFunctionality.toProtocol, fwtBind, fwt,
    ProbOracleComp.sample_pure, pure_bind]
  refine congrArg Machine.closeProgram ?_
  have hStep : ∀ q (s : FwtBindState),
      (P.handle q).run (proj s) = Prod.map _root_.id proj <$> (PM.handle q).run s := by
    rintro (⟨i, q⟩ | q) s <;>
    · change ProbOracleComp.sample (pure _) =
        Prod.map _root_.id proj <$> ProbOracleComp.sample (pure _)
      rw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, map_pure]
      cases q <;> cases overwrite <;> rfl
  have hrun := Machine.runFrom_map_state (corruptRouter C P) (corruptRouter C PM) proj
    (handle_corruptRouter_map_state C P PM proj hStep) (absorbAdversary C A Z κ z) {}
  change Prod.fst <$> (corruptRouter C PM).runFrom (absorbAdversary C A Z κ z) {} =
    Prod.fst <$> (corruptRouter C P).runFrom (absorbAdversary C A Z κ z) (proj {})
  rw [hrun, Functor.map_map]
  rfl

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
  exact congrArg PMF.pure (hrun sA₀ res hres)

/-- **Concrete `0`-error first-write immutability (`fwtBind`).** Holds for every `n : ℕ`, static
corruption set `C : Finset (Fin n)`, adversary `A`, `z`, `{Resource : Type*}`, and `Within`
(including `ucWithinCalls` and `RuntimeBudget`). -/
theorem fwtBind_succWithin {Resource : Type*} (n : ℕ) (C : Finset (Fin n)) {AdvQ AdvR : Type}
    (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR) (z : List Bool)
    (Within : ℕ → Resource → Environment n FwtQuery FwtReply AdvQ AdvR → Prop) :
    Game.SuccWithin (fwtBindGame n false C A z) Within (fun _ _ => 0) :=
  fun κ _ Z _ => by simp [fwtBindGame_eq_pure_false, Game.succProbability]

/-! ### 4. Key-isolation non-interference and UC composition (`fwtPreloaded`, `fwtKeyIsoGame`) -/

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
      · rw [lookup_insertTableIfAbsent_ne _ hkk', lookup_insertTableIfAbsent_ne _ hkk',
          hne k' hk']
  | read k =>
    refine ⟨?_, hstar, hne⟩
    dsimp only [FwtState.maskedStep]
    by_cases hk : k = kStar
    · simp [hk]
    · simp [hk, hne k hk]

private theorem exec_fwtPreloaded_eq {n : ℕ} {AdvQ AdvR : Type} (kStar v₀ v₁ : List Bool)
    (C : Finset (Fin n)) (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR)
    (Z : Environment n FwtQuery FwtReply AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fwtPreloaded n true kStar v₀).toProtocol A C Z κ z =
      exec (fwtPreloaded n true kStar v₁).toProtocol A C Z κ z := by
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
  have hl := fun v => (fwtPreloaded n true kStar v).corruptRouter_handle_inl_run_pure κ C
    (onIn := fun _ q s => Prod.map some id (FwtState.maskedStep kStar q s)) fun _ _ _ => rfl
  have hr := fun v => (fwtPreloaded n true kStar v).corruptRouter_handle_inr_run_pure κ C
    (onIn := fun _ q s => Prod.map some id (FwtState.maskedStep kStar q s))
    (onBack := FwtState.maskedStep kStar) (fun _ _ _ => rfl) fun _ _ => rfl
  rcases q with ⟨i, fq⟩ | ⟨⟨i, fq⟩ | bq⟩
  · rw [hl v₀ i fq a₁, hl v₁ i fq a₂]
    by_cases hi : i ∈ C
    · uc_norm [hi]
      exact hk none a₁ a₂ ha
    · uc_norm [hi, Prod.map, id]
      have hm := fwtKeyEquiv_maskedStep kStar fq ha
      rw [hm.1]
      exact hk _ _ _ hm.2
  · rw [(hr v₀ (.inl (i, fq)) a₁).trans (congrArg pure (routedPure_inl C _ _ i fq a₁)),
      (hr v₁ (.inl (i, fq)) a₂).trans (congrArg pure (routedPure_inl C _ _ i fq a₂))]
    by_cases hi : i ∈ C
    · uc_norm [hi, Prod.map, id]
      have hm := fwtKeyEquiv_maskedStep kStar fq ha
      rw [hm.1]
      exact hk _ _ _ hm.2
    · uc_norm [hi]
      exact hk (.inl none) a₁ a₂ ha
  · rw [(hr v₀ (.inr bq) a₁).trans (congrArg pure (routedPure_inr C _ _ bq a₁)),
      (hr v₁ (.inr bq) a₂).trans (congrArg pure (routedPure_inr C _ _ bq a₂))]
    uc_norm
    have hm := fwtKeyEquiv_maskedStep kStar bq ha
    rw [hm.1]
    exact hk _ _ _ hm.2

/-- When `read kStar` is masked, pre-binding `kStar` to `v₀` vs `v₁` produces identical
distributions for every `n : ℕ`, static corruption set `C`, adversary `A`, and environment `Z`. -/
theorem fwtKeyIsoGame_eq {n : ℕ} {AdvQ AdvR : Type} (kStar v₀ v₁ : List Bool)
    (C : Finset (Fin n)) (A : ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply AdvQ AdvR)
    (z : List Bool) (Z : Environment n FwtQuery FwtReply AdvQ AdvR) (κ : ℕ) :
    fwtKeyIsoGame true kStar v₀ v₁ false C A z Z κ =
      fwtKeyIsoGame true kStar v₀ v₁ true C A z Z κ := by
  simp only [fwtKeyIsoGame, Bool.false_eq_true, ↓reduceIte]
  exact congrArg ProbComp.eval (exec_fwtPreloaded_eq kStar v₀ v₁ C A Z κ z)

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

/-- **UC composition invariance for `fwtPreloaded`:** embedding `fwtPreloaded n true kStar _`
inside any `HybridProtocol ρ` preserves exact `exec` distribution equality across `v₀` and `v₁`
for every adversary `A`, corruption set `C`, and environment `Z`. -/
theorem fwtKeyIso_compose_eq {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (ρ : HybridProtocol n In Out NetQ NetR FwtQuery FwtReply) (kStar v₀ v₁ : List Bool)
    (C : Finset (Fin n))
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n FwtQuery FwtQuery)
      (NetR ⊕ RoutedNetR FwtReply FwtReply) AdvQ AdvR)
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (UC.compose ρ (fwtPreloaded n true kStar v₀).toProtocol) A C Z κ z =
      exec (UC.compose ρ (fwtPreloaded n true kStar v₁).toProtocol) A C Z κ z := by
  rw [exec_eq_exec_dummy (UC.compose ρ (fwtPreloaded n true kStar v₀).toProtocol),
    exec_eq_exec_dummy (UC.compose ρ (fwtPreloaded n true kStar v₁).toProtocol),
    exec_compose_dummy, exec_compose_dummy]
  exact exec_fwtPreloaded_eq kStar v₀ v₁ C (dummyAdversary n _ _) (absorbHybrid C ρ _) κ z

/-- **Composed `0`-error key isolation under `UC.compose`:** holds for every outer
`HybridProtocol ρ`, adversary `A`, corruption set `C`, `{Resource : Type*}`, and `Within`. -/
theorem fwtKeyIso_compose_indistinguishableWithin
    {Resource : Type*} {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (ρ : HybridProtocol n In Out NetQ NetR FwtQuery FwtReply) (kStar v₀ v₁ : List Bool)
    (C : Finset (Fin n))
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n FwtQuery FwtQuery)
      (NetR ⊕ RoutedNetR FwtReply FwtReply) AdvQ AdvR)
    (z : List Bool) (Within : ℕ → Resource → Environment n In Out AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (UC.compose ρ (fwtPreloaded n true kStar v₀).toProtocol) A C Z κ z).eval)
      (fun Z κ => (exec (UC.compose ρ (fwtPreloaded n true kStar v₁).toProtocol) A C Z κ z).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [fwtKeyIso_compose_eq ρ kStar v₀ v₁ C A Z κ z, Game.advantage_self]

/-! ### 5. One-query first-write-wins vs mutable-overwrite indistinguishability -/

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
whose admitted environments make at most `1` external oracle query (including `ucWithinCalls · 1`)
has distinguishing advantage `0` between first-write-wins and mutable overwrite behind
`dummyAdversary`, across all `n : ℕ`, `C : Finset (Fin n)`, and `{Resource : Type*}`. -/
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

/-! ### 6. Concrete runtime bounds & sharpness witnesses (`Within` and `RuntimeBudget`) -/

private theorem fwtCloseOracle_runWith_table_length_le {α : Type} (n : ℕ) [NeZero n]
    (oracle : (WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n)).Channel × List Bool →
      StateT FwtState PMF (List Bool))
    (hstep : ∀ cw s r, r ∈ (oracle cw s).support → r.2.table.length ≤ s.table.length + 1)
    {prog : FunctionOracleComp
      (WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n)).Channel α}
    {q : ℕ} (hq : prog.IsQueryBounded q) (s₀ : FwtState) {a : α} {s₁ : FwtState}
    (hres : (a, s₁) ∈ (ProbOracleComp.runWith oracle prog s₀).support) :
    s₁.table.length ≤ s₀.table.length + q := by
  induction hq generalizing s₀ with
  | pure b m =>
    rw [ProbOracleComp.runWith_pure] at hres
    cases (PMF.mem_support_pure_iff _ _).mp hres
    exact Nat.le_add_right _ _
  | liftBind req cont m hcont ih =>
    rcases req with k | cw
    · change (a, s₁) ∈ (ProbOracleComp.runWith oracle
        (OracleComp.query (.inl k) >>= cont) s₀).support at hres
      rw [← ProbOracleComp.sample_unifFin k, ProbOracleComp.runWith_sample_bind] at hres
      supp_cases hres with ⟨r, htail⟩
      simpa only [Sum.elim_inl, Nat.add_zero] using ih r s₀ htail
    · change (a, s₁) ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.query cw >>= cont) s₀).support at hres
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hres
      supp_cases hres with ⟨⟨w, st⟩, hw, htail⟩
      have h1 := hstep cw s₀ (w, st) hw
      dsimp only at h1
      have h2 := ih w st htail
      rw [Sum.elim_inr]
      omega

/-- **Concrete finite-control runtime table-growth bound:** for any environment `Z` satisfying
`WithinEnvControlTime (fwtPartyPort n) (fwtIdealNetPort n) κ replyCap auxLen b Z`, running
lowered `Z κ z` (with `rc ≤ replyCap` and `z.length ≤ auxLen`) against
`(WordInterface.exec _ _).encodeOracle` of `fwt n overwrite` from state `s₀` produces a final
table of length at most `s₀.table.length + b.steps`. -/
theorem fwt_lowerWith_table_length_le_of_withinEnvControlTime (n : ℕ) [NeZero n] (overwrite : Bool)
    (κ replyCap auxLen rc : ℕ) (b : StageControlBudget) (C : Finset (Fin n))
    {Z : Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply)}
    (hZ : WithinEnvControlTime (fwtPartyPort n) (fwtIdealNetPort n) κ replyCap auxLen b Z)
    (hrc : rc ≤ replyCap) {z : List Bool} (hz : z.length ≤ auxLen) (s₀ : FwtState)
    {out : Bool} {s₁ : FwtState}
    (hres : (out, s₁) ∈ (ProbOracleComp.runWith
      ((WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n)).encodeOracle
        (fun q s => Machine.closeEval
          (((corruptRouter C ((fwt n overwrite).toProtocol κ C)).handle q).run s)))
      (ProbOracleComp.lowerWith (WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n)) rc
        (Z κ z))
      s₀).support) :
    s₁.table.length ≤ s₀.table.length + b.steps := by
  obtain ⟨T, k, Control, _, M, _, _, hTle, hM⟩ := hZ
  let oracle : (WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n)).Channel × List Bool →
      StateT FwtState PMF (List Bool) :=
    (WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n)).encodeOracle fun q s =>
      Machine.closeEval (((corruptRouter C ((fwt n overwrite).toProtocol κ C)).handle q).run s)
  have hlaw := (hM ⟨κ, rc, z⟩ FwtState oracle s₀).1
  have hmem0 : (encBool out, s₁) ∈ (ProbOracleComp.runWith oracle
      (encBool <$> ProbOracleComp.lowerWith
        (WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n)) rc (Z κ z)) s₀).support := by
    rw [ProbOracleComp.runWith_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(out, s₁), hres, rfl⟩
  have hmem : (encBool out, s₁) ∈ (ProbOracleComp.runWith oracle
      (M.runOracle (T ⟨κ, rc, z⟩) (encEnvParam ⟨κ, rc, z⟩)) s₀).support :=
    hlaw ▸ hmem0
  have hq : ProbOracleComp.IsQueryBounded
      (M.runOracle (T ⟨κ, rc, z⟩) (encEnvParam ⟨κ, rc, z⟩)) (T ⟨κ, rc, z⟩) :=
    (M.query_bounds_runOracle (T ⟨κ, rc, z⟩) (encEnvParam ⟨κ, rc, z⟩)).1
  have hstep : ∀ cw s r, r ∈ (oracle cw s).support → r.2.table.length ≤ s.table.length + 1 := by
    intro cw s r hr
    dsimp only [oracle] at hr
    rw [WordInterface.encodeOracle_apply, PMF.mem_support_map_iff] at hr
    rcases hr with ⟨⟨rep, s'⟩, hsup, rfl⟩
    exact corruptRouter_fwt_step_length_le n overwrite κ C
      ((WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n)).decodeQuery cw.1 cw.2) s hsup
  exact (fwtCloseOracle_runWith_table_length_le n oracle hstep hq s₀ hmem).trans
    (Nat.add_le_add_left (hTle rc hrc z hz) _)

private theorem fwt_isOraclePPTOn_backWrite {n : ℕ} [NeZero n] (k v : List Bool)
    {γ : Type} {ec : γ ↪ List Bool}
    {next : EnvParam → ProbOracleComp (execSpec n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply)) γ}
    (hnext : IsOraclePPTOn (Operation := (WordInterface.exec (fwtPartyPort n)
        (fwtIdealNetPort n)).Channel) encEnvParam ec
      (fun e => ProbOracleComp.lowerWith (WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n))
        e.replyBound (next e))) :
    IsOraclePPTOn (Operation := (WordInterface.exec (fwtPartyPort n)
        (fwtIdealNetPort n)).Channel) encEnvParam ec
      (fun e => ProbOracleComp.lowerWith (WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n))
        e.replyBound (queryAdv (Sum.inr (.write k v)) >>= fun _ => next e)) := by
  let iface := WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n)
  let q : (Fin n × FwtQuery) ⊕ RoutedNetQ n FwtQuery FwtQuery := .inr (.inr (.write k v))
  refine (iface.isOraclePPTOn_lowerWith_queryIgnore
    (ea := encEnvParam) (ec := ec) (lim := fun e => e.replyBound) (q := fun _ => q)
    (by
      change ComputableInPolyTime (fun _ : EnvParam => (Sum.inr () : iface.Channel))
        encEnvParam (encFinite iface.Channel)
      realize_ppt)
    (ComputableInPolyTime.const _)
    (by realize_ppt) hnext).congr fun e State oracle s => rfl

/-- Two-query attack on `fwtBind`: writes `(k, v₀)` and `(k, v₁)` on the backdoor. -/
@[expose] def fwtOverwriteBindAttack (n : ℕ) (k v₀ v₁ : List Bool) :
    Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.write k v₀))
    let _ ← queryAdv (.inr (.write k v₁))
    pure true

/-- `fwtOverwriteBindAttack` makes at most `2` oracle queries (and `2` total calls). -/
theorem fwtOverwriteBindAttack_isQueryBounded (n : ℕ) (k v₀ v₁ : List Bool) (κ : ℕ)
    (aux : List Bool) :
    OracleComp.IsQueryBounded (fwtOverwriteBindAttack n k v₀ v₁ κ aux) 2 :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

/-- `fwtOverwriteBindAttack` is uniform strict PPT over `(fwtPartyPort n, fwtIdealNetPort n)`. -/
theorem fwtOverwriteBindAttack_isPPT (n : ℕ) [NeZero n] (k v₀ v₁ : List Bool) :
    (fwtOverwriteBindAttack n k v₀ v₁).IsPPT (fwtPartyPort n) (fwtIdealNetPort n) := by
  have hpure : IsOraclePPTOn (Operation := (WordInterface.exec (fwtPartyPort n)
      (fwtIdealNetPort n)).Channel) encEnvParam encBool
      (fun e => ProbOracleComp.lowerWith (WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n))
        e.replyBound (pure true)) :=
    (ComputableInPolyTime.const true).isPPTOn.isOraclePPTOn.congr fun _ _ _ _ => by
      rw [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_sample, ProbComp.eval_pure,
        ProbOracleComp.runWith_pure]
      simp
  exact (fwt_isOraclePPTOn_backWrite k v₀ (fwt_isOraclePPTOn_backWrite k v₁ hpure)).congr
    fun _ _ _ _ => rfl

/-- Against mutable overwrite (`overwrite = true`) with distinct `v₀ ≠ v₁`, `fwtOverwriteBindAttack`
breaks `fwtBindGame` with exact probability `1`. -/
theorem succProbability_fwtOverwriteBindAttack_eq_one (n : ℕ) (C : Finset (Fin n))
    (k v₀ v₁ : List Bool) (hne : v₀ ≠ v₁) (z : List Bool) (κ : ℕ) :
    Game.succProbability
      (fwtBindGame n true C (dummyAdversary n _ _) z (fwtOverwriteBindAttack n k v₀ v₁) κ) = 1 := by
  have heval : fwtBindGame n true C (dummyAdversary n _ _) z
      (fwtOverwriteBindAttack n k v₀ v₁) κ = PMF.pure true := by
    let M := execMachine (fwtBind n true).toProtocol (dummyAdversary n _ _) κ C
    let st₀ : M.State := (PUnit.unit, ({} : FwtBindState))
    have hinit : M.init = pure st₀ := by
      dsimp only [M, execMachine, Machine.comp, corruptRouter, liftAdversary, Machine.liftRight,
        dummyAdversary, Machine.id, fwtBind, IdealFunctionality.toProtocol, st₀]
      simp
    have hstep : ∀ (fq : FwtQuery) (s : FwtBindState),
        (M.handle (.inr (.inr fq))).run (PUnit.unit, s) =
          pure (Sum.inr (FwtBindState.step true fq s).1,
            ((PUnit.unit, (FwtBindState.step true fq s).2) : M.State)) := by
      intro fq s
      dsimp only [M, execMachine, Machine.comp, corruptRouter, liftAdversary, Machine.liftRight,
        dummyAdversary, Machine.id, fwtBind, IdealFunctionality.toProtocol, StateT.run, StateT.lift]
      simp only [ProbOracleComp.sample_pure, routeNet, bind_pure_comp]
      rfl
    let s₁ : FwtBindState := (FwtBindState.step true (.write k v₀) {}).2
    let s₂ : FwtBindState := (FwtBindState.step true (.write k v₁) s₁).2
    let st₂ : M.State := (PUnit.unit, s₂)
    have hrun : M.runFrom (fwtOverwriteBindAttack n k v₀ v₁ κ z) st₀ = pure (true, st₂) := by
      dsimp only [fwtOverwriteBindAttack, queryAdv]
      rw [Machine.runFrom_query_bind_of_pure _ (hstep _ _),
        Machine.runFrom_query_bind_of_pure _ (hstep _ _), Machine.runFrom_pure]
    dsimp only [fwtBindGame]
    change ProbComp.eval (do
      let s ← M.init
      let res ← Machine.closeProgram (M.runFrom (fwtOverwriteBindAttack n k v₀ v₁ κ z) s)
      pure ((FwtBindState.bad ∘ Prod.snd ∘ Prod.snd) res)) = PMF.pure true
    rw [hinit, pure_bind, hrun, Machine.closeProgram_pure, pure_bind, ProbComp.eval_pure]
    simp only [st₂, s₂, s₁, FwtBindState.step, insertTableIfAbsent, List.lookup_nil,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.lookup_cons_self,
      Option.isSome_some, Bool.false_or]
    change PMF.pure (decide (v₁ ≠ v₀)) = PMF.pure true
    rw [decide_eq_true hne.symm]
  simp [heval, Game.succProbability]

/-- One-query attack on `fwtPreloaded`: reads `kStar` on the backdoor and outputs `true` iff it
matches `v₁`. -/
@[expose] def fwtReadKeyAttack (n : ℕ) (kStar v₁ : List Bool) :
    Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) :=
  fun _ _ => do
    match ← queryAdv (.inr (.read kStar)) with
    | .inr (.value (some v)) => pure (decide (v = v₁))
    | _ => pure false

/-- `fwtReadKeyAttack` makes at most `1` oracle query (and `1` total call). -/
theorem fwtReadKeyAttack_isQueryBounded (n : ℕ) (kStar v₁ : List Bool) (κ : ℕ) (aux : List Bool) :
    OracleComp.IsQueryBounded (fwtReadKeyAttack n kStar v₁ κ aux) 1 := by
  dsimp only [fwtReadKeyAttack, queryAdv, ProbOracleComp.query]
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 0) fun r => ?_
  rcases r with _ | (_ | (_ | _)) <;> exact .pure _ 0

private theorem fwt_isOraclePPTOn_backQueryReturn {n : ℕ} [NeZero n] (fq : FwtQuery)
    (post : FwtReply → Bool) (hpost : ComputableInPolyTime post encFwtReply encBool) :
    let iface := WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n)
    IsOraclePPTOn (Operation := iface.Channel) encEnvParam encBool
      (fun e => ProbOracleComp.lowerWith iface e.replyBound
        (queryAdv (.inr fq) >>= fun r =>
          pure (match r with | .inl _ => false | .inr fr => post fr))) := by
  let iface := WordInterface.exec (fwtPartyPort n) (fwtIdealNetPort n)
  let q : (Fin n × FwtQuery) ⊕ RoutedNetQ n FwtQuery FwtQuery := .inr (.inr fq)
  let wrap : RoutedNetR FwtReply FwtReply → Bool := fun r =>
    match r with | .inl _ => false | .inr fr => post fr
  have hwrap : ComputableInPolyTime wrap (fwtIdealNetPort n).reply encBool := by
    unfold wrap fwtIdealNetPort fwtPartyPort WordPort.sum WordPort.party fwtBackPort
      fwtInputPort WordPort.ofDecoder
    realize_ppt
  have hdec : ComputableInPolyTime (fun w => wrap ((fwtIdealNetPort n).replyDecoder.decode w))
      encBits encBool :=
    hwrap.comp (fwtIdealNetPort n).replyDecoder.computableInPolyTime
  refine (iface.isOraclePPTOn_lowerWith_queryBind
    (ea := encEnvParam) (ec := encBool) (lim := fun e => e.replyBound) (q := fun _ => q)
    (k := fun _ w => pure (wrap ((fwtIdealNetPort n).replyDecoder.decode w)))
    (by
      change ComputableInPolyTime (fun _ : EnvParam => (Sum.inr () : iface.Channel))
        encEnvParam (encFinite iface.Channel)
      realize_ppt)
    (ComputableInPolyTime.const _)
    (by realize_ppt)
    ((hdec.comp (ComputableInPolyTime.snd encEnvParam encBits)).isPPTOn.isOraclePPTOn.congr
      fun _ _ _ _ => by
        rw [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_sample, ProbComp.eval_pure,
          ProbOracleComp.runWith_pure]
        simp)).congr
    fun _ _ _ _ => by
    dsimp only [queryAdv, iface, q, wrap]
    refine congrArg (ProbOracleComp.runWith _ · _) (congrArg (ProbOracleComp.lowerWith _ _)
      (congrArg (ProbOracleComp.query _ >>= ·) (funext fun r => ?_)))
    change pure (match (fwtIdealNetPort n).replyDecoder.decode ((fwtIdealNetPort n).reply r) with
      | .inl _ => false | .inr fr => post fr) = _
    rw [(fwtIdealNetPort n).replyDecoder.decode_enc r]

/-- `fwtReadKeyAttack` is uniform strict PPT over `(fwtPartyPort n, fwtIdealNetPort n)`. -/
theorem fwtReadKeyAttack_isPPT (n : ℕ) [NeZero n] (kStar v₁ : List Bool) :
    (fwtReadKeyAttack n kStar v₁).IsPPT (fwtPartyPort n) (fwtIdealNetPort n) := by
  let post : FwtReply → Bool := fun fr =>
    match fr with | .value (some v) => decide (v = v₁) | _ => false
  have _ : ComputableInPolyTime fwtReplyEquiv encFwtReply
      (encSum encBool (encSilentOption encBits)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hpost : ComputableInPolyTime post encFwtReply encBool :=
    (show ComputableInPolyTime
        (fun fr : FwtReply => match fwtReplyEquiv fr with
          | .inl _ => false
          | .inr v? => match v? with | none => false | some v => decide (v = v₁))
        encFwtReply encBool by realize_ppt).of_enc_eq fun fr => by
      rcases fr with _ | (_ | _) <;> rfl
  refine (fwt_isOraclePPTOn_backQueryReturn (.read kStar) post hpost).congr fun _ _ _ _ => ?_
  dsimp only [fwtReadKeyAttack, post]
  refine congrArg (ProbOracleComp.runWith _ · _) (congrArg (ProbOracleComp.lowerWith _ _)
    (congrArg _ (funext fun r => ?_)))
  rcases r with _ | (_ | (_ | _)) <;> rfl

/-- Without read masking (`masked = false`), `fwtReadKeyAttack` distinguishes pre-bound `v₀ ≠ v₁`
with exact advantage `1`. -/
theorem advantage_fwtReadKeyAttack_eq_one (n : ℕ) (C : Finset (Fin n)) (kStar v₀ v₁ : List Bool)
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
    uc_norm [corruptRouter, IdealFunctionality.toProtocol, fwtPreloaded, fwtReadKeyAttack,
      queryAdv, routeNet, FwtState.step, FwtState.maskedStep, StateT.run]
    cases b <;> simp [hne]
  rw [heval false, heval true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

/-- Two-query distinguisher separating `overwrite = false` from `overwrite = true`: writes `(k, v₀)`
followed by `(k, v₁)` and outputs whether the second write was accepted. -/
@[expose] def fwtOverwriteDistinguishAttack (n : ℕ) (k v₀ v₁ : List Bool) :
    Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.write k v₀))
    match ← queryAdv (.inr (.write k v₁)) with
    | .inr (.wrote accepted) => pure accepted
    | _ => pure false

/-- `fwtOverwriteDistinguishAttack` makes at most `2` oracle queries (and `2` total calls). -/
theorem fwtOverwriteDistinguishAttack_isQueryBounded (n : ℕ) (k v₀ v₁ : List Bool) (κ : ℕ)
    (aux : List Bool) :
    OracleComp.IsQueryBounded (fwtOverwriteDistinguishAttack n k v₀ v₁ κ aux) 2 := by
  dsimp only [fwtOverwriteDistinguishAttack, queryAdv, ProbOracleComp.query]
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 0) fun r => ?_
  rcases r with _ | (_ | _) <;> exact .pure _ 0

/-- `fwtOverwriteDistinguishAttack` is uniform strict PPT over
`(fwtPartyPort n, fwtIdealNetPort n)`. -/
theorem fwtOverwriteDistinguishAttack_isPPT (n : ℕ) [NeZero n] (k v₀ v₁ : List Bool) :
    (fwtOverwriteDistinguishAttack n k v₀ v₁).IsPPT (fwtPartyPort n) (fwtIdealNetPort n) := by
  let post : FwtReply → Bool := fun fr =>
    match fr with | .wrote accepted => accepted | _ => false
  have _ : ComputableInPolyTime fwtReplyEquiv encFwtReply
      (encSum encBool (encSilentOption encBits)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hpost : ComputableInPolyTime post encFwtReply encBool :=
    (show ComputableInPolyTime
        (fun fr : FwtReply => match fwtReplyEquiv fr with
          | .inl accepted => accepted
          | .inr _ => false)
        encFwtReply encBool by realize_ppt).of_enc_eq fun fr => by rcases fr with _ | _ <;> rfl
  have hstep2 := fwt_isOraclePPTOn_backQueryReturn (n := n) (.write k v₁) post hpost
  refine (fwt_isOraclePPTOn_backWrite k v₀ hstep2).congr fun _ _ _ _ => ?_
  dsimp only [fwtOverwriteDistinguishAttack, post]
  refine congrArg (ProbOracleComp.runWith _ · _) (congrArg (ProbOracleComp.lowerWith _ _)
    (congrArg _ (funext fun _ => congrArg _ (funext fun r => ?_))))
  rcases r with _ | (_ | _) <;> rfl

/-- With `2` queries, `fwtOverwriteDistinguishAttack` separates first-write-wins (`overwrite =
false`) from mutable overwrite (`overwrite = true`) with exact advantage `1` for every `n`, `C`,
`k`, `v₀`, `v₁`. -/
theorem advantage_fwtOverwriteDistinguishAttack_eq_one (n : ℕ) (C : Finset (Fin n))
    (k v₀ v₁ : List Bool) (z : List Bool) (κ : ℕ) :
    Game.advantage
      (fwtModeGame n false C (dummyAdversary n _ _) z
        (fwtOverwriteDistinguishAttack n k v₀ v₁) κ)
      (fwtModeGame n true C (dummyAdversary n _ _) z
        (fwtOverwriteDistinguishAttack n k v₀ v₁) κ) = 1 := by
  have heval : ∀ b : Bool,
      fwtModeGame n b C (dummyAdversary n _ _) z (fwtOverwriteDistinguishAttack n k v₀ v₁) κ =
        PMF.pure b := by
    intro b
    rw [fwtModeGame, exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [fwtOverwriteDistinguishAttack, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fwt, StateT.run, FwtState.step, insertTableIfAbsent]
    cases b <;> simp
  rw [heval false, heval true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

/-- **Concrete `WithinRuntime` separation witness for `fwtModeGame`:** under any polynomially
bounded reply-cap floor `minCap`, `2`-query PPT distinguisher `fwtOverwriteDistinguishAttack`
satisfies `WithinRuntime` along a single fixed `RuntimeBudget.IsPolynomial` schedule and
simultaneously refutes every `Game.IndistinguishableWithin` bound `ε` taking a `< 1` value on that
schedule. -/
theorem not_fwtMode_withinRuntime (n : ℕ) [NeZero n] (C : Finset (Fin n))
    (k v₀ v₁ : List Bool) (minCap : ℕ → ℕ) (hcap : PolynomiallyBounded minCap) :
    ∃ (Z : Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply)) (draw : Sampler) (budget : ℕ → RuntimeBudget),
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, minCap κ ≤ (budget κ).replyCap) ∧
      (∀ κ, WithinRuntime (fwtPartyPort n) (fwtIdealNetPort n) κ (budget κ) Z draw) ∧
      ∀ ε : ℕ → RuntimeBudget → ℝ≥0,
        (∃ κ, ε κ (budget κ) < 1) →
        ¬ Game.IndistinguishableWithin
          (fun Z' κ => sampled (exec (fwt n false).toProtocol (dummyAdversary n _ _) C Z')
            draw κ)
          (fun Z' κ => sampled (exec (fwt n true).toProtocol (dummyAdversary n _ _) C Z')
            draw κ)
          (fun κ (b : RuntimeBudget)
            (Z' : Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
              (RoutedNetR FwtReply FwtReply)) =>
            minCap κ ≤ b.replyCap ∧
              WithinRuntime (fwtPartyPort n) (fwtIdealNetPort n) κ b Z' draw)
          ε := by
  let Z := fwtOverwriteDistinguishAttack n k v₀ v₁
  let draw : Sampler := fun _ => pure []
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  obtain ⟨budget, hpoly, hle, hrun⟩ :=
    exists_polyRuntimeSchedule (fwtOverwriteDistinguishAttack_isPPT n k v₀ v₁) hdraw minCap hcap
  refine ⟨Z, draw, budget, hpoly, hle, hrun, fun ε ⟨κ, hlt⟩ hInd => ?_⟩
  have hle_adv := hInd κ (budget κ) Z ⟨hle κ, hrun κ⟩
  have hadv : Game.advantage
      (sampled (exec (fwt n false).toProtocol (dummyAdversary n _ _) C Z) draw κ)
      (sampled (exec (fwt n true).toProtocol (dummyAdversary n _ _) C Z) draw κ) = 1 := by
    simp only [sampled, draw, ProbComp.eval_pure, PMF.pure_bind]
    exact advantage_fwtOverwriteDistinguishAttack_eq_one n C k v₀ v₁ [] κ
  rw [hadv] at hle_adv
  exact not_lt_of_ge hle_adv hlt

/-- Two-call adversary demonstrating necessity of `dummyAdversary` in
`fwtMode_oneQuery_indistinguishableWithin`: upon receiving `()`, it writes `(k, v₀)` and `(k, v₁)`
to the backdoor and returns whether the second write succeeded. -/
@[expose] def fwtDoubleWriteAdv (n : ℕ) (k v₀ v₁ : List Bool) :
    ExecAdversary n FwtQuery FwtReply FwtQuery FwtReply Unit Bool := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle
      | () => StateT.lift do
        let _ ← queryNet (.inr (.write k v₀))
        match ← queryNet (.inr (.write k v₁)) with
        | .inr (.wrote accepted) => pure accepted
        | _ => pure false }

/-- `fwtDoubleWriteAdv` makes at most `2` network queries per activation. -/
theorem fwtDoubleWriteAdv_isBounded (n : ℕ) (k v₀ v₁ : List Bool) (κ : ℕ) (C : Finset (Fin n)) :
    ((fwtDoubleWriteAdv n k v₀ v₁) κ C).IsBounded 2 := by
  refine ⟨(OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 2), fun () s => ?_⟩
  dsimp only [fwtDoubleWriteAdv, StateT.lift, StateT.run, queryNet, ProbOracleComp.query]
  refine OracleComp.IsCostBounded.bind (n := 2) (m := 0) ?_ fun _ => .pure _ 0
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ => ?_
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 0) fun r => ?_
  rcases r with _ | (_ | _) <;> exact .pure _ 0

/-- One-query environment triggering `fwtDoubleWriteAdv`. -/
@[expose] def fwtDoubleWriteEnv (n : ℕ) : Environment n FwtQuery FwtReply Unit Bool :=
  fun _ _ => queryAdv ()

/-- `fwtDoubleWriteEnv` makes at most `1` external call. -/
theorem fwtDoubleWriteEnv_isQueryBounded (n κ : ℕ) (aux : List Bool) :
    OracleComp.IsQueryBounded (fwtDoubleWriteEnv n κ aux) 1 :=
  OracleComp.IsCostBounded.query _

/-- Behind `fwtDoubleWriteAdv`, the `1`-query environment `fwtDoubleWriteEnv` separates
first-write-wins (`overwrite = false`) from mutable overwrite (`overwrite = true`) with exact
advantage `1`. -/
theorem advantage_fwtDoubleWriteAdv_eq_one (n : ℕ) (C : Finset (Fin n))
    (k v₀ v₁ : List Bool) (z : List Bool) (κ : ℕ) :
    Game.advantage
      (fwtModeGame n false C (fwtDoubleWriteAdv n k v₀ v₁) z (fwtDoubleWriteEnv n) κ)
      (fwtModeGame n true C (fwtDoubleWriteAdv n k v₀ v₁) z (fwtDoubleWriteEnv n) κ) = 1 := by
  have heval : ∀ b : Bool,
      fwtModeGame n b C (fwtDoubleWriteAdv n k v₀ v₁) z (fwtDoubleWriteEnv n) κ = PMF.pure b := by
    intro b
    let M := execMachine (fwt n b).toProtocol (fwtDoubleWriteAdv n k v₀ v₁) κ C
    let st₀ : M.State := (PUnit.unit, ({} : FwtState))
    let st₁ : M.State := (PUnit.unit, (FwtState.step b (.write k v₁)
      (FwtState.step b (.write k v₀) {}).2).2)
    have hinit : M.init.eval = PMF.pure st₀ := by
      simp [M, execMachine, Machine.comp, corruptRouter, liftAdversary, Machine.liftRight,
        fwtDoubleWriteAdv, IdealFunctionality.toProtocol, fwt, ProbComp.eval_pure, st₀]
    have hstep : (M.handle (.inr ())).run st₀ = pure (b, st₁) := by
      dsimp only [M, execMachine, Machine.comp, corruptRouter, liftAdversary, Machine.liftRight,
        fwtDoubleWriteAdv, queryNet, IdealFunctionality.toProtocol, fwt, StateT.run, StateT.lift,
        st₀, st₁]
      simp [ProbOracleComp.sample_pure, Machine.liftRightProgram_bind,
        Machine.liftRightProgram_query, Machine.runFrom_bind, Machine.runFrom_query, routeNet]
      cases b <;> simp [StateT.run, Machine.liftRightProgram_pure, Machine.runFrom_pure,
        FwtState.step, insertTableIfAbsent] <;> rfl
    rw [fwtModeGame, exec, Machine.eval_run_of_init_pure _ _ hinit]
    rw [fwtDoubleWriteEnv, queryAdv, Machine.runFrom_query, hstep, Machine.closeEval_pure]
    simp
  rw [heval false, heval true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

end Cslib.Crypto.Protocols.UC
