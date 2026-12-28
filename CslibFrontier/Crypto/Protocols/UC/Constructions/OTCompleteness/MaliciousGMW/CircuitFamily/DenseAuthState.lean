/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulator
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete
import Batteries.Data.Vector.Lemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Non-Dependent Dense Wire-Table State for Circuit-Family Malicious GMW Simulation

Original library infrastructure (no cited external theorem) defining `DenseAuthState n`, a
non-dependent `List`-backed counterpart of `BoundedAuthState n M` carrying the exact same seven
fields with no `Fin M` parameter, together with a computable binary encoding and total
polynomial-time decoder (`encDenseAuthState`, `denseAuthStateDecoder`), capacity validity
(`DenseAuthState.Valid`), polynomial-time normalization (`DenseAuthState.normalizeCap`), an explicit
polynomial encoded-length bound (`denseAuthStateBound`), and an exact projection
`DenseAuthState.toBoundedAuthState` commuting step-for-step with `BoundedAuthState` initialization,
`AuthGMWState.evalWireOp`, `AuthGMWState.onInput`, `AuthGMWState.onBackdoor`, and honest-party
synchronization `gmwSimSyncHonest`.

## Model boundary and encoding choices

* **No `Fin M`, `of_finite`, or `Decoder.finite` on wires or wire tables.** Wire tables are framed
  `List`s indexed by `0, …, M - 1`, per-party rows use canonical-order `encFinFn n` (for fixed
  constant party count `n`) and raw `n`-bit `encBitString n`, and stored wire operations reuse
  `encAuthGMWWireOp n` and `authGMWWireOpDecoder` (little-endian binary `encNat` wire indices and
  unary `Fin n` owner indices). At `n = 0`, the empty row `Fin 0 → Option (AuthGMWWireOp 0)` decodes
  trivially by empty elimination on `Fin 0`, so `denseAuthStateDecoder n` is total for every
  `n : ℕ`.
* **Relation to the fixed-capacity `BoundedAuthState` codec.**
  `CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/MaliciousGMW/SimStep.lean`
  provides `encBoundedAuthState`, `boundedAuthStateDecoder`, `boundedAuthStateLenBound`, and
  `length_encBoundedAuthState_le` for a fixed capacity `M` and `[NeZero n]`. Those fix `M` in the
  type `BoundedAuthState n M` (via `Fin M` and `Decoder.finFn`), yielding a separate state type and
  decoder for each `M`, whereas a uniform circuit-family simulator needs one `κ`-independent state
  type and one uniform codec across growing `M`. `DenseAuthState n` removes `M` from the type using
  `List` tables and `Decoder.list` (total at `n = 0` as well), takes `M` at runtime in unary via
  `DenseAuthState.normalizeCap`, and does not import `SimStep.lean` (whose `encBoundedAuthState` is
  unexposed and which targets fixed-instance step certificates).
* **Unconditional state-size bound via normalization.** `DenseAuthState.normalizeCap M s` truncates
  or right-pads all five lists to exact length `M` and filters out any stored `AuthGMWWireOp n`
  failing `AuthGMWWireOp.inBounds M`. Every `Valid M` state encodes in at most
  `denseAuthStateBound n M = 24 * n * M ^ 2 + (16 * n ^ 2 + 80 * n + 18) * M + 9` bits (bounding
  each binary operand length `(encNat w).length` coarsely by `M` via `w < M < 2 ^ M` rather than
  `Nat.log2 M + 1` so the bound is a pure polynomial in `n` and `M`).
* **Exact alignment with `maliciousGMWAuthSim`.** `DenseAuthState.syncHonest` overwrites every
  wire slot `w < M` of each honest submitted party (`j ∉ Cset ∧ submitted j = true`), matching
  `gmwSimSyncHonest` on arbitrary states (not only monotone reachable ones), and filters candidate
  wire commands by `AuthGMWWireOp.inBounds M` so `Valid M` is preserved for arbitrary input specs.
* **Strict rows, no closure stacking.** Party rows have type `Fin n → α`, so a transition storing
  `Function.update row i v` or `fun j => … row j …` would retain the previous row (and, for
  `syncHonest`, the previous state) inside a closure. Every transition therefore first evaluates
  its new rows into `Vector`s and stores only `Vector.get` projections of them, and `.openTo` /
  `.deliverOpen` leave the state unchanged once the flag is set. `syncHonest` builds its command
  and opening lookup tables in one pass over `spec` and each `openWires r`, then pads and traverses
  the three synchronized wire tables once. Because padding scans the full length of each source
  list, an arbitrary state performs
  `O(|spec| + ∑ r, |openWires r| + L + (n ^ 2 + 1) * M + n + 1)` table operations (where
  `L = s.inputVal.length + s.wireCmd.length + s.openVote.length`), plus `n` membership checks in
  `Cset`, reducing to `O(|spec| + ∑ r, |openWires r| + (n ^ 2 + 1) * M + n + 1)` on `Valid M`
  states (with `+ M` at `n = 0` and `+ n + 1` at `M = 0`); this is an informal pass count of the
  executable definition, not a Lean machine-time theorem. `normalizeCap` and `syncHonest` keep
  their padding, tabulation, and lookup-table helpers private and publish `normalizeCap_eq` and
  `syncHonest_eq` for downstream reasoning, while `stepInput`, `stepBackdoor`, and `setRow` stay
  exposed so downstream uniform-simulator code can unfold single-step transitions without
  duplicating their bodies.
* **Scope.** All results belong to the fixed-`n`, static-corruption, pull-based word-port UC model;
  no equivalence with interactive Turing machine UC ([Canetti2020]) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DenseAuthState`: non-dependent `List`-backed seven-field state.
* `Cslib.Crypto.Protocols.UC.DenseAuthState.wireCmdRowDecoder`,
  `Cslib.Crypto.Protocols.UC.encDenseAuthState`,
  `Cslib.Crypto.Protocols.UC.denseAuthStateDecoder`: computable binary encoding and total
  polynomial-time decoder generated via `dec_structure` (for all `n : ℕ`).
* `Cslib.Crypto.Protocols.UC.denseAuthStateBound`: explicit polynomial encoded-length upper bound
  `O(n * M ^ 2 + n ^ 2 * M + M + 1)` (reducing to `18 * M + 9` at `n = 0` and `9` at `M = 0`).
* `Cslib.Crypto.Protocols.UC.DenseAuthState.Valid`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.empty`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.normalizeCap`: capacity validity invariant, empty state,
  and normalizing projection to capacity `M`.
* `Cslib.Crypto.Protocols.UC.DenseAuthState.toBoundedAuthState`: exact projection to
  `BoundedAuthState n M`.
* `Cslib.Crypto.Protocols.UC.DenseAuthState.setRow`: strict row write helper exposed solely for the
  exposed `stepInput` and `stepBackdoor` bodies.
* `Cslib.Crypto.Protocols.UC.DenseAuthState.evalWireOp`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.stepInput`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.stepBackdoor`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.syncHonest`: list-backed wire evaluation, party step,
  backdoor step, and honest-party synchronization.

## Main results

* `Cslib.Crypto.Protocols.UC.DenseAuthState.valid_empty`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.valid_normalizeCap`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.normalizeCap_eq`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.normalizeCap_eq_self_of_valid`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.Valid.stepInput`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.Valid.stepBackdoor`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.Valid.syncHonest`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.Valid.with_aborted`: validity and normalization laws.
* `Cslib.Crypto.Protocols.UC.DenseAuthState.length_enc_le_of_valid`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.length_enc_normalizeCap_le`: explicit polynomial
  encoded-length bounds.
* `Cslib.Crypto.Protocols.UC.DenseAuthState.computableInPolyTime_empty`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.computableInPolyTime_normalizeCap`: polynomial-time
  certificates for `empty` and `normalizeCap` given unary capacity `M`.
* `Cslib.Crypto.Protocols.UC.DenseAuthState.toBoundedAuthState_empty`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.toBoundedAuthState_normalizeCap`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.toBoundedAuthState_with_aborted`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.toAuthState_toBoundedAuthState_of_valid`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.evalWireOp_toAuthState`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.stepInput_toBoundedAuthState`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.stepInput_toAuthState`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.stepBackdoor_toBoundedAuthState`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.stepBackdoor_toAuthState`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.syncHonest_eq`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.toBoundedAuthState_syncHonest`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.toAuthState_syncHonest`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.syncHonest_idem`: exact step-for-step commutation with
  `BoundedAuthState`, `AuthGMWState`, and `gmwSimSyncHonest`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits via committed authenticated
  shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Turing.MultiTapeTM

/-! ### State type and computable binary codec -/

/-- Non-dependent `List`-backed representation of `BoundedAuthState n M` with no `Fin M` parameter.
In a `Valid M` state, all five lists have exact length `M` and every stored `AuthGMWWireOp n` has
all referenced wire IDs strictly below `M`. -/
@[ext]
structure DenseAuthState (n : ℕ) : Type where
  /-- Defined logical wire values, indexed by wire ID `w`. -/
  wires : List (Option Bool) := []
  /-- Write-once per-party input bits, indexed by wire ID `w`. -/
  inputVal : List (Fin n → Option Bool) := []
  /-- Write-once per-party wire-defining votes, indexed by wire ID `w`. -/
  wireCmd : List (Fin n → Option (AuthGMWWireOp n)) := []
  /-- Monotone opening votes `r ↦ j ↦ voted`, indexed by wire ID `w`. -/
  openVote : List (Fin n → Fin n → Bool) := []
  /-- Monotone opened flags `r ↦ opened`, indexed by wire ID `w`. -/
  opened : List (Fin n → Bool) := []
  /-- Global abort flag. -/
  aborted : Bool := false
  /-- Whether backdoor `.abort` is enabled (`decide Cset.Nonempty`). -/
  canAbort : Bool := false
  deriving DecidableEq

/-- Total polynomial-time decoder for a per-party `wireCmd` row
`Fin n → Option (AuthGMWWireOp n)`, decoding the empty `Fin 0` row trivially at `n = 0` and
reusing `authGMWWireOpDecoder` for `n ≥ 1`. -/
def DenseAuthState.wireCmdRowDecoder :
    (n : ℕ) → Decoder (encFinFn n (encSilentOption (encAuthGMWWireOp n)))
  | 0 =>
    { decode := fun _ i => Fin.elim0 i
      decode_enc := fun _ => funext fun i => Fin.elim0 i
      computable := (ComputableInPolyTime.const (fun i : Fin 0 => Fin.elim0 i)).exists_degree }
  | m + 1 => Decoder.finFn (m + 1) (Decoder.option (authGMWWireOpDecoder (m + 1)))

/-- Computable binary encoding and total polynomial-time decoder for `DenseAuthState n` in
declaration field order `(wires, inputVal, wireCmd, openVote, opened, aborted, canAbort)` via
right-nested `encProd`: framed `encList` wire tables, canonical-order `encFinFn n` party rows,
`encSilentOption` for optional entries, `encAuthGMWWireOp n` (unary `Fin n` owner, little-endian
**binary** `encNat` gate operands) for wire commands, raw `n`-bit `encBitString n` for Boolean
party vectors, and `encBool` for the two flags. Total for every `n : ℕ` (including `n = 0`) via
`DenseAuthState.wireCmdRowDecoder`. -/
dec_structure encDenseAuthState denseAuthStateDecoder (n : ℕ) : DenseAuthState n where
  wires : (Decoder.list (Decoder.option Decoder.bool)),
  inputVal : (Decoder.list (Decoder.finFn n (Decoder.option Decoder.bool))),
  wireCmd : (Decoder.list (DenseAuthState.wireCmdRowDecoder n)),
  openVote : (Decoder.list (Decoder.finFn n (Decoder.bitString n))),
  opened : (Decoder.list (Decoder.bitString n)),
  aborted : Decoder.bool,
  canAbort : Decoder.bool

/-- Explicit polynomial upper bound `24 * n * M ^ 2 + (16 * n ^ 2 + 80 * n + 18) * M + 9` on
`(encDenseAuthState n s).length` for any `DenseAuthState.Valid M s` state. -/
@[expose] def denseAuthStateBound (n M : ℕ) : ℕ :=
  24 * n * M ^ 2 + (16 * n ^ 2 + 80 * n + 18) * M + 9

namespace DenseAuthState

/-! ### Strict row storage -/

/-- Pad or truncate `l` to exact length `M` with default entry `d`, scanning all of `l` to compute
`l.length`. -/
private def padTo {α : Type} (M : ℕ) (l : List α) (d : α) : List α :=
  l.take M ++ List.replicate (M - l.length) d

/-- `l.set w row` with `row` evaluated into a `Vector` before it is stored, so the stored entry
retains neither `row` nor anything `row` captures. -/
@[expose] def setRow {n : ℕ} {α : Type} (l : List (Fin n → α)) (w : ℕ) (row : Fin n → α) :
    List (Fin n → α) :=
  let v := Vector.ofFn row
  l.set w v.get

/-- `l.map f` with every party row evaluated into a `Vector` before it is stored. -/
private def tabulateRows {n : ℕ} {α β : Type} (f : β → Fin n → α) (l : List β) :
    List (Fin n → α) :=
  (l.map fun b => Vector.ofFn (f b)).map fun v j => v.get j

/-- `l.map f` with every party-by-party matrix evaluated into nested `Vector`s before it is
stored. -/
private def tabulateMats {n : ℕ} {α β : Type} (f : β → Fin n → Fin n → α) (l : List β) :
    List (Fin n → Fin n → α) :=
  (l.map fun b => Vector.ofFn fun r => Vector.ofFn (f b r)).map fun v r j => (v.get r).get j

private theorem get_ofFn_eq {n : ℕ} {α : Type} (f : Fin n → α) : (Vector.ofFn f).get = f :=
  funext (Vector.get_ofFn f)

private theorem setRow_eq {n : ℕ} {α : Type} (l : List (Fin n → α)) (w : ℕ) (row : Fin n → α) :
    setRow l w row = l.set w row :=
  congrArg (l.set w) (get_ofFn_eq row)

private theorem tabulateRows_eq {n : ℕ} {α β : Type} (f : β → Fin n → α) (l : List β) :
    tabulateRows f l = l.map f := by
  simp [tabulateRows, Function.comp_def]

private theorem tabulateMats_eq {n : ℕ} {α β : Type} (f : β → Fin n → Fin n → α) (l : List β) :
    tabulateMats f l = l.map f := by
  simp [tabulateMats, Function.comp_def]

/-! ### Validity, empty state, and capacity normalization -/

/-- Capacity validity invariant for `DenseAuthState n`: all five wire tables have exact length `M`
and every stored `AuthGMWWireOp n` satisfies `AuthGMWWireOp.inBounds M = true`. -/
structure Valid {n : ℕ} (M : ℕ) (s : DenseAuthState n) : Prop where
  /-- `wires` has exact length `M`. -/
  wires_length : s.wires.length = M
  /-- `inputVal` has exact length `M`. -/
  inputVal_length : s.inputVal.length = M
  /-- `wireCmd` has exact length `M`. -/
  wireCmd_length : s.wireCmd.length = M
  /-- `openVote` has exact length `M`. -/
  openVote_length : s.openVote.length = M
  /-- `opened` has exact length `M`. -/
  opened_length : s.opened.length = M
  /-- Every stored wire command references only wire IDs strictly below `M`. -/
  wireCmd_inBounds : ∀ row ∈ s.wireCmd, ∀ j op, row j = some op → op.inBounds M = true

/-- Empty `DenseAuthState n` of capacity `M` with abort-enable flag `canAbort`. -/
@[expose] def empty {n : ℕ} (M : ℕ) (canAbort : Bool) : DenseAuthState n where
  wires := List.replicate M none
  inputVal := List.replicate M (fun _ => none)
  wireCmd := List.replicate M (fun _ => none)
  openVote := List.replicate M (fun _ _ => false)
  opened := List.replicate M (fun _ => false)
  aborted := false
  canAbort := canAbort

/-- Normalize an arbitrary `DenseAuthState n` to capacity `M` by truncating or right-padding each of
the five wire tables to exact length `M` and dropping any stored wire command whose operands are
not strictly below `M`. Filtered `wireCmd` rows are stored strictly, and `normalizeCap_eq` gives
the field-wise equation. -/
def normalizeCap {n : ℕ} (M : ℕ) (s : DenseAuthState n) : DenseAuthState n :=
  { wires := padTo M s.wires none
    inputVal := padTo M s.inputVal (fun _ => none)
    wireCmd := tabulateRows (fun row j => (row j).filter (·.inBounds M))
      (padTo M s.wireCmd (fun _ => none))
    openVote := padTo M s.openVote (fun _ _ => false)
    opened := padTo M s.opened (fun _ => false)
    aborted := s.aborted
    canAbort := s.canAbort }

/-- Field-wise operational equation for `normalizeCap M`, truncating or right-padding each wire
table to length `M` and retaining only wire commands satisfying `AuthGMWWireOp.inBounds M`. -/
theorem normalizeCap_eq {n : ℕ} (M : ℕ) (s : DenseAuthState n) :
    s.normalizeCap M =
      { wires := s.wires.take M ++ List.replicate (M - s.wires.length) none
        inputVal := s.inputVal.take M ++ List.replicate (M - s.inputVal.length) (fun _ => none)
        wireCmd :=
          (s.wireCmd.take M ++ List.replicate (M - s.wireCmd.length) (fun _ => none)).map
            fun (row : Fin n → Option (AuthGMWWireOp n)) j => (row j).filter (·.inBounds M)
        openVote :=
          s.openVote.take M ++ List.replicate (M - s.openVote.length) (fun _ _ => false)
        opened := s.opened.take M ++ List.replicate (M - s.opened.length) (fun _ => false)
        aborted := s.aborted
        canAbort := s.canAbort } := by
  simp only [normalizeCap, padTo, tabulateRows_eq]

@[simp] private theorem length_padTo {α : Type} (M : ℕ) (l : List α) (d : α) :
    (padTo M l d).length = M := by
  simp only [padTo, List.length_append, List.length_take, List.length_replicate]
  omega

private theorem padTo_eq_self {α : Type} {M : ℕ} {l : List α} (hl : l.length = M) (d : α) :
    padTo M l d = l := by
  simp [padTo, hl]

private theorem getD_padTo {α : Type} {M w : ℕ} (hw : w < M) (l : List α) (d : α) :
    (padTo M l d).getD w d = l.getD w d := by
  rw [padTo, List.getD_append_replicate, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hw]

/-- `DenseAuthState.empty M canAbort` is `Valid M`. -/
theorem valid_empty {n : ℕ} (M : ℕ) (canAbort : Bool) :
    (empty (n := n) M canAbort).Valid M where
  wires_length := List.length_replicate
  inputVal_length := List.length_replicate
  wireCmd_length := List.length_replicate
  openVote_length := List.length_replicate
  opened_length := List.length_replicate
  wireCmd_inBounds row hrow _ _ hop := by
    obtain rfl := List.eq_of_mem_replicate hrow
    cases hop

/-- `normalizeCap M s` is `Valid M` for every `s`, including unreachable states. -/
theorem valid_normalizeCap {n : ℕ} (M : ℕ) (s : DenseAuthState n) :
    (s.normalizeCap M).Valid M where
  wires_length := length_padTo M _ _
  inputVal_length := length_padTo M _ _
  wireCmd_length := by simp only [normalizeCap, tabulateRows_eq, List.length_map, length_padTo]
  openVote_length := length_padTo M _ _
  opened_length := length_padTo M _ _
  wireCmd_inBounds row hrow j op hop := by
    simp only [normalizeCap, tabulateRows_eq] at hrow
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrow
    exact (Option.filter_eq_some_iff.mp hop).2

/-- `normalizeCap M` is the identity on every `Valid M` state. -/
theorem normalizeCap_eq_self_of_valid {n M : ℕ} {s : DenseAuthState n} (hs : s.Valid M) :
    s.normalizeCap M = s := by
  have hwc : s.wireCmd.map (fun row j => (row j).filter (·.inBounds M)) = s.wireCmd := by
    refine (List.map_congr_left (g := _root_.id) fun row hrow => funext fun j => ?_).trans
      (List.map_id s.wireCmd)
    dsimp only [id_eq]
    cases h : row j with
    | none => rfl
    | some op => simp [Option.filter, hs.wireCmd_inBounds row hrow j op h]
  ext : 1 <;> simp only [normalizeCap, tabulateRows_eq, padTo_eq_self hs.wires_length,
    padTo_eq_self hs.inputVal_length, padTo_eq_self hs.wireCmd_length,
    padTo_eq_self hs.openVote_length, padTo_eq_self hs.opened_length, hwc]

/-- Updating the `aborted` flag preserves `Valid M`. -/
theorem Valid.with_aborted {n M : ℕ} {s : DenseAuthState n} (hs : s.Valid M) (b : Bool) :
    ({ s with aborted := b } : DenseAuthState n).Valid M :=
  ⟨hs.wires_length, hs.inputVal_length, hs.wireCmd_length, hs.openVote_length, hs.opened_length,
    hs.wireCmd_inBounds⟩

/-! ### Explicit polynomial encoded-length bound -/

private theorem length_encAuthGMWWireOp_le_of_inBounds {n M : ℕ} {op : AuthGMWWireOp n}
    (hop : op.inBounds M = true) :
    (encAuthGMWWireOp n op).length ≤ n + 3 * M + 5 := by
  have hnat : ∀ {w : ℕ}, w < M → (encNat w).length ≤ M := fun hw =>
    length_encNat_le_of_lt_two_pow (hw.trans Nat.lt_two_pow_self)
  simp only [encAuthGMWWireOp, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  cases op with
  | input owner =>
    have := owner.isLt
    simp only [authGMWWireOpEquiv, Equiv.coe_fn_mk]
    enc_len [encFinEnum_fin_apply]
  | gate g =>
    simp only [authGMWWireOpEquiv, Equiv.coe_fn_mk, encSum_inr, List.length_cons,
      encAuthGMWGateOp, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      authGMWGateOpEquiv]
    cases g with
    | const _ => enc_len
    | not w₁ =>
      have h1 := hnat (by simpa [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds] using hop)
      enc_len
    | xor w₁ w₂ | and w₁ w₂ =>
      obtain ⟨h1, h2⟩ : w₁ < M ∧ w₂ < M := by
        simpa [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds] using hop
      have hl1 := hnat h1
      have hl2 := hnat h2
      enc_len

/-- Every `Valid M` state encodes under `encDenseAuthState n` in at most `denseAuthStateBound n M`
bits (`O(n * M ^ 2 + n ^ 2 * M + M + 1)` across all `n, M : ℕ`, explicitly
`24 * n * M ^ 2 + (16 * n ^ 2 + 80 * n + 18) * M + 9`). -/
theorem length_enc_le_of_valid {n M : ℕ} {s : DenseAuthState n} (hs : s.Valid M) :
    (encDenseAuthState n s).length ≤ denseAuthStateBound n M := by
  have hoptBool : ∀ o : Option Bool, (encSilentOption encBool o).length ≤ 2 := fun o => by
    cases o <;> simp
  have h1 : (encList (encSilentOption encBool) s.wires).length ≤ M * (2 * 2 + 1) :=
    hs.wires_length ▸ length_encList_le _ s.wires fun o _ => hoptBool o
  have h2 : (encList (encFinFn n (encSilentOption encBool)) s.inputVal).length ≤
      M * (2 * (n * (2 * 2 + 1)) + 1) :=
    hs.inputVal_length ▸ length_encList_le _ s.inputVal fun row _ =>
      length_encFinFn_le n _ row fun j => hoptBool (row j)
  have h3 : (encList (encFinFn n (encSilentOption (encAuthGMWWireOp n))) s.wireCmd).length ≤
      M * (2 * (n * (2 * (n + 3 * M + 6) + 1)) + 1) := by
    refine (length_encList_le _ s.wireCmd fun row hrow =>
      length_encFinFn_le n _ row fun j => ?_).trans_eq (by rw [hs.wireCmd_length])
    cases h : row j with
    | none => simp
    | some op =>
      have hop := length_encAuthGMWWireOp_le_of_inBounds (hs.wireCmd_inBounds row hrow j op h)
      enc_len
  have h4 : (encList (encFinFn n (encBitString n)) s.openVote).length ≤
      M * (2 * (n * (2 * n + 1)) + 1) :=
    hs.openVote_length ▸ length_encList_le _ s.openVote fun row _ =>
      length_encFinFn_le n _ row fun r => by simp [encBitString_apply]
  have h5 : (encList (encBitString n) s.opened).length ≤ M * (2 * n + 1) :=
    hs.opened_length ▸ length_encList_le _ s.opened fun row _ => by simp [encBitString_apply]
  have hsum :
      2 * (M * (2 * 2 + 1) + M * (2 * (n * (2 * 2 + 1)) + 1) +
        M * (2 * (n * (2 * (n + 3 * M + 6) + 1)) + 1) +
        M * (2 * (n * (2 * n + 1)) + 1) + M * (2 * n + 1)) + 9 =
      denseAuthStateBound n M := by
    dsimp only [denseAuthStateBound]
    ring
  simp only [encDenseAuthState_apply, encDenseAuthStateFields, length_encProd, encBool_apply,
    List.length_singleton]
  omega

/-- Unconditional encoded-length bound after `normalizeCap M`, valid even for unreachable `s`. -/
theorem length_enc_normalizeCap_le {n : ℕ} (M : ℕ) (s : DenseAuthState n) :
    (encDenseAuthState n (s.normalizeCap M)).length ≤ denseAuthStateBound n M :=
  length_enc_le_of_valid (valid_normalizeCap M s)

/-! ### Polynomial-time `empty` and `normalizeCap` -/

section PolyTime

open ComputableInPolyTime

private theorem computable_padTo {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {M : γ → ℕ} {l : γ → List α} (d : α)
    (hM : ComputableInPolyTime M encIn encUnary)
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun a => padTo (M a) (l a) d) encIn (encList encA) :=
  listAppend' (listTakeWithInput hl hM) (replicate (unary_sub' hM (length_list' hl)) (const d))

/-- Constructing `DenseAuthState.empty` from a unary capacity `M` and a Boolean `canAbort` flag is
polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_empty (n : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {M : γ → ℕ} {canAbort : γ → Bool}
    (hM : ComputableInPolyTime M encIn encUnary)
    (hca : ComputableInPolyTime canAbort encIn encBool) :
    ComputableInPolyTime (fun a => (empty (M a) (canAbort a) : DenseAuthState n))
      encIn (encDenseAuthState n) :=
  encDenseAuthState_mk_polyTime n
    (replicate hM (const none))
    (replicate hM (const (fun _ => none)))
    (replicate hM (const (fun _ => none)))
    (replicate hM (const (fun _ _ => false)))
    (replicate hM (const (fun _ => false)))
    (const false) hca

/-- Normalizing a `DenseAuthState n` to a unary capacity `M` via `normalizeCap` is polynomial-time.
-/
@[fun_prop] theorem computableInPolyTime_normalizeCap (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {M : γ → ℕ} {s : γ → DenseAuthState n}
    (hM : ComputableInPolyTime M encIn encUnary)
    (hs : ComputableInPolyTime s encIn (encDenseAuthState n)) :
    ComputableInPolyTime (fun a => (s a).normalizeCap (M a))
      encIn (encDenseAuthState n) := by
  let encOp := encAuthGMWWireOp n
  let encRow := encFinFn n (encSilentOption encOp)
  have hwcPad := computable_padTo (fun _ => none) hM (encDenseAuthState_wireCmd_polyTime n hs)
  have hMB : ComputableInPolyTime (fun p : γ × (Fin n → Option (AuthGMWWireOp n)) => M p.1)
      (encProd encIn encRow) encNat :=
    unary_to_binary.comp (by realize_ppt)
  have hrow := snd encIn encRow
  have hwc : ComputableInPolyTime
      (fun a => tabulateRows
        (fun (row : Fin n → Option (AuthGMWWireOp n)) j => (row j).filter (·.inBounds (M a)))
        (padTo (M a) (s a).wireCmd (fun _ => none)))
      encIn (encList encRow) := by
    simp only [tabulateRows_eq]
    refine mapWithInput hwcPad (finFn fun j => ?_)
    have hentry : ComputableInPolyTime (fun p : γ × (Fin n → Option (AuthGMWWireOp n)) => p.2 j)
        (encProd encIn encRow) (encSilentOption encOp) :=
      (listGetDWithInput (ofFn_finFn hrow) (const j.val) none).of_enc_eq fun _ =>
        congrArg _ (by simp [List.getD_eq_getElem?_getD])
    have hop := snd (encProd encIn encRow) encOp
    have hinb := computable_authGMWWireOp_inBounds n (hMB.comp (fst _ encOp)) hop
    refine (optionElimWithInput
      (body := fun p op => if op.inBounds (M p.1) = true then some op else none)
      hentry (const none)
      (hinb.ite' ((optionSome encOp).comp hop) (const none))).of_enc_eq fun ⟨_, row⟩ =>
      congrArg _ ?_
    dsimp only
    cases row j <;> rfl
  exact encDenseAuthState_mk_polyTime n
    (computable_padTo none hM (encDenseAuthState_wires_polyTime n hs))
    (computable_padTo (fun _ => none) hM (encDenseAuthState_inputVal_polyTime n hs))
    hwc
    (computable_padTo (fun _ _ => false) hM (encDenseAuthState_openVote_polyTime n hs))
    (computable_padTo (fun _ => false) hM (encDenseAuthState_opened_polyTime n hs))
    (encDenseAuthState_aborted_polyTime n hs)
    (encDenseAuthState_canAbort_polyTime n hs)

end PolyTime

/-! ### Projection to `BoundedAuthState` and list-backed transitions -/

/-- Project a `DenseAuthState n` to `BoundedAuthState n M` by reading each wire slot `w : Fin M`
with default fallbacks and narrowing stored `AuthGMWWireOp n` entries via `FinWireOp.ofWireOp? M`.
-/
@[expose] def toBoundedAuthState {n : ℕ} (M : ℕ) (s : DenseAuthState n) :
    BoundedAuthState n M where
  wires w := s.wires.getD w.val none
  inputVal w j := s.inputVal.getD w.val (fun _ => none) j
  wireCmd w j := (s.wireCmd.getD w.val (fun _ => none) j).bind (FinWireOp.ofWireOp? M)
  openVote w r j := s.openVote.getD w.val (fun _ _ => false) r j
  opened w r := s.opened.getD w.val (fun _ => false) r
  aborted := s.aborted
  canAbort := s.canAbort

/-- Evaluate a wire-defining operation against the `wires` and `inputVal` lists of `s`, delegating
to the shared `AuthGMWWireOp.eval` evaluator. -/
@[expose] def evalWireOp {n : ℕ} (s : DenseAuthState n) (w : ℕ)
    (op : AuthGMWWireOp n) : Option Bool :=
  op.eval (fun u => s.wires.getD u none) (fun u j => s.inputVal.getD u (fun _ => none) j) w

/-- Pure party-port step on `DenseAuthState n` at wire capacity `M`, matching
`AuthGMWState.onInput` on `Valid M` states. Updated rows are stored strictly (`setRow`), and a
repeated `.openTo` leaves the state unchanged. -/
@[expose] def stepInput {n : ℕ} (M : ℕ) (i : Fin n) (x : AuthGMWInput n)
    (s : DenseAuthState n) : Option AuthGMWOutput × DenseAuthState n :=
  match x with
  | .commitInput w owner b =>
    let cmdRow := s.wireCmd.getD w (fun _ => none)
    if decide (w < M) && (cmdRow i).isNone then
      let inVal' :=
        if i = owner then
          setRow s.inputVal w (Function.update (s.inputVal.getD w (fun _ => none)) owner (some b))
        else s.inputVal
      (none, { s with
        wireCmd := setRow s.wireCmd w (Function.update cmdRow i (some (.input owner)))
        inputVal := inVal' })
    else (none, s)
  | .gate w op =>
    let cmdRow := s.wireCmd.getD w (fun _ => none)
    if decide (w < M) && op.inBounds M && (cmdRow i).isNone then
      (none, { s with wireCmd := setRow s.wireCmd w (Function.update cmdRow i (some (.gate op))) })
    else (none, s)
  | .openTo w recipient =>
    let row := s.openVote.getD w (fun _ _ => false)
    if decide (w < M) && !row recipient i then
      let votes := Vector.ofFn (Function.update (row recipient) i true)
      (none, { s with openVote := setRow s.openVote w (Function.update row recipient votes.get) })
    else (none, s)
  | .queryWire w =>
    if decide (w < M) && (s.wires.getD w none).isSome then (some .wireReady, s)
    else if s.aborted then (some .aborted, s)
    else (none, s)
  | .queryOpen w =>
    if decide (w < M) && s.opened.getD w (fun _ => false) i then
      ((s.wires.getD w none).map .opened, s)
    else if s.aborted then (some .aborted, s)
    else (none, s)

/-- Pure backdoor step on `DenseAuthState n` at wire capacity `M`, matching
`AuthGMWState.onBackdoor` on `Valid M` states. Updated rows are stored strictly (`setRow`), a
repeated `.deliverOpen` leaves the state unchanged, and status replies carry evaluated rows. -/
@[expose] def stepBackdoor {n : ℕ} (M : ℕ) (q : AuthGMWBackQ n)
    (s : DenseAuthState n) : AuthGMWBackR n × DenseAuthState n :=
  match q with
  | .queryWire w op =>
    if decide (w < M) then
      let cmdRow := s.wireCmd.getD w (fun _ => none)
      let votes := Vector.ofFn fun i => op.inBounds M && decide (cmdRow i = some op)
      (.wireStatus votes.get (s.wires.getD w none).isSome s.aborted, s)
    else (.wireStatus (fun _ => false) false s.aborted, s)
  | .queryOpen w r =>
    if decide (w < M) then
      let votes := Vector.ofFn (s.openVote.getD w (fun _ _ => false) r)
      (.openStatus votes.get (s.opened.getD w (fun _ => false) r) s.aborted, s)
    else (.openStatus (fun _ => false) false s.aborted, s)
  | .deliverWire w op =>
    let cmdRow := s.wireCmd.getD w (fun _ => none)
    let allVoted := (List.finRange n).all fun i => cmdRow i == some op
    if decide (w < M) && op.inBounds M && !s.aborted && (s.wires.getD w none).isNone &&
        allVoted then
      match s.evalWireOp w op with
      | some v => (.ack, { s with wires := s.wires.set w (some v) })
      | none => (.ack, s)
    else (.ack, s)
  | .deliverOpen w r =>
    let row := s.opened.getD w (fun _ => false)
    let voteRow := s.openVote.getD w (fun _ _ => false) r
    let allVoted := (List.finRange n).all fun i => voteRow i
    if decide (w < M) && !s.aborted && (s.wires.getD w none).isSome && allVoted && !row r then
      (.ack, { s with opened := setRow s.opened w (Function.update row r true) })
    else (.ack, s)
  | .abort => if s.canAbort then (.ack, { s with aborted := true }) else (.ack, s)

private def wireOpTable {n : ℕ} (M : ℕ) (spec : List (ℕ × AuthGMWWireOp n)) :
    Array (Option (AuthGMWWireOp n)) :=
  spec.foldr (fun p t => t.setIfInBounds p.1 (if p.2.inBounds M then some p.2 else none))
    (Array.replicate M none)

private def openFlagTable (M : ℕ) (ws : List ℕ) : Array Bool :=
  ws.foldl (fun t w => t.setIfInBounds w true) (Array.replicate M false)

/-- Synchronize honest parties' dummy `false` input commitments, canonical wire commands from
`spec` (filtered by `AuthGMWWireOp.inBounds M`), and opening votes from `openWires` across all
`w < M`, matching `gmwSimSyncHonest` under `toBoundedAuthState` when instantiated with `gmwCapVal`,
`gmwWireSpec`, and `gmwPartyOpenWires`. The lookup tables are built once and all rows are stored
strictly; padding scans the full lengths of `s.inputVal`, `s.wireCmd`, and `s.openVote`, so an
arbitrary state performs `O(|spec| + ∑ r, |openWires r| + L + (n ^ 2 + 1) * M + n + 1)` table
operations (where `L = s.inputVal.length + s.wireCmd.length + s.openVote.length`), reducing to
`O(|spec| + ∑ r, |openWires r| + (n ^ 2 + 1) * M + n + 1)` on `Valid M` states, plus `n`
membership checks in `Cset`. `syncHonest_eq` gives the pointwise form. -/
def syncHonest {n : ℕ} (M wIn : ℕ) (spec : List (ℕ × AuthGMWWireOp n))
    (openWires : Fin n → List ℕ) (Cset : Finset (Fin n)) (submitted : Fin n → Bool)
    (s : DenseAuthState n) : DenseAuthState n :=
  let sync := Vector.ofFn fun j : Fin n => decide (j ∉ Cset) && submitted j
  let ops := wireOpTable M spec
  let flags := Vector.ofFn fun r => openFlagTable M (openWires r)
  { s with
    inputVal := tabulateRows
      (fun p j =>
        if sync.get j then
          if j.val * wIn ≤ p.2 ∧ p.2 < (j.val + 1) * wIn then some false else none
        else p.1 j)
      (padTo M s.inputVal (fun _ => none)).zipIdx
    wireCmd := tabulateRows (fun p j => if sync.get j then p.2 else p.1 j)
      ((padTo M s.wireCmd (fun _ => none)).zip ops.toList)
    openVote := tabulateMats
      (fun p r j => if sync.get j then (flags.get r).getD p.2 false else p.1 r j)
      (padTo M s.openVote (fun _ _ => false)).zipIdx }

private theorem size_wireOpTable {n : ℕ} (M : ℕ) (spec : List (ℕ × AuthGMWWireOp n)) :
    (wireOpTable M spec).size = M := by
  induction spec with
  | nil => exact Array.size_replicate
  | cons p spec ih => exact Array.size_setIfInBounds.trans ih

private theorem getElem_wireOpTable {n M w : ℕ} (spec : List (ℕ × AuthGMWWireOp n))
    (hw : w < (wireOpTable M spec).size) :
    (wireOpTable M spec)[w] =
      ((spec.find? (·.1 == w)).map Prod.snd).filter (·.inBounds M) := by
  induction spec with
  | nil => simp [wireOpTable]
  | cons p spec ih =>
    have hw' : w < (wireOpTable M spec).size := by simpa only [size_wireOpTable] using hw
    change ((wireOpTable M spec).setIfInBounds p.1 _)[w]'_ = _
    refine (Array.getElem_setIfInBounds hw').trans ?_
    rw [ih hw', List.find?_cons]
    by_cases h : p.1 = w
    · simp [h, Option.filter]
    · simp only [h, beq_eq_false_iff_ne.mpr h, ↓reduceIte]

private theorem getD_openFlagTable {M w : ℕ} (hw : w < M) (ws : List ℕ) :
    (openFlagTable M ws).getD w false = ws.contains w := by
  suffices h : ∀ t : Array Bool, w < t.size →
      (ws.foldl (fun t w => t.setIfInBounds w true) t).getD w false =
        (t.getD w false || ws.contains w) by
    simpa [openFlagTable, hw] using h (Array.replicate M false) (by simpa using hw)
  induction ws with
  | nil => simp
  | cons v ws ih =>
    intro t ht
    rw [List.foldl_cons, ih _ (by simpa using ht)]
    rcases eq_or_ne v w with rfl | h
    · simp [Array.getD, ht]
    · simp [Array.getD, ht, h, h.symm]

private theorem zipIdx_padTo {α : Type} (M : ℕ) (l : List α) (d : α) :
    (padTo M l d).zipIdx = (List.range M).map fun w => (l.getD w d, w) :=
  List.ext_getElem (by simp) fun w h _ => by
    have hw : w < (padTo M l d).length := by simpa using h
    rw [List.getElem_zipIdx, List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ d hw,
      getD_padTo (by simpa using hw), Nat.zero_add]

/-- Pointwise form of `syncHonest`: every wire table is the `List.range M` tabulation of its
per-wire lookup (`List.getD`, `List.find?`, `List.contains`). -/
theorem syncHonest_eq {n : ℕ} (M wIn : ℕ) (spec : List (ℕ × AuthGMWWireOp n))
    (openWires : Fin n → List ℕ) (Cset : Finset (Fin n)) (submitted : Fin n → Bool)
    (s : DenseAuthState n) :
    s.syncHonest M wIn spec openWires Cset submitted =
      { s with
        inputVal := (List.range M).map fun w j =>
          if decide (j ∉ Cset) && submitted j then
            if j.val * wIn ≤ w ∧ w < (j.val + 1) * wIn then some false else none
          else s.inputVal.getD w (fun _ => none) j
        wireCmd := (List.range M).map fun w j =>
          if decide (j ∉ Cset) && submitted j then
            ((spec.find? (·.1 == w)).map Prod.snd).filter (·.inBounds M)
          else s.wireCmd.getD w (fun _ => none) j
        openVote := (List.range M).map fun w r j =>
          if decide (j ∉ Cset) && submitted j then (openWires r).contains w
          else s.openVote.getD w (fun _ _ => false) r j } := by
  simp only [syncHonest, tabulateRows_eq, tabulateMats_eq, zipIdx_padTo, List.map_map,
    Vector.get_ofFn, mk.injEq, true_and, and_true]
  refine ⟨rfl, ?_, List.map_congr_left fun w hw => ?_⟩
  · refine List.ext_getElem (by simp [size_wireOpTable]) fun w h _ => ?_
    have hw : w < M := by simpa [size_wireOpTable] using h
    simp only [List.getElem_map, List.getElem_zip, Array.getElem_toList, getElem_wireOpTable,
      List.getElem_range]
    rw [← List.getD_eq_getElem _ (fun _ => none) (by simpa using hw), getD_padTo hw]
  · simp only [Function.comp_def, getD_openFlagTable (List.mem_range.mp hw)]

/-! ### Validity preservation -/

private theorem wireCmd_getD_inBounds {n M : ℕ} {s : DenseAuthState n} (hs : s.Valid M)
    (w : ℕ) (j : Fin n) {op : AuthGMWWireOp n}
    (hop : s.wireCmd.getD w (fun _ => none) j = some op) : op.inBounds M = true := by
  by_cases hw : w < s.wireCmd.length
  · rw [List.getD_eq_getElem _ _ hw] at hop
    exact hs.wireCmd_inBounds _ (List.getElem_mem hw) j op hop
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hw)] at hop
    cases hop

private theorem wireCmd_setRow_inBounds {n M : ℕ} {s : DenseAuthState n} (hs : s.Valid M)
    (w : ℕ) (i : Fin n) {op₀ : AuthGMWWireOp n} (h₀ : op₀.inBounds M = true) :
    ∀ row ∈ setRow s.wireCmd w
        (Function.update (s.wireCmd.getD w (fun _ => none)) i (some op₀)),
      ∀ j op, row j = some op → op.inBounds M = true := by
  intro row hrow j op hop
  rw [setRow_eq] at hrow
  rcases List.mem_or_eq_of_mem_set hrow with hmem | rfl
  · exact hs.wireCmd_inBounds row hmem j op hop
  · by_cases hji : j = i
    · subst hji
      rw [Function.update_self, Option.some.injEq] at hop
      exact hop ▸ h₀
    · rw [Function.update_of_ne hji] at hop
      exact wireCmd_getD_inBounds hs w j hop

/-- `stepInput M` preserves `Valid M`. -/
theorem Valid.stepInput {n M : ℕ} {s : DenseAuthState n} (hs : s.Valid M)
    (i : Fin n) (x : AuthGMWInput n) : (s.stepInput M i x).2.Valid M := by
  cases x <;> dsimp only [DenseAuthState.stepInput] <;> split_ifs with h1 <;> try exact hs
  · exact { hs with
      inputVal_length := by simp [setRow_eq, hs.inputVal_length]
      wireCmd_length := by simp [setRow_eq, hs.wireCmd_length]
      wireCmd_inBounds := wireCmd_setRow_inBounds hs _ i rfl }
  · exact { hs with
      wireCmd_length := by simp [setRow_eq, hs.wireCmd_length]
      wireCmd_inBounds := wireCmd_setRow_inBounds hs _ i rfl }
  · simp only [Bool.and_eq_true] at h1
    exact { hs with
      wireCmd_length := by simp [setRow_eq, hs.wireCmd_length]
      wireCmd_inBounds := wireCmd_setRow_inBounds hs _ i h1.1.2 }
  · exact { hs with openVote_length := by simp [setRow_eq, hs.openVote_length] }

/-- `stepBackdoor M` preserves `Valid M`. -/
theorem Valid.stepBackdoor {n M : ℕ} {s : DenseAuthState n} (hs : s.Valid M)
    (q : AuthGMWBackQ n) : (s.stepBackdoor M q).2.Valid M := by
  cases q <;> dsimp only [DenseAuthState.stepBackdoor] <;> split_ifs <;> try exact hs
  · cases s.evalWireOp _ _ with
    | none => exact hs
    | some _ => exact { hs with wires_length := by simp [hs.wires_length] }
  · exact { hs with opened_length := by simp [setRow_eq, hs.opened_length] }
  · exact hs.with_aborted true

/-- `syncHonest M` preserves `Valid M` for arbitrary `spec` and `openWires`. -/
theorem Valid.syncHonest {n M : ℕ} {s : DenseAuthState n} (hs : s.Valid M)
    (wIn : ℕ) (spec : List (ℕ × AuthGMWWireOp n)) (openWires : Fin n → List ℕ)
    (Cset : Finset (Fin n)) (submitted : Fin n → Bool) :
    (s.syncHonest M wIn spec openWires Cset submitted).Valid M where
  wires_length := hs.wires_length
  inputVal_length := by simp [syncHonest_eq]
  wireCmd_length := by simp [syncHonest_eq]
  openVote_length := by simp [syncHonest_eq]
  opened_length := hs.opened_length
  wireCmd_inBounds row hrow j op hop := by
    rw [syncHonest_eq] at hrow
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hrow
    dsimp only at hop
    split_ifs at hop
    · exact (Option.filter_eq_some_iff.mp hop).2
    · exact wireCmd_getD_inBounds hs w j hop

/-! ### Exact commutation with `BoundedAuthState`, `AuthGMWState`, and `gmwSimSyncHonest` -/

private theorem getD_set_ite {α : Type} {l : List α} {w : ℕ} (hw : w < l.length)
    (v d : α) (w' : ℕ) : (l.set w v).getD w' d = if w' = w then v else l.getD w' d := by
  by_cases h : w' = w
  · subst h
    simp only [↓reduceIte, Cslib.ForMathlib.List.getD_set_self hw]
  · simp only [h, ↓reduceIte, Cslib.ForMathlib.List.getD_set_ne (Ne.symm h)]

private theorem getD_set_update {ι α : Type} [DecidableEq ι] {l : List (ι → α)} {w : ℕ}
    (hw : w < l.length) (d : ι → α) (i : ι) (v : α) (w' : ℕ) (j : ι) :
    (l.set w (Function.update (l.getD w d) i v)).getD w' d j =
      if w' = w ∧ j = i then v else l.getD w' d j := by
  rw [getD_set_ite hw]
  by_cases h1 : w' = w <;> by_cases h2 : j = i <;> simp [h1, h2]

private theorem getD_ite_lt {α : Type} {M : ℕ} {l : List α} (hl : l.length = M) (d : α) (w : ℕ) :
    (if w < M then l.getD w d else d) = l.getD w d := by
  split_ifs with h
  · rfl
  · exact (List.getD_eq_default l d (by omega)).symm

/-- `toBoundedAuthState M` maps `empty M canAbort` to `{ canAbort := canAbort }`. -/
@[simp] theorem toBoundedAuthState_empty (n M : ℕ) (canAbort : Bool) :
    (empty (n := n) M canAbort).toBoundedAuthState M = { canAbort := canAbort } := by
  simp only [toBoundedAuthState, empty, BoundedAuthState.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · funext w
      simp [w.isLt]

/-- `normalizeCap M` leaves `toBoundedAuthState M` unchanged on every state `s`. -/
@[simp] theorem toBoundedAuthState_normalizeCap {n : ℕ} (M : ℕ) (s : DenseAuthState n) :
    (s.normalizeCap M).toBoundedAuthState M = s.toBoundedAuthState M := by
  simp only [toBoundedAuthState, normalizeCap, tabulateRows_eq, BoundedAuthState.mk.injEq,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact funext fun w => getD_padTo w.isLt _ _
  · exact funext fun w => getD_padTo w.isLt _ _
  · funext w j
    have hlt : w.val < (padTo M s.wireCmd (fun _ => none)).length :=
      (length_padTo M _ _).symm ▸ w.isLt
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map,
      ← List.getD_eq_getElem _ (fun _ => none) hlt, getD_padTo w.isLt]
    cases h : s.wireCmd.getD w.val (fun _ => none) j with
    | none => rfl
    | some op =>
      cases hb : op.inBounds M
      · simp [Option.filter, hb, FinWireOp.ofWireOp?_eq_none_of_not_inBounds hb]
      · simp [Option.filter, hb]
  · exact funext fun w => getD_padTo w.isLt _ _
  · exact funext fun w => getD_padTo w.isLt _ _

/-- Setting `aborted` commutes with `toBoundedAuthState M` and `BoundedAuthState.ofAuthState M`. -/
theorem toBoundedAuthState_with_aborted {n : ℕ} (M : ℕ) (s : DenseAuthState n) (b : Bool) :
    ({ s with aborted := b } : DenseAuthState n).toBoundedAuthState M =
      BoundedAuthState.ofAuthState M
        { (s.toBoundedAuthState M).toAuthState with aborted := b } := by
  simp only [toBoundedAuthState, BoundedAuthState.ofAuthState, BoundedAuthState.toAuthState,
    Fin.is_lt, ↓reduceDIte, BoundedAuthState.mk.injEq, true_and, and_true]
  funext w j
  cases (s.wireCmd.getD w.val (fun _ => none) j).bind (FinWireOp.ofWireOp? M) with
  | none => rfl
  | some fop => simp [FinWireOp.ofWireOp?_toWireOp]

/-- On any `Valid M` state, `(s.toBoundedAuthState M).toAuthState` reads each table directly via
`List.getD` (with no `FinWireOp` narrowing loss and default values at indices `≥ M`). -/
theorem toAuthState_toBoundedAuthState_of_valid {n M : ℕ} {s : DenseAuthState n}
    (hs : s.Valid M) :
    (s.toBoundedAuthState M).toAuthState =
      { cap := M
        wires := fun w => s.wires.getD w none
        inputVal := fun w j => s.inputVal.getD w (fun _ => none) j
        wireCmd := fun w j => s.wireCmd.getD w (fun _ => none) j
        openVote := fun w r j => s.openVote.getD w (fun _ _ => false) r j
        opened := fun w r => s.opened.getD w (fun _ => false) r
        aborted := s.aborted
        canAbort := s.canAbort } := by
  simp only [BoundedAuthState.toAuthState, toBoundedAuthState, AuthGMWState.mk.injEq,
    true_and, and_true]
  refine ⟨funext (getD_ite_lt hs.wires_length none), ?_, ?_, ?_, ?_⟩
  · exact funext fun w => funext fun j => by
      simpa [apply_ite (fun f : Fin n → Option Bool => f j)] using
        congrFun (getD_ite_lt hs.inputVal_length (fun _ => none) w) j
  · funext w j
    split_ifs with hw
    · cases hc : s.wireCmd.getD w (fun _ => none) j with
      | none => rfl
      | some op => exact finWireOp_roundtrip (wireCmd_getD_inBounds hs w j hc)
    · rw [List.getD_eq_default _ _ (hs.wireCmd_length ▸ Nat.le_of_not_lt hw)]
  · exact funext fun w => funext fun r => funext fun j => by
      by_cases hw : w < M <;> simp [hw, hs.openVote_length]
  · exact funext fun w => funext fun r => by
      by_cases hw : w < M <;> simp [hw, hs.opened_length]

/-- `DenseAuthState.evalWireOp` agrees with `AuthGMWState.evalWireOp` on
`(s.toBoundedAuthState M).toAuthState` for any state `s` whenever every wire read by `op` lies
strictly below `M` (`w < M` for `.input`, and `u < M` for every `u ∈ op.deps` for `.gate`). -/
theorem evalWireOp_toAuthState {n M : ℕ} (s : DenseAuthState n) {w : ℕ} {op : AuthGMWWireOp n}
    (hread : match op with
      | .input _ => w < M
      | .gate _ => ∀ u ∈ op.deps, u < M) :
    s.evalWireOp w op = (s.toBoundedAuthState M).toAuthState.evalWireOp w op := by
  rw [← op.eval_state (s.toBoundedAuthState M).toAuthState w]
  refine AuthGMWWireOp.eval_congr (fun u hu => ?_) (fun owner hop => ?_)
  · cases op with
    | input _ => simp [AuthGMWWireOp.deps] at hu
    | gate _ =>
      simp only [BoundedAuthState.toAuthState, toBoundedAuthState, hread u hu, ↓reduceDIte]
  · subst hop
    simp only [BoundedAuthState.toAuthState, toBoundedAuthState, hread, ↓reduceDIte]

/-- On any `Valid M` state, `stepInput M` commutes with `AuthGMWState.onInput` through
`toBoundedAuthState M` and `BoundedAuthState.ofAuthState M`. -/
theorem stepInput_toBoundedAuthState {n M : ℕ} {s : DenseAuthState n} (hs : s.Valid M)
    (i : Fin n) (x : AuthGMWInput n) :
    Prod.map _root_.id (toBoundedAuthState M) (s.stepInput M i x) =
      Prod.map _root_.id (BoundedAuthState.ofAuthState M)
        ((s.toBoundedAuthState M).toAuthState.onInput i x) := by
  rw [toAuthState_toBoundedAuthState_of_valid hs]
  cases x with
  | commitInput w owner b =>
    dsimp only [stepInput, AuthGMWState.onInput]
    simp only [Bool.and_eq_true, decide_eq_true_eq, setRow_eq]
    split_ifs with h1 h2 <;> try rfl
    · simp only [Prod.map_apply, id_eq, toBoundedAuthState, BoundedAuthState.ofAuthState,
        getD_set_update (hs.inputVal_length ▸ h1.1), getD_set_update (hs.wireCmd_length ▸ h1.1)]
    · simp only [Prod.map_apply, id_eq, toBoundedAuthState, BoundedAuthState.ofAuthState,
        getD_set_update (hs.wireCmd_length ▸ h1.1)]
  | gate w op =>
    dsimp only [stepInput, AuthGMWState.onInput]
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, setRow_eq]
    split_ifs with h1 <;> try rfl
    simp only [Prod.map_apply, id_eq, toBoundedAuthState, BoundedAuthState.ofAuthState,
      getD_set_update (hs.wireCmd_length ▸ h1.1)]
  | openTo w recipient =>
    dsimp only [stepInput, AuthGMWState.onInput]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', setRow_eq, get_ofFn_eq]
    split_ifs with h1 h2 h2 <;> try first | rfl | exact absurd h1.1 h2
    all_goals
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq, toBoundedAuthState,
        BoundedAuthState.ofAuthState, BoundedAuthState.mk.injEq, true_and, and_true]
      funext w' r' j
    · rw [getD_set_ite (hs.openVote_length ▸ h2)]
      by_cases hw : w'.val = w <;> by_cases hr : r' = recipient <;> by_cases hj : j = i <;>
        simp [hw, hr, hj]
    · have hset : s.openVote.getD w (fun _ _ => false) recipient i = true := by simpa [h2] using h1
      split_ifs with h
      · rw [h.1, h.2.1, h.2.2, hset]
      · rfl
  | queryWire _ | queryOpen _ =>
    dsimp only [stepInput, AuthGMWState.onInput]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> rfl

/-- On any `Valid M` state, `stepInput M` commutes directly with `AuthGMWState.onInput` after
embedding via `(·.toBoundedAuthState M).toAuthState`. -/
theorem stepInput_toAuthState {n M : ℕ} {s : DenseAuthState n} (hs : s.Valid M)
    (i : Fin n) (x : AuthGMWInput n) :
    Prod.map _root_.id (fun t => (t.toBoundedAuthState M).toAuthState) (s.stepInput M i x) =
      (s.toBoundedAuthState M).toAuthState.onInput i x := by
  have h := stepInput_toBoundedAuthState hs i x
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p => p.2.toAuthState) h
  exact Prod.ext h1 (h2.trans (BoundedAuthState.toAuthState_ofAuthState
    ((s.toBoundedAuthState M).toAuthState_inBounds.onInput i x)))

/-- On any `Valid M` state, `stepBackdoor M` commutes with `AuthGMWState.onBackdoor` through
`toBoundedAuthState M` and `BoundedAuthState.ofAuthState M`. -/
theorem stepBackdoor_toBoundedAuthState {n M : ℕ} {s : DenseAuthState n} (hs : s.Valid M)
    (q : AuthGMWBackQ n) :
    Prod.map _root_.id (toBoundedAuthState M) (s.stepBackdoor M q) =
      Prod.map _root_.id (BoundedAuthState.ofAuthState M)
        ((s.toBoundedAuthState M).toAuthState.onBackdoor q) := by
  cases q with
  | queryWire _ _ | queryOpen _ _ =>
    rw [toAuthState_toBoundedAuthState_of_valid hs]
    dsimp only [stepBackdoor, AuthGMWState.onBackdoor]
    simp only [decide_eq_true_eq, get_ofFn_eq]
    split_ifs <;> rfl
  | abort =>
    rw [toAuthState_toBoundedAuthState_of_valid hs]
    dsimp only [stepBackdoor, AuthGMWState.onBackdoor]
    split_ifs <;> rfl
  | deliverWire w op =>
    have hv : ((List.finRange n).all fun i =>
        s.wireCmd.getD w (fun _ => none) i == some op) = true ↔
        ∀ i : Fin n, s.wireCmd.getD w (fun _ => none) i = some op := by simp
    dsimp only [stepBackdoor, AuthGMWState.onBackdoor]
    rw [toAuthState_toBoundedAuthState_of_valid hs]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hv, and_assoc]
    split_ifs with h
    · have hev : s.evalWireOp w op = (s.toBoundedAuthState M).toAuthState.evalWireOp w op :=
        evalWireOp_toAuthState s (match op with
          | .input _ => h.1
          | .gate _ => (AuthGMWWireOp.inBounds_iff_deps M _).mp h.2.1)
      rw [toAuthState_toBoundedAuthState_of_valid hs] at hev
      rw [← hev]
      cases s.evalWireOp w op with
      | none => rfl
      | some _ =>
        simp only [Prod.map_apply, id_eq, toBoundedAuthState, BoundedAuthState.ofAuthState,
          getD_set_ite (hs.wires_length ▸ h.1)]
    · rfl
  | deliverOpen w r =>
    have hv : ((List.finRange n).all fun i =>
        s.openVote.getD w (fun _ _ => false) r i) = true ↔
        ∀ i : Fin n, s.openVote.getD w (fun _ _ => false) r i = true := by simp
    rw [toAuthState_toBoundedAuthState_of_valid hs]
    dsimp only [stepBackdoor, AuthGMWState.onBackdoor]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hv, and_assoc, setRow_eq]
    split_ifs with h1 h2 h2
    · simp only [Prod.map_apply, id_eq, toBoundedAuthState, BoundedAuthState.ofAuthState,
        getD_set_update (hs.opened_length ▸ h1.1)]
    · exact absurd ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩ h2
    · have hset : s.opened.getD w (fun _ => false) r = true := by
        by_contra hne
        exact h1 ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, by simpa using hne⟩
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq, toBoundedAuthState,
        BoundedAuthState.ofAuthState, BoundedAuthState.mk.injEq, true_and, and_true]
      funext w' r'
      split_ifs with h
      · rw [h.1, h.2, hset]
      · rfl
    · rfl

/-- On any `Valid M` state, `stepBackdoor M` commutes directly with `AuthGMWState.onBackdoor` after
embedding via `(·.toBoundedAuthState M).toAuthState`. -/
theorem stepBackdoor_toAuthState {n M : ℕ} {s : DenseAuthState n} (hs : s.Valid M)
    (q : AuthGMWBackQ n) :
    Prod.map _root_.id (fun t => (t.toBoundedAuthState M).toAuthState) (s.stepBackdoor M q) =
      (s.toBoundedAuthState M).toAuthState.onBackdoor q := by
  have h := stepBackdoor_toBoundedAuthState hs q
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p => p.2.toAuthState) h
  exact Prod.ext h1 (h2.trans (BoundedAuthState.toAuthState_ofAuthState
    ((s.toBoundedAuthState M).toAuthState_inBounds.onBackdoor q)))

private theorem inputSlot_iff {n wIn w : ℕ} (j : Fin n) :
    (j.val * wIn ≤ w ∧ w < (j.val + 1) * wIn) ↔
      ∃ h : w < n * wIn, (finProdFinEquiv.symm ⟨w, h⟩).1 = j := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hw : w < n * wIn := hhi.trans_le (Nat.mul_le_mul_right wIn j.isLt)
    refine ⟨hw, Fin.ext ?_⟩
    change w / wIn = j.val
    exact Nat.div_eq_of_lt_le hlo hhi
  · rintro ⟨hw, rfl⟩
    have hpos : 0 < wIn := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hw
    change (w / wIn) * wIn ≤ w ∧ w < (w / wIn + 1) * wIn
    exact ⟨Nat.div_mul_le_self w wIn, by
      have := Nat.div_add_mod' w wIn
      have := Nat.mod_lt w hpos
      rw [Nat.add_mul, Nat.one_mul]
      omega⟩

/-- `syncHonest` instantiated with `gmwCapVal`, `gmwWireSpec`, and `gmwPartyOpenWires` commutes
with `gmwSimSyncHonest` through `toBoundedAuthState` and `BoundedAuthState.ofAuthState`. -/
theorem toBoundedAuthState_syncHonest {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (Cset : Finset (Fin n)) (submitted : Fin n → Bool) (s : DenseAuthState n) :
    let M := gmwCapVal n wIn wOut C
    (s.syncHonest M wIn (gmwWireSpec n wIn wOut C) (gmwPartyOpenWires n wIn wOut C)
        Cset submitted).toBoundedAuthState M =
      BoundedAuthState.ofAuthState M
        (gmwSimSyncHonest C Cset submitted (s.toBoundedAuthState M).toAuthState) := by
  intro M
  simp only [toBoundedAuthState, syncHonest_eq, BoundedAuthState.ofAuthState,
    BoundedAuthState.toAuthState, gmwSimSyncHonest, Fin.is_lt, ↓reduceDIte,
    BoundedAuthState.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_⟩
  · funext w j
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, w.isLt,
      Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs with hsync hslot hw hown hw' hown'
    · rfl
    · exact absurd ((inputSlot_iff j).mp hslot).2 hown
    · exact absurd ((inputSlot_iff j).mp hslot).1 hw
    · exact absurd ((inputSlot_iff j).mpr ⟨hw', hown'⟩) hslot
    · rfl
    · rfl
    · rfl
  · funext w j
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, w.isLt,
      Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq, ← gmwSpecOp_eq]
    split_ifs
    · cases hop : gmwSpecOp n wIn wOut C w.val with
      | none => rfl
      | some op =>
        have hinb := (gmwWireSpec_inBounds (gmwSpecOp_eq_some_iff.mp hop)).2
        simp [Option.filter, M, hinb]
    · cases (s.wireCmd[w.val]?.getD (fun _ => none) j).bind (FinWireOp.ofWireOp? M) with
      | none => rfl
      | some fop => simp [FinWireOp.ofWireOp?_toWireOp]
  · funext w r j
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, w.isLt,
      Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq,
      List.contains_eq_mem]

/-- `syncHonest` commutes directly with `gmwSimSyncHonest` after embedding via
`(·.toBoundedAuthState M).toAuthState`. -/
theorem toAuthState_syncHonest {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (Cset : Finset (Fin n)) (submitted : Fin n → Bool) (s : DenseAuthState n) :
    let M := gmwCapVal n wIn wOut C
    ((s.syncHonest M wIn (gmwWireSpec n wIn wOut C) (gmwPartyOpenWires n wIn wOut C)
        Cset submitted).toBoundedAuthState M).toAuthState =
      gmwSimSyncHonest C Cset submitted (s.toBoundedAuthState M).toAuthState := by
  intro M
  rw [toBoundedAuthState_syncHonest C Cset submitted s]
  exact BoundedAuthState.toAuthState_ofAuthState
    (gmwSimSyncHonest_inBounds (s.toBoundedAuthState M).toAuthState_inBounds)

/-- `syncHonest` is idempotent for fixed parameters. -/
theorem syncHonest_idem {n : ℕ} (M wIn : ℕ) (spec : List (ℕ × AuthGMWWireOp n))
    (openWires : Fin n → List ℕ) (Cset : Finset (Fin n)) (submitted : Fin n → Bool)
    (s : DenseAuthState n) :
    (s.syncHonest M wIn spec openWires Cset submitted).syncHonest
        M wIn spec openWires Cset submitted =
      s.syncHonest M wIn spec openWires Cset submitted := by
  simp only [syncHonest_eq]
  ext : 1 <;> try rfl
  all_goals
    refine List.ext_getElem (by simp) fun w hw _ => ?_
    simp only [List.length_map, List.length_range] at hw
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range, hw, Option.map_some, Option.getD_some]
    first
    | (funext j
       split_ifs <;> rfl)
    | (funext r j
       split_ifs <;> rfl)

end DenseAuthState

end Cslib.Crypto.Protocols.UC

end
