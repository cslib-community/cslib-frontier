/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.InputFromTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import Mathlib.Tactic.DeriveFintype

/-!
# Native lookup of a QBF variable binding

A binding list uses `encList (encProd encNat encBool)`. The terminal phase starts with a
preloaded query and binding list. It compares raw bits, advancing the query head only on
matches, and rewinds from that position rather than from the end of the query. A later match
replaces the earlier result. At the end of the binding list the machine replies directly
from the latest result in finite control, distinguishing absence from a stored `false`.

## Main definitions

* `bindingLookup`: terminal lookup with a caller-chosen Boolean reply to the latest binding.
* `bindingLookupCfg`: the preloaded tape layout used at the lookup entry.

## Main results

* `bindingLookup_run`: the terminal machine halts with the singleton reply in time affine
  in the length of the binding list. It does not validate malformed records.
-/

namespace Cslib.Complexity.TQBF

open Turing Turing.MultiTapeTM

/-- Binary name, delimited before the single Boolean value bit. -/
public abbrev encBinding := encProd encNat encBool

private inductive Payload where
  | name (inner agreeing : Bool)
  | value (matched : Bool)
  | closing
  deriving Fintype

private inductive Phase where
  | read (outer : Bool) (payload : Payload)
  | rewind (state : RewindWorkState)
  deriving Fintype

/-- Finite control of the binding scan. -/
private structure LookupState where
  /-- The most recent exact match, if any. -/
  latest : Option Bool
  /-- The part of the current record being read, or the query rewind. -/
  phase : Phase
  deriving Fintype

private def recordStart (latest : Option Bool) : LookupState :=
  ⟨latest, .read false (.name false true)⟩

private def readBindingBit (latest : Option Bool) (outer : Bool) (payload : Payload)
    (work : Option Bool) (bit : Bool) : LookupState × SignType :=
  let (nextOuter, decoded) := frameValueReader.step outer bit
  match nextOuter, decoded with
  | none, _ => (⟨latest, .rewind .start⟩, 0)
  | some q, none => (⟨latest, .read q payload⟩, 0)
  | some q, some b =>
    match payload with
    | .name inner agreeing =>
      let (nextInner, nameBit) := frameValueReader.step inner b
      match nextInner, nameBit with
      | none, _ => (⟨latest, .read q (.value (agreeing && work.isNone))⟩, 0)
      | some r, none => (⟨latest, .read q (.name r agreeing)⟩, 0)
      | some r, some a =>
        let eq := agreeing && (work == some a)
        (⟨latest, .read q (.name r eq)⟩, if eq then 1 else 0)
    | .value matched => (⟨if matched then some b else latest, .read q .closing⟩, 0)
    | .closing => (⟨latest, .read q .closing⟩, 0)

private def afterRewind (latest : Option Bool) (st : Option RewindWorkState) : Option LookupState :=
  some (st.elim (recordStart latest) fun q => ⟨latest, .rewind q⟩)

section

variable (reply : Option Bool → Bool)

private def lookupTable : MultiTapeMachine 1 Bool LookupState Empty Id :=
  MultiTapeMachine.ofTr (recordStart none) fun state bit work =>
    match state.phase with
    | .rewind q =>
      let a := MultiTapeMachine.Action.emptyOracleEquiv
        ((MultiTapeMachine.rewindWork Bool).tr q bit work Empty.elim)
      { a with state := afterRewind state.latest a.state }
    | .read outer payload =>
      match bit with
      | some b =>
        let next := readBindingBit state.latest outer payload (work 0) b
        ⟨1, fun _ => (none, next.2), none, some next.1⟩
      | none => ⟨0, fun _ => (none, 0), some (reply state.latest), none⟩

private def lookupCfg (input query : List Bool) (state : Option LookupState)
    (j : ℕ) (hj : j ≤ input.length) (p : ℤ) (out : List Bool) :
    Cfg 1 Bool LookupState input :=
  ⟨state, ⟨1 + j, by omega⟩, fun _ => tapeOfList query, fun _ => p, out⟩

private theorem runFrom_bindingBit {input rest : List Bool} {j : ℕ} {bit : Bool}
    (h : input.drop j = bit :: rest) (hj : j + 1 ≤ input.length)
    (query out : List Bool) (latest : Option Bool) (outer : Bool) (payload : Payload) (p : ℤ) :
    let next := readBindingBit latest outer payload (tapeOfList query p) bit
    (lookupTable reply).toTM.runFrom
        (lookupCfg input query (some ⟨latest, .read outer payload⟩) j (by omega) p out) 1 =
      lookupCfg input query (some next.1) (j + 1) hj (p + (next.2 : ℤ)) out := by
  dsimp only
  have hl : j < input.length := by omega
  obtain ⟨hb, _⟩ := List.cons_eq_cons.mp ((List.drop_eq_getElem_cons hl).symm.trans h)
  rw [runFrom_one, step_of_state rfl, inputSymbolInner j rfl hl, hb]
  tm_step [lookupCfg, lookupTable, MultiTapeMachine.toTM_ofTr]

/-- A framed data cell has a stationary tag followed by the effect of its payload bit. -/
private theorem runFrom_bindingPair {input rest : List Bool} {j : ℕ} {bit : Bool}
    (h : input.drop j = true :: bit :: rest) (hj : j + 2 ≤ input.length)
    (query out : List Bool) (latest : Option Bool) (payload : Payload) (p : ℤ) :
    let next := readBindingBit latest true payload (tapeOfList query p) bit
    (lookupTable reply).toTM.runFrom
        (lookupCfg input query (some ⟨latest, .read false payload⟩) j (by omega) p out) 2 =
      lookupCfg input query (some next.1) (j + 2) hj (p + (next.2 : ℤ)) out := by
  have h₁ : input.drop (j + 1) = bit :: rest := by
    rw [← List.drop_drop, h, List.drop_succ_cons, List.drop_zero]
  have htag := runFrom_bindingBit reply h (by omega) query out latest false payload p
  simp only [readBindingBit, frameValueReader, SignType.coe_zero, add_zero] at htag
  change (lookupTable reply).toTM.runFrom _ (1 + 1) = _
  rw [runFrom_add, htag, runFrom_bindingBit reply h₁ hj query out latest true payload p]

/-- A name bit occupies four cells in the two nested frames. Only the data cell can move the
query head, and it does so only while the names have matched. -/
private theorem runFrom_bindingNameBit {input rest : List Bool} {j : ℕ} {bit : Bool}
    (h : input.drop j = true :: true :: true :: bit :: rest) (hj : j + 4 ≤ input.length)
    (query out : List Bool) (latest : Option Bool) (agreeing : Bool) (p : ℕ) :
    let eq := agreeing && (query[p]? == some bit)
    (lookupTable reply).toTM.runFrom
        (lookupCfg input query (some ⟨latest, .read false (.name false agreeing)⟩) j
          (by omega) p out) 4 =
      lookupCfg input query (some ⟨latest, .read false (.name false eq)⟩) (j + 4) hj
        ((p + if eq then 1 else 0 : ℕ) : ℤ) out := by
  dsimp only
  have h₂ : input.drop (j + 2) = true :: bit :: rest := by
    rw [← List.drop_drop, h]
    rfl
  have htag := runFrom_bindingPair reply h (by omega) query out latest (.name false agreeing) p
  have hbit := runFrom_bindingPair reply h₂ hj query out latest (.name true agreeing) p
  simp only [readBindingBit, frameValueReader, SignType.coe_zero, add_zero] at htag
  simp only [readBindingBit, frameValueReader, tapeOfList_ofNat] at hbit
  change (lookupTable reply).toTM.runFrom _ (2 + 2) = _
  rw [runFrom_add, htag, hbit]
  split <;> simp_all only [Bool.false_eq_true, ite_false, ite_true, SignType.coe_zero,
    SignType.coe_one, Nat.cast_add, Nat.cast_one, add_zero]

private theorem runFrom_bindingValue {input rest : List Bool} {j : ℕ} {value : Bool}
    (h : input.drop j = true :: false :: true :: value :: false :: rest) (hj : j + 5 ≤ input.length)
    (query out : List Bool) (latest : Option Bool) (agreeing : Bool) (p : ℕ) :
    let updated := if agreeing && (query[p]?).isNone then some value else latest
    (lookupTable reply).toTM.runFrom
        (lookupCfg input query (some ⟨latest, .read false (.name false agreeing)⟩) j
          (by omega) p out) 5 =
      lookupCfg input query (some ⟨updated, .rewind .start⟩) (j + 5) hj p out := by
  dsimp only
  have h₂ : input.drop (j + 2) = true :: value :: false :: rest := by
    rw [← List.drop_drop, h]
    rfl
  have h₄ : input.drop (j + 2 + 2) = false :: rest := by
    rw [← List.drop_drop, h₂]
    rfl
  let matchAtEnd := agreeing && (query[p]?).isNone
  let updated := if matchAtEnd then some value else latest
  have hname := runFrom_bindingPair reply h (by omega) query out latest (.name false agreeing) p
  have hval := runFrom_bindingPair reply h₂ (by omega) query out latest (.value matchAtEnd) p
  have hclose := runFrom_bindingBit reply h₄ (by omega) query out updated false .closing p
  simp only [readBindingBit, frameValueReader, tapeOfList_ofNat, SignType.coe_zero, add_zero]
    at hname hval hclose
  change (lookupTable reply).toTM.runFrom _ (2 + (2 + 1)) = _
  rw [runFrom_add, hname, runFrom_add, hval, hclose]

/-- Read the complete record, update the result on a match, and stop with the query head within
the query and at most one cell farther right per name bit. -/
private theorem runFrom_bindingFrame {input : List Bool} (name query rest out : List Bool)
    (value agreeing : Bool) (latest : Option Bool) (j p : ℕ) (hp : p ≤ query.length)
    (h : input.drop j = delimit (delimit name ++ [value]) ++ rest)
    (hj : j + (4 * name.length + 5) ≤ input.length) :
    ∃ n : ℕ, n ≤ name.length ∧ p + n ≤ query.length ∧
      (lookupTable reply).toTM.runFrom
          (lookupCfg input query (some ⟨latest, .read false (.name false agreeing)⟩) j
            (by omega) p out) (4 * name.length + 5) =
        lookupCfg input query
          (some ⟨if agreeing && decide (query.drop p = name) then some value else latest,
            .rewind .start⟩) (j + (4 * name.length + 5)) hj ((p + n : ℕ) : ℤ) out := by
  induction name generalizing j p agreeing with
  | nil =>
    have he : (query[p]?).isNone = decide (query.drop p = []) := by
      rw [Bool.eq_iff_iff, Option.isNone_iff_eq_none, List.getElem?_eq_none_iff,
        decide_eq_true_eq, List.drop_eq_nil_iff]
    refine ⟨0, by omega, by omega, ?_⟩
    simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.add_zero, he] using
      runFrom_bindingValue reply (rest := rest) h (by omega) query out latest agreeing p
  | cons b name ih =>
    have hbits : input.drop j =
        true :: true :: true :: b :: (delimit (delimit name ++ [value]) ++ rest) := h
    have htail : input.drop (j + 4) = delimit (delimit name ++ [value]) ++ rest := by
      simpa only [List.drop_drop, List.drop_succ_cons, List.drop_zero] using
        congrArg (List.drop 4) hbits
    simp only [List.length_cons] at hj ⊢
    let eq := agreeing && (query[p]? == some b)
    let d : ℕ := if eq then 1 else 0
    have ⟨hq, hagree⟩ : p + d ≤ query.length ∧
        (eq && decide (query.drop (p + d) = name)) =
          (agreeing && decide (query.drop p = b :: name)) := by
      cases hcell : query[p]? with
      | none =>
        have hnil := List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp hcell)
        simp [eq, d, hcell, hnil, hp]
      | some a =>
        have hbound := Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp hcell).1
        have hdrop : query.drop p = a :: query.drop (p + 1) := by
          simpa only [hcell, Option.toList_some, List.singleton_append] using
            (List.drop_eq_getElem?_toList_append (l := query) (i := p))
        by_cases hab : a = b
        · subst a
          cases agreeing <;> simp [eq, d, hcell, hdrop, hp, hbound]
        · simp [eq, d, hcell, hdrop, hab, hp]
    obtain ⟨n, hn, hnp, hrun⟩ := ih eq (j + 4) (p + d) hq htail (by omega)
    have hd : d ≤ 1 := by dsimp only [d]; split <;> omega
    refine ⟨d + n, by omega, by omega, ?_⟩
    have hstep := runFrom_bindingNameBit reply hbits (by omega) query out latest agreeing p
    change (lookupTable reply).toTM.runFrom _ 4 =
      lookupCfg input query (some ⟨latest, .read false (.name false eq)⟩) (j + 4)
        _ ((p + d : ℕ) : ℤ) out at hstep
    conv_lhs => rw [show 4 * (name.length + 1) + 5 = 4 + (4 * name.length + 5) by omega]
    rw [runFrom_add, hstep, hrun, hagree]
    congr 1 <;> omega

/-- Continue after the canonical rewinder halts, retaining the most recent binding in control.
Only the work-head offset is charged. -/
private theorem runFrom_lookupRewind (input query out : List Bool) (latest : Option Bool)
    (j : ℕ) (hj : j ≤ input.length) (p : ℕ) (hp : p ≤ query.length) :
    ∃ t ≤ p + 2,
        (lookupTable reply).toTM.runFrom
            (lookupCfg input query (some ⟨latest, .rewind .start⟩) j hj p out) t =
        lookupCfg input query (some (recordStart latest)) j hj 0 out := by
  let r := (MultiTapeMachine.rewindWork Bool).toTM
  let ip : Fin (input.length + 2) := ⟨1 + j, by omega⟩
  let c : Cfg 1 Bool RewindWorkState input := ⟨some .start, ip, fun _ => tapeOfList query,
    fun _ => (p : ℤ), out⟩
  let path := MultiTapeNTM.RunPath.ofDeterministic r c (p + 2)
  have hr : path.last = ⟨none, ip, fun _ => tapeOfList query, fun _ => 0, out⟩ :=
    MultiTapeMachine.runFrom_rewindWork_none ip (tapeOfList query) out rfl hp
  obtain ⟨live, hhead, hlast, ht, _⟩ := path.exists_running (by rw [hr])
  change live.head = c at hhead
  let M := (lookupTable reply).toTM
  let liftStep : (r.toMultiTapeNTM.runningStepRel input).Hom (M.stepRel input) := by
    refine ⟨Cfg.mapState (afterRewind latest), ?_⟩
    intro a b ⟨ha, hab⟩
    apply (mem_stepRel_iff (tm := M)).mpr
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp ha
    rw [← (step_iff (tm := r)).mp hab, step_of_state (tm := r) hq,
      step_of_state (tm := M) (q := ⟨latest, .rewind q⟩) (by simp [Cfg.mapState, afterRewind, hq])]
    dsimp only [M]
    rw [lookupTable, MultiTapeMachine.toTM_ofTr, tr_ofTr]
    dsimp only [r, MultiTapeMachine.toTM]
    rw [tr_ofTr]
    rfl
  refine ⟨live.length, ht, ?_⟩
  have hend := (runPath_last_eq_runFrom (tm := M) (live.map liftStep)).symm
  rw [RelSeries.head_map, RelSeries.last_map, hhead, hlast, hr] at hend
  exact hend

private theorem runFrom_bindingEOF (input query out : List Bool) (latest : Option Bool) :
    (lookupTable reply).toTM.runFrom
        (lookupCfg input query (some (recordStart latest)) input.length le_rfl 0 out) 1 =
      lookupCfg input query none input.length le_rfl 0 (out ++ [reply latest]) := by
  have hs : (lookupCfg input query (some (recordStart latest))
      input.length le_rfl 0 out).inputSymbol = none :=
    inputSymbol_eq_none_of_boundary (.inr (by simp [lookupCfg, Nat.add_comm]))
  rw [runFrom_one, step_of_state rfl, hs]
  tm_step [lookupCfg, recordStart, lookupTable, MultiTapeMachine.toTM_ofTr]

private theorem lookup_reverse_cons (query name : ℕ) (value : Bool)
    (records : List (ℕ × Bool)) (latest : Option Bool) :
    (((name, value) :: records).reverse.lookup query).or latest =
      (records.reverse.lookup query).or (if query = name then some value else latest) := by
  simp only [List.reverse_cons, List.lookup_eq_findSome?, List.findSome?_append,
    Option.or_assoc, List.findSome?_cons, List.findSome?_nil, beq_iff_eq]
  by_cases h : query = name <;> simp only [h, ite_true, ite_false, Option.some_or, Option.none_or]

/-- From the first binding, running time charges the encoded records and the final reply; the
query is already on its work tape and no entire-query pass occurs inside the loop. -/
private theorem runFrom_bindings (query : ℕ) (records : List (ℕ × Bool))
    (input out : List Bool) (latest : Option Bool) (j : ℕ)
    (h : input.drop j = encList encBinding records)
    (hj : j + (encList encBinding records).length = input.length) :
    ∃ t ≤ 2 * (encList encBinding records).length + 1,
      (lookupTable reply).toTM.runFrom
          (lookupCfg input (encNat query) (some (recordStart latest)) j (by omega) 0 out) t =
        lookupCfg input (encNat query) none input.length le_rfl 0
          (out ++ [reply ((records.reverse.lookup query).or latest)]) := by
  induction records generalizing j latest with
  | nil =>
    simp only [encList_nil, List.length_nil, Nat.add_zero] at hj
    subst j
    exact ⟨1, le_rfl, runFrom_bindingEOF reply input (encNat query) out latest⟩
  | cons record records ih =>
    obtain ⟨name, value⟩ := record
    let word := delimit (delimit (encNat name) ++ [value])
    let n := 4 * (encNat name).length + 5
    have hn : word.length = n := by
      simp only [word, n, length_delimit, List.length_append, List.length_singleton]
      omega
    have hword : input.drop j = word ++ encList encBinding records := h
    have htotal : (encList encBinding ((name, value) :: records)).length =
        n + (encList encBinding records).length := by
      simp only [encList_cons, List.length_append,
        show (delimit (encBinding (name, value))).length = n from hn]
    have hnext : input.drop (j + n) = encList encBinding records := by
      rw [← hn, ← List.drop_drop, hword, List.drop_append_length]
    have hrest : (j + n) + (encList encBinding records).length = input.length := by omega
    obtain ⟨m, hm, hmq, hscan⟩ := runFrom_bindingFrame reply (encNat name) (encNat query)
      (encList encBinding records) out value true latest j 0 (Nat.zero_le _) hword (by omega)
    let updated := if query = name then some value else latest
    have he : (if true && decide ((encNat query).drop 0 = encNat name)
        then some value else latest) = updated := by
      simp [updated]
    simp only [he, Nat.zero_add] at hscan hmq
    change (lookupTable reply).toTM.runFrom
      (lookupCfg input (encNat query) (some (recordStart latest)) j _ 0 out) n =
        lookupCfg input (encNat query) (some ⟨updated, .rewind .start⟩) (j + n) _ m out at hscan
    obtain ⟨u, hu, hrewind⟩ := runFrom_lookupRewind reply input (encNat query) out updated (j + n)
      (by omega) m hmq
    obtain ⟨v, hv, hlookup⟩ := ih updated (j + n) hnext hrest
    refine ⟨n + (u + v), by rw [htotal]; dsimp only [n] at *; omega, ?_⟩
    rw [runFrom_add, hscan, runFrom_add, hrewind, hlookup, lookup_reverse_cons]

end

/-! ### Terminal lookup from preloaded bindings -/

/-- Preload the query and bindings on tapes 0 and 1, a `true` left-boundary marker at cell `-1`
on tape 2, and a blank spare tape. All work heads are at zero and the input head is at cell 1. -/
@[expose] public def bindingLookupCfg {S : Type} (input query bindings : List Bool)
    (state : Option S) : Cfg 4 Bool S input :=
  embed Fin.castSuccEmb
    (inCfg true (⟨state, ⟨1, by omega⟩, fun _ => tapeOfList query, fun _ => 0, []⟩ :
      Cfg 1 Bool S bindings) input) (fun _ _ => none) (fun _ => 0)

/-- The finite control of terminal binding lookup. The comparison states are private. -/
public def BindingLookupState : Type := LookupState

public instance : Finite BindingLookupState := by
  change Finite LookupState
  infer_instance

/-- Read preloaded bindings and write the caller's Boolean reply to the latest match.
The reply receives `none` on absence rather than a default Boolean value. -/
public noncomputable def bindingLookup (reply : Option Bool → Bool) :
    MultiTapeTM 4 Bool BindingLookupState :=
  (lookupTable reply).toTM.inputFromTape.extendTapes Fin.castSuccEmb

/-- A preloaded lookup halts in `2 * recordBits + 5` steps and emits exactly one bit. -/
public theorem bindingLookup_run (query : ℕ) (records : List (ℕ × Bool))
    (input : List Bool) (reply : Option Bool → Bool) :
    let rs := encList encBinding records
    let M := bindingLookup reply
    let fin := M.runFrom (bindingLookupCfg input (encNat query) rs (some M.q₀)) (2 * rs.length + 5)
    fin.Halted ∧ fin.output = [reply (records.reverse.lookup query)] := by
  dsimp only
  let rs := encList encBinding records
  let M := (lookupTable reply).toTM
  let c := lookupCfg rs (encNat query) (some (recordStart none)) 0 (Nat.zero_le _) 0 []
  obtain ⟨t, ht, h⟩ := runFrom_bindings reply query records rs [] none 0 rfl (Nat.zero_add _)
  change t ≤ 2 * rs.length + 1 at ht
  change M.runFrom c t = _ at h
  have hi := runFrom_map (inCfgHom M true input) c t
  simp only [inCfgHom_apply, h, List.nil_append, Option.or_none] at hi
  have he := runFrom_map (embedHom M.inputFromTape (Fin.castSuccEmb : Fin 3 ↪ Fin 4)
    (fun _ _ => none) (fun _ => 0)) (inCfg true c input) t
  simp only [embedHom_apply, hi] at he
  change (bindingLookup reply).runFrom
    (bindingLookupCfg input (encNat query) rs (some (bindingLookup reply).q₀)) t = _ at he
  rw [runFrom_eq_of_halt _ _ (by omega : t ≤ 2 * rs.length + 5) (congrArg Cfg.state he), he]
  exact ⟨rfl, rfl⟩

-- A long unmatched query and a shadowed false binding give different replies.
private example (shortCount : ℕ) (input : List Bool) :
    let query := 2 ^ 64
    let short := List.replicate shortCount (2, true)
    let shadowed := (query, true) :: short ++ [(query, false)]
    let M := bindingLookup (· == some false)
    let run (records : List (ℕ × Bool)) :=
      let rs := encList encBinding records
      (M.runFrom (bindingLookupCfg input (encNat query) rs (some M.q₀)) (2 * rs.length + 5)).output
    run short = [false] ∧ run shadowed = [true] := by
  dsimp only
  have hnone (n : ℕ) : (List.replicate n (2, true)).lookup (2 ^ 64 : ℕ) = none := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.lookup_cons]
      exact ih
  constructor
  · rw [(bindingLookup_run _ _ input _).2, List.reverse_replicate, hnone]
    rfl
  · rw [(bindingLookup_run _ _ input _).2]
    simp only [List.cons_append, List.reverse_cons, List.reverse_append]
    rfl

end Cslib.Complexity.TQBF
