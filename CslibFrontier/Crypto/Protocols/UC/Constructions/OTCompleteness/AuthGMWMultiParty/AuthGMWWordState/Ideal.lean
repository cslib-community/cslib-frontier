/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Association-List Word State and Strict-PPT Certificate for `n`-Party `fAuthGMWWord`

Defines the association-list word-state counterpart `fAuthGMWWord n cap` of the `n`-party ideal
authenticated committed-wire-share functionality `fAuthGMW n cap`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMW.lean`, #1212), proving exact UC execution
equivalence (`eval_exec_fAuthGMWWord_eq`) for every `n : ℕ` (including `n = 0`) and a uniform
strict-PPT certificate (`fAuthGMWWord_isPPT`) for every fixed `n ≥ 1` (`[NeZero n]`) over the
existing `(authGMWPartyPort n, authGMWBackPort n)` ports from `AuthGMWConcrete.lean`.

`AuthGMWState n` stores `ℕ`-indexed total functions, so it cannot directly carry a `WordCodec`. The
private state `AuthGMWIdealWordState n` replaces those tables with prepend-only association lists
keyed by binary `encNat` wire indices and unary `encFinEnum (Fin n)` party indices, reusing
`encAuthGMWWireOp n` and `authGMWWireOpDecoder n` without `Decoder.finite` truncation on wire IDs.
This generalizes the two-party `fAuthGMW2Word` in `AuthGMWFromHComMul.WordState.Ideal` to arbitrary
fixed party count `n` without modifying that module.

## Main definitions

* `Cslib.Crypto.Protocols.UC.fAuthGMWWord`: association-list word-state ideal functionality
  counterpart of `fAuthGMW n cap`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_fAuthGMWWord_eq`: exact UC execution equivalence between
  `fAuthGMWWord n cap` and `fAuthGMW n cap` for every `n : ℕ` (including `n = 0`).
* `Cslib.Crypto.Protocols.UC.fAuthGMWWord_isPPT`: uniform strict-PPT certificate for
  `fAuthGMWWord n cap` over `(authGMWPartyPort n, authGMWBackPort n)` for every fixed `n ≥ 1` and
  every `cap : ℕ → ℕ` computable in polynomial time from unary `κ` to binary `encNat`.

## Scope and guarantees

The party count `n` is a fixed constant, not a function of `κ`. At `n = 0`,
`Fin 0 × AuthGMWInput 0` is empty so no total party `WordPort` exists (checked below), while
`eval_exec_fAuthGMWWord_eq` still holds. All results live in this library's static-corruption,
pull-based word-port UC model (`WordInterface.lean`, `PPT.lean`); no equivalence with interactive
Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Association-list state and transitions -/

private structure AuthGMWIdealWordState (n : ℕ) : Type where
  cap : ℕ
  wires : List (ℕ × Bool) := []
  inputVal : List ((ℕ × Fin n) × Bool) := []
  wireCmd : List ((ℕ × Fin n) × AuthGMWWireOp n) := []
  openVote : List (ℕ × Fin n × Fin n) := []
  opened : List (ℕ × Fin n) := []
  aborted : Bool := false
  deriving DecidableEq, Repr

private enc_structure encAuthGMWIdealWordState (n : ℕ) : AuthGMWIdealWordState n where
  cap : encNat,
  wires : (encList (encProd encNat encBool)),
  inputVal : (encList (encProd (encProd encNat (encFinEnum (Fin n))) encBool)),
  wireCmd : (encList (encProd (encProd encNat (encFinEnum (Fin n))) (encAuthGMWWireOp n))),
  openVote : (encList (encProd encNat (encProd (encFinEnum (Fin n)) (encFinEnum (Fin n))))),
  opened : (encList (encProd encNat (encFinEnum (Fin n)))),
  aborted : encBool

private def authGMWIdealWordStateDecoder (n : ℕ) [NeZero n] :
    Decoder (encAuthGMWIdealWordState n) :=
  let dF := WordPort.finDecoder n
  let dNF := Decoder.nat.pair dF
  (Decoder.nat.pair
    ((Decoder.list (Decoder.nat.pair Decoder.bool)).pair
      ((Decoder.list (dNF.pair Decoder.bool)).pair
        ((Decoder.list (dNF.pair (authGMWWireOpDecoder n))).pair
          ((Decoder.list (Decoder.nat.pair (dF.pair dF))).pair
            ((Decoder.list dNF).pair Decoder.bool)))))).map
    (fun ⟨c, ws, iv, wc, ov, op, ab⟩ => ⟨c, ws, iv, wc, ov, op, ab⟩)
    (fun s => (s.cap, s.wires, s.inputVal, s.wireCmd, s.openVote, s.opened, s.aborted))
    (fun _ => rfl) (fun _ => rfl)

namespace AuthGMWIdealWordState

private def toState {n : ℕ} (s : AuthGMWIdealWordState n) : AuthGMWState n where
  cap := s.cap
  wires w := s.wires.lookup w
  inputVal w j := s.inputVal.lookup (w, j)
  wireCmd w j := s.wireCmd.lookup (w, j)
  openVote w r j := s.openVote.contains (w, r, j)
  opened w r := s.opened.contains (w, r)
  aborted := s.aborted

private def evalWireOp {n : ℕ} (s : AuthGMWIdealWordState n) (w : ℕ) :
    AuthGMWWireOp n → Option Bool
  | .input owner => s.inputVal.lookup (w, owner)
  | .gate (.const b) => some b
  | .gate (.not w₁) => (s.wires.lookup w₁).map (!·)
  | .gate (.xor w₁ w₂) =>
    match s.wires.lookup w₁, s.wires.lookup w₂ with
    | some a, some b => some (a ^^ b)
    | _, _ => none
  | .gate (.and w₁ w₂) =>
    match s.wires.lookup w₁, s.wires.lookup w₂ with
    | some a, some b => some (a && b)
    | _, _ => none

private def stepInput {n : ℕ} (i : Fin n) (x : AuthGMWInput n)
    (s : AuthGMWIdealWordState n) : Option AuthGMWOutput × AuthGMWIdealWordState n :=
  match x with
  | .commitInput w owner b =>
    if decide (w < s.cap) && (s.wireCmd.lookup (w, i)).isNone then
      (none, { s with
        wireCmd := ((w, i), .input owner) :: s.wireCmd
        inputVal := if i = owner then ((w, owner), b) :: s.inputVal else s.inputVal })
    else (none, s)
  | .gate w g =>
    if decide (w < s.cap) && g.inBounds s.cap && (s.wireCmd.lookup (w, i)).isNone then
      (none, { s with wireCmd := ((w, i), .gate g) :: s.wireCmd })
    else (none, s)
  | .openTo w r =>
    if decide (w < s.cap) then (none, { s with openVote := (w, r, i) :: s.openVote })
    else (none, s)
  | .queryWire w =>
    if decide (w < s.cap) && (s.wires.lookup w).isSome then (some .wireReady, s)
    else if s.aborted then (some .aborted, s)
    else (none, s)
  | .queryOpen w =>
    if decide (w < s.cap) && s.opened.contains (w, i) then ((s.wires.lookup w).map .opened, s)
    else if s.aborted then (some .aborted, s)
    else (none, s)

private def allWireVoted {n : ℕ} (s : AuthGMWIdealWordState n) (w : ℕ)
    (op : AuthGMWWireOp n) : Bool :=
  (List.finRange n).all fun i => s.wireCmd.lookup (w, i) == some op

private def allOpenVoted {n : ℕ} (s : AuthGMWIdealWordState n) (w : ℕ) (r : Fin n) : Bool :=
  (List.finRange n).all fun i => s.openVote.contains (w, r, i)

private def stepBackdoor {n : ℕ} (q : AuthGMWBackQ n) (s : AuthGMWIdealWordState n) :
    AuthGMWBackR n × AuthGMWIdealWordState n :=
  match q with
  | .queryWire w op =>
    if decide (w < s.cap) then
      (.wireStatus (fun i => op.inBounds s.cap && decide (s.wireCmd.lookup (w, i) = some op))
        (s.wires.lookup w).isSome s.aborted, s)
    else (.wireStatus (fun _ => false) false s.aborted, s)
  | .queryOpen w r =>
    if decide (w < s.cap) then
      (.openStatus (fun i => s.openVote.contains (w, r, i)) (s.opened.contains (w, r)) s.aborted, s)
    else (.openStatus (fun _ => false) false s.aborted, s)
  | .deliverWire w op =>
    if decide (w < s.cap) && op.inBounds s.cap && !s.aborted && (s.wires.lookup w).isNone &&
        s.allWireVoted w op then
      match s.evalWireOp w op with
      | some v => (.ack, { s with wires := (w, v) :: s.wires })
      | none => (.ack, s)
    else (.ack, s)
  | .deliverOpen w r =>
    if decide (w < s.cap) && !s.aborted && (s.wires.lookup w).isSome && s.allOpenVoted w r then
      (.ack, { s with opened := (w, r) :: s.opened })
    else (.ack, s)
  | .abort => (.ack, { s with aborted := true })

/-! ### Exact simulation of `fAuthGMW` -/

private theorem lookup_pair_cons {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (v : γ) (l : List ((α × β) × γ)) :
    (fun a' b' => (((a, b), v) :: l).lookup (a', b')) =
      fun a' b' => if a' = a ∧ b' = b then some v else l.lookup (a', b') := by
  funext a' b'
  simp [List.lookup_cons_eq_ite, Prod.ext_iff]

private theorem stepInput_toState {n : ℕ} (i : Fin n) (x : AuthGMWInput n)
    (s : AuthGMWIdealWordState n) :
    Prod.map id toState (s.stepInput i x) = s.toState.onInput i x := by
  cases x with
  | commitInput w owner b =>
    dsimp only [stepInput, AuthGMWState.onInput, toState]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split_ifs
    · exact Prod.ext rfl (by
        dsimp only [Prod.map_apply, toState]
        congr 1 <;> exact lookup_pair_cons _ _ _ _)
    · exact Prod.ext rfl (by
        dsimp only [Prod.map_apply, toState]
        congr 1
        exact lookup_pair_cons _ _ _ _)
    · rfl
  | gate w g =>
    dsimp only [stepInput, AuthGMWState.onInput, toState]
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    split_ifs
    · exact Prod.ext rfl (by
        dsimp only [Prod.map_apply, toState]
        congr 1
        exact lookup_pair_cons _ _ _ _)
    · rfl
  | openTo w r =>
    dsimp only [stepInput, AuthGMWState.onInput, toState]
    simp only [decide_eq_true_eq]
    split_ifs
    · refine Prod.ext rfl ?_
      dsimp only [Prod.map_apply, toState]
      congr 1
      funext w' r' j'
      by_cases h : w' = w ∧ r' = r ∧ j' = i <;> simp_all
    · rfl
  | queryWire _ | queryOpen _ =>
    dsimp only [stepInput, AuthGMWState.onInput, toState]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> rfl

private theorem evalWireOp_eq {n : ℕ} (s : AuthGMWIdealWordState n) (w : ℕ)
    (op : AuthGMWWireOp n) : s.evalWireOp w op = s.toState.evalWireOp w op := by
  cases op with
  | input _ => rfl
  | gate g => cases g <;> rfl

private theorem stepBackdoor_toState {n : ℕ} (q : AuthGMWBackQ n) (s : AuthGMWIdealWordState n) :
    Prod.map id toState (s.stepBackdoor q) = s.toState.onBackdoor q := by
  cases q with
  | queryWire _ _ | queryOpen _ _ =>
    dsimp only [stepBackdoor, AuthGMWState.onBackdoor, toState]
    simp only [decide_eq_true_eq]
    split_ifs <;> rfl
  | deliverWire w op =>
    have hv : (s.allWireVoted w op = true) ↔ ∀ i : Fin n, s.wireCmd.lookup (w, i) = some op := by
      simp [allWireVoted]
    dsimp only [stepBackdoor, AuthGMWState.onBackdoor]
    rw [evalWireOp_eq]
    generalize s.toState.evalWireOp w op = ev
    dsimp only [toState]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hv, and_assoc]
    by_cases h : w < s.cap ∧ op.inBounds s.cap = true ∧ (!s.aborted) = true ∧
        (s.wires.lookup w).isNone = true ∧ ∀ i : Fin n, s.wireCmd.lookup (w, i) = some op
    · simp only [h, implies_true, and_self, ↓reduceIte]
      cases ev with
      | none => rfl
      | some _ =>
        refine Prod.ext rfl ?_
        dsimp only [Prod.map_apply, toState]
        congr 1
        funext w'
        simp [List.lookup_cons_eq_ite]
    · simp only [h, ↓reduceIte]; rfl
  | deliverOpen w r =>
    have hv : (s.allOpenVoted w r = true) ↔ ∀ i : Fin n, s.openVote.contains (w, r, i) = true := by
      simp [allOpenVoted]
    dsimp only [stepBackdoor, AuthGMWState.onBackdoor, toState]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hv, and_assoc]
    split_ifs
    · refine Prod.ext rfl ?_
      dsimp only [Prod.map_apply, toState]
      congr 1
      funext w' r'
      by_cases h : w' = w ∧ r' = r <;> simp_all
    · rfl
  | abort => rfl

end AuthGMWIdealWordState

/-- Association-list word-state ideal functionality corresponding to `fAuthGMW n cap`. -/
def fAuthGMWWord (n : ℕ) (cap : ℕ → ℕ) :
    IdealFunctionality n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) where
  State := AuthGMWIdealWordState n
  init κ _ := pure { cap := cap κ }
  onInput i x s := pure (s.stepInput i x)
  onBackdoor q s := pure (s.stepBackdoor q)

/-- Exact UC execution equivalence between `fAuthGMWWord n cap` and `fAuthGMW n cap` for every
party count `n : ℕ` (including `n = 0`), adversary, static corruption set, environment, security
parameter, and auxiliary word. -/
theorem eval_exec_fAuthGMWWord_eq (n : ℕ) (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMWWord n cap).toProtocol A C Z κ z).eval =
      (exec (fAuthGMW n cap).toProtocol A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent (fAuthGMWWord n cap).toProtocol
    (fAuthGMW n cap).toProtocol A C Z κ z AuthGMWIdealWordState.toState ?_ fun q s => ?_
  · simp only [IdealFunctionality.toProtocol, fAuthGMWWord, fAuthGMW, ProbComp.eval_pure,
      PMF.pure_map]
    rfl
  · change AuthGMWIdealWordState n at s
    rcases q with ⟨i, x⟩ | bq <;>
      simp only [IdealFunctionality.toProtocol, fAuthGMWWord, fAuthGMW, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map]
    · exact congrArg PMF.pure (s.stepInput_toState i x)
    · exact congrArg PMF.pure (s.stepBackdoor_toState bq)

/-! ### Polynomial-time transitions -/

@[local fun_prop]
private theorem computable_ideal_evalWireOp {n : ℕ} :
    ComputableInPolyTime
      (fun p : (AuthGMWIdealWordState n × ℕ) × AuthGMWWireOp n =>
        p.1.1.evalWireOp p.1.2 p.2)
      (encProd (encProd (encAuthGMWIdealWordState n) encNat) (encAuthGMWWireOp n))
      (encSilentOption encBool) :=
  (authGMWWireOp_cases_poly n
    (eg := encProd (encAuthGMWIdealWordState n) encNat) (ed := encSilentOption encBool)
    (fI := fun p owner => p.1.inputVal.lookup (p.2, owner))
    (fC := fun _ b => some b)
    (fN := fun p w₁ => (p.1.wires.lookup w₁).map (!·))
    (fX := fun p q => match p.1.wires.lookup q.1, p.1.wires.lookup q.2 with
      | some a, some b => some (a ^^ b) | _, _ => none)
    (fA := fun p q => match p.1.wires.lookup q.1, p.1.wires.lookup q.2 with
      | some a, some b => some (a && b) | _, _ => none)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt)).of_enc_eq fun ⟨_, op⟩ => by
      cases op with | input _ => rfl | gate g => cases g <;> rfl

@[local fun_prop]
private theorem computable_ideal_allWireVoted {n : ℕ} :
    ComputableInPolyTime
      (fun p : AuthGMWIdealWordState n × (ℕ × AuthGMWWireOp n) =>
        p.1.allWireVoted p.2.1 p.2.2)
      (encProd (encAuthGMWIdealWordState n) (encProd encNat (encAuthGMWWireOp n))) encBool := by
  exact ComputableInPolyTime.allWith
    (test := fun z : (AuthGMWIdealWordState n × (ℕ × AuthGMWWireOp n)) × Fin n =>
      let p := z.1
      p.1.wireCmd.lookup (p.2.1, z.2) == some p.2.2)
    (by dsimp only; realize_ppt) .id'
    (.const (encOut := encList (encFinEnum (Fin n))) (List.finRange n))

@[local fun_prop]
private theorem computable_ideal_allOpenVoted {n : ℕ} :
    ComputableInPolyTime
      (fun p : AuthGMWIdealWordState n × (ℕ × Fin n) => p.1.allOpenVoted p.2.1 p.2.2)
      (encProd (encAuthGMWIdealWordState n) (encProd encNat (encFinEnum (Fin n)))) encBool := by
  exact ComputableInPolyTime.allWith
    (test := fun z : (AuthGMWIdealWordState n × (ℕ × Fin n)) × Fin n =>
      let p := z.1
      p.1.openVote.contains (p.2.1, p.2.2, z.2))
    (by dsimp only; realize_ppt) .id'
    (.const (encOut := encList (encFinEnum (Fin n))) (List.finRange n))

private structure IdealInCtx (n : ℕ) : Type where
  state : AuthGMWIdealWordState n
  party : Fin n

private enc_structure encIdealInCtx (n : ℕ) : IdealInCtx n where
  state : (encAuthGMWIdealWordState n),
  party : (encFinEnum (Fin n))

private theorem computable_ideal_stepInput (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : (Fin n × AuthGMWInput n) × AuthGMWIdealWordState n => p.2.stepInput p.1.1 p.1.2)
      (encProd (authGMWPartyPort n).query (encAuthGMWIdealWordState n))
      (encProd (authGMWPartyPort n).reply (encAuthGMWIdealWordState n)) := by
  let encOutKey := encSilentOption (encSum encUnit (encSilentOption encBool))
  let D := encProd encOutKey (encAuthGMWIdealWordState n)
  have hstep := authGMWInput_elim_poly n (eg := encIdealInCtx n) (ed := D)
    (fun c x => ((none : AuthGMWOutKey),
      if decide (x.1 < c.state.cap) && (c.state.wireCmd.lookup (x.1, c.party)).isNone then
        { c.state with
          wireCmd := ((x.1, c.party), .input x.2.1) :: c.state.wireCmd
          inputVal := if c.party = x.2.1 then ((x.1, x.2.1), x.2.2) :: c.state.inputVal
            else c.state.inputVal }
      else c.state))
    (fun c x => ((none : AuthGMWOutKey),
      if decide (x.1 < c.state.cap) && x.2.inBounds c.state.cap &&
          (c.state.wireCmd.lookup (x.1, c.party)).isNone then
        { c.state with wireCmd := ((x.1, c.party), .gate x.2) :: c.state.wireCmd }
      else c.state))
    (fun c x => ((none : AuthGMWOutKey),
      if decide (x.1 < c.state.cap) then
        { c.state with openVote := (x.1, x.2, c.party) :: c.state.openVote }
      else c.state))
    (fun c w => (if decide (w < c.state.cap) && (c.state.wires.lookup w).isSome then
        some (.inr none)
      else if c.state.aborted then some (.inl ()) else none, c.state))
    (fun c w => (if decide (w < c.state.cap) && c.state.opened.contains (w, c.party) then
        (c.state.wires.lookup w).elim none fun b => some (.inr (some b))
      else if c.state.aborted then some (.inl ()) else none, c.state))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hprep : ComputableInPolyTime
      (fun p : (Fin n × AuthGMWInput n) × AuthGMWIdealWordState n =>
        ((⟨p.2, p.1.1⟩ : IdealInCtx n), p.1.2))
      (encProd (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query)
        (encAuthGMWIdealWordState n))
      (encProd (encIdealInCtx n) (authGMWInputPort n).query) := by realize_ppt
  have hmap := ((computable_authGMWOutKeyToOutput n).comp
    (.fst encOutKey (encAuthGMWIdealWordState n))).prod (.snd _ _)
  refine (hmap.comp (hstep.comp hprep)).of_enc_eq fun ⟨⟨_, x⟩, s⟩ => congrArg _ ?_
  cases x <;>
    dsimp only [Function.comp_def, AuthGMWIdealWordState.stepInput, authGMWOutKeyToOutput]
  all_goals split_ifs <;> first | rfl | (cases s.wires.lookup _ <;> rfl)

private abbrev IdealBackRKey (n : ℕ) : Type := Unit ⊕ (Bool × (Fin n → Bool) × Bool × Bool)

private def idealBackRKeyToReply {n : ℕ} : IdealBackRKey n → AuthGMWBackR n
  | .inl () => .ack
  | .inr (true, votes, d, ab) => .wireStatus votes d ab
  | .inr (false, votes, o, ab) => .openStatus votes o ab

private theorem computable_ideal_wireVotes (n : ℕ) :
    ComputableInPolyTime
      (fun p : AuthGMWIdealWordState n × (ℕ × AuthGMWWireOp n) =>
        fun i : Fin n =>
          p.2.2.inBounds p.1.cap && decide (p.1.wireCmd.lookup (p.2.1, i) = some p.2.2))
      (encProd (encAuthGMWIdealWordState n) (encProd encNat (encAuthGMWWireOp n)))
      (encFinFn n encBool) :=
  ComputableInPolyTime.finFn fun i => by
    have hi : ComputableInPolyTime
        (fun _ : AuthGMWIdealWordState n × (ℕ × AuthGMWWireOp n) => i)
        (encProd (encAuthGMWIdealWordState n) (encProd encNat (encAuthGMWWireOp n)))
        (encFinEnum (Fin n)) := .const i
    realize_ppt

private theorem computable_ideal_openVotes (n : ℕ) :
    ComputableInPolyTime
      (fun p : AuthGMWIdealWordState n × (ℕ × Fin n) =>
        fun i : Fin n => p.1.openVote.contains (p.2.1, p.2.2, i))
      (encProd (encAuthGMWIdealWordState n) (encProd encNat (encFinEnum (Fin n))))
      (encFinFn n encBool) :=
  ComputableInPolyTime.finFn fun i => by
    have hi : ComputableInPolyTime
        (fun _ : AuthGMWIdealWordState n × (ℕ × Fin n) => i)
        (encProd (encAuthGMWIdealWordState n) (encProd encNat (encFinEnum (Fin n))))
        (encFinEnum (Fin n)) := .const i
    realize_ppt

private theorem computable_ideal_statusBranch {n : ℕ} {α : Type} {eA : α ↪ List Bool}
    (isWire : Bool) {votes : AuthGMWIdealWordState n × (ℕ × α) → Fin n → Bool}
    {flag : AuthGMWIdealWordState n × (ℕ × α) → Bool}
    (hv : ComputableInPolyTime votes
      (encProd (encAuthGMWIdealWordState n) (encProd encNat eA)) (encFinFn n encBool))
    (hf : ComputableInPolyTime flag
      (encProd (encAuthGMWIdealWordState n) (encProd encNat eA)) encBool) :
    let K := encSum encUnit
      (encProd encBool (encProd (encFinFn n encBool) (encProd encBool encBool)))
    ComputableInPolyTime
      (fun p : AuthGMWIdealWordState n × (ℕ × α) =>
        ((if decide (p.2.1 < p.1.cap) then
            Sum.inr (isWire, votes p, flag p, p.1.aborted)
          else Sum.inr (isWire, fun _ => false, false, p.1.aborted)), p.1))
      (encProd (encAuthGMWIdealWordState n) (encProd encNat eA))
      (encProd K (encAuthGMWIdealWordState n)) := by
  intro K
  let eIn := encProd (encAuthGMWIdealWordState n) (encProd encNat eA)
  let eR := encProd encBool (encProd (encFinFn n encBool) (encProd encBool encBool))
  have hcond : ComputableInPolyTime
      (fun p : AuthGMWIdealWordState n × (ℕ × α) => decide (p.2.1 < p.1.cap))
      eIn encBool := by realize_ppt
  have hab : ComputableInPolyTime
      (fun p : AuthGMWIdealWordState n × (ℕ × α) => p.1.aborted) eIn encBool := by realize_ppt
  let T := Unit ⊕ Bool × (Fin n → Bool) × Bool × Bool
  have hT : ComputableInPolyTime
      (fun p => (Sum.inr (isWire, votes p, flag p, p.1.aborted) : T)) eIn K :=
    (ComputableInPolyTime.sumInr encUnit eR).comp
      ((ComputableInPolyTime.const isWire).prod (hv.prod (hf.prod hab)))
  have hF : ComputableInPolyTime
      (fun p => (Sum.inr (isWire, fun _ : Fin n => false, false, p.1.aborted) : T)) eIn K :=
    (ComputableInPolyTime.sumInr encUnit eR).comp
      ((ComputableInPolyTime.const isWire).prod
        ((ComputableInPolyTime.const (fun _ : Fin n => false)).prod
          ((ComputableInPolyTime.const false).prod hab)))
  have hite : ComputableInPolyTime
      (fun p : AuthGMWIdealWordState n × (ℕ × α) =>
        if decide (p.2.1 < p.1.cap) then
          (Sum.inr (isWire, votes p, flag p, p.1.aborted) : T)
        else Sum.inr (isWire, fun _ => false, false, p.1.aborted)) eIn K :=
    hcond.finite_cases (branch := fun (b : Bool) (p : AuthGMWIdealWordState n × (ℕ × α)) =>
        (if b then Sum.inr (isWire, votes p, flag p, p.1.aborted)
        else Sum.inr (isWire, fun _ => false, false, p.1.aborted) : T)) fun b =>
      match b with
      | false => hF
      | true => hT
  exact hite.prod (.fst _ _)

private theorem computable_ideal_stepBackdoor (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : AuthGMWBackQ n × AuthGMWIdealWordState n => p.2.stepBackdoor p.1)
      (encProd (authGMWBackPort n).query (encAuthGMWIdealWordState n))
      (encProd (authGMWBackPort n).reply (encAuthGMWIdealWordState n)) := by
  let K := encSum encUnit (encProd encBool (encProd (encFinFn n encBool) (encProd encBool encBool)))
  have hToR : ComputableInPolyTime (idealBackRKeyToReply (n := n)) K (authGMWBackPort n).reply :=
    .of_finite _
  have hstep := authGMWBackQ_elim_poly n (eg := encAuthGMWIdealWordState n)
    (ed := encProd K (encAuthGMWIdealWordState n))
    (fun s x => (if decide (x.1 < s.cap) then
        .inr (true, fun i => x.2.inBounds s.cap && decide (s.wireCmd.lookup (x.1, i) = some x.2),
          (s.wires.lookup x.1).isSome, s.aborted)
      else .inr (true, fun _ => false, false, s.aborted), s))
    (fun s x => (if decide (x.1 < s.cap) then
        .inr (false, fun i => s.openVote.contains (x.1, x.2, i),
          s.opened.contains (x.1, x.2), s.aborted)
      else .inr (false, fun _ => false, false, s.aborted), s))
    (fun s x => (.inl (),
      if decide (x.1 < s.cap) && x.2.inBounds s.cap && !s.aborted &&
          (s.wires.lookup x.1).isNone && s.allWireVoted x.1 x.2 then
        (s.evalWireOp x.1 x.2).elim s fun v => { s with wires := (x.1, v) :: s.wires }
      else s))
    (fun s x => (.inl (),
      if decide (x.1 < s.cap) && !s.aborted && (s.wires.lookup x.1).isSome &&
          s.allOpenVoted x.1 x.2 then
        { s with opened := (x.1, x.2) :: s.opened }
      else s))
    (fun s _ => (.inl (), { s with aborted := true }))
    (computable_ideal_statusBranch true (computable_ideal_wireVotes n) (by realize_ppt))
    (computable_ideal_statusBranch false (computable_ideal_openVotes n) (by realize_ppt))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hmap := (hToR.comp (.fst K (encAuthGMWIdealWordState n))).prod (.snd _ _)
  refine (hmap.comp (hstep.comp ((ComputableInPolyTime.snd _ _).prod (.fst _ _)))).of_enc_eq
    fun ⟨q, s⟩ => congrArg _ ?_
  cases q with
  | queryWire _ _ | queryOpen _ _ | deliverOpen _ _ =>
    dsimp only [Function.comp_def, AuthGMWIdealWordState.stepBackdoor, idealBackRKeyToReply]
    split_ifs <;> rfl
  | deliverWire w op =>
    dsimp only [Function.comp_def, AuthGMWIdealWordState.stepBackdoor, idealBackRKeyToReply]
    split_ifs
    · cases s.evalWireOp w op <;> rfl
    · rfl
  | abort => rfl

/-! ### Encoded-state growth and strict-PPT certificate -/

private theorem length_encIdeal {n : ℕ} (s : AuthGMWIdealWordState n) :
    (encAuthGMWIdealWordState n s).length =
      2 * (encNat s.cap).length +
      2 * (encList (encProd encNat encBool) s.wires).length +
      2 * (encList (encProd (encProd encNat (encFinEnum (Fin n))) encBool) s.inputVal).length +
      2 * (encList (encProd (encProd encNat (encFinEnum (Fin n))) (encAuthGMWWireOp n))
        s.wireCmd).length +
      2 * (encList (encProd encNat (encProd (encFinEnum (Fin n)) (encFinEnum (Fin n))))
        s.openVote).length +
      2 * (encList (encProd encNat (encFinEnum (Fin n))) s.opened).length +
      (encBool s.aborted).length + 6 := by
  enc_len [encAuthGMWIdealWordState_apply, encAuthGMWIdealWordStateFields]

private theorem length_ideal_stepInput_le {n : ℕ} [NeZero n] (q : Fin n × AuthGMWInput n)
    (s : AuthGMWIdealWordState n) :
    (encAuthGMWIdealWordState n (s.stepInput q.1 q.2).2).length ≤
      (encAuthGMWIdealWordState n s).length +
        64 * ((authGMWPartyPort n).query q).length + (64 * n + 128) := by
  rcases q with ⟨i, x⟩
  have hi := ((length_encFinEnum_lt i).trans_eq (Nat.card_fin n)).le
  cases x with
  | commitInput w owner b =>
    have ho := ((length_encFinEnum_lt owner).trans_eq (Nat.card_fin n)).le
    have hq := length_authGMWPartyPort_query_commitInput_le n i w owner b
    have hop : (encAuthGMWWireOp n (.input owner)).length ≤ n + 1 := by
      change (encSum (encFinEnum (Fin n)) encAuthGMWGateOp (.inl owner)).length ≤ n + 1
      enc_len
    dsimp only [AuthGMWIdealWordState.stepInput]
    split_ifs <;>
      first
      | (dsimp only; omega)
      | (rw [length_encIdeal, length_encIdeal]; dsimp only; enc_len [encList_cons])
  | gate w g =>
    have ⟨hqw, hqg⟩ := length_authGMWPartyPort_query_gate_le n i w g
    have hop : (encAuthGMWWireOp n (.gate g)).length = (encAuthGMWGateOp g).length + 1 := by
      change (encSum (encFinEnum (Fin n)) encAuthGMWGateOp (.inr g)).length = _
      simp [encSum_inr]
    dsimp only [AuthGMWIdealWordState.stepInput]
    split_ifs
    · rw [length_encIdeal, length_encIdeal]; dsimp only; enc_len [encList_cons]
    · dsimp only; omega
  | openTo w r =>
    have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
    have hq := length_authGMWPartyPort_query_openTo_le n i w r
    dsimp only [AuthGMWIdealWordState.stepInput]
    split_ifs
    · rw [length_encIdeal, length_encIdeal]; dsimp only; enc_len [encList_cons]
    · dsimp only; omega
  | queryWire _ | queryOpen _ =>
    dsimp only [AuthGMWIdealWordState.stepInput]
    split_ifs <;> dsimp only <;> omega

private theorem length_ideal_stepBackdoor_le {n : ℕ} [NeZero n] (q : AuthGMWBackQ n)
    (s : AuthGMWIdealWordState n) :
    (encAuthGMWIdealWordState n (s.stepBackdoor q).2).length ≤
      (encAuthGMWIdealWordState n s).length +
        64 * ((authGMWBackPort n).query q).length + (64 * n + 128) := by
  cases q with
  | queryWire _ _ | queryOpen _ _ =>
    dsimp only [AuthGMWIdealWordState.stepBackdoor]
    split_ifs <;> dsimp only <;> omega
  | deliverWire w op =>
    have hq : (encNat w).length ≤ ((authGMWBackPort n).query (.deliverWire w op)).length := by
      rw [authGMWBackPort_query_apply]
      simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
      enc_len [encSilentOption_some]
    dsimp only [AuthGMWIdealWordState.stepBackdoor]
    split_ifs
    · cases s.evalWireOp w op
      · dsimp only; omega
      · rw [length_encIdeal, length_encIdeal]; dsimp only; enc_len [encList_cons]
    · dsimp only; omega
  | deliverOpen w r =>
    have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
    have hq : (encNat w).length ≤ ((authGMWBackPort n).query (.deliverOpen w r)).length := by
      rw [authGMWBackPort_query_apply]
      simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
      enc_len [encSilentOption_some]
    dsimp only [AuthGMWIdealWordState.stepBackdoor]
    split_ifs
    · rw [length_encIdeal, length_encIdeal]; dsimp only; enc_len [encList_cons]
    · dsimp only; omega
  | abort =>
    dsimp only [AuthGMWIdealWordState.stepBackdoor]
    rw [length_encIdeal, length_encIdeal]
    dsimp only
    enc_len

/-- In the word-port UC model over `(authGMWPartyPort n, authGMWBackPort n)`, `fAuthGMWWord n cap`
is uniform strict PPT for every fixed `n ≥ 1` whenever `cap` is computable in polynomial time from
unary `κ` to binary `encNat`. -/
theorem fAuthGMWWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (fAuthGMWWord n cap).IsPPT (authGMWPartyPort n) (authGMWBackPort n) := by
  let dec := authGMWIdealWordStateDecoder n
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin n) => ({ cap := cap p.1 } : AuthGMWIdealWordState n))
      (encProd encUnary (encFinite (Finset (Fin n)))) (encAuthGMWIdealWordState n) := by
    realize_ppt
  refine ⟨{
    stateCodec := WordCodec.ofDecoder dec
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [fAuthGMWWord]
      simp only [map_pure]
      rfl
    onInput := IdealFunctionality.wordStep_isPPTOn dec
      (fun p : (Fin n × AuthGMWInput n) × AuthGMWIdealWordState n => p.2.stepInput p.1.1 p.1.2)
      (fun q => (fAuthGMWWord n cap).onInput q.1 q.2) (fun _ _ => rfl)
      (computable_ideal_stepInput n)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn dec
      (fun p : AuthGMWBackQ n × AuthGMWIdealWordState n => p.2.stepBackdoor p.1)
      (fAuthGMWWord n cap).onBackdoor (fun _ _ => rfl) (computable_ideal_stepBackdoor n)
    normalize := dec.computableInPolyTime.encoding_comp
    growth := fun req => 64 *
      (((authGMWPartyPort n).query ((authGMWPartyPort n).queryDecoder.decode req)).length +
        ((authGMWBackPort n).query ((authGMWBackPort n).queryDecoder.decode req)).length) +
      (64 * n + 128)
    growth_poly := ((PolyBounded.const 64).mul
      ((authGMWPartyPort n).queryDecoder.computableInPolyTime.polyBounded_length.add
        (authGMWBackPort n).queryDecoder.computableInPolyTime.polyBounded_length)).add
      (.const (64 * n + 128))
    preserve_onInput := fun req s res hres => by
      simp only [fAuthGMWWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := res)).mp hres
      exact (length_ideal_stepInput_le _ s).trans (by dsimp only; omega)
    preserve_onBackdoor := fun req s res hres => by
      simp only [fAuthGMWWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := res)).mp hres
      exact (length_ideal_stepBackdoor_le _ s).trans (by dsimp only; omega) }⟩

/-! ### Checked non-vacuity and boundary witnesses -/

/- `fAuthGMWWord_isPPT` instantiates at `n = 1` (`cap = 0`) and `n = 3` (`cap = 4` and linear
`cap = id`), lifting cleanly via `IdealFunctionality.IsPPT.toProtocol`. -/
private example :
    (fAuthGMWWord 1 fun _ => 0).IsPPT (authGMWPartyPort 1) (authGMWBackPort 1) ∧
      (fAuthGMWWord 3 fun _ => 4).toProtocol.IsPPT (authGMWPartyPort 3) (authGMWBackPort 3) ∧
      (fAuthGMWWord 3 id).IsPPT (authGMWPartyPort 3) (authGMWBackPort 3) :=
  ⟨fAuthGMWWord_isPPT 1 (.const 0), (fAuthGMWWord_isPPT 3 (.const 4)).toProtocol,
    fAuthGMWWord_isPPT 3 ComputableInPolyTime.unary_to_binary⟩

/- Boundary `n = 0`: no total party word port exists, while `eval_exec_fAuthGMWWord_eq` holds. -/
private example (R : Type) : IsEmpty (WordPort (Fin 0 × AuthGMWInput 0) R) :=
  ⟨fun p => (p.queryDecoder.decode []).1.elim0⟩

private example {AdvQ AdvR : Type}
    (A : ExecAdversary 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWBackQ 0) (AuthGMWBackR 0)
      AdvQ AdvR)
    (Z : Environment 0 (AuthGMWInput 0) AuthGMWOutput AdvQ AdvR) :
    (exec (fAuthGMWWord 0 fun _ => 0).toProtocol A ∅ Z 0 []).eval =
      (exec (fAuthGMW 0 fun _ => 0).toProtocol A ∅ Z 0 []).eval :=
  eval_exec_fAuthGMWWord_eq 0 _ A ∅ Z 0 []

/- Three-party word-state trace at capacity `2`: all parties vote for party `1`'s input `true` on
wire `0` (while out-of-bounds wire `2` is ignored), deliver wire `0`, unanimously open it to party
`2`, and abort; party `2`'s opening persists while party `0` observes `aborted`. -/
private example :
    let s0 : AuthGMWIdealWordState 3 := { cap := 2 }
    let s1 := (s0.stepInput 0 (.commitInput 0 1 false)).2
    let s2 := (s1.stepInput 1 (.commitInput 0 1 true)).2
    let s3 := (s2.stepInput 2 (.commitInput 0 1 false)).2
    let s4 := (s3.stepInput 0 (.commitInput 2 0 true)).2
    let s5 := (s4.stepBackdoor (.deliverWire 0 (.input 1))).2
    let s6 := (s5.stepInput 0 (.openTo 0 2)).2
    let s7 := (s6.stepInput 1 (.openTo 0 2)).2
    let s8 := (s7.stepInput 2 (.openTo 0 2)).2
    let s9 := (s8.stepBackdoor (.deliverOpen 0 2)).2
    let s10 := (s9.stepBackdoor .abort).2
    s4.wireCmd.lookup (2, 0) = none ∧
      (s9.stepInput 2 (.queryOpen 0)).1 = some (.opened true) ∧
      (s9.stepInput 0 (.queryOpen 0)).1 = none ∧
      (s10.stepInput 2 (.queryOpen 0)).1 = some (.opened true) ∧
      (s10.stepInput 0 (.queryOpen 0)).1 = some .aborted := by
  decide

end Cslib.Crypto.Protocols.UC

end
