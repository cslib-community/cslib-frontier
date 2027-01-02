/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.TQBF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating
import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.GuessVerify
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordMoves
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WorkRuns
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import Mathlib.Tactic.DeriveFintype

/-!
# Checking the raw QBF token stream

The bounded token control checks both layers of the existing framing. The inner layer accepts
only up to seven unary ones. The payload records only its last bit (or absence of bits), enough
to check canonical binary words and require zero for non-variable, non-binder kinds.
The token certificate returns precisely the kind of one complete valid token and its suffix.

The deterministic guard stores the pending-root count as the head distance from one marker
and checks the resulting forest with `wfStep`. It halts in at most `2 * w.length + 2` steps
from blank tapes. Success recognizes exactly a code of one typed formula; it does not check
truth or closure. No evaluation follows a rejected word.
-/

namespace Cslib.Complexity.TQBF

open Cslib.Logic.PL _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeATM

private inductive TokenCheck where
  | kind (inner : Bool) (count : Fin 8)
  | payload (kind : QBF.Kind) (last : Option Bool)
  deriving Fintype

private def tokenStart : Option TokenCheck := some (.kind false 0)

private def feedToken (check : Option TokenCheck) (b : Bool) : Option TokenCheck :=
  match check with
  | none => none
  | some (.payload k _) => some (.payload k (some b))
  | some (.kind inner n) =>
    match frameValueReader.step inner b with
    | (none, _) => some (.payload (kindOfIndex n) none)
    | (some next, none) => some (.kind next n)
    | (some next, some true) =>
      if h : n.val + 1 < 8 then some (.kind next ⟨n.val + 1, h⟩) else none
    | (some _, some false) => none

private def finishToken : Option TokenCheck → Option QBF.Kind
  | some (.payload k none) => some k
  | some (.payload k (some b)) => if b && tokenOk (k, 1) then some k else none
  | _ => none

private def checkPrefix (outer : Bool) (check : Option TokenCheck) :
    List Bool → Option (QBF.Kind × List Bool)
  | [] => none
  | b :: rest =>
    match frameValueReader.step outer b with
    | (none, _) => (finishToken check).map (fun k => (k, rest))
    | (some next, emitted) => checkPrefix next (emitted.elim check (feedToken check)) rest

private theorem checkPrefix_frame (payload rest : List Bool) (s : Option TokenCheck) :
    checkPrefix false s (delimit payload ++ rest) =
      (finishToken (payload.foldl feedToken s)).map (fun k => (k, rest)) := by
  induction payload generalizing s with
  | nil => rfl
  | cons b payload ih =>
    change checkPrefix false (feedToken s b) (delimit payload ++ rest) = _
    exact ih _

private theorem checkPrefix_sound (bits : List Bool) (s : Option TokenCheck)
    {k : QBF.Kind} {rest : List Bool} (h : checkPrefix false s bits = some (k, rest)) :
    ∃ payload, bits = delimit payload ++ rest ∧
      finishToken (payload.foldl feedToken s) = some k := by
  match bits with
  | [] | [true] => cases h
  | false :: tail =>
    change (finishToken s).map (fun k => (k, tail)) = some (k, rest) at h
    cases hs : finishToken s with
    | none => simp only [hs, Option.map_none, reduceCtorEq] at h
    | some found =>
      obtain ⟨rfl, rfl⟩ := Option.some.inj (by simpa only [hs, Option.map_some] using h)
      exact ⟨[], rfl, hs⟩
  | true :: b :: tail =>
    change checkPrefix false (feedToken s b) tail = some (k, rest) at h
    obtain ⟨payload, hp, hk⟩ := checkPrefix_sound tail (feedToken s b) h
    exact ⟨b :: payload, by rw [hp]; rfl, hk⟩

private theorem fold_feed_dead (w : List Bool) : w.foldl feedToken none = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem fold_feed_payload (w : List Bool) (k : QBF.Kind) (last : Option Bool) :
    w.foldl feedToken (some (.payload k last)) =
      some (.payload k (w.getLast?.or last)) := by
  induction w generalizing last with
  | nil => rfl
  | cons b w ih =>
    change w.foldl feedToken (some (.payload k (some b))) = _
    rw [ih]
    cases w with
    | nil => rfl
    | cons c w =>
      rw [List.getLast?_cons_cons]
      cases h : (c :: w).getLast? with
      | none => exact (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp h)).elim
      | some _ => rfl

private theorem encNat_getLast_iff (w : List Bool) :
    (∃ n, encNat n = w) ↔ w.getLast? ≠ some false := by
  have hnorm : w.rdropWhile (!·) = w ↔ w.getLast? ≠ some false := by
    rw [List.rdropWhile_eq_self_iff]
    cases w using List.reverseRecOn with
    | nil => simp
    | append_singleton w b => cases b <;> simp
  constructor
  · rintro ⟨n, rfl⟩
    apply hnorm.mp
    rw [← bits_ofBits, ofBits_encNat, encNat_apply]
  · intro h
    exact ⟨ofBits w, (bits_ofBits w).trans (hnorm.mpr h)⟩

private theorem tokenOk_nonzero (k : QBF.Kind) (n : ℕ) (hn : n ≠ 0) :
    tokenOk (k, n) = tokenOk (k, 1) := by
  cases k <;> simp [tokenOk, hn]

private theorem finish_payload_iff (k k' : QBF.Kind) (w : List Bool) :
    finishToken (w.foldl feedToken (some (.payload k none))) = some k' ↔
      k = k' ∧ ∃ n, encNat n = w ∧ tokenOk (k, n) = true := by
  rw [fold_feed_payload]
  have hempty : w.getLast? = none ↔ w = [] := List.getLast?_eq_none_iff
  cases h : w.getLast? with
  | none =>
    rw [hempty.mp h]
    simp only [Option.or_none, finishToken, Option.some.injEq]
    exact ⟨fun hk => ⟨hk, 0, rfl, by cases k <;> rfl⟩, And.left⟩
  | some b =>
    change (if b && tokenOk (k, 1) then some k else none) = some k' ↔ _
    have hn (n : ℕ) (hw : encNat n = w) : n ≠ 0 := by
      rintro rfl
      have he : w = [] := hw.symm
      simp [he] at h
    constructor
    · intro hs
      split at hs
      next hok =>
        have hgood : b = true ∧ tokenOk (k, 1) = true := by
          simpa only [Bool.and_eq_true] using hok
        have hc : w.getLast? ≠ some false := by rw [h, hgood.1]; decide
        obtain ⟨n, hw⟩ := (encNat_getLast_iff w).mpr hc
        exact ⟨Option.some.inj hs, n, hw,
          (tokenOk_nonzero k n (hn n hw)).trans hgood.2⟩
      next => cases hs
    · rintro ⟨rfl, n, hw, hok⟩
      have hc := (encNat_getLast_iff w).mp ⟨n, hw⟩
      have hb : b = true := by cases b <;> simp_all
      rw [hb]
      rw [← tokenOk_nonzero k n (hn n hw), hok]
      rfl

private theorem finish_kind_sound (w : List Bool) (count : Fin 8) {k : QBF.Kind}
    (h : finishToken (w.foldl feedToken (some (.kind false count))) = some k) :
    ∃ n payload, count.val + n = kindIndex k ∧
      w = delimit (List.replicate n true) ++ encNat payload ∧ tokenOk (k, payload) = true := by
  match w with
  | [] | [true] => cases h
  | false :: tail =>
    change finishToken (tail.foldl feedToken (some (.payload (kindOfIndex count) none))) =
      some k at h
    obtain ⟨rfl, payload, hp, hok⟩ := (finish_payload_iff _ _ _).mp h
    exact ⟨0, payload, by fin_cases count <;> rfl, by rw [hp]; rfl, hok⟩
  | true :: false :: tail =>
    change finishToken (tail.foldl feedToken none) = some k at h
    rw [fold_feed_dead] at h
    cases h
  | true :: true :: tail =>
    change finishToken (tail.foldl feedToken
      (if hn : count.val + 1 < 8 then some (.kind false ⟨count.val + 1, hn⟩) else none)) =
        some k at h
    split at h
    next hn =>
      obtain ⟨n, v, hc, hw, hok⟩ := finish_kind_sound tail ⟨count.val + 1, hn⟩ h
      refine ⟨n + 1, v, by change count.val + 1 + n = _ at hc; omega, ?_, hok⟩
      rw [hw, List.replicate_succ, delimit_cons]
      rfl
    next =>
      rw [fold_feed_dead] at h
      cases h

private theorem finish_encoded_token (k : QBF.Kind) (n : ℕ) (h : tokenOk (k, n) = true) :
    finishToken ((encToken (k, n)).foldl feedToken tokenStart) = some k := by
  change finishToken ((delimit (encKind k) ++ encNat n).foldl feedToken tokenStart) = _
  rw [List.foldl_append, show (delimit (encKind k)).foldl feedToken tokenStart =
    some (.payload k none) by cases k <;> rfl]
  exact (finish_payload_iff k k (encNat n)).mpr ⟨rfl, n, rfl, h⟩

/-- A successful prefix check recognizes exactly one canonical token accepted by `tokenOk`. -/
private theorem checkPrefix_token_iff (w rest : List Bool) (k : QBF.Kind) :
    checkPrefix false tokenStart w = some (k, rest) ↔
      ∃ n, w = delimit (encToken (k, n)) ++ rest ∧ tokenOk (k, n) = true := by
  constructor
  · intro h
    obtain ⟨payload, hw, hf⟩ := checkPrefix_sound w tokenStart h
    obtain ⟨n, v, hk, hp, hv⟩ := finish_kind_sound payload 0 hf
    change 0 + n = kindIndex k at hk
    rw [Nat.zero_add] at hk
    subst n
    exact ⟨v, by rw [hw, hp]; rfl, hv⟩
  · rintro ⟨n, rfl, h⟩
    rw [checkPrefix_frame, finish_encoded_token k n h]
    rfl

/-! ### Native token and counter steps -/

private inductive GuardState where
  | boot
  | boundary
  | scan (outer : Bool) (check : Option TokenCheck)
  deriving Fintype

private def guardMove (advance : Bool) (d : SignType) (reply : Option Bool)
    (next : Option GuardState) : Turing.Action 1 Bool GuardState :=
  ⟨if advance then 1 else 0, fun _ => (none, d), reply, next⟩

private def reject : Turing.Action 1 Bool GuardState := guardMove false 0 (some false) none

private def arityMove : QBF.Kind → SignType
  | .var | .top | .bot => -1
  | .and | .or => 1
  | _ => 0

private theorem arityMove_eq (k : QBF.Kind) : (arityMove k : ℤ) = (arity k : ℤ) - 1 := by
  cases k <;> decide

private def scanAction (outer : Bool) (check : Option TokenCheck) :
    Option Bool → Turing.Action 1 Bool GuardState
  | none => reject
  | some b =>
    match frameValueReader.step outer b with
    | (none, _) => (finishToken check).elim reject fun k =>
      guardMove true (arityMove k) none (some .boundary)
    | (some next, emitted) =>
      guardMove true 0 none (some (.scan next (emitted.elim check (feedToken check))))

/-- The boundary check prevents counter underflow and treats a real EOF differently from an
ordinary `false` bit. Only success erases the marker; only rejection emits a bit. -/
private def guardAction (q : GuardState) (input : Option Bool) (work : Fin 1 → Option Bool) :
    Turing.Action 1 Bool GuardState :=
  match q with
  | .boot => ⟨0, fun _ => (some (some true), 1), none, some .boundary⟩
  | .boundary =>
    if work 0 = some true then
      if input.isNone then ⟨0, fun _ => (some none, 0), none, none⟩ else reject
    else if input.isNone then reject else guardMove false 0 none (some (.scan false tokenStart))
  | .scan o s => scanAction o s input

private def guardTM : MultiTapeTM 1 Bool GuardState := MultiTapeTM.ofTr .boot guardAction

private def guardCfg (input : List Bool) (q : Option GuardState) (j : ℕ)
    (hj : j ≤ input.length) (marker : Bool) (p : ℤ) (out : List Bool) :
    Cfg 1 Bool GuardState input :=
  ⟨q, ⟨1 + j, by omega⟩, fun _ => tapeOfList (if marker then [true] else []), fun _ => p, out⟩

private theorem guardSymbol {input w : List Bool} {j : ℕ} (hj : j ≤ input.length)
    (h : input.drop j = w) (q : Option GuardState) (p : ℤ) :
    (guardCfg input q j hj true p []).inputSymbol = w.head? := by
  cases w with
  | nil =>
    exact inputSymbol_eq_none_of_boundary (Or.inr (by
      change 1 + j = input.length + 1
      have := List.drop_eq_nil_iff.mp h
      omega))
  | cons b w =>
    have hlt : j < input.length := by
      have hl := congrArg List.length h
      simp only [List.length_drop, List.length_cons] at hl
      omega
    rw [inputSymbolInner j rfl hlt]
    exact congrArg List.head? ((List.drop_eq_getElem_cons hlt).symm.trans h)

private theorem guardMove_run {input : List Bool} (j : ℕ) (advance : Bool)
    (hj : j + advance.toNat ≤ input.length) (q : GuardState) (p : ℤ) (d : SignType)
    (reply : Option Bool) (next : Option GuardState)
    (h : guardAction q (guardCfg input (some q) j (by omega) true p []).inputSymbol
      (guardCfg input (some q) j (by omega) true p []).workTapeSymbols =
        guardMove advance d reply next) :
    guardTM.runFrom (guardCfg input (some q) j (by omega) true p []) 1 =
      guardCfg input next (j + advance.toNat) hj true (p + (d : ℤ)) reply.toList := by
  rw [runFrom_one, step_of_state rfl, guardTM, tr_ofTr, h]
  cases advance
  · cases reply <;> tm_step [guardMove, guardCfg, Bool.toNat]
  · change j + 1 ≤ input.length at hj
    have hp : moveInputPos (⟨1 + j, by omega⟩ : Fin (input.length + 2)) 1 =
        ⟨1 + (j + 1), by omega⟩ :=
      (moveInputPos_pos_of_ne_right _ (by
        intro he
        change 1 + j = input.length + 1 at he
        omega)).trans (Fin.ext rfl)
    cases reply <;> tm_step [guardMove, guardCfg, Bool.toNat, hp]

private theorem runFrom_rawToken {input w : List Bool} (o : Bool) (s : Option TokenCheck)
    (j : ℕ) (hj : j ≤ input.length) (h : input.drop j = w) (p : ℕ) :
    let c := guardCfg input (some (.scan o s)) j hj true p []
    match checkPrefix o s w with
    | none =>
      let fin := guardTM.runFrom c (w.length + 1)
      fin.Halted ∧ fin.output = [false]
    | some (k, rest) =>
      let n := w.length - rest.length
      ∃ (hn : j + n ≤ input.length), rest.length < w.length ∧ input.drop (j + n) = rest ∧
        guardTM.runFrom c n =
          guardCfg input (some .boundary) (j + n) hn true ((p : ℤ) + (arityMove k : ℤ)) [] := by
  induction w generalizing j o s with
  | nil =>
    have hstep := guardMove_run (input := input) j false (by simpa using hj)
      (.scan o s) p 0 (some false) none (by
      rw [guardAction, guardSymbol hj h]
      rfl)
    rw [checkPrefix]
    dsimp only
    rw [show ([] : List Bool).length + 1 = 1 from rfl, hstep]
    exact ⟨rfl, rfl⟩
  | cons b w ih =>
    have hlen : j + (b :: w).length = input.length := by
      have hl := congrArg List.length h
      simp only [List.length_drop] at hl
      omega
    have hj₁ : j + 1 ≤ input.length := by simp only [List.length_cons] at hlen; omega
    have htail : input.drop (j + 1) = w := by
      rw [← List.drop_drop, h, List.drop_succ_cons, List.drop_zero]
    have hs := guardSymbol hj h (some (.scan o s)) p
    rw [checkPrefix]
    rcases hf : frameValueReader.step o b with ⟨next, emitted⟩
    cases next with
    | none =>
      cases hk : finishToken s with
      | none =>
        have hstep := guardMove_run (input := input) j false (by simpa using hj)
          (.scan o s) p 0 (some false) none (by
          rw [guardAction, hs]
          simp only [List.head?_cons, scanAction, hf, hk, Option.elim_none, reject])
        simp only [Option.map_none]
        rw [runFrom_eq_of_halt _ _ (by omega)
          (congrArg Cfg.state hstep), hstep]
        exact ⟨rfl, rfl⟩
      | some k =>
        have hstep := guardMove_run (input := input) j true hj₁ (.scan o s) p (arityMove k) none
          (some .boundary) (by
            rw [guardAction, hs]
            simp only [List.head?_cons, scanAction, hf, hk, Option.elim_some])
        simp only [Option.map_some, List.length_cons, Nat.add_sub_cancel_left]
        exact ⟨hj₁, Nat.lt_succ_self _, htail, hstep⟩
    | some o' =>
      let s' := emitted.elim s (feedToken s)
      have hstep := guardMove_run (input := input) j true hj₁ (.scan o s) p 0 none
        (some (.scan o' s')) (by
          rw [guardAction, hs]
          simp only [List.head?_cons, scanAction, hf, s'])
      simp only [Bool.toNat_true, SignType.coe_zero, add_zero, Option.toList_none] at hstep
      dsimp only
      have hr := ih o' s' (j + 1) hj₁ htail
      cases hcheck : checkPrefix o' s' w with
      | none =>
        rw [hcheck] at hr
        dsimp only at hr ⊢
        rw [show (b :: w).length + 1 = 1 + (w.length + 1) by simp only [List.length_cons]; omega,
          runFrom_add, hstep]
        exact hr
      | some result =>
        obtain ⟨k, rest⟩ := result
        rw [hcheck] at hr
        dsimp only at hr ⊢
        obtain ⟨hn, hlt, hdrop, hrun⟩ := hr
        have ht : (b :: w).length - rest.length = 1 + (w.length - rest.length) := by
          simp only [List.length_cons]
          omega
        refine ⟨by omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
        · rwa [ht, ← Nat.add_assoc]
        · conv_lhs => rw [ht, runFrom_add, hstep, hrun]
          congr 1
          omega

/-! ### Forest acceptance from blank tapes -/

private def rawForest (w : List Bool) (pending : ℕ) : Prop :=
  ∃ ts : List (QBF.Kind × ℕ), w = encList encToken ts ∧
    ts.foldl wfStep (true, pending) = (true, 0)

private theorem rawForest_nil (p : ℕ) : rawForest [] p ↔ p = 0 := by
  constructor
  · rintro ⟨ts, hw, hf⟩
    cases ts with
    | nil => exact congrArg Prod.snd hf
    | cons t ts =>
      have hframes : delimit (encToken t) ++ encList encToken ts = [] := hw.symm
      exact (delimit_ne_nil _ (List.append_eq_nil_iff.mp hframes).1).elim
  · rintro rfl
    exact ⟨[], rfl, rfl⟩

private theorem rawForest_nonempty {w : List Bool} (h : w ≠ []) (p : ℕ) :
    rawForest w p ↔ ∃ k rest, checkPrefix false tokenStart w = some (k, rest) ∧
      p ≠ 0 ∧ rawForest rest (p - 1 + arity k) := by
  constructor
  · rintro ⟨ts, hw, hf⟩
    cases ts with
    | nil => exact (h hw).elim
    | cons t ts =>
      obtain ⟨k, n⟩ := t
      let ok := decide (p ≠ 0) && tokenOk (k, n)
      change ts.foldl wfStep (ok, p - 1 + arity k) = (true, 0) at hf
      have ho : ok = true := by
        cases he : ok with
        | false =>
          rw [he] at hf
          have hc := congrArg Prod.fst hf
          rw [foldl_wfStep_false] at hc
          cases hc
        | true => rfl
      have ⟨hp, ht⟩ : p ≠ 0 ∧ tokenOk (k, n) = true := by
        simpa only [ok, Bool.and_eq_true, decide_eq_true_eq] using ho
      rw [ho] at hf
      exact ⟨k, encList encToken ts, (checkPrefix_token_iff _ _ _).mpr ⟨n, hw, ht⟩, hp, ts,
        rfl, hf⟩
  · rintro ⟨k, rest, hc, hp, ts, hrest, hf⟩
    obtain ⟨n, hw, ht⟩ := (checkPrefix_token_iff _ _ _).mp hc
    refine ⟨(k, n) :: ts, by rwa [encList_cons, ← hrest], ?_⟩
    simpa only [List.foldl_cons, wfStep, decide_eq_true hp, ht, Bool.and_self] using hf

private theorem rawForest_one (w : List Bool) : rawForest w 1 ↔ ∃ f : QBF ℕ, encQBF f = w := by
  constructor
  · rintro ⟨ts, rfl, hf⟩
    obtain ⟨f, hf⟩ := (wellFormed_iff ts).mp (by simp only [wellFormed, hf, decide_true])
    exact ⟨f, by rw [encQBF_apply, hf]⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f.tokens, encQBF_apply f, by
      simpa only [wellFormed, decide_eq_true_eq] using
        (wellFormed_iff f.tokens).mpr ⟨f, rfl⟩⟩

private def guardSuccess (w : List Bool) : Cfg 1 Bool GuardState w :=
  guardCfg w none w.length le_rfl false 0 []

private theorem boundary_run {input w : List Bool} (j p : ℕ) (hj : j ≤ input.length)
    (h : input.drop j = w) :
    guardTM.runFrom (guardCfg input (some .boundary) j hj true p []) 1 =
      if p = 0 then
        if w = [] then guardSuccess input else guardCfg input none j hj true p [false]
      else if w = [] then guardCfg input none j hj true p [false]
        else guardCfg input (some (.scan false tokenStart)) j hj true p [] := by
  have hs := guardSymbol hj h (some .boundary) p
  have hw : (guardCfg input (some .boundary) j hj true p []).workTapeSymbols 0 =
      if p = 0 then some true else none := by
    cases p <;> rfl
  cases p with
  | zero =>
    rw [ite_eq_left rfl]
    cases w with
    | nil =>
      have he : j = input.length := le_antisymm hj (List.drop_eq_nil_iff.mp h)
      subst j
      rw [ite_eq_left rfl, runFrom_one, step_of_state rfl, guardTM, tr_ofTr, guardAction, hs, hw]
      refine Cfg.ext rfl (moveInputPos_zero _) ?_ rfl rfl
      funext i z
      change Function.update (tapeOfList [true]) 0 none z = tapeOfList [] z
      by_cases hz : z = 0
      · subst z
        rw [Function.update_self]
        rfl
      · rw [Function.update_of_ne hz, tapeOfList_cons_of_ne _ _ hz, tapeOfList_nil]
    | cons b w =>
      rw [ite_eq_right (List.cons_ne_nil _ _)]
      have hrun := guardMove_run (input := input) j false (by simpa using hj) .boundary (0 : ℕ) 0
        (some false) none (by
          rw [guardAction, hs, hw]
          rfl)
      simpa only [Bool.toNat_false, Nat.add_zero, SignType.coe_zero, add_zero, Option.toList_some]
        using hrun
  | succ p =>
    rw [ite_eq_right (Nat.succ_ne_zero p)]
    cases w with
    | nil =>
      rw [ite_eq_left rfl]
      have hrun := guardMove_run (input := input) j false (by simpa using hj) .boundary
        (p + 1 : ℕ) 0 (some false) none (by
          rw [guardAction, hs, hw, ite_eq_right (Nat.succ_ne_zero p)]
          rfl)
      simpa only [Bool.toNat_false, Nat.add_zero, SignType.coe_zero, add_zero, Option.toList_some]
        using hrun
    | cons b w =>
      rw [ite_eq_right (List.cons_ne_nil _ _)]
      have hrun := guardMove_run (input := input) j false (by simpa using hj) .boundary
        (p + 1 : ℕ) 0 none (some (.scan false tokenStart)) (by
          rw [guardAction, hs, hw, ite_eq_right (Nat.succ_ne_zero p)]
          rfl)
      simpa only [Bool.toNat_false, Nat.add_zero, SignType.coe_zero, add_zero, Option.toList_none]
        using hrun

private def GuardResult {input : List Bool} (c : Cfg 1 Bool GuardState input) (ok : Prop) : Prop :=
  (ok → c = guardSuccess input) ∧ (¬ ok → c.Halted ∧ c.output = [false])

private theorem GuardResult.pad {input : List Bool} {c : Cfg 1 Bool GuardState input}
    {a b : ℕ} {ok : Prop} (h : GuardResult (guardTM.runFrom c a) ok) (hab : a ≤ b) :
    GuardResult (guardTM.runFrom c b) ok := by
  classical
  have hh : (guardTM.runFrom c a).Halted := by
    by_cases hok : ok
    · rw [h.1 hok]
      rfl
    · exact (h.2 hok).1
  rwa [runFrom_eq_of_halt _ _ hab hh]

/-- A boundary run succeeds exactly when the unread word fills the forest's owed nodes.

* Route: handle EOF and a zero counter at the boundary, then scan a token and recurse on its
  strictly shorter suffix. Pad the halted run to the common bound.
* Facts: `boundary_run`, `runFrom_rawToken`, `rawForest_nil`, `rawForest_nonempty`,
  `runFrom_add`, and `GuardResult.pad`.
* Tactics: `by_cases` separates exits, `rw` joins phases, and `omega` bounds fuel.

`runFrom_rawToken` uses one induction because EOF, an invalid or finished token, and a
continued scan all share the invariant relating the unread bits, cursor, and frame state.
It returns the exact suffix and counter shift for the forest recursion. Extracting the
terminal cases into single-use helpers would repeat premises without exposing reusable facts. -/
private theorem runFrom_rawForest {input : List Bool} (w : List Bool) (j p : ℕ)
    (hj : j ≤ input.length) (h : input.drop j = w) :
    GuardResult (guardTM.runFrom (guardCfg input (some .boundary) j hj true p [])
      (2 * w.length + 1)) (rawForest w p) := by
  have hstep := boundary_run j p hj h
  by_cases hw : w = []
  · rw [hw, rawForest_nil]
    rw [hw] at hstep
    change GuardResult (guardTM.runFrom _ 1) (p = 0)
    rw [hstep, ite_eq_left rfl]
    by_cases hp : p = 0
    · rw [ite_eq_left hp]
      exact ⟨fun _ => rfl, fun hn => False.elim (hn hp)⟩
    · rw [ite_eq_right hp]
      exact ⟨fun hy => False.elim (hp hy), fun _ => ⟨rfl, rfl⟩⟩
  · have hpos : 0 < w.length := List.length_pos_iff.mpr hw
    rw [rawForest_nonempty hw]
    by_cases hp : p = 0
    · rw [ite_eq_left hp, ite_eq_right hw] at hstep
      apply GuardResult.pad _ (by omega : 1 ≤ 2 * w.length + 1)
      rw [hstep]
      exact ⟨fun ⟨_, _, _, hp', _⟩ => False.elim (hp' hp), fun _ => ⟨rfl, rfl⟩⟩
    · rw [ite_eq_right hp, ite_eq_right hw] at hstep
      have hr := runFrom_rawToken false tokenStart j hj h p
      cases hc : checkPrefix false tokenStart w with
      | none =>
        rw [hc] at hr
        apply GuardResult.pad _ (by omega : 1 + (w.length + 1) ≤ 2 * w.length + 1)
        rw [runFrom_add, hstep]
        refine ⟨?_, fun _ => hr⟩
        rintro ⟨_, _, he, _, _⟩
        cases he
      | some found =>
        obtain ⟨k, rest⟩ := found
        rw [hc] at hr
        obtain ⟨hj', hlt, hdrop, hrun⟩ := hr
        let n := w.length - rest.length
        let p' := p - 1 + arity k
        have hcast : (p : ℤ) + (arityMove k : ℤ) = (p' : ℤ) := by
          rw [arityMove_eq, show (p' : ℤ) = (p - 1 : ℕ) + (arity k : ℤ) by exact Nat.cast_add ..,
            Nat.cast_sub (by omega)]
          omega
        have ht : 1 + (n + (2 * rest.length + 1)) ≤ 2 * w.length + 1 := by
          dsimp only [n]
          omega
        have he : (∃ k' rest', some (k, rest) = some (k', rest') ∧
            p ≠ 0 ∧ rawForest rest' (p - 1 + arity k')) ↔ rawForest rest p' := by
          constructor
          · rintro ⟨k', rest', e, _, hf⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
            exact hf
          · exact fun hf => ⟨k, rest, rfl, hp, hf⟩
        apply GuardResult.pad _ ht
        rw [runFrom_add, hstep, runFrom_add, hrun, hcast, he]
        exact runFrom_rawForest rest (j + n) p' hj' hdrop
termination_by w.length

private theorem guard_boot (input : List Bool) :
    guardTM.runFrom (guardTM.initCfg input) 1 =
      guardCfg input (some .boundary) 0 (Nat.zero_le _) true 1 [] := by
  change guardTM.runFrom (Cfg.init GuardState.boot input) 1 = _
  rw [runFrom_one, step_of_state rfl, guardTM, tr_ofTr, guardAction]
  refine Cfg.ext rfl ?_ ?_ rfl rfl
  · change moveInputPos (1 : Fin (input.length + 2)) 0 = ⟨1, _⟩
    exact (moveInputPos_zero _).trans rfl
  · funext i
    simpa only [Action.apply_workTapes, guardCfg, Cfg.init, ite_true, tapeOfList_nil,
      List.nil_append, List.length_nil, Nat.cast_zero] using
      (tapeOfList_append_single ([] : List Bool) true).symm

/-- The raw guard decides membership in the image of `encQBF` on every input. Successful
termination has blank work and output, work head zero, and input head `1 + w.length` at physical
EOF. Thus `rewindInputOn` can restore the first input cell in `w.length + 2` more steps. -/
private theorem guard_blank (w : List Bool) :
    let c := guardTM.runFrom (guardTM.initCfg w) (2 * w.length + 2)
    let code := ∃ f : QBF ℕ, encQBF f = w
    c.Halted ∧ (c.output = [] ↔ code) ∧ (code → c = guardSuccess w) ∧
      (¬ code → c.output = [false]) := by
  have hr : GuardResult (guardTM.runFrom (guardTM.initCfg w) (2 * w.length + 2))
      (∃ f : QBF ℕ, encQBF f = w) := by
    rw [show 2 * w.length + 2 = 1 + (2 * w.length + 1) by omega, runFrom_add, guard_boot,
      ← rawForest_one]
    exact runFrom_rawForest w 0 1 (Nat.zero_le _) rfl
  dsimp only
  by_cases h : ∃ f : QBF ℕ, encQBF f = w
  · rw [hr.1 h]
    exact ⟨rfl, ⟨fun _ => h, fun _ => rfl⟩, fun _ => rfl, fun hn => (hn h).elim⟩
  · obtain ⟨hh, ho⟩ := hr.2 h
    refine ⟨hh, ⟨?_, fun hc => (h hc).elim⟩, fun hc => (h hc).elim, fun _ => ho⟩
    intro he
    rw [ho] at he
    cases he

/-! ### Guarding the alternating evaluator -/

private abbrev GuardedState (S : Type) := GuardState ⊕ RewindState ⊕ S

/-- The private guard and rewinder states, followed by the evaluator's finite control. -/
public def GuardedQBFState (S : Type) : Type := GuardedState S

public instance {S : Type} [Finite S] : Finite (GuardedQBFState S) := by
  change Finite (GuardState ⊕ RewindState ⊕ S)
  infer_instance

private noncomputable def guardOn : MultiTapeTM 5 Bool GuardState :=
  guardTM.extendTapes (tapeEmb 0)

private noncomputable def guardRewind : MultiTapeTM 5 Bool RewindState := rewindInputOn 5 Bool

private def guardResume {S : Type} (q : Option GuardState) (reply : Option Bool) :
    Option (GuardedState S) :=
  match q, reply with
  | some q, _ => some (.inl q)
  | none, none => some (.inr (.inl .start))
  | none, some _ => none

private def rewindResume {S : Type} (body : MultiTapeATM 5 Bool S) (q : Option RewindState) :
    Option (GuardedState S) :=
  some (q.elim (.inr (.inr body.toPTM.initial)) fun q => .inr (.inl q))

private noncomputable def guardedAction {S : Type} (body : MultiTapeATM 5 Bool S) (b : Bool) :
    GuardedState S → Option Bool → (Fin 5 → Option Bool) →
      Turing.Action 5 Bool (GuardedState S)
  | .inl q, inp, work =>
    let a := guardOn.tr q inp work
    { a with state := guardResume a.state a.output }
  | .inr (.inl q), inp, work =>
    let a := guardRewind.tr q inp work
    { a with state := rewindResume body a.state }
  | .inr (.inr q), inp, work =>
    let a := body.action q inp work b
    { a with state := a.state.map (fun q => .inr (.inr q)) }

private noncomputable def guardedATM {S : Type} (body : MultiTapeATM 5 Bool S) :
    MultiTapeATM 5 Bool (GuardedState S) :=
  ofTMs (fun b => MultiTapeTM.ofTr (.inl .boot) (guardedAction body b)) fun
    | .inr (.inr q) => body.universal q
    | _ => false

/-- Check raw `encQBF` syntax before running the evaluator. A silent guard halt rewinds the input;
an emitting guard halt rejects without an evaluator move. The evaluator's owners are unchanged. -/
public noncomputable def guardQBF {S : Type} (body : MultiTapeATM 5 Bool S) :
    MultiTapeATM 5 Bool (GuardedQBFState S) :=
  guardedATM body

private theorem guardAction_silent (q : GuardState) (inp : Option Bool)
    (work : Fin 1 → Option Bool) :
    (guardAction q inp work).state ≠ none → (guardAction q inp work).output = none := by
  cases q with
  | boot => intro; rfl
  | boundary =>
    simp only [guardAction]
    split <;> split <;> simp [guardMove, reject]
  | scan o s =>
    cases inp with
    | none => simp [guardAction, scanAction, reject, guardMove]
    | some b =>
      generalize he : frameValueReader.step o b = step
      rcases step with ⟨(_ | next), emitted⟩
      · cases hf : finishToken s <;> simp [guardAction, scanAction, he, hf, guardMove, reject]
      · simp [guardAction, scanAction, he, guardMove]

private theorem guardStep_silent {w : List Bool} (c : Cfg 5 Bool GuardState w)
    (hc : c.state ≠ none) (hd : (guardOn.step c).state ≠ none) :
    (guardOn.step c).output = c.output := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hc
  rw [step_of_state hq] at hd ⊢
  simp only [Action.apply_state, Action.apply_output, guardOn, extendTapes, adapt, tr_ofTr,
    adaptedTr, guardTM] at hd ⊢
  rw [guardAction_silent _ _ _ hd, Option.toList_none, List.append_nil]

private def liftGuard {S : Type} {w : List Bool} (c : Cfg 5 Bool GuardState w) :
    Cfg 5 Bool (GuardedState S) w :=
  c.mapState (guardResume · c.output.head?)

private def liftBody {S : Type} {w : List Bool} (c : Cfg 5 Bool S w) :
    Cfg 5 Bool (GuardedState S) w :=
  c.mapState (Option.map fun q => .inr (.inr q))

private theorem next_guarded {S : Type} (body : MultiTapeATM 5 Bool S) (b : Bool) {w : List Bool}
    {c : Cfg 5 Bool (GuardedState S) w} {q : GuardedState S} (hq : c.state = some q) :
    (guardedATM body).next b c =
      (guardedAction body b q c.inputSymbol c.workTapeSymbols).apply c := by
  rw [guardedATM, next_ofTMs, step_of_state hq, tr_ofTr]

private theorem next_guard {S : Type} (body : MultiTapeATM 5 Bool S) (b : Bool)
    {w : List Bool} (c : Cfg 5 Bool GuardState w) (hc : c.state ≠ none) (ho : c.output = []) :
    (guardedATM body).next b (liftGuard c) = liftGuard (guardOn.step c) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hc
  rw [next_guarded body b (q := .inl q) (by simp [liftGuard, hq, guardResume]), step_of_state hq]
  refine Cfg.ext ?_ rfl rfl rfl rfl
  let a := guardOn.tr q c.inputSymbol c.workTapeSymbols
  change guardResume a.state a.output = guardResume a.state (c.output ++ a.output.toList).head?
  rw [ho, List.nil_append]
  cases a.output <;> rfl

private theorem next_rewind {S : Type} (body : MultiTapeATM 5 Bool S) (b : Bool)
    {w : List Bool} (c : Cfg 5 Bool RewindState w) (hc : c.state ≠ none) :
    (guardedATM body).next b (c.mapState (rewindResume body)) =
      (guardRewind.step c).mapState (rewindResume body) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hc
  rw [next_guarded body b (q := .inr (.inl q)) (by simp [hq, rewindResume]), step_of_state hq]
  rfl

private theorem next_body {S : Type} (body : MultiTapeATM 5 Bool S) (b : Bool)
    {w : List Bool} (c : Cfg 5 Bool S w) :
    (guardedATM body).next b (liftBody c) = liftBody (body.next b c) := by
  cases hq : c.state with
  | none =>
    rw [next_of_halted _ (by simp [liftBody, hq]), next_of_halted _ hq]
  | some q =>
    rw [next_guarded body b (q := .inr (.inr q)) (by simp [liftBody, hq]),
      next_of_state _ hq b]
    rfl

private theorem bodyWithin {S : Type} (body : MultiTapeATM 5 Bool S) {w : List Bool}
    (n : ℕ) (c : Cfg 5 Bool S w) :
    ((guardedATM body).HaltsWithin n (liftBody c) ↔ body.HaltsWithin n c) ∧
      ((guardedATM body).AcceptsWithin n (liftBody c) ↔ body.AcceptsWithin n c) := by
  induction n generalizing c with
  | zero => simp [haltsWithin_zero, AcceptsWithin, liftBody]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · simp only [haltsWithin_succ, next_body, (ih _).1]
    · cases hq : c.state with
      | none => simp [AcceptsWithin, liftBody, hq]
      | some q =>
        have hL : (liftBody c).state = some (.inr (.inr q)) := by simp [liftBody, hq]
        have hu : (guardedATM body).universal (.inr (.inr q)) = body.universal q := rfl
        simp only [AcceptsWithin, hL, hq, hu, next_body, (ih _).2]

private def guardEmbed {w : List Bool} (c : Cfg 1 Bool GuardState w) : Cfg 5 Bool GuardState w :=
  embed (tapeEmb 0) c (fun _ _ => none) (fun _ => 0)

private theorem guardEmbed_init (w : List Bool) :
    guardEmbed (guardTM.initCfg w) = guardOn.initCfg w := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;>
    simp only [guardEmbed, embed] <;> cases partialInv (tapeEmb (0 : Fin 5)) i <;> rfl

private theorem run_guardOn (w : List Bool) (n : ℕ) :
    guardOn.runFrom (guardOn.initCfg w) n =
      guardEmbed (guardTM.runFrom (guardTM.initCfg w) n) := by
  rw [← guardEmbed_init]
  simpa only [guardEmbed, guardOn, embedHom_apply] using
    runFrom_map (embedHom guardTM (tapeEmb (0 : Fin 5)) (fun _ _ => none) (fun _ => 0))
      (guardTM.initCfg w) n

-- Only reachable running guard configurations have the empty-output invariant used by the lift.
private theorem guard_phase {S : Type} (body : MultiTapeATM 5 Bool S) {w : List Bool} {n : ℕ}
    (h : (guardOn.runFrom (guardOn.initCfg w) n).Halted) :
    let c := (guardedATM body).toPTM.toNTM.initCfg w
    let step := (guardedATM body).next false
    ∃ t ≤ n, (∀ j < t, ∀ b, (guardedATM body).next b (step^[j] c) = step^[j + 1] c) ∧
      (∀ j < t, (step^[j] c).state ≠ none) ∧
      step^[t] c = liftGuard (guardOn.runFrom (guardOn.initCfg w) n) := by
  dsimp only
  let c := guardOn.initCfg w
  let step := (guardedATM body).next (input := w) false
  change ∃ t ≤ n, (∀ j < t, ∀ b, (guardedATM body).next b (step^[j] (liftGuard c)) =
    step^[j + 1] (liftGuard c)) ∧ (∀ j < t, (step^[j] (liftGuard c)).state ≠ none) ∧
    step^[t] (liftGuard c) = liftGuard (guardOn.runFrom c n)
  obtain ⟨t, ht, hhalt⟩ := exists_haltsAt h
  have hr (j : ℕ) (hj : j < t) : (guardOn.runFrom c j).state ≠ none := hhalt.not_halted hj
  have trace (j : ℕ) (hj : j ≤ t) :
      step^[j] (liftGuard c) = liftGuard (guardOn.runFrom c j) ∧
        (j < t → (guardOn.runFrom c j).output = []) := by
    induction j with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ j ih =>
      have hj' : j < t := by omega
      obtain ⟨hjtrace, ho⟩ := ih hj'.le
      rw [Function.iterate_succ_apply', hjtrace, runFrom_succ]
      exact ⟨next_guard body false _ (hr j hj') (ho hj'),
        fun hlt => (guardStep_silent _ (hr j hj') (by rw [← runFrom_succ]; exact hr _ hlt)).trans
          (ho hj')⟩
  refine ⟨t, ht, ?_, ?_, (trace t le_rfl).1.trans (congrArg liftGuard (hhalt.runFrom_eq ht).symm)⟩
  · intro j hj b
    rw [Function.iterate_succ_apply', (trace j hj.le).1]
    exact (next_guard body b _ (hr j hj) ((trace j hj.le).2 hj)).trans
      (next_guard body false _ (hr j hj) ((trace j hj.le).2 hj)).symm
  · intro j hj
    rw [(trace j hj.le).1]
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hr j hj)
    simp [liftGuard, hq, guardResume]

private theorem rewind_phase {S : Type} (body : MultiTapeATM 5 Bool S) (w : List Bool) :
    let c := liftGuard (S := S) (guardEmbed (guardSuccess w))
    let d := liftBody (body.toPTM.toNTM.initCfg w)
    let step := (guardedATM body).next false
    ∃ t ≤ w.length + 2, (∀ j < t, ∀ b, (guardedATM body).next b (step^[j] c) = step^[j + 1] c) ∧
      (∀ j < t, (step^[j] c).state ≠ none) ∧ step^[t] c = d := by
  dsimp only
  let c := (guardEmbed (guardSuccess w)).withState (some guardRewind.q₀)
  have hp : c.inputPos.val - 1 + 2 = w.length + 2 := by
    change 1 + w.length - 1 + 2 = w.length + 2
    omega
  have hrun := runFrom_rewindInput (input := w) c.inputPos
    (nofun : Fin 0 → ℤ → Option Bool) (nofun : Fin 0 → ℤ) c.output
  rw [hp] at hrun
  have h : guardRewind.runFrom c (w.length + 2) =
      ⟨none, 1, c.workTapes, c.workTapePos, c.output⟩ := by
    rw [guardRewind, rewindInputOn, runFrom_noTapes]
    have hc : noTapesCfg c = ⟨some (rewindInput Bool).q₀, c.inputPos, nofun, nofun, c.output⟩ :=
      rfl
    rw [hc, hrun]
  obtain ⟨t, ht, hnext, hr, hlast, -⟩ :=
    exists_traced_phase_of_lift (D := guardRewind) (fun c => c.mapState (rewindResume body))
      (fun b c hc => next_rewind body b c hc) c (w.length + 2)
  rw [h] at hlast
  refine ⟨t, ht, hnext, hr, hlast.trans ?_⟩
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    change c.workTapes i = fun _ => none
    simp only [c, Cfg.withState, guardEmbed, embed]
    split
    · exact tapeOfList_nil
    · rfl
  · funext i
    change c.workTapePos i = 0
    simp only [c, Cfg.withState, guardEmbed, embed]
    split <;> rfl

/-- The evaluator's bound is required only on codes. Malformed words halt in the guard, while
codes take at most `3 * w.length + 4` moves to reach the evaluator on blank tapes. -/
public theorem guardQBF_run {S : Type} (body : MultiTapeATM 5 Bool S) (w : List Bool) (n : ℕ)
    (hbody : (∃ f : QBF ℕ, encQBF f = w) → body.toPTM.toNTM.RunsInTime w n) :
    (guardQBF body).toPTM.toNTM.RunsInTime w (3 * w.length + 4 + n) ∧
      ((guardQBF body).Accepts w ↔ (∃ f : QBF ℕ, encQBF f = w) ∧ body.Accepts w) := by
  change (guardedATM body).toPTM.toNTM.RunsInTime w (3 * w.length + 4 + n) ∧
    ((guardedATM body).Accepts w ↔ (∃ f : QBF ℕ, encQBF f = w) ∧ body.Accepts w)
  let fin := guardTM.runFrom (guardTM.initCfg w) (2 * w.length + 2)
  have hfin : (guardOn.runFrom (guardOn.initCfg w) (2 * w.length + 2)).Halted := by
    rw [run_guardOn]
    exact (guard_blank w).1
  obtain ⟨t, ht, hnext, hr, hlast⟩ := guard_phase body hfin
  rw [run_guardOn] at hlast
  let N := 3 * w.length + 4 + n
  have htN : t ≤ N := by dsimp only [N]; omega
  by_cases hw : ∃ f : QBF ℕ, encQBF f = w
  · rw [(guard_blank w).2.2.1 hw] at hlast
    obtain ⟨u, hu, hnext', hr', hlast'⟩ := rewind_phase body w
    have hH' := haltsWithin_iff_of_phase hnext' hr' hlast' (N - t)
    have hA' := acceptsWithin_iff_of_phase hnext' hr' hlast' (N - t)
    have huN : u ≤ N - t := by dsimp only [N]; omega
    have hm : n ≤ N - t - u := by dsimp only [N]; omega
    have hhalt := runsInTime_iff_haltsWithin.mp (hbody hw)
    have ht' : (guardedATM body).toPTM.toNTM.RunsInTime w N :=
      runsInTime_iff_haltsWithin.mpr
        ((haltsWithin_iff_of_phase hnext hr hlast N).mpr
          ⟨htN, hH'.mpr ⟨huN, (bodyWithin body _ _).1.mpr (hhalt.mono hm)⟩⟩)
    refine ⟨ht', ?_⟩
    rw [accepts_iff_acceptsWithin ht', acceptsWithin_iff_of_phase hnext hr hlast N, hA',
      (bodyWithin body _ _).2, accepts_iff_acceptsWithin (runsInTime_iff_haltsWithin.mpr
        (hhalt.mono hm))]
    simp [hw, htN, huN]
  · have ho : fin.output = [false] := (guard_blank w).2.2.2 hw
    have hs : (liftGuard (S := S) (guardEmbed fin)).state = none := by
      change guardResume fin.state (fin.output.head?) = none
      rw [(guard_blank w).1, ho]
      rfl
    have hreject : (guardedATM body).HaltsWithin (2 * w.length + 2)
        ((guardedATM body).toPTM.toNTM.initCfg w) :=
      (haltsWithin_iff_of_phase hnext hr hlast _).mpr ⟨ht, haltsWithin_of_halted hs⟩
    refine ⟨runsInTime_iff_haltsWithin.mpr (hreject.mono (by omega)), ?_⟩
    rw [accepts_iff_acceptsWithin (runsInTime_iff_haltsWithin.mpr hreject),
      acceptsWithin_iff_of_phase hnext hr hlast, acceptsWithin_of_halted _ hs]
    change (t ≤ 2 * w.length + 2 ∧ fin.output = [true]) ↔ _
    simp [hw, ho]

-- A well-formed open formula is a successful input, even with arbitrarily long names.
private example (n : ℕ) :
    let f : QBF ℕ := .and (.var n) (.ex n (.not (.var n)))
    let w := encQBF f
    guardTM.runFrom (guardTM.initCfg w) (2 * w.length + 2) = guardSuccess w :=
  (guard_blank _).2.2.1 ⟨_, rfl⟩

-- Missing frame markers, bad unary kinds, and invalid binary payloads fail the token check.
private example :
    let bad := [[true, false], delimit [true], delimit (delimit [false]),
      delimit (delimit (encUnary 8)), delimit (delimit (encKind .var) ++ [false]),
      delimit (encToken (.top, 1))]
    bad.map (checkPrefix false tokenStart) = List.replicate bad.length none := rfl

-- The native run rejects a truncated frame, an unfinished tree, and input after a complete tree.
private example :
    let out (w : List Bool) := (guardTM.runFrom (guardTM.initCfg w) (2 * w.length + 2)).output
    out [true, false] = [false] ∧ out (delimit (encToken (.not, 0))) = [false] ∧
      out (encQBF .top ++ [false]) = [false] ∧ out (encQBF .top ++ encQBF .top) = [false] := by
  have reject (w : List Bool) (hw : ¬ rawForest w 1) :=
    (guard_blank w).2.2.2 (fun h => hw ((rawForest_one w).mpr h))
  have trailing (rest : List Bool) (hne : rest ≠ []) : ¬ rawForest (encQBF .top ++ rest) 1 := by
    have hword : encQBF .top ++ rest ≠ [] := fun h => hne (List.append_eq_nil_iff.mp h).2
    have hp := (checkPrefix_token_iff (encQBF .top ++ rest) rest .top).mpr ⟨0, rfl, rfl⟩
    rw [rawForest_nonempty hword, hp]
    rintro ⟨k, rest', he, _, hf⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    obtain ⟨_, _, _, hzero, _⟩ := (rawForest_nonempty hne 0).mp hf
    exact hzero rfl
  refine ⟨reject _ ?_, reject _ ?_, reject _ (trailing [false] (by decide)),
    reject _ (trailing (encQBF .top) (by decide))⟩
  all_goals
    rw [rawForest_nonempty (by decide)]
    rintro ⟨k, rest, hk, _, hf⟩
  · cases hk
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk)
    exact Nat.one_ne_zero ((rawForest_nil 1).mp hf)

end Cslib.Complexity.TQBF
