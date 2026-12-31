/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.PP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Program
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Checker
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Native language-oracle branch counts are relativized #P

Fix a finite-control `MultiTapeMachine k Bool State Unit List`, an input encoding `enc`, and a
polynomial clock `p`. Write `t a = p.eval (enc a).length`. Interpret `runConfigFrom` with
`chooseOccurrence` and the singleton replies of `languageOracle A`. Count endpoint occurrences
whose control has halted and whose output is `[true]`; stuck paths and live cutoffs do not count.

The bridge constructs one positive block width `w` and one `WordQueryComp Unit Bool` verifier on
encoded instance/witness pairs `(encProd enc encBits)`, with an `IsOraclePolyTimeOn` certificate.
For every language `A` and input `a`, interpreting that same verifier with `languageOracle A`
and counting accepted witnesses of length `w * t a` gives the native count. Valid occurrence
indices distinguish identical entries; after the first halt only zero blocks are allowed.

The verifier clock is `c * (|(encProd enc encBits) (a, witness)| + 1)^d` with constants fixed
before inputs and oracle replies. There are at most `t a` source instructions per witness, each
query word has length at most `t a`, and a membership query reads only the first reply cell.
Tape operations, writing the request, submitting it and reading the reply are paid native
instructions; the oracle's internal answer computation is not charged. Enumerating all paths is
the counting semantics, not a polynomial-time procedure. The reverse construction is open.

## Main definitions

* `Turing.MultiTapeMachine.languageAcceptCount`: accepting occurrence count under a language oracle.

## Main results

* `Cslib.Complexity.exists_nativeOracleVerifier`: one certified verifier, uniform over the oracle.
* `Cslib.Complexity.nativeOracleCount_mem_SharpPWithOracle`: membership in relativized #P.
* `Cslib.Complexity.nativeOracleThreshold_mem_PPWithOracle`: comparison with a binary threshold.

## References

This is a library-specific integration of indexed path counting and language-oracle verification,
not a claim to formalize a textbook's precise machine model. For the classical conventions see
[S. Arora and B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak07],
Definition 3.6 and Definition 9.2 with Remark 9.3.
-/

public section

namespace Turing.MultiTapeMachine

open Cslib MultiTapeCTM Cslib.Complexity

private noncomputable def languageRun {k : ℕ} {State : Type} {input : List Bool}
    (M : MultiTapeMachine k Bool State Unit List) (A : Set (List Bool))
    (fuel : ℕ) (cfg : Config k Bool State Unit input) : List (Config k Bool State Unit input) :=
  let program := M.runConfigFrom
    (fun actions => OracleComp.liftLeft (chooseOccurrence actions))
    (fun op word => OracleComp.liftRight (OracleComp.query (op, word)))
    fuel cfg
  OracleComp.interpret (OracleComp.sumHandler (fun n => List.ofFn (id : Fin n → Fin n))
    (fun q : Unit × List Bool => [languageOracle A q])) program

/-- The accepting terminal occurrences of a native List machine at its clock, counting each
transition-list position separately and returning a singleton reply at each language query. -/
noncomputable def languageAcceptCount {k : ℕ} {State : Type}
    (M : MultiTapeMachine k Bool State Unit List) (A : Set (List Bool))
    (fuel : ℕ) (input : List Bool) : ℕ :=
  (languageRun M A fuel (M.initialConfig input)).countP
    (fun cfg => cfg.tapes.state.isNone && cfg.tapes.output == [true])

end Turing.MultiTapeMachine

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapeTM Probability
open _root_.Turing.MultiTapeCTM.Checker (Runtime encRuntime finishRuntime)

variable {k : ℕ} {State : Type}

private abbrev Machine := MultiTapeMachine k Bool State Unit List
private abbrev Storage := FiniteConfig k Bool State Unit
private abbrev Replay := Runtime k State Unit
private abbrev Instruction := MultiTapeMachine.Action k Bool State Unit

private instance [Finite State] : Finite (Instruction (k := k) (State := State)) :=
  Finite.of_injective
    (fun
      | .step a write move => Sum.inl (a, write, move)
      | .query op next => Sum.inr (op, next))
    (fun a b h => by cases a <;> cases b <;> simp_all)

private def snapshot (M : Machine (k := k) (State := State))
    (r : Replay (k := k) (State := State)) : Storage (k := k) (State := State) :=
  r.storage.getD (FiniteConfig.init M.initial [])

private def choices (M : Machine (k := k) (State := State))
    (c : Storage (k := k) (State := State)) : List (Instruction (k := k) (State := State)) :=
  c.tapes.state.elim [] fun q => M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols

private def selected (M : Machine (k := k) (State := State)) (w : ℕ)
    (r : Replay (k := k) (State := State)) :
    Option (Option (Instruction (k := k) (State := State))) :=
  if r.storage.isNone then none
  else if (snapshot M r).tapes.state.isNone then
    if r.index w = 0 then some none else none
  else ((choices M (snapshot M r))[r.index w]?).map some

private theorem storage_pt [Finite State] :
    ComputableInPolyTime (fun r : Replay (k := k) (State := State) => r.storage)
      encRuntime (encSilentOption encFiniteConfig) :=
  (ComputableInPolyTime.snd encBits _).comp
    (ComputableInPolyTime.of_eq (f := fun r : Replay => (r.remaining, r.storage)) fun _ => rfl)

private theorem snapshot_pt [Finite State] (M : Machine (k := k) (State := State)) :
    ComputableInPolyTime (snapshot M) encRuntime encFiniteConfig :=
  storage_pt.optionGetDWithInput (.const _)

private theorem choices_pt [Finite State] (M : Machine (k := k) (State := State)) :
    ComputableInPolyTime (choices M) encFiniteConfig (encList (encFinite Instruction)) := by
  let e := encProd (encFinite (Option State)) (encProd (encFinEnum (Option Bool))
    (encProd (encFinEnum (Fin k → Option Bool))
      (encPi (encSilentOption encBool) : (Unit → Option Bool) ↪ List Bool)))
  have hview : ComputableInPolyTime
      (fun c : Storage (k := k) (State := State) =>
        (c.tapes.state, c.tapes.inputSymbol, c.tapes.workTapeSymbols, c.answerSymbols))
      encFiniteConfig e := by
    dsimp only [e]
    polytime
  exact (ComputableInPolyTime.of_finite
    (fun p => p.1.elim [] fun q => M.tr q p.2.1 p.2.2.1 p.2.2.2)).comp hview

private theorem selected_pt [Finite State] (M : Machine (k := k) (State := State)) (w : ℕ) :
    ComputableInPolyTime (selected M w) encRuntime (encFinite _) := by
  have hs := snapshot_pt M
  have hc := (choices_pt M).comp hs
  unfold selected
  have hi := Runtime.computableInPolyTime_index (k := k) (State := State) (Oracle := Unit) w
  have ha := hc.getElem? (encA := encFinite _) hi
  have hmap : ComputableInPolyTime
      (Option.map some : Option (Instruction (k := k) (State := State)) → _)
      (encSilentOption (encFinite Instruction)) (encFinite _) := ComputableInPolyTime.of_finite _
  have hhalt := (ComputableInPolyTime.of_finite (encIn := encFinite (Option State))
    (encOut := encBool) Option.isNone).comp
    (ComputableInPolyTime.finiteCfg_state.comp (ComputableInPolyTime.finiteConfig_tapes.comp hs))
  exact ComputableInPolyTime.ite storage_pt.optionIsNone
    (.const none) (ComputableInPolyTime.ite hhalt
      (ComputableInPolyTime.ite_decide (hi.decide_eq' (.const 0))
        (.const (some none)) (.const none))
      (hmap.comp ha))

private def perform (M : Machine (k := k) (State := State)) (w : ℕ)
    (tag : Option (Option (Instruction (k := k) (State := State))))
    (r : Replay (k := k) (State := State)) :
    WordQueryComp Unit (Replay (k := k) (State := State)) :=
  match tag with
  | none => pure (r.advance w none)
  | some none => pure (r.advance w r.storage)
  | some (some (.step a write move)) =>
    pure (r.advance w (some ((snapshot M r).step a write move)))
  | some (some (.query op next)) =>
    (fun b => r.advance w (some ((snapshot M r).receive op next [b]))) <$>
      queryBit (((snapshot M r).channels op).1)

private def replayStep (M : Machine (k := k) (State := State)) (w : ℕ)
    (r : Replay (k := k) (State := State)) :
    WordQueryComp Unit (Replay (k := k) (State := State)) :=
  perform M w (selected M w r) r

private theorem replayStep_cert [Finite State] (M : Machine (k := k) (State := State)) (w : ℕ) :
    IsOraclePPTOn encRuntime encRuntime
      (fun r => OracleComp.interpret ProbOracleComp.query (replayStep M w r)) := by
  have hs := snapshot_pt M
  have ha := Runtime.computableInPolyTime_advance (k := k) (State := State) (Oracle := Unit) w
  refine IsOraclePPTOn.finite_cases (selected_pt M w) (branch := fun tag r =>
    OracleComp.interpret ProbOracleComp.query (perform M w tag r)) ?_
  rintro (_ | (_ | (_ | ⟨op, next⟩)))
  · simpa only [perform, OracleComp.interpret_pure, Function.comp_def] using
      (ha.comp (ComputableInPolyTime.id'.prod (.const none))).isOraclePPTOn (Operation := Unit)
  · exact (ha.comp (ComputableInPolyTime.id'.prod storage_pt)).isOraclePPTOn
  · rename_i act write move
    exact (ha.comp (ComputableInPolyTime.id'.prod ((ComputableInPolyTime.optionSome _).comp
      ((ComputableInPolyTime.finiteConfig_step act write move).comp hs)))).isOraclePPTOn
  · simp only [perform, OracleComp.interpret_map]
    have hq := isOraclePPTOn_queryBit (req := fun r => ((snapshot M r).channels op).1)
      (input := encRuntime) (by polytime)
    apply hq.map_with
    have hr := ComputableInPolyTime.finiteConfig_receive
      (hs.comp (ComputableInPolyTime.fst encRuntime encBool))
      (show ComputableInPolyTime (fun p : Replay × Bool => [p.2])
        (encProd encRuntime encBool) encBits by polytime) op next
    exact ha.comp ((ComputableInPolyTime.fst encRuntime encBool).prod
      ((ComputableInPolyTime.optionSome _).comp hr))

private def ReplayBound (x : List Bool × List Bool) (i : ℕ)
    (r : Replay (k := k) (State := State)) : Prop :=
  r.remaining.length ≤ x.2.length ∧
    ∀ c, r.storage = some c → FiniteConfig.SpaceBound x.1.length i 1 c

private theorem ReplayBound.advance {x : List Bool × List Bool} {i w : ℕ}
    {r : Replay (k := k) (State := State)} (h : ReplayBound x i r)
    {s : Option (Storage (k := k) (State := State))}
    (hs : ∀ c, s = some c → FiniteConfig.SpaceBound x.1.length (i + 1) 1 c) :
    ReplayBound x (i + 1) (r.advance w s) :=
  ⟨(by simpa only [Runtime.advance, List.length_drop] using
    (Nat.sub_le r.remaining.length w).trans h.1), hs⟩

private theorem ReplayBound.snapshot_bound (M : Machine (k := k) (State := State))
    {x : List Bool × List Bool} {i : ℕ} {r : Replay (k := k) (State := State)}
    (h : ReplayBound x i r) : FiniteConfig.SpaceBound x.1.length i 1 (snapshot M r) := by
  cases he : r.storage with
  | none =>
    simpa only [snapshot, he, Option.getD_none] using
      (FiniteConfig.spaceBound_init (Oracle := Unit) M.initial [] 1).mono
        (Nat.zero_le x.1.length) (Nat.zero_le i) le_rfl
  | some c => simpa only [snapshot, he, Option.getD_some] using h.2 c he

private theorem replayStep_bound (M : Machine (k := k) (State := State)) (w : ℕ)
    {x : List Bool × List Bool} {i : ℕ} {r : Replay (k := k) (State := State)}
    (h : ReplayBound x i r) :
    ∀ s ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query (replayStep M w r)),
      ReplayBound x (i + 1) s := by
  unfold replayStep
  generalize selected M w r = tag
  rcases tag with (_ | (_ | (_ | ⟨op, next⟩)))
  · intro s hs
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hs
    exact h.advance (by simp)
  · intro s hs
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hs
    exact h.advance (fun c hc => (h.2 c hc).mono le_rfl (Nat.le_succ _) le_rfl)
  · rename_i act write move
    intro s hs
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hs
    exact h.advance (fun _ hc => (Option.some.inj hc) ▸ (h.snapshot_bound M).step act write move)
  · intro s hs
    simp only [perform, OracleComp.interpret_map] at hs
    obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hs
    exact h.advance (fun _ hc => (Option.some.inj hc) ▸
      (h.snapshot_bound M).receive op next [b] (by simp))

private def start (M : Machine (k := k) (State := State)) (x : List Bool × List Bool) :
    Replay (k := k) (State := State) :=
  ⟨x.2, some (FiniteConfig.init M.initial x.1)⟩

private def runReplay (M : Machine (k := k) (State := State)) (w : ℕ)
    (p : Polynomial ℕ) (x : List Bool × List Bool) :
    WordQueryComp Unit (Replay (k := k) (State := State)) :=
  OracleComp.iterate (p.eval x.1.length) (replayStep M w) (start M x)

private theorem runReplay_cert [Finite State] (M : Machine (k := k) (State := State)) (w : ℕ)
    (p : Polynomial ℕ) :
    IsOraclePolyTimeOn (encProd encBits encBits) encRuntime (runReplay M w p) := by
  obtain ⟨c, hc⟩ := length_encFiniteConfig_le (k := k) (State := State) (Oracle := Unit)
  have hr : ComputableInPolyTime (fun x : List Bool × List Bool => p.eval x.1.length)
      (encProd encBits encBits) encUnary :=
    (ComputableInPolyTime.unary_eval p).comp (by polytime)
  have hs : ComputableInPolyTime (start M) (encProd encBits encBits) encRuntime := by
    exact ((ComputableInPolyTime.snd encBits encBits).prod
      ((ComputableInPolyTime.optionSome _).comp
        ((ComputableInPolyTime.finiteConfig_init (Oracle := Unit))
          (ComputableInPolyTime.fst encBits encBits) M.initial))).of_enc_eq fun _ => rfl
  have hstep := (replayStep_cert M w).preprocess
    (ComputableInPolyTime.snd (encProd encBits encBits) encRuntime)
  refine IsOraclePPTOn.isOraclePolyTimeOn ?_
  simp only [runReplay, OracleComp.interpret_iterate]
  refine (IsOraclePPTOn.iterateWith_spec hr hs hstep ReplayBound
    (fun x => ⟨le_rfl, fun c hc => (Option.some.inj hc).symm ▸
      FiniteConfig.spaceBound_init M.initial x.1 1⟩)
    (fun _ _ _ _ h => replayStep_bound M w h)
    (size := fun x => 2 * x.2.length + 2 + c * (x.1.length + p.eval x.1.length + 2))
    (by growth_poly) ?_).1
  intro x i s hi ⟨hw, hcfg⟩
  cases h : s.storage with
  | none =>
    simp only [Turing.MultiTapeCTM.Checker.encRuntime_apply, length_encProd, encBits_apply,
      h, encSilentOption_none, List.length_nil]
    omega
  | some cfg =>
    have hsize := hc x.1.length i 1 cfg (hcfg cfg h)
    have hmul := Nat.mul_le_mul_left c (show x.1.length + i + 1 + 1 ≤
      x.1.length + p.eval x.1.length + 2 by omega)
    simp only [Turing.MultiTapeCTM.Checker.encRuntime_apply, length_encProd, encBits_apply,
      h, encSilentOption_some, List.length_cons]
    omega

private def checkFuel (M : Machine (k := k) (State := State)) (w fuel : ℕ)
    (x : List Bool × List Bool) : WordQueryComp Unit Bool :=
  (fun r => decide (x.2.length = w * fuel) && decide (finishRuntime r = some [true])) <$>
    OracleComp.iterate fuel (replayStep M w) (start M x)

private def checkRaw (M : Machine (k := k) (State := State)) (w : ℕ)
    (p : Polynomial ℕ) (x : List Bool × List Bool) : WordQueryComp Unit Bool :=
  checkFuel M w (p.eval x.1.length) x

private theorem checkRaw_cert [Finite State] (M : Machine (k := k) (State := State))
    (w : ℕ) (p : Polynomial ℕ) :
    IsOraclePolyTimeOn (encProd encBits encBits) encBool (checkRaw M w p) := by
  apply (runReplay_cert M w p).map_with
  have hr := Turing.MultiTapeCTM.Checker.computableInPolyTime_finishRuntime
    (k := k) (State := State) (Oracle := Unit)
  have hr' := hr.comp (ComputableInPolyTime.snd (encProd encBits encBits) encRuntime)
  have hfinish := hr'.decide_eq' (ComputableInPolyTime.const (some [true]))
  have hlen : ComputableInPolyTime
      (fun x : (List Bool × List Bool) × Replay (k := k) (State := State) =>
        decide (x.1.2.length = w * p.eval x.1.1.length))
      (encProd (encProd encBits encBits) encRuntime) encBool := by polytime
  exact ComputableInPolyTime.bool_and.comp (hlen.prod hfinish)

private theorem take_binaryWord_append {w i : ℕ} (hi : i < 2 ^ w) (xs : List Bool) :
    (BitString.binaryWord w i ++ xs).take w = BitString.binaryWord w i := by
  have h : (BitString.binaryWord w i ++ xs).take (BitString.binaryWord w i).length =
      BitString.binaryWord w i := List.take_left
  rwa [BitString.length_binaryWord hi] at h

private theorem enumList_blocks_perm (w n : ℕ) :
    (BitString.enumList (w + n)).Perm ((List.range (2 ^ w)).flatMap fun i =>
      (BitString.enumList n).map (BitString.binaryWord w i ++ ·)) := by
  have hnodup : ((List.range (2 ^ w)).flatMap fun i =>
      (BitString.enumList n).map (BitString.binaryWord w i ++ ·)).Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact (BitString.nodup_enumList n).map (fun _ _ h => List.append_cancel_left h)
    · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
      apply List.disjoint_left.mpr
      intro z hx hy
      obtain ⟨l, _, hl⟩ := List.mem_map.mp hx
      obtain ⟨r, _, hr⟩ := List.mem_map.mp hy
      have hi' : i < 2 ^ w := by simpa using hi
      have hj' : j < 2 ^ w := by simpa using hj
      simp only [List.getElem_range] at hl hr
      have he := congrArg (List.take w) (hl.trans hr.symm)
      rw [take_binaryWord_append hi', take_binaryWord_append hj'] at he
      have := congrArg BitString.binaryValue he
      simp only [BitString.binaryValue_binaryWord] at this
      omega
  apply (List.perm_ext_iff_of_nodup (BitString.nodup_enumList _) hnodup).mpr
  intro word
  simp only [BitString.mem_enumList, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · intro h
    let b := word.take w
    let i := BitString.binaryValue b
    have hb : b.length = w := by simp [b, List.length_take, h]
    have hi : i < 2 ^ w := hb ▸ BitString.binaryValue_lt_two_pow b
    have hword : BitString.binaryWord w i = b :=
      BitString.binaryValue_injective_of_length_eq
        ((BitString.length_binaryWord hi).trans hb.symm) (BitString.binaryValue_binaryWord w i)
    exact ⟨i, hi, word.drop w, by simp [List.length_drop, h],
      hword ▸ List.take_append_drop w word⟩
  · rintro ⟨i, hi, xs, hxs, rfl⟩
    simp only [List.length_append, BitString.length_binaryWord hi, hxs]

private noncomputable def nativeNext (A : Set (List Bool)) {input : List Bool}
    (c : Config k Bool State Unit input) :
    Instruction (k := k) (State := State) → Config k Bool State Unit input
  | .step a write move => c.step a write move
  | .query op next => c.receive op next (languageOracle A (op, (c.channels op).queryBuffer))

private theorem languageRun_succ (M : Machine (k := k) (State := State)) (A : Set (List Bool))
    {input : List Bool} (c : Config k Bool State Unit input) (fuel : ℕ) (q : State)
    (hq : c.tapes.state = some q) :
    MultiTapeMachine.languageRun M A (fuel + 1) c =
      (M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols).flatMap
        (fun a => MultiTapeMachine.languageRun M A fuel (nativeNext A c a)) := by
  unfold MultiTapeMachine.languageRun
  simp only [runConfigFrom, hq, OracleComp.interpret_bind, OracleComp.interpret_sumHandler_liftLeft,
    MultiTapeCTM.interpret_chooseOccurrence]
  apply List.flatMap_congr
  intro act _
  cases act with
  | step => rfl
  | query =>
    simp only [nativeNext, OracleComp.interpret_bind, OracleComp.liftRight_query,
      OracleComp.interpret_query]
    change ([_] : List (List Bool)).flatMap _ = _
    rw [List.flatMap_singleton]

private noncomputable def finiteNext (A : Set (List Bool))
    (c : Storage (k := k) (State := State)) :
    Instruction (k := k) (State := State) → Storage (k := k) (State := State)
  | .step a write move => c.step a write move
  | .query op next => c.receive op next (languageOracle A (op, (c.channels op).1))

private noncomputable def replayIndex (M : Machine (k := k) (State := State))
    (A : Set (List Bool)) (i : ℕ) (s : Option (Storage (k := k) (State := State))) :
    Option (Storage (k := k) (State := State)) := do
  let c ← s
  if c.tapes.state.isNone then
    if i = 0 then some c else none
  else (choices M c)[i]?.map (finiteNext A c)

private theorem replayStep_binaryWord (M : Machine (k := k) (State := State))
    (A : Set (List Bool)) {w i : ℕ} (hi : i < 2 ^ w) (suffix : List Bool)
    (s : Option (Storage (k := k) (State := State))) :
    OracleComp.interpret (m := Id) (languageOracle A)
      (replayStep M w ⟨BitString.binaryWord w i ++ suffix, s⟩) =
        ⟨suffix, replayIndex M A i s⟩ := by
  have hl := BitString.length_binaryWord hi
  have hdrop : (BitString.binaryWord w i ++ suffix).drop w = suffix := by
    have h : (BitString.binaryWord w i ++ suffix).drop (BitString.binaryWord w i).length =
        suffix := List.drop_left
    rwa [hl] at h
  have hidx : (⟨BitString.binaryWord w i ++ suffix, s⟩ : Replay).index w = i := by
    simp only [Runtime.index, take_binaryWord_append hi, BitString.boundedBinaryValue_eq,
      BitString.binaryValue_binaryWord, Nat.min_eq_right hi.le]
  have hpure (r : Replay (k := k) (State := State)) : (pure r : Id _) = r := rfl
  cases s with
  | none => simp [replayStep, selected, perform, Runtime.advance, replayIndex, hdrop, hpure]
  | some c =>
    unfold replayStep selected
    rw [hidx]
    cases hs : c.tapes.state with
    | none =>
      by_cases hz : i = 0
      · subst i
        simp [snapshot, hs, perform, Runtime.advance, replayIndex, hdrop, hpure]
      · simp [snapshot, hs, hz, perform, Runtime.advance, replayIndex, hdrop, hpure]
    | some q =>
      cases ht : (choices M c)[i]? with
      | none =>
        simp [snapshot, hs, ht, perform, Runtime.advance, replayIndex, hdrop, hpure]
      | some a =>
        cases a <;>
          simp [snapshot, hs, ht, perform, Runtime.advance, replayIndex, finiteNext,
            OracleComp.interpret_map, interpret_queryBit, languageOracle_apply, hdrop] <;> rfl

private noncomputable def replayFor (M : Machine (k := k) (State := State))
    (A : Set (List Bool)) (w fuel : ℕ) (r : Replay (k := k) (State := State)) :
    Replay (k := k) (State := State) :=
  OracleComp.interpret (m := Id) (languageOracle A)
    (OracleComp.iterate fuel (replayStep M w) r)

private noncomputable def certCount (M : Machine (k := k) (State := State))
    (A : Set (List Bool)) (w fuel : ℕ) (s : Option (Storage (k := k) (State := State))) : ℕ :=
  (BitString.enumList (w * fuel)).countP fun y =>
    decide (finishRuntime (replayFor M A w fuel ⟨y, s⟩) = some [true])

private theorem replayFor_zero (M : Machine (k := k) (State := State))
    (A : Set (List Bool)) (w : ℕ) (r : Replay (k := k) (State := State)) :
    replayFor M A w 0 r = r := rfl

private theorem certCount_succ (M : Machine (k := k) (State := State))
    (A : Set (List Bool)) (w fuel : ℕ) (s : Option (Storage (k := k) (State := State))) :
    certCount M A w (fuel + 1) s =
      ((List.range (2 ^ w)).map (fun i => certCount M A w fuel (replayIndex M A i s))).sum := by
  unfold certCount
  rw [Nat.mul_succ, Nat.add_comm (w * fuel) w, (enumList_blocks_perm w (w * fuel)).countP_eq,
    List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_def, List.countP_map]
  apply List.countP_congr
  intro y _
  simp only [replayFor, OracleComp.iterate_succ_bind, OracleComp.interpret_bind,
    replayStep_binaryWord M A (List.mem_range.mp hi)]
  rfl

private theorem certCount_invalid (M : Machine (k := k) (State := State))
    (A : Set (List Bool)) (w fuel : ℕ) : certCount M A w fuel none = 0 := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simp [certCount_succ, replayIndex, ih]

private theorem certCount_halted (M : Machine (k := k) (State := State))
    (A : Set (List Bool)) (w fuel : ℕ) (c : Storage (k := k) (State := State))
    (h : c.tapes.state = none) :
    certCount M A w fuel (some c) = if c.tapes.output = [true] then 1 else 0 := by
  induction fuel with
  | zero =>
    simp [certCount, replayFor_zero, finishRuntime,
      MultiTapeCTM.Checker.finish, h]
  | succ fuel ih =>
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos w).ne'
    rw [certCount_succ, hn, List.sum_range_succ']
    simp [replayIndex, h, ih, certCount_invalid]

private theorem sum_index_prefix {σ : Type} (f : σ → ℕ) (xs : List σ) {n : ℕ}
    (h : xs.length ≤ n) :
    ((List.range n).map (fun i => (xs[i]?).elim 0 f)).sum = (xs.map f).sum := by
  induction n generalizing xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    rfl
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.sum_range_succ']
      simpa using congrArg (f x + ·) (ih xs (by simpa using h))

private theorem certCount_native (M : Machine (k := k) (State := State))
    (A : Set (List Bool)) (w fuel : ℕ) (hwidth : ∀ c, (choices M c).length ≤ 2 ^ w)
    {c : Storage (k := k) (State := State)} {cfg : Config k Bool State Unit c.tapes.input}
    (h : c.Represents cfg) :
    certCount M A w fuel (some c) =
      (MultiTapeMachine.languageRun M A fuel cfg).countP
        (fun final => final.tapes.state.isNone && final.tapes.output == [true]) := by
  induction fuel generalizing c with
  | zero =>
    cases hs : c.tapes.state <;>
      simp [certCount, replayFor_zero, finishRuntime,
        MultiTapeCTM.Checker.finish, MultiTapeMachine.languageRun, runConfigFrom,
        ← h.tapes.state, ← h.tapes.output, hs]
  | succ fuel ih =>
    cases hs : c.tapes.state with
    | none =>
      rw [certCount_halted M A w _ _ hs]
      simp [MultiTapeMachine.languageRun, runConfigFrom, ← h.tapes.state, ← h.tapes.output, hs]
    | some q =>
      have hchoices : choices M c = M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols := by
        simp only [choices, hs, Option.elim_some, h.tapes.inputSymbol, h.tapes.workTapeSymbols,
          h.answerSymbols]
      rw [certCount_succ, languageRun_succ M A cfg fuel q (h.tapes.state.symm.trans hs),
        ← hchoices, List.countP_flatMap]
      have hterms :
          ((List.range (2 ^ w)).map (fun i => certCount M A w fuel (replayIndex M A i (some c)))) =
          (List.range (2 ^ w)).map (fun i => ((choices M c)[i]?).elim 0
            (fun a => certCount M A w fuel (some (finiteNext A c a)))) := by
        apply List.map_congr_left
        intro i _
        cases hi : (choices M c)[i]? <;> simp [replayIndex, hs, hi, certCount_invalid]
      rw [hterms, sum_index_prefix _ _ (hwidth c)]
      congr 1
      apply List.map_congr_left
      intro act _
      cases act with
      | step a write move => exact ih (h.step a write move)
      | query op next =>
        change certCount M A w fuel
          (some (c.receive op next (languageOracle A (op, (c.channels op).1)))) =
          (MultiTapeMachine.languageRun M A fuel
            (cfg.receive op next (languageOracle A (op, (cfg.channels op).queryBuffer)))).countP _
        rw [h.queries op]
        exact ih (h.receive op next _)

private theorem exists_width [Finite State] (M : Machine (k := k) (State := State)) :
    ∃ w : ℕ, 0 < w ∧ ∀ c, (choices M c).length ≤ 2 ^ w := by
  classical
  let := Fintype.ofFinite State
  let size : State × Option Bool × (Fin k → Option Bool) × (Unit → Option Bool) → ℕ
    | (q, head, work, answer) => (M.tr q head work answer).length
  let bound := Finset.univ.sup size
  refine ⟨bound + 1, Nat.succ_pos _, fun c => ?_⟩
  cases h : c.tapes.state with
  | none => simp [choices, h]
  | some q =>
    have hsize : (choices M c).length ≤ bound := by
      simpa only [choices, h, Option.elim_some] using
        (Finset.le_sup (f := size) (Finset.mem_univ
          (q, c.tapes.inputSymbol, c.tapes.workTapeSymbols, c.answerSymbols)))
    exact hsize.trans (Nat.lt_two_pow_self.trans' (Nat.lt_succ_self bound)).le

/-- Polynomial-clock native List-machine counts equal exact-width verifier counts. The same
verifier works for every language oracle, and its certificate holds under arbitrary replies. -/
theorem exists_nativeOracleVerifier {α : Type} [Finite State]
    (M : MultiTapeMachine k Bool State Unit List) (enc : α ↪ List Bool) (p : Polynomial ℕ) :
    ∃ (w : ℕ) (_ : 0 < w) (V : α × List Bool → WordQueryComp Unit Bool),
      IsOraclePolyTimeOn (encProd enc encBits) encBool V ∧
      ∀ (A : Set (List Bool)) (a : α),
        acceptCount (fun q => OracleComp.interpret (m := Id) (languageOracle A) (V q))
          a (w * p.eval (enc a).length) =
        M.languageAcceptCount A (p.eval (enc a).length) (enc a) := by
  obtain ⟨w, hw, hwidth⟩ := exists_width M
  refine ⟨w, hw, fun q => checkRaw M w p (enc q.1, q.2), ?_, fun A a => ?_⟩
  · obtain ⟨hops, tapes, Control, hfin, machine, c, d, hrun⟩ := checkRaw_cert M w p
    exact ⟨hops, tapes, Control, hfin, machine, c, d, fun q => hrun (enc q.1, q.2)⟩
  · rw [acceptCount, ← BitString.countP_enumList _ (fun word =>
      OracleComp.interpret (m := Id) (languageOracle A) (checkRaw M w p (enc a, word)))]
    refine (List.countP_congr (q := fun word => decide (finishRuntime
      (replayFor M A w (p.eval (enc a).length) (start M (enc a, word))) = some [true]))
      (fun word hw' => ?_)).trans ?_
    · have hlen := BitString.length_of_mem_enumList hw'
      simp only [checkRaw, checkFuel, OracleComp.interpret_map]
      change (decide (word.length = w * p.eval (enc a).length) && decide (finishRuntime
        (replayFor M A w (p.eval (enc a).length) (start M (enc a, word))) = some [true])) =
        true ↔ _
      simp only [hlen, decide_true, Bool.true_and]
    · exact certCount_native M A w _ hwidth (FiniteConfig.represents_init M.initial (enc a))

/-- The accepting occurrence count of a polynomial-clock native language-oracle List machine
belongs to `SharpPWithOracle`. -/
theorem nativeOracleCount_mem_SharpPWithOracle {α : Type} [Finite State]
    (M : MultiTapeMachine k Bool State Unit List) (A : Set (List Bool))
    (enc : α ↪ List Bool) (p : Polynomial ℕ) :
    (fun a => M.languageAcceptCount A (p.eval (enc a).length) (enc a)) ∈
      SharpPWithOracle A enc := by
  obtain ⟨w, _, V, hcert, hcount⟩ := exists_nativeOracleVerifier M enc p
  refine ⟨Polynomial.C w * p, fun q => OracleComp.interpret (m := Id) (languageOracle A) (V q),
    ComputableInPolyTimeWithOracle.of_program hcert (fun _ => rfl), fun a => ?_⟩
  simpa only [Polynomial.eval_mul, Polynomial.eval_C] using (hcount A a).symm

/-- A binary threshold against a polynomial-clock native language-oracle occurrence count is
decidable by strict majority with the same language oracle. -/
theorem nativeOracleThreshold_mem_PPWithOracle {α : Type} [Finite State]
    (M : MultiTapeMachine k Bool State Unit List) (A : Set (List Bool))
    (enc : α ↪ List Bool) (p : Polynomial ℕ) :
    {x : α × ℕ | x.2 ≤ M.languageAcceptCount A (p.eval (enc x.1).length) (enc x.1)} ∈
      PPWithOracle A (encProd enc encNat) :=
  setOf_le_mem_PPWithOracle (nativeOracleCount_mem_SharpPWithOracle M A enc p)

private def writesTrue : Machine (k := 0) (State := Fin 3) where
  initial := 0
  tr q _ _ answer :=
    let localStep (next : Option (Fin 3)) (out request : Option Bool) :
        MultiTapeMachine.Action 0 Bool (Fin 3) Unit :=
      .step { inputTape := 0, workTapes := Fin.elim0, output := out, state := next }
        (fun _ => request) (fun _ => 0)
    if q = 0 then [localStep (some 1) none (some true)]
    else if q = 1 then [localStep none (some true) none, .query () 2, .query () 2]
    else [localStep none (answer ()) none]

private def replyTrueToTrue (q : Unit × List Bool) : List Bool :=
  [decide (q.2 = [true])]

private theorem languageOracle_singleton_true :
    languageOracle ({[true]} : Set (List Bool)) = replyTrueToTrue := by
  funext q
  simp only [languageOracle_apply, replyTrueToTrue, Set.mem_singleton_iff]

private theorem languageOracle_empty :
    languageOracle (Operation := Unit) (∅ : Set (List Bool)) = fun _ => [false] := by
  funext q
  simp only [languageOracle_apply, Set.notMem_empty, decide_false]

-- A genuine membership query can change two identical branch occurrences, but not the early
-- halt. At the shorter clock the continuations are still live, so they do not count.
private example :
    writesTrue.languageAcceptCount {[true]} 4 [] = 3 ∧
      writesTrue.languageAcceptCount ∅ 4 [] = 1 ∧
      writesTrue.languageAcceptCount {[true]} 2 [] = 1 := by
  unfold MultiTapeMachine.languageAcceptCount MultiTapeMachine.languageRun
  rw [languageOracle_singleton_true, languageOracle_empty]
  decide +kernel

-- Width two: the short branch has exactly one accepted completion, the duplicate queries
-- both accept, index three is invalid, and a live path is not a terminal occurrence.
private def regressionCheck (fuel : ℕ) (word : List Bool) : Bool :=
  OracleComp.interpret (m := Id) replyTrueToTrue (checkFuel writesTrue 2 fuel ([], word))

private example :
    (BitString.enumList 8).countP (regressionCheck 4) = 3 ∧
      regressionCheck 4 [false, false, false, false, false, false, false, false] = true ∧
      regressionCheck 4 [false, false, false, true, false, false, false, false] = true ∧
      regressionCheck 4 [false, false, true, false, false, false, false, false] = true ∧
      regressionCheck 4 [false, false, false, false, false, true, false, false] = false ∧
      regressionCheck 4 [false, false, true, true, false, false, false, false] = false ∧
      regressionCheck 2 [false, false, false, true] = false := by
  decide +kernel

end Cslib.Complexity
