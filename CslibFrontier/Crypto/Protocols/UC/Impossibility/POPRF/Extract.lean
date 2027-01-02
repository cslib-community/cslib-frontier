/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.POPRF.Scheme
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Straight-Line Extractor, Attack Environments, and Real-World POPRF Execution Identities

This module defines the straight-line extractor `simExtract` derived from a `C = {1}` simulator for
`PlainPOPRFScheme`, proves its single-ticket invariant against `fpoprf` (one `allow info` ticket
lets a corrupted client query the honest table at most once, under metadata `info`), defines the
attack environments `honestPOPRFEnv`, `corruptClientEnv`, and `corruptServerEnv` together with
their query budgets, and establishes the real-world execution identities.

## Main definitions

* `fpoprfExtractInitState`, `extractedInput`, `simExtractRaw`, `simExtract`, `extractedGame`,
  `honestPOPRFEnv`, `corruptClientEnv`, `corruptServerEnv`: straight-line extractor, extraction
  game, and attack environments in namespace `Cslib.Crypto.Protocols.UC.POPRF`.

## Main results

* `isQueryBounded_simExtractRaw`, `isQueryBounded_simExtract`, `simExtractRaw_mem_support_spec`,
  `isQueryBounded_honestPOPRFEnv`, `isQueryBounded_corruptClientEnv`,
  `corruptClientEnv_polyBounded`, `isQueryBounded_corruptServerEnv`,
  `corruptServerEnv_polyBounded`.
* `eval_exec_honestPOPRFEnv`, `eval_exec_real_corruptClientEnv`,
  `eval_exec_real_corruptServerEnv`.
-/

namespace Cslib.Crypto.Protocols.UC.POPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Straight-line extraction and single-ticket invariant (`C = {1}`) -/

/-- Initial `fpoprf` state for straight-line extraction (`C = {1}`, one `allow info` ticket). -/
@[expose] public def fpoprfExtractInitState {Param : Type} (κ : ℕ) (param : Param)
    (info : List Bool) : POPRFState Param :=
  { secParam := κ, param := param, serverCorrupt := false, clientCorrupt := true,
    allowedLog := [info] }

/-- Candidate extracted client input: the input of the head entry of `fpoprf`'s table. -/
@[expose] public def extractedInput {Param : Type} (s : POPRFState Param) : Option (List Bool) :=
  s.table.head?.map fun e => e.1.input

/-- Run `S1` on `publishPK` and, when `S1` commits a key `pk`, on `deliverToServer info m1` and
`readResponse` against `fpoprf` (`C = {1}`) after a single server authorization `allow info`. -/
@[expose] public def simExtractRaw {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (info : List Bool) (m₁ : BlindedMsg) :
    ProbComp (Option (List Bool ×
      RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)) ×
      POPRFState Param) := do
  let st₀ ← (S₁ κ {1}).init
  let ((_, st₁), s₁) ← Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2))
      ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
      (liftNet (((S₁ κ {1}).handle (.inr .publishPK)).run st₀))
      (fpoprfExtractInitState κ param info))
  match s₁.committedKey with
  | none => return (none, s₁)
  | some pk =>
    let ((_, st₂), s₂) ← Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2))
        ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
        (liftNet (((S₁ κ {1}).handle (.inr (.deliverToServer info m₁))).run st₁)) s₁)
    let ((r₃, _), s₃) ← Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2))
        ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
        (liftNet (((S₁ κ {1}).handle (.inr .readResponse)).run st₂)) s₂)
    return (some (pk, r₃), s₃)

/-- Straight-line extractor derived from `S1` for `C = {1}`. -/
@[expose] public def simExtract {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (info : List Bool) (m₁ : BlindedMsg) :
    ProbComp (Option (List Bool)) :=
  (fun x => extractedInput x.2) <$> simExtractRaw outBits S₁ κ param info m₁

/-- If `S1 kappa {1}` has budget `t`, `simExtractRaw` makes at most `7 * t` queries. -/
public theorem isQueryBounded_simExtractRaw {Param BlindedMsg RespMsg : Type}
    {outBits : ℕ → ℕ} {S₁ : PlainPOPRFSim Param BlindedMsg RespMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (param : Param) (info : List Bool) (m₁ : BlindedMsg) :
    (simExtractRaw outBits S₁ κ param info m₁).IsQueryBounded (7 * t) := by
  have hf1 : ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1}).IsBounded 1 := by
    simpa only [Nat.max_self] using
      fpoprf_isBounded (gen := fun _ => pure param) (outBits := outBits) (Bgen := 1) κ {1}
        (.pure _ 1)
  have hrun : ∀ q st s,
      (Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2))
          ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
          (liftNet (((S₁ κ {1}).handle q).run st)) s)).IsQueryBounded (2 * t) := fun q st s =>
    (Machine.isQueryBounded_closeProgram
      (Machine.isQueryBounded_runFrom (isBounded_routeCorrupt ({1} : Finset (Fin 2)) hf1)
        (Machine.isQueryBounded_liftRightProgram _ (hS.2 q st)) s)).mono
      (by rw [Nat.mul_comm])
  rw [show 7 * t = t + (2 * t + (2 * t + 2 * t)) by omega]
  dsimp only [simExtractRaw]
  refine hS.1.bind fun st₀ => (hrun _ st₀ _).bind fun ⟨⟨_, st₁⟩, s₁⟩ => ?_
  cases s₁.committedKey with
  | none => exact .pure _ (2 * t + 2 * t)
  | some _ => exact (hrun _ st₁ s₁).bind fun ⟨⟨_, st₂⟩, s₂⟩ => (hrun _ st₂ s₂).bind_pure

/-- If `S1 kappa {1}` has budget `t`, `simExtract` makes at most `7 * t` queries. -/
public theorem isQueryBounded_simExtract {Param BlindedMsg RespMsg : Type}
    {outBits : ℕ → ℕ} {S₁ : PlainPOPRFSim Param BlindedMsg RespMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (param : Param) (info : List Bool) (m₁ : BlindedMsg) :
    (simExtract outBits S₁ κ param info m₁).IsQueryBounded (7 * t) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_simExtractRaw hS param info m₁)

private def SingleTicketInv {Param : Type} (κ : ℕ) (info : List Bool) (s : POPRFState Param) :
    Prop :=
  s.secParam = κ ∧ s.serverCorrupt = false ∧ s.clientCorrupt = true ∧
    s.allowedLog = [info] ∧ s.usedLog.count info ≤ 1 ∧ s.pending = none ∧
    s.table.length ≤ s.usedLog.count info

private theorem singleTicketInv_eval {Param : Type} (outBits : ℕ → ℕ) (κ : ℕ)
    (info info' inp : List Bool) (s : POPRFState Param) (hs : SingleTicketInv κ info s)
    {out : Option (POPRFOutput Param)} {s' : POPRFState Param}
    (h : (out, s') ∈ (fpoprfOnInput outBits 1 (.eval info' inp) s).eval.support) :
    SingleTicketInv κ info s' := by
  obtain ⟨hsec, hsc, hcc, hall, hus, hpend, hlen⟩ := hs
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [fpoprfOnInput, h10, ↓reduceIte, hcc, hsc, Bool.not_false, true_and,
    POPRFState.usedCount, POPRFState.allowedCount, hall] at h
  split_ifs at h with hlt
  · by_cases heq : info' = info
    · subst heq
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at h
      obtain ⟨⟨_, s₁⟩, hmem, hpure⟩ := h
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpure
      obtain ⟨_, rfl⟩ := Prod.mk.inj hpure
      simp only [List.count_singleton_self] at hlt
      dsimp only [evalTable] at hmem
      rcases evalRandomOracleOn_mem_support _ _ _ _ _ _ rfl hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        refine ⟨hsec, rfl, rfl, rfl, ?_, hpend, ?_⟩ <;>
        simp only [List.count_cons_self, List.length_cons] <;> omega
    · simp [Ne.symm heq] at hlt
  · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj h
    exact ⟨hsec, hsc, hcc, hall, hus, hpend, hlen⟩

private theorem singleTicketInv_runFrom {Param α : Type} (outBits : ℕ → ℕ) (κ : ℕ)
    (param : Param) (info : List Bool)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 POPRFInput POPRFBackQ)
      (RoutedNetR (POPRFOutput Param) (POPRFBackR Param))) α)
    {s₀ : POPRFState Param} (hs₀ : SingleTicketInv κ info s₀) {a : α} {s' : POPRFState Param}
    (hx : (a, s') ∈ (Machine.closeEval
      ((corruptRouter ({1} : Finset (Fin 2))
        ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
        (liftNet prog) s₀)).support) :
    SingleTicketInv κ info s' := by
  refine corruptRouter_ideal_liftNet_invariant_of_mem_support_runFrom
    (fpoprf (fun _ => pure param) outBits) κ {1} (SingleTicketInv κ info) ?_ ?_ prog hs₀ hx
  · intro i x s hi hs ⟨out, s₁⟩ hr
    have hi1 : i = 1 := Finset.mem_singleton.mp hi
    subst hi1
    change (out, s₁) ∈ (fpoprfOnInput outBits 1 x s).eval.support at hr
    cases x
    case eval info' inp => exact singleTicketInv_eval outBits κ info info' inp s hs hr
    all_goals
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [fpoprfOnInput, h10, ↓reduceIte, ProbComp.eval_pure] at hr
      obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hr)
      exact hs
  · intro bq s hs ⟨out, s₁⟩ hr
    change (out, s₁) ∈ (fpoprfOnBackdoor outBits bq s).eval.support at hr
    obtain ⟨hsec, hsc, hcc, hall, hus, hpend, hlen⟩ := hs
    cases bq
    case registerKey pk =>
      simp only [fpoprfOnBackdoor] at hr
      split_ifs at hr <;>
        (simp only [ProbComp.eval_pure] at hr
         obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hr)
         exact ⟨hsec, hsc, hcc, hall, hus, hpend, hlen⟩)
    all_goals
      simp only [fpoprfOnBackdoor, hpend, hsc, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure] at hr
      obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hr)
      exact ⟨hsec, hsc, hcc, hall, hus, hpend, hlen⟩

/-- Every state in the support of `simExtractRaw` keeps `secParam = kappa` and leaves
`(none, info, x)` uncached whenever `extractedInput s2 != some x`. -/
public theorem simExtractRaw_mem_support_spec {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (info : List Bool) (m₁ : BlindedMsg)
    {res : Option (List Bool ×
      RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg))}
    {s₂ : POPRFState Param}
    (h : (res, s₂) ∈ (simExtractRaw outBits S₁ κ param info m₁).eval.support) (x : List Bool) :
    s₂.secParam = κ ∧ (extractedInput s₂ ≠ some x →
      s₂.table.lookup { keyTag := none, info := info, input := x } = none) := by
  have h0 : SingleTicketInv κ info (fpoprfExtractInitState κ param info) :=
    ⟨rfl, rfl, rfl, rfl, by simp [fpoprfExtractInitState], rfl,
      by simp [fpoprfExtractInitState]⟩
  have hinv : SingleTicketInv κ info s₂ := by
    simp only [simExtractRaw, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h
    rcases h with ⟨st₀, _, ⟨⟨_, st₁⟩, s₁⟩, hs1, hrest⟩
    have hinv1 := singleTicketInv_runFrom outBits κ param info _ h0 hs1
    cases hck : s₁.committedKey with
    | none =>
      simp only [hck, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hrest
      obtain ⟨_, rfl⟩ := Prod.mk.inj hrest
      exact hinv1
    | some pk =>
      simp only [hck, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hrest
      rcases hrest with ⟨⟨⟨_, st₂⟩, s₂'⟩, hs2, ⟨⟨_, _⟩, s₃⟩, hs3, heq⟩
      obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact singleTicketInv_runFrom outBits κ param info _
        (singleTicketInv_runFrom outBits κ param info _ hinv1 hs2) hs3
  refine ⟨hinv.1, fun hne => ?_⟩
  obtain ⟨_, _, _, _, hus, _, hlen⟩ := hinv
  cases ht : s₂.table with
  | nil => rfl
  | cons e es =>
    have hes : es = [] := List.eq_nil_of_length_eq_zero (by
      simp only [ht, List.length_cons] at hlen
      omega)
    subst hes
    obtain ⟨k, _⟩ := e
    have h2 : k.input ≠ x := fun heq => hne (by simp [extractedInput, ht, heq])
    have hne_key : ({ keyTag := none, info := info, input := x } : POPRFTableKey) ≠ k :=
      fun heq => h2 (congrArg POPRFTableKey.input heq).symm
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne_key]
    rfl

/-! ### Attack environments, call budgets, and real-world execution identities -/

section Environments

variable {Param KeyState ClientState BlindedMsg RespMsg : Type}

/-- Standalone extraction game checking whether `simExtract` recovers `x` under metadata `info`. -/
@[expose] public noncomputable def extractedGame
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (info x : List Bool) : Game :=
  ProbComp.eval do
    let p ← scheme.gen κ
    let (m₁, _) ← scheme.blind κ p info x
    let xExt ← simExtract outBits S₁ κ p info m₁
    return decide (xExt = some x)

/-- Honest environment (`C = empty`) publishing `pk` and comparing client `1`'s `poll` against
`serverEval info x`. -/
@[expose] public def honestPOPRFEnv (info x : List Bool) :
    Environment 2 POPRFInput (POPRFOutput Param)
      (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)) := fun _ _ => do
  let _ ← queryAdv (.inr .publishPK)
  let _ ← queryParty 0 (.allow info)
  let _ ← queryParty 1 (.eval info x)
  match ← queryAdv (.inr .readBlinded) with
  | .inr (.blindedMsg (some (info', m₁))) =>
    let _ ← queryAdv (.inr (.deliverToServer info' m₁))
    match ← queryAdv (.inr .readResponse) with
    | .inr (.responseMsg (some m₂)) =>
      let _ ← queryAdv (.inr (.deliverToClient m₂))
      match ← queryParty 1 .poll, ← queryParty 0 (.serverEval info x) with
      | some (.value v), some (.value vs) => return decide (v = vs)
      | _, _ => return false
    | _ => return false
  | _ => return false

/-- Corrupted-client environment (`C = {1}`) testing one `info` ticket and committed server public
key `pk` against `serverEval`. -/
@[expose] public def corruptClientEnv
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (info x : List Bool) :
    Environment 2 POPRFInput (POPRFOutput Param)
      (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)) := fun κ _ => do
  match ← queryParty 0 .params with
  | some (.params p) =>
    let _ ← queryParty 0 (.allow info)
    let (m₁, st₁) ← ProbOracleComp.sample (scheme.blind κ p info x)
    let _ ← queryAdv (.inr .publishPK)
    match ← queryParty 0 .publicKey with
    | some (.publicKey pk) =>
      let _ ← queryAdv (.inr (.deliverToServer info m₁))
      match ← queryAdv (.inr .readResponse) with
      | .inr (.responseMsg (some m₂)) =>
        match ← ProbOracleComp.sample (scheme.finalize κ p pk st₁ m₂) with
        | some v =>
          match ← queryParty 0 (.serverEval info x) with
          | some (.value vs) => return decide (v = vs)
          | _ => return false
        | none => return false
      | _ => return false
    | _ => return false
  | _ => return false

/-- Corrupted-server environment (`C = {0}`) running `simExtract` on the posted request and
testing `= some x`. -/
@[expose] public def corruptServerEnv (outBits : ℕ → ℕ)
    (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg) (info x : List Bool) :
    Environment 2 POPRFInput (POPRFOutput Param)
      (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)) := fun κ _ => do
  match ← queryParty 1 .params with
  | some (.params p) =>
    let _ ← queryParty 1 (.eval info x)
    match ← queryAdv (.inr .readBlinded) with
    | .inr (.blindedMsg (some (info', m₁))) =>
      let xExt ← ProbOracleComp.sample (simExtract outBits S₁ κ p info' m₁)
      return decide (xExt = some x)
    | _ => return false
  | _ => return false

/-- `honestPOPRFEnv info x kappa z` makes at most `9` total calls. -/
public theorem isQueryBounded_honestPOPRFEnv (info x : List Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (honestPOPRFEnv (Param := Param)
      (BlindedMsg := BlindedMsg) (RespMsg := RespMsg) info x κ z) 9 := by
  simp only [honestPOPRFEnv]
  rw [show (9 : ℕ) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) from rfl]
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun r₁ => ?_
  rcases r₁ with _ | (_ | (_ | ⟨info', m₁⟩) | _ | _)
  case inr.blindedMsg.some =>
    refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun r₂ => ?_
    rcases r₂ with _ | (_ | _ | (_ | m₂) | _)
    case inr.responseMsg.some =>
      refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun y =>
          (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun ys => ?_
      rcases y with _ | (_ | _ | _) <;> rcases ys with _ | (_ | _ | _) <;> exact .pure _ _
    all_goals exact .pure _ _
  all_goals exact .pure _ _

/-- If `blind` and `finalize` have budgets `pB`, `pF`, `corruptClientEnv` makes `<= pB+pF+7`. -/
public theorem isQueryBounded_corruptClientEnv
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {κ pB pF : ℕ} {info x : List Bool}
    (hB : ∀ p, (scheme.blind κ p info x).IsQueryBounded pB)
    (hF : ∀ p pk st r, (scheme.finalize κ p pk st r).IsQueryBounded pF) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptClientEnv scheme info x κ z) (pB + pF + 7) := by
  simp only [corruptClientEnv]
  have hbud : pB + pF + 7 = 1 + (1 + (pB + (1 + (1 + (1 + (1 + (pF + 1))))))) := by omega
  rw [hbud]
  refine (OracleComp.IsCostBounded.query _).bind fun pOpt => ?_
  rcases pOpt with _ | (p | _ | _)
  case some.params =>
    refine (OracleComp.IsCostBounded.query _).bind fun _ =>
      (Machine.isQueryBounded_sample (hB p)).bind fun ⟨_, st₁⟩ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun pkOpt => ?_
    rcases pkOpt with _ | (_ | pk | _)
    case some.publicKey =>
      refine (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun r₂ => ?_
      rcases r₂ with _ | (_ | _ | (_ | m₂) | _)
      case inr.responseMsg.some =>
        refine (Machine.isQueryBounded_sample (hF p pk st₁ m₂)).bind fun y => ?_
        cases y with
        | none => exact .pure _ _
        | some _ =>
          rw [show (1 : ℕ) = 1 + 0 from rfl]
          refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
            (Sum.inr (Sum.inl ((0 : Fin 2), POPRFInput.serverEval info x)))).bind fun ys => ?_
          rcases ys with _ | (_ | _ | _) <;> exact .pure _ 0
      all_goals exact .pure _ _
    all_goals exact .pure _ _
  all_goals exact .pure _ _

/-- Polynomial call budget `pB + pF + 7` for `corruptClientEnv`. -/
public theorem corruptClientEnv_polyBounded
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {pB pF : Polynomial ℕ} (info x : List Bool)
    (hB : ∀ κ p, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p pk st r, (scheme.finalize κ p pk st r).IsQueryBounded (pF.eval κ)) :
    (corruptClientEnv scheme info x).PolyBounded (pB + pF + 7) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
    isQueryBounded_corruptClientEnv (hB κ) (hF κ) z

/-- If `S1 kappa {1}` has budget `t`, `corruptServerEnv` makes `<= 7*t+3` calls. -/
public theorem isQueryBounded_corruptServerEnv
    {outBits : ℕ → ℕ} {S₁ : PlainPOPRFSim Param BlindedMsg RespMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (info x : List Bool) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptServerEnv outBits S₁ info x κ z) (7 * t + 3) := by
  simp only [corruptServerEnv]
  have hbud : 7 * t + 3 = 1 + (1 + (1 + 7 * t)) := by omega
  rw [hbud]
  refine (OracleComp.IsCostBounded.query _).bind fun pOpt => ?_
  rcases pOpt with _ | (p | _ | _)
  case some.params =>
    refine (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun r₁ => ?_
    rcases r₁ with _ | (_ | (_ | ⟨info', m₁⟩) | _ | _)
    case inr.blindedMsg.some =>
      exact (Machine.isQueryBounded_sample (isQueryBounded_simExtract hS p info' m₁)).bind_pure
    all_goals exact .pure _ _
  all_goals exact .pure _ _

/-- Polynomial call budget `7 * pS + 3` for `corruptServerEnv`. -/
public theorem corruptServerEnv_polyBounded
    {outBits : ℕ → ℕ} {S₁ : PlainPOPRFSim Param BlindedMsg RespMsg} {pS : Polynomial ℕ}
    (hS : ∀ κ, (S₁ κ {1}).IsBounded (pS.eval κ)) (info x : List Bool) :
    (corruptServerEnv outBits S₁ info x).PolyBounded (7 * pS + 3) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using
    isQueryBounded_corruptServerEnv (hS κ) info x z

/-- Honest execution (`C = empty`) equals `scheme.correctGame kappa info x`. -/
public theorem eval_exec_honestPOPRFEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (honestPOPRFEnv info x) κ z).eval =
      scheme.correctGame κ info x := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, honestPOPRFEnv,
    PlainPOPRFScheme.correctGame, PlainPOPRFScheme.toProtocol, corruptRouter, routeNet,
    Finset.notMem_empty, not_false_eq_true, ↓reduceIte, h10, StateT.run, bind_pure_comp,
    List.count_cons_self, List.count_nil, Nat.lt_succ_self, Option.isNone_none, Option.isSome_some,
    Option.map_some, true_or, and_self, true_and, and_true]
  refine congrArg (PMF.bind _) (funext fun p => congrArg (PMF.bind _) (funext fun sk =>
    congrArg (PMF.bind _) (funext fun ⟨m₁, st₁⟩ => ?_)))
  uc_norm [PlainPOPRFScheme.toProtocol, corruptRouter, routeNet, Finset.notMem_empty,
    not_false_eq_true, h10, StateT.run, Option.map_some, Option.some.injEq, Option.isSome_some,
    false_or, true_or, ↓reduceIte, List.count_cons_self, List.count_nil, Nat.lt_succ_self,
    Option.isNone_none, and_self, and_true, true_and, bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun m₂ => congrArg (PMF.bind _) (funext fun y => ?_))
  cases y with
  | none =>
    simp only [Option.map_none, Machine.runFrom_pure, Machine.closeProgram_pure,
      ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
  | some v =>
    simp only [Option.map_some]
    uc_norm [PlainPOPRFScheme.toProtocol, corruptRouter, routeNet, Finset.notMem_empty, h10,
      StateT.run, ↓reduceIte, bind_pure_comp]

/-- Real execution (`C = {1}`) of `corruptClientEnv` equals `scheme.correctGame kappa info x`. -/
public theorem eval_exec_real_corruptClientEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) {1}
      (corruptClientEnv scheme info x) κ z).eval = scheme.correctGame κ info x := by
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h11 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, corruptClientEnv,
    PlainPOPRFScheme.correctGame, PlainPOPRFScheme.toProtocol, corruptRouter, routeNet,
    h01, h11, ↓reduceIte, StateT.run, bind_pure_comp, List.count_cons_self, List.count_nil,
    Nat.lt_succ_self, Option.isNone_none, Option.isSome_some, Option.map_some, true_or,
    and_self, true_and, and_true]
  refine congrArg (PMF.bind _) (funext fun p => congrArg (PMF.bind _) (funext fun sk =>
    congrArg (PMF.bind _) (funext fun ⟨m₁, st₁⟩ => ?_)))
  uc_norm [PlainPOPRFScheme.toProtocol, corruptRouter, routeNet, h01, h11, not_false_eq_true,
    StateT.run, ↓reduceIte, List.count_cons_self, List.count_nil, Nat.lt_succ_self,
    Option.isNone_none, Option.isSome_some, Option.map_some, true_or, and_self, and_true,
    true_and, bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun m₂ => congrArg (PMF.bind _) (funext fun y => ?_))
  cases y with
  | none =>
    simp only [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]
  | some v =>
    uc_norm [PlainPOPRFScheme.toProtocol, corruptRouter, routeNet, h01, h11, StateT.run,
      ↓reduceIte, bind_pure_comp]

/-- Real execution (`C = {0}`) of `corruptServerEnv outBits S1 info x` with `dummyAdversary` equals
`extractedGame scheme outBits S1 kappa info x`. -/
public theorem eval_exec_real_corruptServerEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) {0}
      (corruptServerEnv outBits S₁ info x) κ z).eval =
      extractedGame scheme outBits S₁ κ info x := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h1n0 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, corruptServerEnv,
    extractedGame, PlainPOPRFScheme.toProtocol, corruptRouter, routeNet,
    h10, h1n0, ↓reduceIte, StateT.run, bind_pure_comp, Option.map_some, PMF.bind_const]

end Environments

end Cslib.Crypto.Protocols.UC.POPRF
