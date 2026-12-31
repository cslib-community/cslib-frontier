/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.POPRF.Scheme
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

* `extractedInput`, `simExtractRaw`, `simExtract`, `extractedGame`, `honestPOPRFEnv`,
  `corruptClientEnv`, `corruptServerEnv` (in namespace `Cslib.Crypto.Protocols.UC.POPRF`).

## Main results

* `corruptRouter_fpoprf_isBounded`, `isQueryBounded_simExtractRaw`, `isQueryBounded_simExtract`,
  `simExtractRaw_mem_support_spec`, `isQueryBounded_honestPOPRFEnv`,
  `isQueryBounded_corruptClientEnv`, `corruptClientEnv_polyBounded`,
  `isQueryBounded_corruptServerEnv`, `corruptServerEnv_polyBounded`.
* `eval_exec_honestPOPRFEnv`, `eval_exec_real_corruptClientEnv`,
  `eval_exec_real_corruptServerEnv`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Straight-line extraction and single-ticket invariant (`C = {1}`) -/

private def fpoprfExtractInitState {Param : Type} (κ : ℕ) (param : Param) (info : List Bool) :
    POPRFState Param :=
  { secParam := κ, param := param, serverCorrupt := false, clientCorrupt := true,
    allowedLog := [info] }

/-- Candidate extracted client input: the input of the head entry of `fpoprf`'s table. -/
@[expose] def extractedInput {Param : Type} (s : POPRFState Param) : Option (List Bool) :=
  s.table.head?.map fun e => e.1.input

/-- Run `S1` on `deliverToServer info m1` and `readResponse` against `fpoprf` (`C = {1}`) after a
single server authorization `allow info`. -/
def simExtractRaw {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (info : List Bool) (m₁ : BlindedMsg) :
    ProbComp (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg) ×
      POPRFState Param) := do
  let st₀ ← (S₁ κ {1}).init
  let ((_, st₁), s₁) ← Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2))
      ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
      (liftNet (((S₁ κ {1}).handle (.inr (.deliverToServer info m₁))).run st₀))
      (fpoprfExtractInitState κ param info))
  let ((r₂, _), s₂) ← Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2))
      ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
      (liftNet (((S₁ κ {1}).handle (.inr .readResponse)).run st₁)) s₁)
  return (r₂, s₂)

/-- Bind characterization of `simExtractRaw`. -/
theorem eval_simExtractRaw_bind {Param BlindedMsg RespMsg α : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (info : List Bool) (m₁ : BlindedMsg)
    (k : RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg) ×
      POPRFState Param → PMF α) :
    (simExtractRaw outBits S₁ κ param info m₁).eval.bind k =
      (S₁ κ {1}).init.eval.bind fun st₀ =>
        (Machine.closeEval ((corruptRouter ({1} : Finset (Fin 2))
          ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
          (liftNet (((S₁ κ {1}).handle (.inr (.deliverToServer info m₁))).run st₀))
          { secParam := κ, param := param, serverCorrupt := false, clientCorrupt := true,
            allowedLog := [info] })).bind fun ⟨⟨_, st₁⟩, s₁⟩ =>
          (Machine.closeEval ((corruptRouter ({1} : Finset (Fin 2))
            ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
            (liftNet (((S₁ κ {1}).handle (.inr .readResponse)).run st₁))
            s₁)).bind fun ⟨⟨r₂, _⟩, s₂⟩ => k (r₂, s₂) := by
  simp only [simExtractRaw, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, Machine.closeEval]; rfl

/-- Straight-line extractor derived from `S1` for `C = {1}`. -/
@[expose] def simExtract {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (info : List Bool) (m₁ : BlindedMsg) :
    ProbComp (Option (List Bool)) :=
  (fun x => extractedInput x.2) <$> simExtractRaw outBits S₁ κ param info m₁

/-- `corruptRouter C (fpoprf.toProtocol kappa C)` has per-activation budget `1` for pure `gen`. -/
theorem corruptRouter_fpoprf_isBounded {Param : Type} (param : Param) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C ((fpoprf (fun _ => pure param) outBits).toProtocol κ C)).IsBounded 1 := by
  have hf1 : ((fpoprf (fun _ => pure param) outBits).toProtocol κ C).IsBounded 1 := by
    simpa only [Nat.max_self] using
      fpoprf_isBounded (gen := fun _ => pure param) (outBits := outBits) (Bgen := 1) κ C
        (.pure _ 1)
  refine ⟨hf1.1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | bq⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi]; exact .pure _ 1
    · rw [corruptRouter_handle_inl_of_notMem C _ hi]; exact hf1.2 (.inl (i, x)) s
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
      exact (hf1.2 (.inl (i, x)) s).bind_pure
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]; exact .pure _ 1
  · rw [corruptRouter_handle_inr_inr]
    exact (hf1.2 (.inr bq) s).bind_pure

/-- If `S1 kappa {1}` has budget `t`, `simExtractRaw` makes at most `5 * t` queries. -/
theorem isQueryBounded_simExtractRaw {Param BlindedMsg RespMsg : Type}
    {outBits : ℕ → ℕ} {S₁ : PlainPOPRFSim Param BlindedMsg RespMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (param : Param) (info : List Bool) (m₁ : BlindedMsg) :
    (simExtractRaw outBits S₁ κ param info m₁).IsQueryBounded (5 * t) := by
  have hrun : ∀ q st s,
      (Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2))
          ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
          (liftNet (((S₁ κ {1}).handle q).run st)) s)).IsQueryBounded (2 * t) := fun q st s =>
    (Machine.isQueryBounded_closeProgram
      (Machine.isQueryBounded_runFrom (corruptRouter_fpoprf_isBounded param outBits κ {1})
        (Machine.isQueryBounded_liftRightProgram _ (hS.2 q st)) s)).mono
      (by rw [Nat.mul_comm])
  exact (hS.1.bind fun st₀ => (hrun _ st₀ _).bind fun ⟨⟨_, st₁⟩, s₁⟩ =>
    (hrun _ st₁ s₁).bind_pure).mono (by omega)

/-- If `S1 kappa {1}` has budget `t`, `simExtract` makes at most `5 * t` queries. -/
theorem isQueryBounded_simExtract {Param BlindedMsg RespMsg : Type}
    {outBits : ℕ → ℕ} {S₁ : PlainPOPRFSim Param BlindedMsg RespMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (param : Param) (info : List Bool) (m₁ : BlindedMsg) :
    (simExtract outBits S₁ κ param info m₁).IsQueryBounded (5 * t) :=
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

private theorem singleTicketInv_step {Param : Type} (outBits : ℕ → ℕ) (κ : ℕ) (param : Param)
    (info : List Bool)
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput POPRFBackQ) (s₁ : POPRFState Param)
    (hq : match q with | .inl _ => False | .inr _ => True) (y : _ × POPRFState Param)
    (hy : y ∈ (Machine.closeEval (((corruptRouter {1}
      ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1})).handle q).run s₁)).support)
    (hs1 : SingleTicketInv κ info s₁) : SingleTicketInv κ info y.2 := by
  rcases q with _ | (⟨i, x⟩ | bq)
  · exact hq.elim
  · by_cases hi : i = 1
    · subst hi
      have hm1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := Finset.mem_singleton_self 1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [corruptRouter, routeNet, hm1, ↓reduceIte, IdealFunctionality.toProtocol, fpoprf,
        StateT.run_map, Machine.closeEval_map] at hy
      dsimp only [StateT.run] at hy; rw [Machine.closeEval_sample] at hy
      obtain ⟨⟨_, _⟩, hs2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      cases x
      case eval info' inp => exact singleTicketInv_eval outBits κ info info' inp s₁ hs1 hs2
      all_goals
        simp only [fpoprfOnInput, h10, ↓reduceIte, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hs2
        obtain ⟨_, rfl⟩ := Prod.mk.inj hs2
        exact hs1
    · have hni : i ∉ ({1} : Finset (Fin 2)) := by simp [hi]
      simp only [corruptRouter, routeNet, hni, ↓reduceIte] at hy
      change y ∈ (Machine.closeEval (pure (Sum.inl none, s₁))).support at hy
      rw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hy
      rw [congrArg Prod.snd hy]; exact hs1
  · simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fpoprf,
      StateT.run_map, Machine.closeEval_map] at hy
    dsimp only [StateT.run] at hy; rw [Machine.closeEval_sample] at hy
    obtain ⟨⟨_, _⟩, hs2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    obtain ⟨hsec, hsc, hcc, hall, hus, hpend, hlen⟩ := hs1
    cases bq
    case registerKey pk =>
      simp only [fpoprfOnBackdoor] at hs2
      split_ifs at hs2 <;> rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs2 <;>
        obtain ⟨_, rfl⟩ := Prod.mk.inj hs2 <;> exact ⟨hsec, hsc, hcc, hall, hus, hpend, hlen⟩
    all_goals
      simp only [fpoprfOnBackdoor, hpend, hsc, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs2
      obtain ⟨_, rfl⟩ := Prod.mk.inj hs2
      exact ⟨hsec, hsc, hcc, hall, hus, hpend, hlen⟩

private theorem queriesSatisfy_liftNet {Param α : Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 POPRFInput POPRFBackQ)
      (RoutedNetR (POPRFOutput Param) (POPRFBackR Param))) α) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True)
        (fun q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput POPRFBackQ =>
          match q with | .inl _ => False | .inr _ => True))
      (liftNet (n := 2) (In := POPRFInput) (Out := POPRFOutput Param) prog) := by
  induction prog using OracleComp.induction with
  | pure _ => exact OracleComp.QueriesSatisfy.pure _
  | query_bind q _ ih =>
    rcases q with _ | _ <;>
      exact OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) ih

private theorem simExtractRaw_mem_support_inv {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (info : List Bool) (m₁ : BlindedMsg)
    {r₂ : RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)}
    {s₂ : POPRFState Param}
    (h : (r₂, s₂) ∈ (simExtractRaw outBits S₁ κ param info m₁).eval.support) :
    SingleTicketInv κ info s₂ := by
  let isNet : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput POPRFBackQ → Prop :=
    fun q => match q with | .inl _ => False | .inr _ => True
  have hrun : ∀ {α : Type} (prog : ProbOracleComp (netSpec _ _) α) (s₀ : POPRFState Param)
      {x : α × POPRFState Param}, SingleTicketInv κ info s₀ →
      x ∈ (Machine.closeEval ((corruptRouter ({1} : Finset (Fin 2))
        ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
        (liftNet prog) s₀)).support → SingleTicketInv κ info x.2 := fun prog s₀ _ hs₀ hx =>
    Machine.mem_support_closeEval_runFrom_invariant
      (corruptRouter ({1} : Finset (Fin 2))
        ((fpoprf (fun _ => pure param) outBits).toProtocol κ {1}))
      isNet (fun a b => SingleTicketInv κ info a → SingleTicketInv κ info b)
      (fun _ h => h) (fun h1 h2 ha => h2 (h1 ha)) (liftNet prog)
      (queriesSatisfy_liftNet prog) s₀ hx
      (fun q s₁ {y} hq hy => singleTicketInv_step outBits κ param info q s₁ hq y hy) hs₀
  have h0 : SingleTicketInv κ info (fpoprfExtractInitState κ param info) :=
    ⟨rfl, rfl, rfl, rfl, by simp [fpoprfExtractInitState], rfl,
      by simp [fpoprfExtractInitState]⟩
  simp only [simExtractRaw, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  rcases h with ⟨st₀, _, ⟨⟨_, st₁⟩, s₁⟩, hs1, ⟨⟨_, _⟩, s₂'⟩, hs2, heq⟩
  rcases Prod.mk.inj heq with ⟨_, rfl⟩
  exact hrun _ s₁ (hrun _ _ h0 hs1) hs2

/-- Every state in the support of `simExtractRaw` keeps `secParam = kappa` and leaves
`(none, info, x)` uncached whenever `extractedInput s2 != some x`. -/
theorem simExtractRaw_mem_support_spec {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (info : List Bool) (m₁ : BlindedMsg)
    {r₂ : RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)}
    {s₂ : POPRFState Param}
    (h : (r₂, s₂) ∈ (simExtractRaw outBits S₁ κ param info m₁).eval.support) (x : List Bool) :
    s₂.secParam = κ ∧ (extractedInput s₂ ≠ some x →
      s₂.table.lookup { keyTag := none, info := info, input := x } = none) := by
  have hinv := simExtractRaw_mem_support_inv outBits S₁ κ param info m₁ h
  refine ⟨hinv.1, fun hne => ?_⟩
  obtain ⟨_, _, _, _, hus, _, hlen⟩ := hinv
  cases ht : s₂.table with
  | nil => rfl
  | cons e es =>
    have hes : es = [] := List.eq_nil_of_length_eq_zero (by simp [ht] at hlen; omega)
    subst hes
    obtain ⟨k, _⟩ := e
    have h2 : k.input ≠ x := fun heq => hne (by simp [extractedInput, ht, heq])
    have hne_key : ({ keyTag := none, info := info, input := x } : POPRFTableKey) ≠ k :=
      fun heq => h2 (congrArg POPRFTableKey.input heq).symm
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne_key]; rfl

/-! ### Attack environments, call budgets, and real-world execution identities -/

section Environments

variable {Param KeyState ClientState BlindedMsg RespMsg : Type}

/-- Standalone extraction game checking whether `simExtract` recovers `x` under metadata `info`. -/
@[expose] noncomputable def extractedGame
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainPOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (info x : List Bool) : Game :=
  ProbComp.eval do
    let p ← scheme.gen κ
    let (m₁, _) ← scheme.blind κ p info x
    let xExt ← simExtract outBits S₁ κ p info m₁
    return decide (xExt = some x)

/-- Honest environment (`C = empty`) comparing client `1`'s `poll` against `serverEval info x`. -/
@[expose] def honestPOPRFEnv (info x : List Bool) :
    Environment 2 POPRFInput (POPRFOutput Param)
      (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)) := fun _ _ => do
  let _ ← queryParty 0 (.allow info); let _ ← queryParty 1 (.eval info x)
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

/-- Corrupted-client environment (`C = {1}`) testing one `info` ticket against `serverEval`. -/
@[expose] def corruptClientEnv
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (info x : List Bool) :
    Environment 2 POPRFInput (POPRFOutput Param)
      (RoutedNetQ 2 POPRFInput (PlainPOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (POPRFOutput Param) (PlainPOPRFNetR BlindedMsg RespMsg)) := fun κ _ => do
  match ← queryParty 0 .params with
  | some (.params p) =>
    let _ ← queryParty 0 (.allow info)
    let (m₁, st₁) ← ProbOracleComp.sample (scheme.blind κ p info x)
    let _ ← queryAdv (.inr (.deliverToServer info m₁))
    match ← queryAdv (.inr .readResponse) with
    | .inr (.responseMsg (some m₂)) =>
      match ← ProbOracleComp.sample (scheme.finalize κ p st₁ m₂) with
      | some v =>
        match ← queryParty 0 (.serverEval info x) with
        | some (.value vs) => return decide (v = vs)
        | _ => return false
      | none => return false
    | _ => return false
  | _ => return false

/-- Corrupted-server environment (`C = {0}`) running `simExtract` on the posted request and
testing `= some x`. -/
@[expose] def corruptServerEnv (outBits : ℕ → ℕ)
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

/-- `honestPOPRFEnv info x kappa z` makes at most `8` total calls. -/
theorem isQueryBounded_honestPOPRFEnv (info x : List Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (honestPOPRFEnv (Param := Param)
      (BlindedMsg := BlindedMsg) (RespMsg := RespMsg) info x κ z) 8 := by
  simp only [honestPOPRFEnv]
  rw [show (8 : ℕ) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) from rfl]
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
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

/-- If `blind` and `finalize` have budgets `pB`, `pF`, `corruptClientEnv` makes `<= pB+pF+5`. -/
theorem isQueryBounded_corruptClientEnv
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {κ pB pF : ℕ} {info x : List Bool}
    (hB : ∀ p, (scheme.blind κ p info x).IsQueryBounded pB)
    (hF : ∀ p st r, (scheme.finalize κ p st r).IsQueryBounded pF) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptClientEnv scheme info x κ z) (pB + pF + 5) := by
  simp only [corruptClientEnv]
  have hbud : pB + pF + 5 = 1 + (1 + (pB + (1 + (1 + (pF + 1))))) := by omega
  rw [hbud]
  refine (OracleComp.IsCostBounded.query _).bind fun pOpt => ?_
  rcases pOpt with _ | (p | _ | _)
  case some.params =>
    refine (OracleComp.IsCostBounded.query _).bind fun _ =>
      (Machine.isQueryBounded_sample (hB p)).bind fun ⟨_, st₁⟩ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun r₂ => ?_
    rcases r₂ with _ | (_ | _ | (_ | m₂) | _)
    case inr.responseMsg.some =>
      refine (Machine.isQueryBounded_sample (hF p st₁ m₂)).bind fun y => ?_
      cases y with
      | none => exact .pure _ _
      | some _ =>
        rw [show (1 : ℕ) = 1 + 0 from rfl]
        refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
          (Sum.inr (Sum.inl ((0 : Fin 2), POPRFInput.serverEval info x)))).bind fun ys => ?_
        rcases ys with _ | (_ | _ | _) <;> exact .pure _ 0
    all_goals exact .pure _ _
  all_goals exact .pure _ _

/-- Polynomial call budget `pB + pF + 5` for `corruptClientEnv`. -/
theorem corruptClientEnv_polyBounded
    {scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {pB pF : Polynomial ℕ}
    (hB : ∀ κ p info x, (scheme.blind κ p info x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (info x : List Bool) :
    (corruptClientEnv scheme info x).PolyBounded (pB + pF + 5) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
    isQueryBounded_corruptClientEnv (fun p => hB κ p info x) (hF κ) z

/-- If `S1 kappa {1}` has budget `t`, `corruptServerEnv` makes `<= 5*t+3` calls. -/
theorem isQueryBounded_corruptServerEnv
    {outBits : ℕ → ℕ} {S₁ : PlainPOPRFSim Param BlindedMsg RespMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (info x : List Bool) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptServerEnv outBits S₁ info x κ z) (5 * t + 3) := by
  simp only [corruptServerEnv]
  have hbud : 5 * t + 3 = 1 + (1 + (1 + 5 * t)) := by omega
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

/-- Polynomial call budget `5 * pS + 3` for `corruptServerEnv`. -/
theorem corruptServerEnv_polyBounded
    {outBits : ℕ → ℕ} {S₁ : PlainPOPRFSim Param BlindedMsg RespMsg} {pS : Polynomial ℕ}
    (hS : ∀ κ, (S₁ κ {1}).IsBounded (pS.eval κ)) (info x : List Bool) :
    (corruptServerEnv outBits S₁ info x).PolyBounded (5 * pS + 3) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using
    isQueryBounded_corruptServerEnv (hS κ) info x z

/-- Honest execution (`C = empty`) equals `scheme.correctGame kappa info x`. -/
theorem eval_exec_honestPOPRFEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (honestPOPRFEnv info x) κ z).eval =
      scheme.correctGame κ info x := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, honestPOPRFEnv,
    PlainPOPRFScheme.correctGame, PlainPOPRFScheme.toProtocol, corruptRouter, routeNet,
    Finset.notMem_empty, ↓reduceIte, h10, StateT.run, bind_pure_comp, List.count_cons_self,
    List.count_nil, Nat.lt_succ_self, Option.isNone_none, Option.map_some, true_or]
  refine congrArg (PMF.bind _) (funext fun p => congrArg (PMF.bind _) (funext fun sk =>
    congrArg (PMF.bind _) (funext fun ⟨m₁, st₁⟩ => ?_)))
  dsimp only [PlainPOPRFScheme.toProtocol, corruptRouter, routeNet, StateT.run,
    Finset.notMem_empty, h10, ↓reduceIte]
  uc_norm [PlainPOPRFScheme.toProtocol, corruptRouter, routeNet, Finset.notMem_empty, h10,
    StateT.run, Option.map_some, Option.some.injEq, false_or, true_or, ↓reduceIte,
    List.count_cons_self, List.count_nil, Nat.lt_succ_self, Option.isNone_none, and_self,
    and_true, true_and, bind_pure_comp]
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
theorem eval_exec_real_corruptClientEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainPOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (info x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) {1}
      (corruptClientEnv scheme info x) κ z).eval = scheme.correctGame κ info x := by
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h11 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, corruptClientEnv,
    PlainPOPRFScheme.correctGame, PlainPOPRFScheme.toProtocol, corruptRouter, routeNet,
    h01, h11, ↓reduceIte, StateT.run, bind_pure_comp, List.count_cons_self, List.count_nil,
    Nat.lt_succ_self, Option.isNone_none, true_or]
  refine congrArg (PMF.bind _) (funext fun p => congrArg (PMF.bind _) (funext fun sk =>
    congrArg (PMF.bind _) (funext fun ⟨m₁, st₁⟩ => ?_)))
  dsimp only [PlainPOPRFScheme.toProtocol, corruptRouter, routeNet, StateT.run, h01, h11,
    ↓reduceIte]
  uc_norm [PlainPOPRFScheme.toProtocol, corruptRouter, routeNet, h01, h11, StateT.run,
    ↓reduceIte, List.count_cons_self, List.count_nil, Nat.lt_succ_self, Option.isNone_none,
    true_or, and_self, and_true, true_and, bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun m₂ => congrArg (PMF.bind _) (funext fun y => ?_))
  cases y with
  | none =>
    simp only [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]
  | some v =>
    uc_norm [PlainPOPRFScheme.toProtocol, corruptRouter, routeNet, h01, h11, StateT.run,
      ↓reduceIte, bind_pure_comp]

/-- Real execution (`C = {0}`) of `corruptServerEnv outBits S1 info x` with `dummyAdversary` equals
`extractedGame scheme outBits S1 kappa info x`. -/
theorem eval_exec_real_corruptServerEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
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
