/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.OPRF.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Straight-Line Extractor, Attack Environments, and Real-World Execution Identities

This module defines the straight-line extractor `simExtract` derived from a `C = {1}` simulator
for `PlainOPRFScheme`, proves its single-ticket invariant against `foprf`, defines the attack
environments `honestOPRFEnv`, `corruptClientEnv`, and `corruptServerEnv` along with their query
budgets, and establishes the real-world execution identities.

## Main definitions

* `extractedInput`, `simExtractRaw`, `simExtract`, `extractedGame`, `honestOPRFEnv`,
  `corruptClientEnv`, `corruptServerExtract`, `corruptServerEnv`: straight-line extractor and
  attack environments in namespace `Cslib.Crypto.Protocols.UC.OPRF`.

## Main results

* `isQueryBounded_simExtractRaw`, `isQueryBounded_simExtract`, `isQueryBounded_honestOPRFEnv`,
  `honestOPRFEnv_isExtQueryBounded`, `isQueryBounded_corruptClientEnv`,
  `corruptClientEnv_polyBounded`, `corruptClientEnv_isExtQueryBounded`,
  `isQueryBounded_corruptServerEnv`, `corruptServerEnv_polyBounded`,
  `corruptServerEnv_isExtQueryBounded`.
* `eval_exec_honestOPRFEnv`, `eval_exec_real_corruptClientEnv`,
  `eval_exec_real_corruptServerEnv`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Polynomial Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Straight-line extraction and single-ticket invariant (`C = {1}`) -/

private def foprfExtractInitState {Param : Type} (κ : ℕ) (param : Param) : OPRFState Param :=
  { secParam := κ, param := param, serverCorrupt := false, clientCorrupt := true,
    allowed := 1, used := 0, pending := none, ready := none, table := [] }

/-- Candidate extracted client input from `foprf`'s single-entry table (`C = {1}`). -/
@[expose] def extractedInput {Param : Type} (s : OPRFState Param) : Option (List Bool) :=
  s.table.head?.map fun ((_, inp), _) => inp

/-- Run `S1` on `deliverToServer m1` and `readResponse` against `foprfExtractInitState`. -/
def simExtractRaw {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (m₁ : BlindedMsg) :
    ProbComp (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg) ×
      OPRFState Param) := do
  let st₀ ← (S₁ κ {1}).init
  let ((_, st₁), s₁) ← Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2))
      ((foprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
      (liftNet (((S₁ κ {1}).handle (.inr (.deliverToServer m₁))).run st₀))
      (foprfExtractInitState κ param))
  let ((r₂, _), s₂) ← Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2))
      ((foprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
      (liftNet (((S₁ κ {1}).handle (.inr .readResponse)).run st₁)) s₁)
  return (r₂, s₂)

/-- Bind characterization of `simExtractRaw`. -/
theorem eval_simExtractRaw_bind {Param BlindedMsg RespMsg α : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (m₁ : BlindedMsg)
    (k : RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg) ×
      OPRFState Param → PMF α) :
    (simExtractRaw outBits S₁ κ param m₁).eval.bind k =
      (S₁ κ {1}).init.eval.bind fun st₀ =>
        (Machine.closeEval ((corruptRouter ({1} : Finset (Fin 2))
          ((foprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
          (liftNet (((S₁ κ {1}).handle (.inr (.deliverToServer m₁))).run st₀))
          { secParam := κ, param := param, serverCorrupt := false, clientCorrupt := true,
            allowed := 1 })).bind fun ⟨⟨_, st₁⟩, s₁⟩ =>
          (Machine.closeEval ((corruptRouter ({1} : Finset (Fin 2))
            ((foprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
            (liftNet (((S₁ κ {1}).handle (.inr .readResponse)).run st₁))
            s₁)).bind fun ⟨⟨r₂, _⟩, s₂⟩ => k (r₂, s₂) := by
  simp only [simExtractRaw, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, Machine.closeEval]; rfl

/-- Straight-line extractor derived from `S1` for `C = {1}`. -/
@[expose] def simExtract {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (m₁ : BlindedMsg) : ProbComp (Option (List Bool)) :=
  (fun x => extractedInput x.2) <$> simExtractRaw outBits S₁ κ param m₁

/-- If `S1 kappa {1}` has budget `t`, `simExtractRaw` makes at most `5 * t` queries. -/
theorem isQueryBounded_simExtractRaw {Param BlindedMsg RespMsg : Type}
    {outBits : ℕ → ℕ} {S₁ : PlainOPRFSim Param BlindedMsg RespMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (param : Param) (m₁ : BlindedMsg) :
    (simExtractRaw outBits S₁ κ param m₁).IsQueryBounded (5 * t) := by
  have hrun : ∀ q st s,
      (Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2))
          ((foprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
          (liftNet (((S₁ κ {1}).handle q).run st)) s)).IsQueryBounded (2 * t) := fun q st s =>
    (Machine.isQueryBounded_closeProgram
      (Machine.isQueryBounded_runFrom (corruptRouter_foprf_isBounded param outBits κ {1})
        (Machine.isQueryBounded_liftRightProgram _ (hS.2 q st)) s)).mono
      (by rw [Nat.mul_comm])
  exact (hS.1.bind fun st₀ => (hrun _ st₀ _).bind fun ⟨⟨_, st₁⟩, s₁⟩ =>
    (hrun _ st₁ s₁).bind_pure).mono (by omega)

/-- If `S1 kappa {1}` has budget `t`, `simExtract` makes at most `5 * t` queries. -/
theorem isQueryBounded_simExtract {Param BlindedMsg RespMsg : Type}
    {outBits : ℕ → ℕ} {S₁ : PlainOPRFSim Param BlindedMsg RespMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (param : Param) (m₁ : BlindedMsg) :
    (simExtract outBits S₁ κ param m₁).IsQueryBounded (5 * t) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_simExtractRaw hS param m₁)

private def SingleTicketInv {Param : Type} (κ : ℕ) (s : OPRFState Param) : Prop :=
  s.secParam = κ ∧ s.serverCorrupt = false ∧ s.clientCorrupt = true ∧
    s.allowed = 1 ∧ s.used ≤ 1 ∧ s.pending = none ∧ s.ready = none ∧
    s.table.length ≤ s.used

private theorem singleTicketInv_step {Param : Type} (outBits : ℕ → ℕ) (κ : ℕ) (param : Param)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput OPRFBackQ) (s₁ : OPRFState Param)
    (hq : match q with | .inl _ => False | .inr _ => True) (y : _ × OPRFState Param)
    (hy : y ∈ (Machine.closeEval (((corruptRouter {1}
      ((foprf (fun _ => pure param) outBits).toProtocol κ {1})).handle q).run s₁)).support)
    (hs1 : SingleTicketInv κ s₁) : SingleTicketInv κ y.2 := by
  rcases q with _ | (⟨i, x⟩ | bq)
  · exact hq.elim
  · by_cases hi : i = 1
    · subst hi
      have hm1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := Finset.mem_singleton_self 1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [corruptRouter, routeNet, hm1, ↓reduceIte, IdealFunctionality.toProtocol, foprf,
        StateT.run_map, Machine.closeEval_map] at hy
      dsimp only [StateT.run] at hy; rw [Machine.closeEval_sample] at hy
      rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨⟨_, _⟩, hs2, rfl⟩
      rcases hs1 with ⟨hsec, hsc, hcc, hall, hus, hpend, hred, hlen⟩
      simp only [foprfOnInput, h10, ↓reduceIte, hcc, hsc, Bool.not_false, hall, hred,
        Option.map_none] at hs2
      cases x
      case eval inp =>
        split_ifs at hs2 with hlt
        · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs2
          rcases hs2 with ⟨⟨_, _⟩, hmem, hpure⟩
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpure
          rcases Prod.mk.inj hpure with ⟨_, rfl⟩
          dsimp only [evalTable] at hmem
          rcases evalRandomOracleOn_mem_support _ _ _ _ (none, inp) _ rfl hmem with
            ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact ⟨hsec, rfl, rfl, rfl, Nat.succ_le_of_lt hlt.2, hpend, rfl,
              Nat.le_succ_of_le hlen⟩
          · exact ⟨hsec, rfl, rfl, rfl, Nat.succ_le_of_lt hlt.2, hpend, rfl,
              Nat.succ_le_succ hlen⟩
        · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs2
          rcases Prod.mk.inj hs2 with ⟨_, rfl⟩
          exact ⟨hsec, hsc, hcc, hall, hus, hpend, hred, hlen⟩
      all_goals
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs2
        rcases Prod.mk.inj hs2 with ⟨_, rfl⟩
        exact ⟨hsec, hsc, hcc, hall, hus, hpend, hred, hlen⟩
    · have hni : i ∉ ({1} : Finset (Fin 2)) := by simp [hi]
      simp only [corruptRouter, routeNet, hni, ↓reduceIte] at hy
      change y ∈ (Machine.closeEval (pure (Sum.inl none, s₁))).support at hy
      rw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hy
      rw [congrArg Prod.snd hy]; exact hs1
  · simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, foprf,
      StateT.run_map, Machine.closeEval_map] at hy
    dsimp only [StateT.run] at hy; rw [Machine.closeEval_sample] at hy
    rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨⟨_, _⟩, hs2, rfl⟩
    rcases hs1 with ⟨hsec, hsc, hcc, hall, hus, hpend, hred, hlen⟩
    cases bq <;> simp only [foprfOnBackdoor, hpend, hsc, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs2 <;>
      rcases Prod.mk.inj hs2 with ⟨_, rfl⟩ <;> exact ⟨hsec, hsc, hcc, hall, hus, hpend, hred, hlen⟩

private theorem queriesSatisfy_liftNet {Param α : Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 OPRFInput OPRFBackQ)
      (RoutedNetR (OPRFOutput Param) (OPRFBackR Param))) α) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True)
        (fun q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput OPRFBackQ =>
          match q with | .inl _ => False | .inr _ => True))
      (liftNet (n := 2) (In := OPRFInput) (Out := OPRFOutput Param) prog) := by
  induction prog using OracleComp.induction with
  | pure _ => exact OracleComp.QueriesSatisfy.pure _
  | query_bind q _ ih =>
    rcases q with _ | _ <;>
      exact OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query trivial) ih

private theorem simExtractRaw_mem_support_inv {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (m₁ : BlindedMsg)
    {r₂ : RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg)}
    {s₂ : OPRFState Param}
    (h : (r₂, s₂) ∈ (simExtractRaw outBits S₁ κ param m₁).eval.support) :
    SingleTicketInv κ s₂ := by
  let isNet : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput OPRFBackQ → Prop :=
    fun q => match q with | .inl _ => False | .inr _ => True
  have hrun : ∀ {α : Type} (prog : ProbOracleComp (netSpec _ _) α) (s₀ : OPRFState Param)
      {x : α × OPRFState Param}, SingleTicketInv κ s₀ →
      x ∈ (Machine.closeEval ((corruptRouter ({1} : Finset (Fin 2))
        ((foprf (fun _ => pure param) outBits).toProtocol κ {1})).runFrom
        (liftNet prog) s₀)).support → SingleTicketInv κ x.2 := fun prog s₀ _ hs₀ hx =>
    Machine.mem_support_closeEval_runFrom_invariant
      (corruptRouter ({1} : Finset (Fin 2))
        ((foprf (fun _ => pure param) outBits).toProtocol κ {1}))
      isNet (fun a b => SingleTicketInv κ a → SingleTicketInv κ b)
      (fun _ h => h) (fun h1 h2 ha => h2 (h1 ha)) (liftNet prog)
      (queriesSatisfy_liftNet prog) s₀ hx
      (fun q s₁ {y} hq hy => singleTicketInv_step outBits κ param q s₁ hq y hy) hs₀
  have h0 : SingleTicketInv κ (foprfExtractInitState κ param) :=
    ⟨rfl, rfl, rfl, rfl, by simp [foprfExtractInitState], rfl, rfl,
      by simp [foprfExtractInitState]⟩
  simp only [simExtractRaw, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  rcases h with ⟨st₀, _, ⟨⟨_, st₁⟩, s₁⟩, hs1, ⟨⟨_, _⟩, s₂'⟩, hs2, heq⟩
  rcases Prod.mk.inj heq with ⟨_, rfl⟩
  exact hrun _ s₁ (hrun _ _ h0 hs1) hs2

/-- Every state in the support of `simExtractRaw` preserves `secParam = kappa` and leaves
`(none, x)` uncached whenever `extractedInput s2 != some x`. -/
theorem simExtractRaw_mem_support_spec {Param BlindedMsg RespMsg : Type}
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (param : Param) (m₁ : BlindedMsg)
    {r₂ : RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg)}
    {s₂ : OPRFState Param}
    (h : (r₂, s₂) ∈ (simExtractRaw outBits S₁ κ param m₁).eval.support) (x : List Bool) :
    s₂.secParam = κ ∧ (extractedInput s₂ ≠ some x → s₂.table.lookup (none, x) = none) := by
  have hinv := simExtractRaw_mem_support_inv outBits S₁ κ param m₁ h
  refine ⟨hinv.1, fun hne => ?_⟩
  rcases hinv with ⟨_, _, _, _, hus, _, _, hlen⟩
  cases ht : s₂.table with
  | nil => rfl
  | cons e es =>
    have hes : es = [] := List.eq_nil_of_length_eq_zero (by simp [ht] at hlen; omega)
    subst hes
    cases e with
    | mk k _ =>
      have h2 : k.snd ≠ x := fun heq => hne (by simp [extractedInput, ht, heq])
      have hne_key : (none, x) ≠ k := fun heq => h2 (congrArg Prod.snd heq).symm
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne_key]; rfl

/-! ### Attack environments, call budgets, and real-world execution identities -/

section Environments

variable {Param KeyState ClientState BlindedMsg RespMsg : Type}

/-- Standalone extraction game checking whether `simExtract` recovers `x`. -/
@[expose] noncomputable def extractedGame
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (κ : ℕ) (x : List Bool) : Game :=
  ProbComp.eval do
    let p ← scheme.gen κ
    let (m₁, _) ← scheme.blind κ p x
    let xExt ← simExtract outBits S₁ κ p m₁
    return decide (xExt = some x)

/-- Honest environment (`C = empty`) comparing client `1`'s `poll` against `serverEval x`. -/
@[expose] def honestOPRFEnv (x : List Bool) :
    Environment 2 OPRFInput (OPRFOutput Param)
      (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg)) := fun _ _ => do
  let _ ← queryParty 0 .allow; let _ ← queryParty 1 (.eval x)
  match ← queryAdv (.inr .readBlinded) with
  | .inr (.blindedMsg (some m₁)) =>
    let _ ← queryAdv (.inr (.deliverToServer m₁))
    match ← queryAdv (.inr .readResponse) with
    | .inr (.responseMsg (some m₂)) =>
      let _ ← queryAdv (.inr (.deliverToClient m₂))
      match ← queryParty 1 .poll, ← queryParty 0 (.serverEval x) with
      | some (.value v), some (.value vs) => return decide (v = vs)
      | _, _ => return false
    | _ => return false
  | _ => return false

/-- Corrupted-client environment (`C = {1}`) testing one ticket against `serverEval x`. -/
@[expose] def corruptClientEnv
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg) (x : List Bool) :
    Environment 2 OPRFInput (OPRFOutput Param)
      (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg)) := fun κ _ => do
  match ← queryParty 0 .params with
  | some (.params p) =>
    let _ ← queryParty 0 .allow
    let (m₁, st₁) ← ProbOracleComp.sample (scheme.blind κ p x)
    let _ ← queryAdv (.inr (.deliverToServer m₁))
    match ← queryAdv (.inr .readResponse) with
    | .inr (.responseMsg (some m₂)) =>
      match ← ProbOracleComp.sample (scheme.finalize κ p st₁ m₂) with
      | some v =>
        match ← queryParty 0 (.serverEval x) with
        | some (.value vs) => return decide (v = vs)
        | _ => return false
      | none => return false
    | _ => return false
  | _ => return false

/-- Corrupted-server extraction program (`C = {0}`) querying `eval xIn` and running
`simExtract` on the resulting blinded message. -/
@[expose] def corruptServerExtract (outBits : ℕ → ℕ)
    (S₁ : PlainOPRFSim Param BlindedMsg RespMsg) (xIn : List Bool) (κ : ℕ) :
    ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param)
      (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg)))
      (Option (List Bool)) := do
  match ← queryParty 1 .params with
  | some (.params p) =>
    let _ ← queryParty 1 (.eval xIn)
    match ← queryAdv (.inr .readBlinded) with
    | .inr (.blindedMsg (some m₁)) => ProbOracleComp.sample (simExtract outBits S₁ κ p m₁)
    | _ => return none
  | _ => return none

/-- Corrupted-server environment (`C = {0}`) running `simExtract` on `m1` and testing `= some x`. -/
@[expose] def corruptServerEnv (outBits : ℕ → ℕ)
    (S₁ : PlainOPRFSim Param BlindedMsg RespMsg) (x : List Bool) :
    Environment 2 OPRFInput (OPRFOutput Param)
      (RoutedNetQ 2 OPRFInput (PlainOPRFNetQ BlindedMsg RespMsg))
      (RoutedNetR (OPRFOutput Param) (PlainOPRFNetR BlindedMsg RespMsg)) := fun κ _ => do
  let xExt ← corruptServerExtract outBits S₁ x κ
  return decide (xExt = some x)

/-- `honestOPRFEnv x kappa z` makes at most `8` total calls. -/
theorem isQueryBounded_honestOPRFEnv (x : List Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (honestOPRFEnv (Param := Param)
      (BlindedMsg := BlindedMsg) (RespMsg := RespMsg) x κ z) 8 := by
  simp only [honestOPRFEnv]
  rw [show (8 : ℕ) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) from rfl]
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun r₁ => ?_
  rcases r₁ with _ | ((_ | m₁) | _ | _)
  · exact .pure _ _
  · exact .pure _ _
  · refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun r₂ => ?_
    rcases r₂ with _ | (_ | (_ | m₂) | _)
    · exact .pure _ _
    · exact .pure _ _
    · exact .pure _ _
    · refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun y =>
          (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun ys => ?_
      rcases y with _ | (_ | _) <;> rcases ys with _ | (_ | _) <;> exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _

/-- `honestOPRFEnv x kappa z` makes at most `8` external queries. -/
theorem honestOPRFEnv_isExtQueryBounded (x : List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (honestOPRFEnv (Param := Param)
      (BlindedMsg := BlindedMsg) (RespMsg := RespMsg) x κ z) 8 :=
  (isQueryBounded_honestOPRFEnv x κ z).of_le fun q => by cases q <;> simp

/-- If `blind` and `finalize` have budgets `pB`, `pF`, `corruptClientEnv` makes `<= pB+pF+5`. -/
theorem isQueryBounded_corruptClientEnv
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {κ pB pF : ℕ} {x : List Bool}
    (hB : ∀ p, (scheme.blind κ p x).IsQueryBounded pB)
    (hF : ∀ p st r, (scheme.finalize κ p st r).IsQueryBounded pF) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptClientEnv scheme x κ z) (pB + pF + 5) := by
  simp only [corruptClientEnv]
  have hbud : pB + pF + 5 = 1 + (1 + (pB + (1 + (1 + (pF + 1))))) := by omega
  rw [hbud]
  refine (OracleComp.IsCostBounded.query _).bind fun pOpt => ?_
  cases pOpt with
  | none => exact .pure _ _
  | some o => cases o with
    | value _ => exact .pure _ _
    | params p =>
      refine (OracleComp.IsCostBounded.query _).bind fun _ =>
        (Machine.isQueryBounded_sample (hB p)).bind fun ⟨_, st₁⟩ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun r₂ => ?_
      rcases r₂ with _ | (_ | (_ | m₂) | _) <;>
        first
        | exact .pure _ _
        | (refine (Machine.isQueryBounded_sample (hF p st₁ m₂)).bind fun y => ?_
           cases y with
           | none => exact .pure _ _
           | some _ =>
             rw [show (1 : ℕ) = 1 + 0 from rfl]
             refine (OracleComp.IsCostBounded.query (cost := fun _ => 1)
               (Sum.inr (Sum.inl ((0 : Fin 2), OPRFInput.serverEval x)))).bind fun ys => ?_
             rcases ys with _ | (_ | _) <;> exact .pure _ 0)

/-- Polynomial call budget `pB + pF + 5` for `corruptClientEnv`. -/
theorem corruptClientEnv_polyBounded
    {scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg}
    {pB pF : Polynomial ℕ}
    (hB : ∀ κ p x, (scheme.blind κ p x).IsQueryBounded (pB.eval κ))
    (hF : ∀ κ p st r, (scheme.finalize κ p st r).IsQueryBounded (pF.eval κ))
    (x : List Bool) :
    (corruptClientEnv scheme x).PolyBounded (pB + pF + 5) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
    isQueryBounded_corruptClientEnv (fun p => hB κ p x) (hF κ) z

/-- `corruptClientEnv scheme x kappa z` makes at most `5` external queries, independent of
`scheme.blind` and `scheme.finalize` coin budgets. -/
theorem corruptClientEnv_isExtQueryBounded
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (x : List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptClientEnv scheme x κ z) 5 := by
  simp only [corruptClientEnv]
  rw [show (5 : ℕ) = 1 + 4 from rfl]
  refine (ProbOracleComp.IsQueryBounded.query _).bind fun pOpt => ?_
  cases pOpt with
  | none => exact .pure _ 4
  | some o => cases o with
    | value _ => exact .pure _ 4
    | params p =>
      rw [show (4 : ℕ) = 1 + (0 + (1 + (1 + 1))) from rfl]
      refine (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.sample _).bind fun ⟨_, st₁⟩ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            (ProbOracleComp.IsQueryBounded.query _).bind fun r₂ => ?_
      rcases r₂ with _ | (_ | (_ | m₂) | _)
      case inr.responseMsg.some =>
        rw [show (1 : ℕ) = 0 + 1 from rfl]
        refine (ProbOracleComp.IsQueryBounded.sample _).bind fun y => ?_
        cases y with
        | none => exact .pure _ 1
        | some _ =>
          rw [show (1 : ℕ) = 1 + 0 from rfl]
          refine (ProbOracleComp.IsQueryBounded.query _).bind fun ys => ?_
          rcases ys with _ | (_ | _) <;> exact .pure _ 0
      all_goals exact .pure _ 1

/-- If `S1 kappa {1}` has budget `t`, `corruptServerEnv` makes `<= 5*t+3` calls. -/
theorem isQueryBounded_corruptServerEnv
    {outBits : ℕ → ℕ} {S₁ : PlainOPRFSim Param BlindedMsg RespMsg} {κ t : ℕ}
    (hS : (S₁ κ {1}).IsBounded t) (x : List Bool) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptServerEnv outBits S₁ x κ z) (5 * t + 3) := by
  simp only [corruptServerEnv, corruptServerExtract, bind_pure_comp,
    OracleComp.isCostBounded_map_iff]
  have hbud : 5 * t + 3 = 1 + (1 + (1 + 5 * t)) := by omega
  rw [hbud]
  refine (OracleComp.IsCostBounded.query _).bind fun pOpt => ?_
  rcases pOpt with _ | (p | _)
  · exact .pure _ _
  · refine (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun r₁ => ?_
    rcases r₁ with _ | ((_ | m₁) | _ | _)
    case inr.blindedMsg.some =>
      exact Machine.isQueryBounded_sample (isQueryBounded_simExtract hS p m₁)
    all_goals exact .pure _ _
  · exact .pure _ _

/-- `corruptServerEnv outBits S1 x kappa z` makes at most `3` external queries, independent of `S1`.
-/
theorem corruptServerEnv_isExtQueryBounded
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (x : List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptServerEnv outBits S₁ x κ z) 3 := by
  simp only [corruptServerEnv, corruptServerExtract, bind_pure_comp,
    OracleComp.isCostBounded_map_iff]
  rw [show (3 : ℕ) = 1 + 2 from rfl]
  refine (ProbOracleComp.IsQueryBounded.query _).bind fun pOpt => ?_
  rcases pOpt with _ | (p | _)
  · exact .pure _ 2
  · change OracleComp.IsCostBounded _ _ (1 + (1 + 0))
    refine (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun r₁ => ?_
    rcases r₁ with _ | ((_ | m₁) | _ | _)
    case inr.blindedMsg.some => exact ProbOracleComp.IsQueryBounded.sample _
    all_goals exact .pure _ 0
  · exact .pure _ 2

/-- Polynomial call budget `5 * pS + 3` for `corruptServerEnv`. -/
theorem corruptServerEnv_polyBounded
    {outBits : ℕ → ℕ} {S₁ : PlainOPRFSim Param BlindedMsg RespMsg} {pS : Polynomial ℕ}
    (hS : ∀ κ, (S₁ κ {1}).IsBounded (pS.eval κ)) (x : List Bool) :
    (corruptServerEnv outBits S₁ x).PolyBounded (5 * pS + 3) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using
    isQueryBounded_corruptServerEnv (hS κ) x z

/-- Honest execution (`C = empty`) equals `scheme.correctGame kappa x`. -/
theorem eval_exec_honestOPRFEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (honestOPRFEnv x) κ z).eval =
      scheme.correctGame κ x := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, honestOPRFEnv,
    PlainOPRFScheme.correctGame, PlainOPRFScheme.toProtocol, corruptRouter, routeNet,
    Finset.notMem_empty, ↓reduceIte, h10, StateT.run, bind_pure_comp, Nat.lt_succ_self,
    Option.isNone_none, Option.map_some, true_or]
  refine congrArg (PMF.bind _) (funext fun p => congrArg (PMF.bind _) (funext fun sk =>
    congrArg (PMF.bind _) (funext fun ⟨m₁, st₁⟩ => ?_)))
  dsimp only [PlainOPRFScheme.toProtocol, corruptRouter, routeNet, StateT.run,
    Finset.notMem_empty, h10, ↓reduceIte]
  uc_norm [PlainOPRFScheme.toProtocol, corruptRouter, routeNet, Finset.notMem_empty, h10,
    StateT.run, Option.map_some, Option.some.injEq, false_or, true_or, ↓reduceIte,
    Nat.lt_succ_self, Option.isNone_none, and_self, and_true, true_and, bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun m₂ => congrArg (PMF.bind _) (funext fun y => ?_))
  cases y with
  | none =>
    simp only [Option.map_none, Machine.runFrom_pure, Machine.closeProgram_pure,
      ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
  | some v =>
    simp only [Option.map_some]
    uc_norm [PlainOPRFScheme.toProtocol, corruptRouter, routeNet, Finset.notMem_empty, h10,
      StateT.run, ↓reduceIte, bind_pure_comp]

/-- Real execution (`C = {1}`) of `corruptClientEnv` equals `scheme.correctGame kappa x`. -/
theorem eval_exec_real_corruptClientEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) {1} (corruptClientEnv scheme x) κ z).eval =
      scheme.correctGame κ x := by
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h11 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, corruptClientEnv,
    PlainOPRFScheme.correctGame, PlainOPRFScheme.toProtocol, corruptRouter, routeNet,
    h01, h11, ↓reduceIte, StateT.run, bind_pure_comp, Nat.lt_succ_self, Option.isNone_none,
    true_or]
  refine congrArg (PMF.bind _) (funext fun p => congrArg (PMF.bind _) (funext fun sk =>
    congrArg (PMF.bind _) (funext fun ⟨m₁, st₁⟩ => ?_)))
  dsimp only [PlainOPRFScheme.toProtocol, corruptRouter, routeNet, StateT.run, h01, h11, ↓reduceIte]
  uc_norm [PlainOPRFScheme.toProtocol, corruptRouter, routeNet, h01, h11, StateT.run,
    ↓reduceIte, Nat.lt_succ_self, Option.isNone_none, true_or, and_self, and_true, true_and,
    bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun m₂ => congrArg (PMF.bind _) (funext fun y => ?_))
  cases y with
  | none =>
    simp only [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]
  | some v =>
    uc_norm [PlainOPRFScheme.toProtocol, corruptRouter, routeNet, h01, h11, StateT.run,
      ↓reduceIte, bind_pure_comp]

/-- Real execution (`C = {0}`) of `corruptServerEnv outBits S1 x` with `dummyAdversary` equals
`extractedGame scheme outBits S1 kappa x`. -/
theorem eval_exec_real_corruptServerEnv [DecidableEq BlindedMsg] [DecidableEq RespMsg]
    (scheme : PlainOPRFScheme Param KeyState ClientState BlindedMsg RespMsg)
    (outBits : ℕ → ℕ) (S₁ : PlainOPRFSim Param BlindedMsg RespMsg)
    (x : List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) {0}
      (corruptServerEnv outBits S₁ x) κ z).eval =
      extractedGame scheme outBits S₁ κ x := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h1n0 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, corruptServerEnv,
    corruptServerExtract, extractedGame, PlainOPRFScheme.toProtocol, corruptRouter, routeNet,
    h10, h1n0, ↓reduceIte, StateT.run, bind_pure_comp, Option.map_some, PMF.bind_const]
  refine congrArg (PMF.bind _) (funext fun _ => ?_)
  refine Eq.trans (congrArg (PMF.bind _) (funext fun _ => ?_)) (PMF.bind_const _ _)
  rfl

end Environments

end Cslib.Crypto.Protocols.UC.OPRF
