/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.VOPRF
public import CslibFrontier.Languages.Probabilistic.RandomOracle.LazyRO
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete Security, Consistency, and Guessing Bounds for `fvoprf`

Original library characterizations (no cited theorem) over `Game.SuccWithin` and
`Game.IndistinguishableWithin` for the ideal two-party verifiable oblivious pseudorandom function
functionality `fvoprf gen outBits` (`CslibFrontier/Crypto/Protocols/UC/Functionality/VOPRF.lean`),
in the static-corruption, call-bounded, pull-port UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`:

1. **Ticket conservation (`fvoprf_ticketConservation_succWithin`):** no `(Z, A)` under any static
   corruption set `C : Finset (Fin 2)` can violate `s.used ≤ s.allowed` in
   `voprfTicketViolationGame` (error `0`).
2. **Honest-table isolation (`fvoprf_honestTable_succWithin`):** when `0 ∉ C`, no adversarial key
   `(some pk, x)` ever enters `table` in `voprfHonestTableViolationGame` (error `0`).
3. **Key-commitment consistency and non-equivocation (`fvoprf_consistency_succWithin`,
   `fvoprf_noEquivocation_succWithin`):** every ready honest-client output agrees with the unique
   committed key's PRF table (`voprfConsistencyViolationGame`), and in any two-stage execution
   (`voprfEquivocationGame`) a committed key never changes and two delivered outputs for the same
   input never disagree, even when `0 ∈ C` (error `0`).
4. **Client-input privacy (`fvoprf_clientPrivacy_indistinguishableWithin`):** for any `C`, `A`
   (even `0 ∈ C`), and `Z`, rewriting client-`1` `.eval x` via `mapVOPRFClientEvalEnv f` leaves
   the execution distribution unchanged (`eval_exec_fvoprf_mapVOPRFClientEvalEnv_eq`), given
   `VOPRFAvoidsPoll` when `1 ∉ C`. The `1 ∉ C` proof exports the decoupled lazy-RO `OraclePkg`
   bridge (`VOPRFCtrl`, `voprfToCtrl`, `voprfEraseCtrl`, `voprfStepIn`, `voprfStepBack`,
   `voprfRoutedPkg`, `voprfExecPkg`, `fvoprfOnInput_map_eager`, `fvoprfOnBackdoor_map_eager`,
   `execMachine_fvoprf_step_eager`, `voprfStep_lazy_erase`, `eval_voprfExecPkg_lazy_erase`,
   `eval_exec_fvoprf_eq_lazy`) built on `RandomOracle.roEagerPkg` / `roLazyPkg`
   (`eval_link_roEagerPkg_eq_roLazyPkg`) without requiring `Fintype`.
5. **Fresh-guess bound (`fvoprf_freshGuess_succWithin`):** no `(adv, A)` predicts a fresh
   `(key, y)` absent from `s.table` in `voprfFreshGuessGame` with probability exceeding
   `((2 : ℝ≥0) ^ outBits κ)⁻¹`, attained exactly by `voprfZeroGuessEnv`
   (`succProbability_voprfZeroGuessEnv_fvoprf`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal
  functionalities.
* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified).
* [S. Jarecki, A. Kiayias, H. Krawczyk, J. Xu, *Highly-Efficient and Composable Password-Protected
  Secret Sharing*][JareckiKiayiasKrawczykXu2016] (locator not verified).
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*][DavidsonFazHernandezSullivanWood2023], IRTF RFC 9497,
  Sections 3.1 and 3.3.2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal Cslib.OraclePkg

/-! ### Shared `execMachine` invariant lifting -/

private theorem mem_support_execMachine_fvoprf_init {Param Key AdvQ AdvR : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    {st₀ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (fvoprf gen outBits).toProtocol A κ C).init.eval.support) :
    ∃ p : Param, st₀.2 = {
      secParam := κ, param := p, committedKey := none,
      serverCorrupt := decide ((0 : Fin 2) ∈ C),
      clientCorrupt := decide ((1 : Fin 2) ∈ C) } := by
  let s : VOPRFState Param Key := st₀.2
  have hinit : s ∈ ((fvoprf gen outBits).init κ C).eval.support :=
    (mem_support_execMachine_init hst₀).2
  change s ∈ (ProbComp.eval (gen κ >>= fun p => pure {
    secParam := κ, param := p, committedKey := none,
    serverCorrupt := decide ((0 : Fin 2) ∈ C),
    clientCorrupt := decide ((1 : Fin 2) ∈ C) })).support at hinit
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hinit
  rcases hinit with ⟨p, _, hp⟩
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
  exact ⟨p, hp⟩

private theorem execMachine_fvoprf_inv {Param Key AdvQ AdvR α : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (P : VOPRFState Param Key → Prop)
    (hallow : ∀ s, P s → P { s with allowed := s.allowed + 1 })
    (huse : ∀ s, P s → s.used < s.allowed → P { s with used := s.used + 1 })
    (hpend : ∀ s inp, P s → P { s with pending := some inp, ready := none })
    (htab : ∀ s key y s', P s → (s.serverCorrupt = false → key.1 = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support → P s')
    (hreg : ∀ s pk, P s → s.committedKey = none → P { s with committedKey := some pk })
    (hdelCorrupt : ∀ s inp pk y s', P s → s.serverCorrupt = true → s.committedKey = some pk →
      (y, s') ∈ (evalTable outBits (some pk, inp) { s with pending := none }).eval.support →
      P { s' with ready := some { input := inp, value := y } })
    (hdelHonest : ∀ s inp pk y s', P s → s.serverCorrupt = false → s.committedKey = some pk →
      s.used < s.allowed →
      (y, s') ∈ (evalTable outBits (none, inp)
        { s with pending := none, used := s.used + 1 }).eval.support →
      P { s' with ready := some { input := inp, value := y } })
    (hoff : ∀ s pk inp y s', P s → s.serverCorrupt = true →
      (y, s') ∈ (evalTable outBits (some pk, inp) s).eval.support → P s')
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State} {a : α} (hs₀ : P st₀.2)
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fvoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    P st₁.2 := by
  refine execMachine_invariant_of_mem_support_runFrom (fvoprf gen outBits).toProtocol A κ C
    (fun s₁ s₂ => P s₁ → P s₂) (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
    (fun q₀ s r hr hs => ?_) prog st₀ hx hs₀
  rcases q₀ with ⟨i, inp⟩ | bq
  · have hr' : r ∈ (Machine.closeEval (ProbOracleComp.sample
      (fvoprfOnInput outBits i inp s))).support := hr
    rw [Machine.closeEval_sample] at hr'
    exact fvoprfOnInput_inv outBits P hallow huse hpend htab i inp s hs hr'
  · have hr' : r ∈ (Machine.closeEval (ProbOracleComp.sample
      (fvoprfOnBackdoor outBits bq s))).support := hr
    rw [Machine.closeEval_sample] at hr'
    exact fvoprfOnBackdoor_inv outBits P hreg hdelCorrupt hdelHonest hoff bq s hs hr'

private theorem evalTable_lookup_mono {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (key : Option Key × List Bool) (s : VOPRFState Param Key) {y : ℕ} {s' : VOPRFState Param Key}
    (h : (y, s') ∈ (evalTable outBits key s).eval.support) :
    s'.table.lookup key = some y ∧
      ∀ k v, s.table.lookup k = some v → s'.table.lookup k = some v := by
  rcases evalRandomOracleOn_mem_support _ _ _ _ key s rfl h with ⟨hlk, rfl⟩ | ⟨hlk, rfl⟩
  · exact ⟨hlk, fun _ _ hv => hv⟩
  · refine ⟨by simp, fun k v hv => ?_⟩
    have hne : k ≠ key := fun heq => by
      rw [heq, hlk] at hv
      cases hv
    simp [List.lookup_cons, beq_false_of_ne hne, hv]

private theorem evalTable_preserves_fields {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (P : VOPRFState Param Key → Prop) (htab : ∀ s tab', P s → P { s with table := tab' })
    (key : Option Key × List Bool) (s : VOPRFState Param Key) (y : ℕ) (s' : VOPRFState Param Key)
    (hs : P s) (hm : (y, s') ∈ (evalTable outBits key s).eval.support) : P s' :=
  (evalTable_mem_support outBits key s hm).elim fun _ heq => heq ▸ htab s _ hs

private theorem execMachine_fvoprf_const_fields {Param Key AdvQ AdvR α : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State} {a : α}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fvoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.clientCorrupt = st₀.2.clientCorrupt ∧ st₁.2.secParam = st₀.2.secParam := by
  let P (s : VOPRFState Param Key) : Prop :=
    s.clientCorrupt = st₀.2.clientCorrupt ∧ s.secParam = st₀.2.secParam
  have hT := evalTable_preserves_fields (Param := Param) (Key := Key) outBits P (fun _ _ h => h)
  exact execMachine_fvoprf_inv gen outBits A κ C P
    (fun _ h => h) (fun _ h _ => h) (fun _ _ h => h) (fun s k y s' h _ hm => hT k s y s' h hm)
    (fun _ _ h _ => h)
    (fun s inp pk y s' h _ _ hm => hT (some pk, inp) { s with pending := none } y s' h hm)
    (fun s inp _ y s' h _ _ _ hm =>
      hT (none, inp) { s with pending := none, used := s.used + 1 } y s' h hm)
    (fun s pk inp y s' h _ hm => hT (some pk, inp) s y s' h hm) prog ⟨rfl, rfl⟩ hx

private theorem execMachine_fvoprf_succWithin_zero {Param Key AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR → Prop)
    (bad : VOPRFState Param Key → Bool) (P : VOPRFState Param Key → Prop)
    (hinit : ∀ κ (s₀ : VOPRFState Param Key),
      s₀ ∈ ((fvoprf gen outBits).init κ C).eval.support → P s₀)
    (hpres : ∀ κ prog (st₀ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State),
      P st₀.2 → ∀ {a : Bool} {st₁ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State},
      (a, st₁) ∈ (Machine.closeEval
        ((execMachine (fvoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support → P st₁.2)
    (hbad : ∀ s, P s → bad s = false) :
    Game.SuccWithin (fun Z κ =>
      let M := execMachine (fvoprf gen outBits).toProtocol A κ C
      (Machine.closeProgram do
        let st₀ ← ProbOracleComp.sample M.init
        let (_, st₁) ← M.runFrom (Z κ z) st₀
        return bad st₁.2).eval) Within (fun _ _ => 0) := by
  intro κ _ Z _
  let M := execMachine (fvoprf gen outBits).toProtocol A κ C
  let g : Game := (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (_, st₁) ← M.runFrom (Z κ z) st₀
    return bad st₁.2).eval
  suffices hfalse : g = PMF.pure false by
    change Game.succProbability g ≤ 0
    simp [hfalse, Game.succProbability]
  rw [← PMF.map_id g, Probability.PMF.map_eq_pure_iff]
  intro b hb
  dsimp only [g] at hb
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hb
  rcases hb with ⟨st₀, hst₀, ⟨_, st₁⟩, hrun, hb'⟩
  rw [id_eq, hb', hbad st₁.2 (hpres κ (Z κ z) st₀
    (hinit κ st₀.2 (mem_support_execMachine_init hst₀).2) hrun)]

/-! ### 1. Unconditional `0`-error ticket conservation (`voprfTicketViolationGame`) -/

/-- Concrete UC ticket-conservation game: wins iff final state satisfies `allowed < used`. -/
@[expose] noncomputable def voprfTicketViolationGame {Param Key AdvQ AdvR : Type}
    (F : IdealFunctionality 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key))
    (used allowed : F.State → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine F.toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (_, st₁) ← M.runFrom (Z κ z) st₀
    return decide (allowed st₁.2 < used st₁.2)).eval

/-- `fvoprf_ticket_conservation` lifted along `execMachine (fvoprf gen outBits).toProtocol`. -/
theorem execMachine_fvoprf_ticket_conservation {Param Key AdvQ AdvR α : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) α)
    {st₀ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State} (hs₀ : st₀.2.TicketInv)
    {a : α} {st₁ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fvoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.TicketInv := by
  have hT := evalTable_preserves_fields (Param := Param) (Key := Key) outBits
    VOPRFState.TicketInv (fun _ _ h => h)
  exact execMachine_fvoprf_inv gen outBits A κ C VOPRFState.TicketInv
    (fun _ h => Nat.le_succ_of_le h) (fun _ _ hlt => Nat.succ_le_of_lt hlt) (fun _ _ h => h)
    (fun s key y s' ht _ hm => hT key s y s' ht hm) (fun _ _ h _ => h)
    (fun s inp pk y s' ht _ _ hm => hT (some pk, inp) { s with pending := none } y s' ht hm)
    (fun s inp _ y s' _ _ _ hlt hm =>
      hT (none, inp) { s with pending := none, used := s.used + 1 } y s' (Nat.succ_le_of_lt hlt) hm)
    (fun s pk inp y s' ht _ hm => hT (some pk, inp) s y s' ht hm) prog hs₀ hx

/-- **Unconditional `0`-error concrete ticket conservation** for `fvoprf gen outBits`. -/
theorem fvoprf_ticketConservation_succWithin {Param Key AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (voprfTicketViolationGame (fvoprf gen outBits) VOPRFState.used VOPRFState.allowed A C z)
      Within (fun _ _ => 0) :=
  execMachine_fvoprf_succWithin_zero gen outBits A C z Within
    (fun s => decide (s.allowed < s.used)) VOPRFState.TicketInv
    (fun κ _ h => (fvoprf_init_inv gen outBits κ C h).1)
    (fun κ prog _ hs₀ _ _ hx =>
      execMachine_fvoprf_ticket_conservation gen outBits A κ C prog hs₀ hx)
    (fun _ h => decide_eq_false (Nat.not_lt.mpr h))

/-! ### 2. Honest-table isolation, key-commitment consistency, and non-equivocation -/

/-- Concrete UC honest-table isolation game: wins iff `serverCorrupt = false` yet a corrupted-key
entry `(some _, _)` appears in `table`. -/
@[expose] noncomputable def voprfHonestTableViolationGame {Param Key AdvQ AdvR : Type}
    (F : IdealFunctionality 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key))
    (serverCorrupt : F.State → Bool) (table : F.State → List ((Option Key × List Bool) × ℕ))
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine F.toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (_, st₁) ← M.runFrom (Z κ z) st₀
    return !serverCorrupt st₁.2 && (table st₁.2).any fun ((tag, _), _) => tag.isSome).eval

/-- `fvoprf_honestTable_invariant` lifted along `execMachine (fvoprf gen outBits).toProtocol`. -/
theorem execMachine_fvoprf_honestTable_invariant {Param Key AdvQ AdvR α : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) α)
    {st₀ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State} (hs₀ : st₀.2.HonestTableInv)
    {a : α} {st₁ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fvoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.serverCorrupt = st₀.2.serverCorrupt ∧ st₁.2.HonestTableInv := by
  have htabStep : ∀ (s : VOPRFState Param Key) key y s',
      (s.serverCorrupt = st₀.2.serverCorrupt ∧ s.HonestTableInv) →
      (s.serverCorrupt = false → key.1 = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support →
      s'.serverCorrupt = st₀.2.serverCorrupt ∧ s'.HonestTableInv :=
    fun s key _ _ ⟨he, hh⟩ hk hm => by
      rcases evalRandomOracleOn_mem_support _ _ _ _ key s rfl hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨he, hh⟩
      · exact ⟨he, fun hsf tag x v heMem =>
          (List.mem_cons.mp heMem).elim
            (fun hEq => (congrArg (Prod.fst ∘ Prod.fst) hEq).trans (hk hsf)) (hh hsf tag x v)⟩
  exact execMachine_fvoprf_inv gen outBits A κ C
    (fun s => s.serverCorrupt = st₀.2.serverCorrupt ∧ s.HonestTableInv)
    (fun _ h => h) (fun _ h _ => h) (fun _ _ h => h) htabStep (fun _ _ h _ => h)
    (fun s inp pk y s' hp hsc _ hm =>
      htabStep { s with pending := none } (some pk, inp) y s' hp
        (fun hsf => by simp [hsc] at hsf) hm)
    (fun s inp pk y s' hp _ _ _ hm =>
      htabStep { s with pending := none, used := s.used + 1 } (none, inp) y s' hp
        (fun _ => rfl) hm)
    (fun s pk inp y s' hp hsc hm =>
      htabStep s (some pk, inp) y s' hp (fun hsf => by simp [hsc] at hsf) hm)
    prog ⟨rfl, hs₀⟩ hx

/-- **Unconditional `0`-error honest-server table isolation** for `fvoprf gen outBits`. -/
theorem fvoprf_honestTable_succWithin {Param Key AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (voprfHonestTableViolationGame (fvoprf gen outBits) VOPRFState.serverCorrupt VOPRFState.table
        A C z)
      Within (fun _ _ => 0) :=
  execMachine_fvoprf_succWithin_zero gen outBits A C z Within
    (fun s => !s.serverCorrupt && s.table.any fun ((tag, _), _) => tag.isSome)
    VOPRFState.HonestTableInv
    (fun κ _ h => (fvoprf_init_inv gen outBits κ C h).2.1)
    (fun κ prog _ hs₀ _ _ hx =>
      (execMachine_fvoprf_honestTable_invariant gen outBits A κ C prog hs₀ hx).2)
    (fun s h => by
      cases hsc : s.serverCorrupt
      · simp only [Bool.not_false, Bool.true_and, List.any_eq_false]
        exact fun ⟨⟨tag, x⟩, y⟩ hm => by simp [h hsc tag x y hm]
      · simp)

/-- Concrete UC consistency game: wins iff a ready honest-client output lacks a committed key or
disagrees with the committed key's PRF table lookup. -/
@[expose] noncomputable def voprfConsistencyViolationGame {Param Key AdvQ AdvR : Type}
    [DecidableEq Key]
    (F : IdealFunctionality 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key))
    (committedKey : F.State → Option Key) (serverCorrupt : F.State → Bool)
    (ready : F.State → Option DeliveredEval)
    (table : F.State → List ((Option Key × List Bool) × ℕ))
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine F.toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (_, st₁) ← M.runFrom (Z κ z) st₀
    let bad := match ready st₁.2 with
      | none => false
      | some d =>
        match committedKey st₁.2 with
        | none => true
        | some pk =>
          (table st₁.2).lookup (if serverCorrupt st₁.2 then some pk else none, d.input) !=
            some d.value
    return bad).eval

/-- `fvoprf_key_commitment_invariant` lifted along `execMachine`: preserves `KeyCommitmentInv`,
keeps `committedKey` write-once, and preserves prior table lookups. -/
theorem execMachine_fvoprf_key_commitment_invariant {Param Key AdvQ AdvR α : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) α)
    {st₀ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State} (hs₀ : st₀.2.KeyCommitmentInv)
    {a : α} {st₁ : (execMachine (fvoprf gen outBits).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fvoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.KeyCommitmentInv ∧
      (∀ pk, st₀.2.committedKey = some pk → st₁.2.committedKey = some pk) ∧
      (∀ k v, st₀.2.table.lookup k = some v → st₁.2.table.lookup k = some v) := by
  let Q (s : VOPRFState Param Key) : Prop :=
    s.KeyCommitmentInv ∧
      (∀ pk, st₀.2.committedKey = some pk → s.committedKey = some pk) ∧
      (∀ k v, st₀.2.table.lookup k = some v → s.table.lookup k = some v)
  have htabStep (s s' : VOPRFState Param Key) (key : Option Key × List Bool) (y : ℕ)
      (hp : Q s) (hm : (y, s') ∈ (evalTable outBits key s).eval.support) : Q s' := by
    have ⟨_, hmono⟩ := evalTable_lookup_mono outBits key s hm
    rcases evalTable_mem_support outBits key s hm with ⟨_, rfl⟩
    refine ⟨fun d hd => ?_, hp.2.1, fun k v hv => hmono k v (hp.2.2 k v hv)⟩
    obtain ⟨pk, hpk, hlu⟩ := hp.1 d hd
    exact ⟨pk, hpk, hmono _ _ hlu⟩
  have hdel (s s' : VOPRFState Param Key) (inp : List Bool) (pk : Key) (y : ℕ)
      (hp : Q s) (hpk : s.committedKey = some pk)
      (hm : (y, s') ∈
        (evalTable outBits (if s.serverCorrupt then some pk else none, inp) s).eval.support) :
      Q { s' with ready := some { input := inp, value := y } } := by
    have ⟨hlu, hmono⟩ := evalTable_lookup_mono outBits _ s hm
    rcases evalTable_mem_support outBits _ s hm with ⟨_, rfl⟩
    exact ⟨fun _ hd => Option.some.inj hd ▸ ⟨pk, hpk, hlu⟩,
      hp.2.1, fun k v hv => hmono k v (hp.2.2 k v hv)⟩
  exact execMachine_fvoprf_inv gen outBits A κ C Q
    (fun _ hp => hp) (fun _ hp _ => hp)
    (fun _ _ hp => ⟨fun _ h => (by cases h), hp.2.1, hp.2.2⟩)
    (fun s key y s' hp _ hm => htabStep s s' key y hp hm)
    (fun _ _ hp hnone => by
      refine ⟨fun d hd => ?_, fun pk₀ h0 => ?_, hp.2.2⟩
      · cases hnone.symm.trans (hp.1 d hd).choose_spec.1
      · cases hnone.symm.trans (hp.2.1 pk₀ h0))
    (fun s inp pk y s' hp hsc hpk hm =>
      hdel { s with pending := none } s' inp pk y hp hpk (by simpa [hsc] using hm))
    (fun s inp pk y s' hp hsc hpk _ hm =>
      hdel { s with pending := none, used := s.used + 1 } s' inp pk y hp hpk
        (by simpa [hsc] using hm))
    (fun s pk inp y s' hp _ hm => htabStep s s' (some pk, inp) y hp hm)
    prog ⟨hs₀, fun _ h0 => h0, fun _ _ h0 => h0⟩ hx

/-- **Unconditional `0`-error evaluation consistency** for `fvoprf gen outBits`. -/
theorem fvoprf_consistency_succWithin {Param Key AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (voprfConsistencyViolationGame (fvoprf gen outBits) VOPRFState.committedKey
        VOPRFState.serverCorrupt VOPRFState.ready VOPRFState.table A C z)
      Within (fun _ _ => 0) :=
  execMachine_fvoprf_succWithin_zero gen outBits A C z Within
    (fun s => match s.ready with
      | none => false
      | some d =>
        match s.committedKey with
        | none => true
        | some pk => s.table.lookup (if s.serverCorrupt then some pk else none, d.input) !=
            some d.value)
    VOPRFState.KeyCommitmentInv
    (fun κ _ h => (fvoprf_init_inv gen outBits κ C h).2.2)
    (fun κ prog _ hs₀ _ _ hx =>
      (execMachine_fvoprf_key_commitment_invariant gen outBits A κ C prog hs₀ hx).1)
    (fun s h => by
      cases hr : s.ready with
      | none => rfl
      | some d =>
        obtain ⟨pk, hpk, hlu⟩ := h d hr
        simp [hpk, hlu])

/-- Two-stage adaptive non-equivocation game: wins iff `committedKey` changes after being set or
two delivered honest-client evaluations for the same input disagree. -/
@[expose] noncomputable def voprfEquivocationGame {Param Key AdvQ AdvR : Type} [DecidableEq Key]
    (F : IdealFunctionality 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key))
    (committedKey : F.State → Option Key) (ready : F.State → Option DeliveredEval)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (adv : ℕ → List Bool → ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR)
      (ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) Unit))
    (κ : ℕ) : Game :=
  let M := execMachine F.toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (stage2, st₁) ← M.runFrom (adv κ z) st₀
    let (_, st₂) ← M.runFrom stage2 st₁
    let keyChanged := match committedKey st₁.2, committedKey st₂.2 with
      | some pk₁, pk₂ => decide (pk₂ ≠ some pk₁)
      | none, _ => false
    let outputEquiv := match ready st₁.2, ready st₂.2 with
      | some d₁, some d₂ => decide (d₁.input = d₂.input ∧ d₁.value ≠ d₂.value)
      | _, _ => false
    return keyChanged || outputEquiv).eval

/-- **Unconditional `0`-error two-stage non-equivocation** for `fvoprf gen outBits`. -/
theorem fvoprf_noEquivocation_succWithin {Param Key AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → (ℕ → List Bool →
      ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR)
        (ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) Unit)) → Prop) :
    Game.SuccWithin
      (voprfEquivocationGame (fvoprf gen outBits) VOPRFState.committedKey VOPRFState.ready A C z)
      Within (fun _ _ => 0) := by
  intro κ _ adv _
  let g := voprfEquivocationGame (fvoprf gen outBits) VOPRFState.committedKey
    VOPRFState.ready A C z adv κ
  suffices hfalse : g = PMF.pure false by
    change Game.succProbability g ≤ 0
    simp [hfalse, Game.succProbability]
  rw [← PMF.map_id g, Probability.PMF.map_eq_pure_iff]
  intro b hb
  dsimp only [g, voprfEquivocationGame] at hb
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hb
  rcases hb with ⟨st₀, hst₀, ⟨stage2, st₁⟩, hrun₁, ⟨_, st₂⟩, hrun₂, hb₃⟩
  have h0 := fvoprf_init_inv gen outBits κ C (mem_support_execMachine_init hst₀).2
  have hkc₁ := (execMachine_fvoprf_key_commitment_invariant gen outBits A κ C (adv κ z)
    h0.2.2 hrun₁).1
  obtain ⟨hkc₂, hpkMono, htabMono⟩ :=
    execMachine_fvoprf_key_commitment_invariant gen outBits A κ C stage2 hkc₁ hrun₂
  have hht₁ := (execMachine_fvoprf_honestTable_invariant gen outBits A κ C (adv κ z)
    h0.2.1 hrun₁).2
  have hscEq := (execMachine_fvoprf_honestTable_invariant gen outBits A κ C stage2 hht₁ hrun₂).1
  have hkey : (match st₁.2.committedKey, st₂.2.committedKey with
      | some pk₁, pk₂ => decide (pk₂ ≠ some pk₁)
      | none, _ => false) = false := by
    cases hpk₁ : st₁.2.committedKey with
    | none => rfl
    | some pk₁ => simp [hpkMono pk₁ hpk₁]
  have hout : (match st₁.2.ready, st₂.2.ready with
      | some d₁, some d₂ => decide (d₁.input = d₂.input ∧ d₁.value ≠ d₂.value)
      | _, _ => false) = false := by
    cases hr₁ : st₁.2.ready with
    | none => rfl
    | some d₁ =>
      cases hr₂ : st₂.2.ready with
      | none => rfl
      | some d₂ =>
        refine decide_eq_false fun ⟨hinp, hne⟩ => hne ?_
        obtain ⟨pk₁, hpk₁, hlu₁⟩ := hkc₁ d₁ hr₁
        obtain ⟨pk₂, hpk₂, hlu₂⟩ := hkc₂ d₂ hr₂
        have hpkEq : pk₂ = pk₁ := Option.some.inj (hpk₂.symm.trans (hpkMono pk₁ hpk₁))
        have hlu₁' := htabMono _ _ hlu₁
        rw [hpkEq, hscEq, ← hinp] at hlu₂
        exact Option.some.inj (hlu₁'.symm.trans hlu₂)
  rw [id_eq, hb₃]
  dsimp only
  rw [hkey, Bool.false_or]
  exact hout

/-! ### 3. Unconditional `0`-error client-input privacy (`mapVOPRFClientEvalEnv`) -/

/-- Rewrites honest client `1`'s `.eval x` inputs via `f`, forwarding all other inputs. -/
@[expose] def mapVOPRFClientEvalInput (f : List Bool → List Bool) : VOPRFInput → VOPRFInput
  | .eval x => .eval (f x)
  | inp => inp

/-- Environment adapter applying `f` to every client (`1`) `.eval` query in `Z`. -/
@[expose] def mapVOPRFClientEvalEnv {Param Key AdvQ AdvR : Type} (f : List Bool → List Bool)
    (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) :
    Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR :=
  fun κ z =>
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
        fun
          | .inl (1, inp) => ProbOracleComp.query (Sum.inl (1, mapVOPRFClientEvalInput f inp))
          | q => ProbOracleComp.query q)
      (Z κ z)

/-- Program predicate asserting the environment never calls client `1`'s local `.poll` port. -/
@[expose] def VOPRFAvoidsPoll {Param Key AdvQ AdvR α : Type}
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) α) : Prop :=
  ProbOracleComp.QueriesSatisfy
    (fun
      | .inl (i, .poll) => i ≠ 1
      | _ => True)
    prog

private theorem mapVOPRFClientEvalEnv_avoidsPoll {Param Key AdvQ AdvR : Type}
    (f : List Bool → List Bool)
    (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : VOPRFAvoidsPoll (Z κ z)) :
    VOPRFAvoidsPoll (mapVOPRFClientEvalEnv f Z κ z) := by
  dsimp only [VOPRFAvoidsPoll, mapVOPRFClientEvalEnv] at hZ ⊢
  generalize Z κ z = prog at hZ ⊢
  induction prog using OracleComp.induction with
  | pure _ => simp [OracleComp.interpret_pure, OracleComp.QueriesSatisfy.pure]
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind] at hZ ⊢
    have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hZ
    refine OracleComp.QueriesSatisfy.bind ?_ fun r => ih r (hq.2 r)
    rcases q with _ | ⟨⟨i, inp⟩ | _⟩
    · exact OracleComp.QueriesSatisfy.query (by simp)
    · fin_cases i
      · cases inp
        all_goals exact OracleComp.QueriesSatisfy.query (by simp)
      · cases inp with
        | poll => exact OracleComp.QueriesSatisfy.query (by simpa using hq.1)
        | _ => exact OracleComp.QueriesSatisfy.query (by simp [mapVOPRFClientEvalInput])
    · exact OracleComp.QueriesSatisfy.query (by simp)

private abbrev VOPRFTableKey (Key : Type) := Option Key × List Bool

/-- Control state of `fvoprf` decoupled from its memoized random-oracle table. -/
structure VOPRFCtrl (Param Key : Type) where
  /-- Public group/scheme parameter sampled during initialization. -/
  param : Param
  /-- Key registered by the server, once committed. -/
  committedKey : Option Key
  /-- Whether server party `0` is statically corrupted. -/
  serverCorrupt : Bool
  /-- Total evaluation tickets granted by the server. -/
  allowed : ℕ
  /-- Total evaluation tickets consumed by honest deliveries. -/
  used : ℕ
  /-- Currently buffered honest-client evaluation input, if any. -/
  pending : Option (List Bool)

/-- Projects a full `VOPRFState` onto its RO-decoupled control state `VOPRFCtrl`. -/
@[expose] def voprfToCtrl {Param Key : Type} (s : VOPRFState Param Key) : VOPRFCtrl Param Key :=
  ⟨s.param, s.committedKey, s.serverCorrupt, s.allowed, s.used, s.pending⟩

/-- Replaces any buffered client-`1` input payload in `VOPRFCtrl.pending` with `[]`. -/
@[expose] def voprfEraseCtrl {Param Key : Type} (c : VOPRFCtrl Param Key) : VOPRFCtrl Param Key :=
  { c with pending := c.pending.map fun _ => [] }

/-- RO-factored party input handler for `fvoprf`; stores `[]` instead of `inp` when
`keep = false`. -/
@[expose] def voprfStepIn {Param Key : Type} (keep : Bool) (i : Fin 2) (x : VOPRFInput)
    (c : VOPRFCtrl Param Key) :
    ProbOracleComp (RandomOracle.ROSpec (Option Key × List Bool) ℕ)
      (Option (VOPRFOutput Param Key) × VOPRFCtrl Param Key) :=
  if i = 0 then
    match x with
    | .params => pure (c.committedKey.map (.params c.param), c)
    | .allow => pure (none, { c with allowed := c.allowed + 1 })
    | .serverEval inp =>
      (fun y => (some (.value y), c)) <$>
        ProbOracleComp.query (RandomOracle.ROQuery.get (none, inp))
    | .eval _ | .poll => pure (none, c)
  else
    match x with
    | .params => pure (c.committedKey.map (.params c.param), c)
    | .eval inp =>
      match c.pending with
      | none => pure (none, { c with pending := some (if keep then inp else []) })
      | some _ => pure (none, c)
    | .poll | .serverEval _ | .allow => pure (none, c)

/-- RO-factored backdoor handler for `fvoprf`, issuing `ROQuery.sample` on delivery and
`ROQuery.get` on corrupt offline evaluation. -/
@[expose] def voprfStepBack {Param Key : Type} (q : VOPRFBackQ Key) (c : VOPRFCtrl Param Key) :
    ProbOracleComp (RandomOracle.ROSpec (Option Key × List Bool) ℕ)
      (VOPRFBackR Param Key × VOPRFCtrl Param Key) :=
  let stR (ck : Option Key) (pend : Bool) : VOPRFBackR Param Key :=
    .status { param := c.param, committedKey := ck, allowed := c.allowed, pending := pend }
  match q with
  | .status => pure (stR c.committedKey c.pending.isSome, c)
  | .registerKey pk =>
    let c' := if c.committedKey.isNone then { c with committedKey := some pk } else c
    pure (stR c'.committedKey c'.pending.isSome, c')
  | .deliver =>
    match c.pending, c.committedKey with
    | some inp, some pk =>
      if c.serverCorrupt then
        (fun _ => (stR (some pk) false, { c with pending := none })) <$>
          ProbOracleComp.query (RandomOracle.ROQuery.sample (some pk, inp))
      else if c.used < c.allowed then
        (fun _ => (stR (some pk) false, { c with pending := none, used := c.used + 1 })) <$>
          ProbOracleComp.query (RandomOracle.ROQuery.sample (none, inp))
      else pure (stR (some pk) true, c)
    | _, _ => pure (stR c.committedKey c.pending.isSome, c)
  | .offlineEval pk inp =>
    if c.serverCorrupt then
      (fun y => (.evalResult (some y), c)) <$>
        ProbOracleComp.query (RandomOracle.ROQuery.get (some pk, inp))
    else pure (.evalResult none, c)

/-- Corrupted-party/backdoor `OraclePkg` over `voprfStepIn` and `voprfStepBack`. -/
@[expose] def voprfRoutedPkg {Param Key : Type} (C : Finset (Fin 2)) (keep : Bool) :
    OraclePkg (RandomOracle.ROSpec (Option Key × List Bool) ℕ)
      (fun _ : RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key) =>
        RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key))
      (VOPRFCtrl Param Key) where
  handle
    | .inl (i, x), c =>
      if i ∈ C then (fun p => (.inl p.1, p.2)) <$> voprfStepIn keep i x c
      else pure (.inl none, c)
    | .inr bq, c => (fun p => (.inr p.1, p.2)) <$> voprfStepBack bq c

/-- UC execution `OraclePkg` pairing adversary `A` with `voprfRoutedPkg C keep`. -/
@[expose] def voprfExecPkg {Param Key AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2)) (keep : Bool) :
    OraclePkg (RandomOracle.ROSpec (Option Key × List Bool) ℕ)
      (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR)
      ((A κ C).State × VOPRFCtrl Param Key) where
  handle
    | .inl (i, x), (sA, c) =>
      if i ∈ C then pure (none, (sA, c))
      else (fun p => (p.1, (sA, p.2))) <$> voprfStepIn keep i x c
    | .inr qA, (sA, c) =>
      (fun ((r, sA'), c') => (r, (sA', c'))) <$>
        (voprfRoutedPkg C keep).simulate (((A κ C).handle qA).run sA) c

private theorem run_routedPkg {Param Key : Type} (C : Finset (Fin 2)) (keep : Bool)
    (q : RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key)) (c : VOPRFCtrl Param Key) :
    ((voprfRoutedPkg C keep).handle q).run c = (voprfRoutedPkg C keep).handle q c := rfl

private theorem run_execPkg {Param Key AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2)) (keep : Bool)
    (q : (Fin 2 × VOPRFInput) ⊕ AdvQ) (st : (A κ C).State × VOPRFCtrl Param Key) :
    ((voprfExecPkg A κ C keep).handle q).run st = (voprfExecPkg A κ C keep).handle q st := rfl

private theorem evalTable_map_roLazy {Param Key α : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (key : VOPRFTableKey Key) (s : VOPRFState Param Key)
    (f : ℕ → VOPRFState Param Key → α) (g : ℕ → VOPRFState Param Key → VOPRFState Param Key)
    (hf : ∀ y tab', f y { s with table := tab' } = f y s)
    (hg : ∀ y tab',
      (voprfToCtrl (g y { s with table := tab' }),
        Oracle.Table.ofList (g y { s with table := tab' }).table) =
        (voprfToCtrl s, .ofList tab')) :
    (fun (r, s') => (r, (voprfToCtrl s', Oracle.Table.ofList s'.table))) <$>
        (evalTable outBits key s >>= fun r => pure (f r.1 r.2, g r.1 r.2)) =
      (fun (y, tab') => (f y s, (voprfToCtrl s, tab'))) <$>
        (RandomOracle.roLazy (fun _ => dyadicSample outBits s.secParam) (.get key)).run
          (Oracle.Table.ofList s.table) := by
  rw [← RandomOracle.map_memoize_eq_roLazy_get]
  have hev : evalTable outBits key s =
      (memoize (fun _ => dyadicSample outBits s.secParam) key).run s.table >>=
        fun (v, c') => pure (v, { s with table := c' }) := by
    change (((memoize (fun _ => dyadicSample outBits s.secParam) key).run s.table >>=
        fun (v, c') => pure (v, ({ secParam := s.secParam, cache := c' } :
          RandomOracleState (VOPRFTableKey Key) ℕ))) >>=
        fun (v, ro') => pure (v, { s with table := ro'.cache })) = _
    simp only [bind_assoc, pure_bind]
  rw [hev]
  simp only [bind_assoc, pure_bind, map_bind, map_pure, Functor.map_map, hf, hg]
  exact bind_pure_comp _ _

/-- Single-step correspondence between `fvoprfOnInput` and `voprfStepIn true` under
`RandomOracle.roEager`. -/
theorem fvoprfOnInput_map_eager {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (κ : ℕ) (i : Fin 2) (x : VOPRFInput) (s : VOPRFState Param Key) (hsec : s.secParam = κ)
    (hi : i = 1 → x ≠ .poll ∧ s.clientCorrupt = false) :
    (fun (r, s') => (r, (voprfToCtrl s', Oracle.Table.ofList s'.table))) <$>
        fvoprfOnInput outBits i x s =
      (fun ((r, c'), t') => (r, (c', t'))) <$>
        ((voprfStepIn true i x (voprfToCtrl s)).runState
          (RandomOracle.roEager fun _ => dyadicSample outBits κ)).run
          (Oracle.Table.ofList s.table) := by
  by_cases hi0 : i = 0
  · subst hi0
    cases x with
    | serverEval inp =>
      simpa only [fvoprfOnInput, ↓reduceIte, voprfStepIn, ProbOracleComp.runState_map,
        ProbOracleComp.runState_query, StateT.run_map, RandomOracle.roEager_get, Functor.map_map,
        Function.comp_def, hsec] using
        evalTable_map_roLazy (α := Option (VOPRFOutput Param Key)) outBits (none, inp) s
          (fun y _ => some (.value y)) (fun _ s' => s') (fun _ _ => rfl) (fun _ _ => rfl)
    | _ => simp [fvoprfOnInput, voprfStepIn, voprfToCtrl]
  · obtain rfl : i = 1 := by omega
    rcases hi rfl with ⟨hnp, hcc⟩
    cases x with
    | poll => exact absurd rfl hnp
    | eval _ =>
      cases hp : s.pending <;> simp [fvoprfOnInput, voprfStepIn, voprfToCtrl, hcc, hp]
    | _ => simp [fvoprfOnInput, voprfStepIn, voprfToCtrl]

/-- Single-step correspondence between `fvoprfOnBackdoor` and `voprfStepBack` under
`RandomOracle.roEager`. -/
theorem fvoprfOnBackdoor_map_eager {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (κ : ℕ) (q : VOPRFBackQ Key) (s : VOPRFState Param Key) (hsec : s.secParam = κ) :
    (fun (r, s') => (r, (voprfToCtrl s', Oracle.Table.ofList s'.table))) <$>
        fvoprfOnBackdoor outBits q s =
      (fun ((r, c'), t') => (r, (c', t'))) <$>
        ((voprfStepBack q (voprfToCtrl s)).runState
          (RandomOracle.roEager fun _ => dyadicSample outBits κ)).run
          (Oracle.Table.ofList s.table) := by
  cases q with
  | status => simp [fvoprfOnBackdoor, voprfStepBack, VOPRFState.toStatus, voprfToCtrl]
  | registerKey pk =>
    dsimp only [fvoprfOnBackdoor, voprfStepBack, voprfToCtrl]
    split_ifs <;> simp [VOPRFState.toStatus]
  | deliver =>
    cases hp : s.pending with
    | none =>
      simp [fvoprfOnBackdoor, voprfStepBack, VOPRFState.toStatus, voprfToCtrl, hp]
    | some inp =>
      cases hpk : s.committedKey with
      | none =>
        simp [fvoprfOnBackdoor, voprfStepBack, VOPRFState.toStatus, voprfToCtrl, hp, hpk]
      | some pk =>
        dsimp only [fvoprfOnBackdoor, voprfStepBack, voprfToCtrl]
        simp only [hp, hpk]
        split_ifs
        · simpa only [ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_map,
            RandomOracle.run_roEager_sample_eq_map_get, Functor.map_map, Function.comp_def,
            VOPRFState.toStatus, Option.isSome_none, voprfToCtrl, hpk, hsec] using
            evalTable_map_roLazy outBits (some pk, inp) { s with pending := none }
              (fun _ s' => (VOPRFBackR.status s'.toStatus : VOPRFBackR Param Key))
              (fun y s' => { s' with ready := some ⟨inp, y⟩ }) (fun _ _ => rfl) (fun _ _ => rfl)
        · simpa only [ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_map,
            RandomOracle.run_roEager_sample_eq_map_get, Functor.map_map, Function.comp_def,
            VOPRFState.toStatus, Option.isSome_none, voprfToCtrl, hpk, hsec] using
            evalTable_map_roLazy outBits (none, inp) { s with pending := none, used := s.used + 1 }
              (fun _ s' => (VOPRFBackR.status s'.toStatus : VOPRFBackR Param Key))
              (fun y s' => { s' with ready := some ⟨inp, y⟩ }) (fun _ _ => rfl) (fun _ _ => rfl)
        · simp [VOPRFState.toStatus, hp, hpk]
  | offlineEval pk inp =>
    dsimp only [fvoprfOnBackdoor, voprfStepBack, voprfToCtrl]
    split_ifs
    · simpa only [ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_map,
        RandomOracle.roEager_get, Functor.map_map, Function.comp_def, voprfToCtrl, hsec] using
        evalTable_map_roLazy outBits (some pk, inp) s
          (fun y _ => (VOPRFBackR.evalResult (some y) : VOPRFBackR Param Key))
          (fun _ s' => s') (fun _ _ => rfl) (fun _ _ => rfl)
    · simp

private theorem idealNetOracle_fvoprf_secParam {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ)
    (q : RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key)) (s : VOPRFState Param Key) (hs : s.secParam = κ)
    (a : RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key)) (s' : VOPRFState Param Key)
    (hm : (a, s') ∈ (idealNetOracle (fvoprf gen outBits) C q s).support) : s'.secParam = κ := by
  have hT := evalTable_preserves_fields (Param := Param) (Key := Key) outBits
    (fun s₀ => s₀.secParam = κ) (fun _ _ h => h)
  rcases q with ⟨i, x⟩ | bq
  · have hm' := (Set.ext_iff.mp
      (congrArg PMF.support (idealNetOracle_inl (fvoprf gen outBits) C i x s)) (a, s')).mp hm
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, PMF.mem_support_map_iff] at hm'
      rcases hm' with ⟨⟨_, _⟩, h, heq⟩
      exact (Prod.mk.inj heq).2 ▸ fvoprfOnInput_inv outBits (·.secParam = κ) (fun _ h => h)
        (fun _ h _ => h) (fun _ _ h => h) (fun s₀ k y s₁ h₀ _ hm => hT k s₀ y s₁ h₀ hm)
        i x s hs h
    · simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm'
      exact (Prod.mk.inj hm').2 ▸ hs
  · have hm' := (Set.ext_iff.mp
      (congrArg PMF.support (idealNetOracle_inr (fvoprf gen outBits) C bq s)) (a, s')).mp hm
    rw [PMF.mem_support_map_iff] at hm'
    rcases hm' with ⟨⟨_, _⟩, h, heq⟩
    exact (Prod.mk.inj heq).2 ▸ fvoprfOnBackdoor_inv outBits (·.secParam = κ) (fun _ _ h _ => h)
      (fun s₀ inp pk y s₁ h _ _ hm => hT (some pk, inp) { s₀ with pending := none } y s₁ h hm)
      (fun s₀ inp _ y s₁ h _ _ _ hm =>
        hT (none, inp) { s₀ with pending := none, used := s₀.used + 1 } y s₁ h hm)
      (fun s₀ pk inp y s₁ h _ hm => hT (some pk, inp) s₀ y s₁ h hm) bq s hs h

/-- Single-query simulation between `execMachine (fvoprf gen outBits).toProtocol A κ C` and
`voprfExecPkg A κ C true` linked to `RandomOracle.roEagerPkg` when `1 ∉ C`. -/
theorem execMachine_fvoprf_step_eager {Param Key AdvQ AdvR : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C)
    (q : (Fin 2 × VOPRFInput) ⊕ AdvQ)
    (st : (execMachine (fvoprf gen outBits).toProtocol A κ C).State)
    (hq : ∀ i, q = .inl (i, .poll) → i ≠ 1)
    (hinv : st.2.clientCorrupt = false ∧ st.2.secParam = κ) :
    (Machine.closeEval (((execMachine (fvoprf gen outBits).toProtocol A κ C).handle q).run st)).map
        (fun (a, st') => (a, ((st'.1, voprfToCtrl st'.2), Oracle.Table.ofList st'.2.table))) =
      ProbComp.eval ((((voprfExecPkg A κ C true).link
        (RandomOracle.roEagerPkg fun _ => dyadicSample outBits κ)).toOracle q).run
        ((st.1, voprfToCtrl st.2), Oracle.Table.ofList st.2.table)) := by
  let O := RandomOracle.roEager fun _ : VOPRFTableKey Key => dyadicSample outBits κ
  rcases st with ⟨sA, sF⟩
  rw [OraclePkg.toOracle_link, OraclePkg.run_attach, run_execPkg,
    show (RandomOracle.roEagerPkg fun _ => dyadicSample outBits κ).toOracle = O from
      funext (RandomOracle.toOracle_roEagerPkg _)]
  rcases q with ⟨i, x⟩ | qA
  · refine (congrArg (PMF.map _)
      (closeEval_execMachine_ideal_inl (fvoprf gen outBits) A κ C i x (sA, sF))).trans ?_
    by_cases hi : i ∈ C
    · simp only [voprfExecPkg, hi, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure,
        pmf_norm]
      exact PMF.pure_map _ _
    · have hi' : i = 1 → x ≠ .poll ∧ sF.clientCorrupt = false := by
        rintro rfl
        exact ⟨fun hp => hq 1 (by rw [hp]) rfl, hinv.1⟩
      have hstep := congrArg
        (fun m => (ProbComp.eval m).map fun (r, c', t') => (r, ((sA, c'), t')))
        (fvoprfOnInput_map_eager outBits κ i x sF hinv.2 hi')
      simp only [voprfExecPkg, hi, ↓reduceIte, IdealFunctionality.toProtocol, fvoprf, O,
        ProbOracleComp.runState_map, StateT.run_map, pmf_norm] at hstep ⊢
      exact (PMF.map_comp _ _ _).trans hstep
  · refine (congrArg (PMF.map _)
      (closeEval_execMachine_ideal_inr (fvoprf gen outBits) A κ C qA sA sF)).trans ?_
    have hinner := ProbOracleComp.runWith_map_state_of_invariant
      (idealNetOracle (fvoprf gen outBits) C)
      (fun q' s' => ProbComp.eval ((voprfRoutedPkg C true).attach O q' s'))
      (fun s' => (voprfToCtrl s', Oracle.Table.ofList s'.table))
      (·.secParam = κ) (idealNetOracle_fvoprf_secParam gen outBits C κ)
      (fun q' s' hs' => by
        change _ = ProbComp.eval (((voprfRoutedPkg C true).attach O q').run
          (voprfToCtrl s', Oracle.Table.ofList s'.table))
        rw [OraclePkg.run_attach, run_routedPkg]
        rcases q' with ⟨i, x⟩ | bq
        · refine (congrArg (PMF.map _) (idealNetOracle_inl (fvoprf gen outBits) C i x s')).trans ?_
          by_cases hi : i ∈ C
          · have hs := congrArg (fun m => (ProbComp.eval m).map
              fun (r, p) => (Sum.inl (β := VOPRFBackR Param Key) r, p))
              (fvoprfOnInput_map_eager outBits κ i x s' hs' fun h => False.elim (h1 (h ▸ hi)))
            simp only [voprfRoutedPkg, hi, ↓reduceIte, fvoprf, O,
              ProbOracleComp.runState_map, StateT.run_map, pmf_norm] at hs ⊢
            exact hs
          · simp [voprfRoutedPkg, hi, pmf_norm]
        · refine (congrArg (PMF.map _) (idealNetOracle_inr (fvoprf gen outBits) C bq s')).trans ?_
          have hs := congrArg (fun m => (ProbComp.eval m).map
            fun (r, p) => (Sum.inr (α := Option (VOPRFOutput Param Key)) r, p))
            (fvoprfOnBackdoor_map_eager outBits κ bq s' hs')
          simp only [voprfRoutedPkg, fvoprf, O, ProbOracleComp.runState_map,
            StateT.run_map, pmf_norm] at hs ⊢
          exact hs)
      (((A κ C).handle qA).run sA) sF hinv.2
    have houter := congrArg (PMF.map fun ((r, sA'), c', t') => (r, ((sA', c'), t'))) hinner
    simp only [voprfExecPkg, ProbOracleComp.runState_map, StateT.run_map,
      OraclePkg.runState_simulate, ProbOracleComp.eval_runState, pmf_norm] at houter ⊢
    exact (PMF.map_comp _ _ _).trans houter

/-- `voprfStepIn` and `voprfStepBack` commute with `voprfEraseCtrl` under `RandomOracle.roLazy`. -/
theorem voprfStep_lazy_erase {Param Key : Type} [DecidableEq Key]
    (dout : (Option Key × List Bool) → ProbComp ℕ) :
    (∀ i x (c : VOPRFCtrl Param Key) (t : Oracle.Table (Option Key × List Bool) ℕ),
      (fun ((r, c'), t') => ((r, voprfEraseCtrl c'), t')) <$>
          ((voprfStepIn true i x c).runState (RandomOracle.roLazy dout)).run t =
        ((voprfStepIn false i x (voprfEraseCtrl c)).runState (RandomOracle.roLazy dout)).run t) ∧
    (∀ q (c : VOPRFCtrl Param Key) (t : Oracle.Table (Option Key × List Bool) ℕ),
      (fun ((r, c'), t') => ((r, voprfEraseCtrl c'), t')) <$>
          ((voprfStepBack q c).runState (RandomOracle.roLazy dout)).run t =
        ((voprfStepBack q (voprfEraseCtrl c)).runState (RandomOracle.roLazy dout)).run t) := by
  refine ⟨fun i x c t => ?_, fun q c t => ?_⟩
  · by_cases hi : i = 0
    · subst hi
      cases x <;> simp [voprfStepIn, voprfEraseCtrl, Functor.map_map]
    · cases x with
      | eval _ => cases hp : c.pending <;> simp [voprfStepIn, voprfEraseCtrl, hi, hp]
      | _ => simp [voprfStepIn, voprfEraseCtrl, hi]
  · cases q with
    | status => simp [voprfStepBack, voprfEraseCtrl]
    | registerKey _ =>
      dsimp only [voprfStepBack, voprfEraseCtrl]
      split_ifs <;> simp
    | deliver =>
      cases hp : c.pending with
      | none => simp [voprfStepBack, voprfEraseCtrl, hp]
      | some _ =>
        cases hpk : c.committedKey with
        | none => simp [voprfStepBack, voprfEraseCtrl, hp, hpk]
        | some _ =>
          dsimp only [voprfStepBack, voprfEraseCtrl]
          simp only [hp, hpk, Option.map_some]
          split_ifs <;> simp [hp, hpk]
    | offlineEval _ _ =>
      dsimp only [voprfStepBack, voprfEraseCtrl]
      split_ifs <;> simp [Functor.map_map]

/-- Running `prog` against `voprfExecPkg A κ C true` with `roLazy` gives the same output
distribution as running against `voprfExecPkg A κ C false` from `voprfEraseCtrl c₀`. -/
theorem eval_voprfExecPkg_lazy_erase {Param Key AdvQ AdvR : Type} [DecidableEq Key]
    (dout : (Option Key × List Bool) → ProbComp ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) Bool)
    (sA : (A κ C).State) (c₀ : VOPRFCtrl Param Key)
    (t₀ : Oracle.Table (Option Key × List Bool) ℕ) :
    (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (((voprfExecPkg A κ C true).attach
          (RandomOracle.roLazy dout) q).run s)) prog ((sA, c₀), t₀)).map Prod.fst =
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (((voprfExecPkg A κ C false).attach
          (RandomOracle.roLazy dout) q).run s))
        prog ((sA, voprfEraseCtrl c₀), t₀)).map Prod.fst := by
  let O := RandomOracle.roLazy dout
  obtain ⟨hIn, hBack⟩ := voprfStep_lazy_erase (Param := Param) dout
  refine ProbOracleComp.runWith_map_fst_of_represent _ _
    (fun ((sA', c), t) => ((sA', voprfEraseCtrl c), t))
    (fun q ⟨⟨sA', c⟩, t⟩ => ?_) prog ((sA, c₀), t₀)
  rw [OraclePkg.run_attach, OraclePkg.run_attach, run_execPkg, run_execPkg]
  rcases q with ⟨i, x⟩ | qA
  · by_cases hi : i ∈ C
    · simp [voprfExecPkg, hi, pmf_norm]
    · have hs := congrArg (fun m => (ProbComp.eval m).map fun ((r, c'), t') => (r, ((sA', c'), t')))
        (hIn i x c t)
      simpa [voprfExecPkg, hi, O, pmf_norm] using hs
  · have hinner := ProbOracleComp.runWith_map_state
      (fun q' s' => ProbComp.eval ((voprfRoutedPkg C true).attach O q' s'))
      (fun q' s' => ProbComp.eval ((voprfRoutedPkg C false).attach O q' s'))
      (fun (c', t') => (voprfEraseCtrl c', t'))
      (fun q' ⟨c', t'⟩ => by
        change (ProbComp.eval (((voprfRoutedPkg C true).attach O q').run (c', t'))).map _ =
          ProbComp.eval (((voprfRoutedPkg C false).attach O q').run (voprfEraseCtrl c', t'))
        rw [OraclePkg.run_attach, OraclePkg.run_attach, run_routedPkg, run_routedPkg]
        rcases q' with ⟨i, x⟩ | bq
        · by_cases hi : i ∈ C
          · have hs := congrArg (fun m => (ProbComp.eval m).map
              fun ((r, c''), t'') => (Sum.inl (β := VOPRFBackR Param Key) r, (c'', t'')))
              (hIn i x c' t')
            simpa [voprfRoutedPkg, hi, O, pmf_norm] using hs
          · simp [voprfRoutedPkg, hi, pmf_norm]
        · have hs := congrArg (fun m => (ProbComp.eval m).map
            fun ((r, c''), t'') => (Sum.inr (α := Option (VOPRFOutput Param Key)) r, (c'', t'')))
            (hBack bq c' t')
          simpa [voprfRoutedPkg, O, pmf_norm] using hs)
      (((A κ C).handle qA).run sA') (c, t)
    have houter := congrArg (PMF.map fun ((r, sA''), c', t') => (r, ((sA'', c'), t'))) hinner
    simpa [voprfExecPkg, OraclePkg.runState_simulate, ProbOracleComp.eval_runState, O,
      pmf_norm] using houter

/-- When `1 ∉ C` and `VOPRFAvoidsPoll (Z κ z)`, executing `fvoprf gen outBits` equals executing
`voprfExecPkg A κ C false` attached to `RandomOracle.roLazy`. -/
theorem eval_exec_fvoprf_eq_lazy {Param Key AdvQ AdvR : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : VOPRFAvoidsPoll (Z κ z)) :
    (exec (fvoprf gen outBits).toProtocol A C Z κ z).eval =
      (gen κ).eval.bind fun p =>
        ((A κ C).init.eval).bind fun sA =>
          (ProbOracleComp.runWith
            (fun q s => ProbComp.eval (((voprfExecPkg A κ C false).attach
              (RandomOracle.roLazy fun _ => dyadicSample outBits κ) q).run s))
            (Z κ z) ((sA, ⟨p, none, decide ((0 : Fin 2) ∈ C), 0, 0, none⟩), ∅)).map Prod.fst := by
  let M := execMachine (fvoprf gen outBits).toProtocol A κ C
  let dout : VOPRFTableKey Key → ProbComp ℕ := fun _ => dyadicSample outBits κ
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  let sF₀ : Param → (A κ C).State → M.State := fun p' sA' => (sA', {
    secParam := κ, param := p', committedKey := none,
    serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C) })
  have hinit : M.init.eval = (gen κ).eval.bind fun p' => ((A κ C).init).eval.bind fun sA' =>
      PMF.pure (sF₀ p' sA') := by
    dsimp only [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fvoprf]
    simp only [bind_assoc, pure_bind, pmf_norm]
    rfl
  rw [hinit]
  simp only [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun p => congrArg (PMF.bind _) (funext fun sA => ?_))
  rw [PMF.pure_bind, Machine.closeEval_runFrom]
  let c₀ : VOPRFCtrl Param Key := ⟨p, none, decide ((0 : Fin 2) ∈ C), 0, 0, none⟩
  have hE := ProbOracleComp.runWith_map_fst_simulation_of_queries
    (fun q t => Machine.closeEval ((M.handle q).run t))
    (fun q s => ProbComp.eval (((voprfExecPkg A κ C true).link
      (RandomOracle.roEagerPkg dout)).toOracle q |>.run s))
    (fun st => PMF.pure ((st.1, voprfToCtrl st.2), Oracle.Table.ofList st.2.table))
    (fun q => match q with | .inl (i, .poll) => i ≠ 1 | _ => True)
    (fun st => st.2.clientCorrupt = false ∧ st.2.secParam = κ)
    (fun q _ _ hinv _ _ hm =>
      let hf := execMachine_fvoprf_const_fields gen outBits A κ C (ProbOracleComp.query q)
        (by simpa only [Machine.runFrom_query] using hm)
      ⟨hf.1.trans hinv.1, hf.2.trans hinv.2⟩)
    (fun q st hq hinv => by
      have hq' : ∀ i, q = .inl (i, .poll) → i ≠ 1 := by
        intro i heq
        subst heq
        exact hq
      simpa only [pmf_norm, PMF.map] using
        execMachine_fvoprf_step_eager gen outBits A κ C h1 q st hq' hinv)
    (Z κ z) (sF₀ p sA) hZ ⟨decide_eq_false h1, rfl⟩
  simp only [pmf_norm, voprfToCtrl, Oracle.Table.ofList_nil, sF₀] at hE
  have hEL := RandomOracle.eval_link_roEagerPkg_eq_roLazyPkg dout (voprfExecPkg A κ C true)
    (Z κ z) (sA, c₀) ∅
  simp only [ProbComp.eval_map, ProbOracleComp.eval_runState] at hEL
  rw [show ((voprfExecPkg A κ C true).link (RandomOracle.roLazyPkg dout)).toOracle =
      (voprfExecPkg A κ C true).attach (RandomOracle.roLazy dout) from
    funext fun q => by rw [OraclePkg.toOracle_link,
      funext (RandomOracle.toOracle_roLazyPkg dout)]] at hEL
  exact hE.trans (hEL.trans (eval_voprfExecPkg_lazy_erase dout A κ C (Z κ z) sA c₀ ∅))

private theorem runWith_mapVOPRFClientEvalEnv_eq {Param Key AdvQ AdvR S : Type}
    (o : (q : Fin 2 × VOPRFInput ⊕ AdvQ) →
      StateT S PMF (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR q))
    (f : List Bool → List Bool)
    (ho : ∀ inp st, o (.inl (1, mapVOPRFClientEvalInput f inp)) st = o (.inl (1, inp)) st)
    (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (st : S) :
    ProbOracleComp.runWith o (mapVOPRFClientEvalEnv f Z κ z) st =
      ProbOracleComp.runWith o (Z κ z) st := by
  dsimp only [mapVOPRFClientEvalEnv]
  rw [ProbOracleComp.runWith_interpret_sumHandler]
  refine congrArg (fun o' => ProbOracleComp.runWith o' (Z κ z) st)
    (funext fun q => funext fun s => ?_)
  rcases q with ⟨i, inp⟩ | qA
  · fin_cases i
    · exact ProbOracleComp.runWith_query o (.inl (0, inp)) s
    · change ProbOracleComp.runWith o
        (ProbOracleComp.query (.inl (1, mapVOPRFClientEvalInput f inp))) s = o (.inl (1, inp)) s
      rw [ProbOracleComp.runWith_query]
      exact ho inp s
  · exact ProbOracleComp.runWith_query o (.inr qA) s

/-- **Exact UC execution invariance under client-`1` input rewriting** (even when `0 ∈ C`; requires
`VOPRFAvoidsPoll (Z κ z)` when `1 ∉ C`, unconditional when `1 ∈ C`). -/
theorem eval_exec_fvoprf_mapVOPRFClientEvalEnv_eq {Param Key AdvQ AdvR : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (f : List Bool → List Bool)
    (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : (1 : Fin 2) ∉ C → VOPRFAvoidsPoll (Z κ z)) :
    (exec (fvoprf gen outBits).toProtocol A C (mapVOPRFClientEvalEnv f Z) κ z).eval =
      (exec (fvoprf gen outBits).toProtocol A C Z κ z).eval := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
    refine congrArg (PMF.bind _) (funext fun st₀ => ?_)
    rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom]
    refine congrArg (PMF.map Prod.fst)
      (runWith_mapVOPRFClientEvalEnv_eq _ f (fun inp ⟨sA, sF⟩ => ?_) Z κ z st₀)
    exact (closeEval_execMachine_ideal_inl_of_mem (fvoprf gen outBits) A κ h1
        (mapVOPRFClientEvalInput f inp) (sA, sF)).trans
      (closeEval_execMachine_ideal_inl_of_mem (fvoprf gen outBits) A κ h1 inp (sA, sF)).symm
  · rw [eval_exec_fvoprf_eq_lazy gen outBits A C h1 (mapVOPRFClientEvalEnv f Z) κ z
        (mapVOPRFClientEvalEnv_avoidsPoll f Z κ z (hZ h1)),
      eval_exec_fvoprf_eq_lazy gen outBits A C h1 Z κ z (hZ h1)]
    refine congrArg (PMF.bind _) (funext fun p => congrArg (PMF.bind _) (funext fun sA =>
      congrArg (PMF.map Prod.fst) (runWith_mapVOPRFClientEvalEnv_eq _ f
        (fun inp ⟨⟨_, _⟩, _⟩ => by
          rw [OraclePkg.run_attach, OraclePkg.run_attach, run_execPkg, run_execPkg]
          cases inp <;> simp [mapVOPRFClientEvalInput, voprfExecPkg, h1, voprfStepIn])
        Z κ z _)))

/-- **Unconditional `0`-error concrete client-input privacy** for `fvoprf gen outBits`. -/
theorem fvoprf_clientPrivacy_indistinguishableWithin {Param Key AdvQ AdvR : Type}
    {Resource : Type*} [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (f : List Bool → List Bool)
    (z : List Bool)
    (Within : ℕ → Resource → Environment 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR → Prop)
    (hNoPoll : (1 : Fin 2) ∉ C → ∀ κ r Z, Within κ r Z → VOPRFAvoidsPoll (Z κ z)) :
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (fvoprf gen outBits).toProtocol A C (mapVOPRFClientEvalEnv f Z) κ' z).eval)
      (fun Z κ' => (exec (fvoprf gen outBits).toProtocol A C Z κ' z).eval) Within (fun _ _ => 0) :=
  fun κ r Z hW => by
    dsimp only
    rw [eval_exec_fvoprf_mapVOPRFClientEvalEnv_eq gen outBits A C f Z κ z
        (fun h1 => hNoPoll h1 κ r Z hW),
      Game.advantage_self]

/-! ### 4. Unconditional `(2 ^ outBits κ)⁻¹` fresh-guess bound and `0`-query sharpness witness -/

/-- Adaptive fresh-guess game: runs `adv κ z` to output `(key, y)` and wins iff `key` is absent from
`st₁.2.table` and `evalTable outBits key st₁.2` returns `y`. -/
@[expose] noncomputable def voprfFreshGuessGame {Param Key AdvQ AdvR : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (adv : ℕ → List Bool → ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR)
      ((Option Key × List Bool) × ℕ))
    (κ : ℕ) : Game :=
  let M := execMachine (fvoprf gen outBits).toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let ((key, y), st₁) ← M.runFrom (adv κ z) st₀
    match st₁.2.table.lookup key with
    | some _ => return false
    | none =>
      let (v, _) ← ProbOracleComp.sample (evalTable outBits key st₁.2)
      return decide (v = y)).eval

/-- **Unconditional fresh-guess bound** `((2 : ℝ≥0) ^ outBits κ)⁻¹` for `fvoprf gen outBits`. -/
theorem fvoprf_freshGuess_succWithin {Param Key AdvQ AdvR : Type} {Resource : Type*}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → (ℕ → List Bool →
      ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR)
        ((Option Key × List Bool) × ℕ)) → Prop) :
    Game.SuccWithin (voprfFreshGuessGame gen outBits A C z) Within
      (fun κ _ => ((2 : ℝ≥0) ^ outBits κ)⁻¹) := by
  intro κ _ adv _
  let M := execMachine (fvoprf gen outBits).toProtocol A κ C
  let stage1 := Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    M.runFrom (adv κ z) st₀
  let stage2 : (((Option Key × List Bool) × ℕ) × M.State) → Game := fun ((key, y), (_, sF)) =>
    match sF.table.lookup key with
    | some _ => PMF.pure false
    | none => ProbComp.eval ((evalTable outBits key sF).bind fun r => pure (decide (r.1 = y)))
  have hgame : voprfFreshGuessGame gen outBits A C z adv κ = stage1.eval.bind stage2 := by
    dsimp only [voprfFreshGuessGame, stage1]
    simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun st₀ =>
      congrArg (PMF.bind _) (funext fun ⟨⟨key, y⟩, ⟨_, sF⟩⟩ => ?_))
    cases hlu : sF.table.lookup key
    · simp [stage2, hlu, PFunctor.FreeM.bind_eq_bind]
    · simp [stage2, hlu, ProbComp.eval_pure, Machine.closeProgram_pure]
  rw [hgame]
  refine Game.succProbability_bind_le_of_support stage1.eval stage2 fun ⟨⟨key, y⟩, ⟨_, sF⟩⟩ hx => ?_
  simp only [stage1, Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hx
  rcases hx with ⟨st₀, hst₀, hx'⟩
  obtain ⟨_, hp₀⟩ := mem_support_execMachine_fvoprf_init gen outBits A κ C hst₀
  have hsec₁ : sF.secParam = κ :=
    (execMachine_fvoprf_const_fields gen outBits A κ C (adv κ z) hx').2.trans (by simp [hp₀])
  dsimp only [stage2]
  cases hmiss : sF.table.lookup key with
  | some _ => simp [Game.succProbability]
  | none =>
    simp only [evalTable, evalRandomOracleOn, evalRandomOracle, StateT.run, hsec₁,
      memoize_of_none _ _ _ hmiss, bind_assoc, pure_bind, PFunctor.FreeM.bind_eq_bind,
      Game.succProbability, pmf_norm]
    rw [Probability.PMF.bind_pure_decide_eq_apply_true', ← ENNReal.coe_le_coe]
    refine ENNReal.coe_toNNReal_le_self.trans ((eval_dyadicSample_le outBits κ y).trans_eq ?_)
    rw [ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- Constant zero-guess environment (`0` queries) guessing `(key₀, 0)`. -/
@[expose] def voprfZeroGuessEnv {Param Key AdvQ AdvR : Type} (key₀ : Option Key × List Bool) :
    ℕ → List Bool → ProbOracleComp (execSpec 2 VOPRFInput (VOPRFOutput Param Key) AdvQ AdvR)
      ((Option Key × List Bool) × ℕ) :=
  fun _ _ => pure (key₀, 0)

/-- `voprfZeroGuessEnv` uses `0` oracle queries. -/
theorem voprfZeroGuessEnv_isQueryBounded {Param Key AdvQ AdvR : Type}
    (key₀ : Option Key × List Bool) (κ : ℕ) (z : List Bool) :
    (voprfZeroGuessEnv (Param := Param) (AdvQ := AdvQ) (AdvR := AdvR) key₀ κ z).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `voprfZeroGuessEnv` attains `((2 : ℝ≥0) ^ outBits κ)⁻¹` exactly in `voprfFreshGuessGame`. -/
theorem succProbability_voprfZeroGuessEnv_fvoprf {Param Key AdvQ AdvR : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (key₀ : Option Key × List Bool) (κ : ℕ) :
    Game.succProbability
      (voprfFreshGuessGame gen outBits A C z (voprfZeroGuessEnv key₀) κ) =
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ := by
  have hgame : voprfFreshGuessGame gen outBits A C z (voprfZeroGuessEnv key₀) κ =
        ProbComp.eval ((dyadicSample outBits κ).bind fun v => pure (decide (v = 0))) := by
    dsimp only [voprfFreshGuessGame, voprfZeroGuessEnv]
    rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun st₀ hst₀ => ?_).trans (PMF.bind_const _ _)
    obtain ⟨_, hp₀⟩ := mem_support_execMachine_fvoprf_init gen outBits A κ C hst₀
    have hsec0 : st₀.2.secParam = κ := by simp [hp₀]
    have htab0 : st₀.2.table = [] := by simp [hp₀]
    simp only [Machine.runFrom_pure, pure_bind, htab0, List.lookup_nil, evalTable,
      evalRandomOracleOn, evalRandomOracle, StateT.run, hsec0, memoize_nil, bind_assoc,
      Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
      ProbComp.eval_bind, PFunctor.FreeM.bind_eq_bind]
  rw [hgame, Game.succProbability]
  have happly : ProbComp.eval ((dyadicSample outBits κ).bind fun v => pure (decide (v = 0))) true =
      (dyadicSample outBits κ).eval 0 := by
    rw [PFunctor.FreeM.bind_eq_bind, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    exact Probability.PMF.bind_pure_decide_eq_apply_true' _ 0
  have hle := eval_dyadicSample_apply outBits κ 0
  simp only [Nat.two_pow_pos (outBits κ), ↓reduceIte] at hle
  rw [happly, hle, ← ENNReal.coe_ofNat, ← ENNReal.coe_pow,
    ← ENNReal.coe_inv (by positivity), ENNReal.toNNReal_coe]

end Cslib.Crypto.Protocols.UC.VOPRF
