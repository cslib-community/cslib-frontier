/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableRO
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Public reads before authorized programming

A real protocol reserves the functionality position for replacement but has no connection
under that position. The adversary can use corrupted party positions. The surrounding
computation can use arbitrary foreign controllers. All three can read the target session.

## Main results

* `globalExec_eq` exposes the joint output and oracle state without any resource hypothesis.
* `globalExec_covered` bounds the target cache under pointwise call budgets.
* `after_program` proves that later calls preserve installed answers.

The target write remains available and the number of cached target addresses is bounded by
the client's query budget. This is a statement about the real execution. It does not justify
changing an answer at a previously read address in an ideal execution.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.ProgrammableRO

open GlobalPort

variable {Sid X : Type} {V : X → Type} {n : ℕ}

/-- The target write remains available and all cached cells of this session are covered by
at most `k` addresses. The witness depends on the actual run. -/
@[expose] def Covered (t : Sid) (k : Nat) (s : State Sid V) : Prop :=
  s.spent t = false ∧ ∃ xs : List X, xs.length ≤ k ∧ ∀ x, (s.cells t x).isSome → x ∈ xs

private theorem covered_mono {t : Sid} {j k : Nat} {s : State Sid V} (h : Covered t j s)
    (le : j ≤ k) : Covered t k s := by
  obtain ⟨hf, xs, hl, hx⟩ := h
  exact ⟨hf, xs, hl.trans le, hx⟩

variable [DecidableEq Sid] [DecidableEq X]
variable [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]

private theorem covered_read {t u : Sid} (x : X) {k : Nat} {s : State Sid V}
    (hs : Covered t k s) (v : V x) (s' : State Sid V)
    (hh : (v, s') ∈ (read u x s).eval.support) : Covered t (k + 1) s' := by
  obtain ⟨free, xs, len, tracks⟩ := hs
  cases hcell : s.cells u x with
  | some old =>
    have eq : v = old ∧ s' = s := by simpa [read, hcell] using hh
    rw [eq.2]
    exact ⟨free, xs, by omega, tracks⟩
  | none =>
    simp only [read, hcell, ProbComp.eval_map, PMF.mem_support_map_iff] at hh
    obtain ⟨v', _, eq⟩ := hh
    cases eq
    refine ⟨free, x :: xs, by simpa using len, ?_⟩
    intro y hy
    rcases eq_or_ne t u with rfl | htu
    · rcases eq_or_ne y x with rfl | hyx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (tracks y (by simpa [Function.update_of_ne hyx] using hy))
    · exact List.mem_cons_of_mem _ (tracks y (by simpa [Function.update_of_ne htu] using hy))

/-- All origins except the target functionality. This includes other functionalities
and even corrupted parties with this same session identifier. -/
@[expose] def others (n : ℕ) (t : Sid) : Set (Caller (Position Sid n)) :=
  {c | c ≠ .component ⟨t, none⟩}

/-- The activation law of the live setup on the restricted interface. -/
@[expose] def kernel (n : ℕ) (t : Sid) (V : X → Type) [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
    (κ : ℕ) : (q : ↥(others n t) × Request Sid V) →
      StateT (State Sid V) PMF (Inside (others n t) (Reply Sid V) q) :=
  fun q s => Machine.closeEval (((resource n Sid V κ).handle (install (others n t) q)).run s)

/-- A client can adaptively read the target and program other sessions. Each external
call accounts for at most one new target address, independently of the batch sizes. -/
theorem covered_prefix {α : Type} (t : Sid) (κ q : ℕ)
    (client : ProbOracleComp (Inside (others n t) (Reply Sid V)) α)
    (budget : ProbOracleComp.IsQueryBounded client q) (out : α) (s : State Sid V)
    (hs : (out, s) ∈ (ProbOracleComp.runWith (kernel n t V κ) client empty).support) :
    Covered t q s := by
  have pre : q ≤ q ∧ Covered t (q - q) (empty : State Sid V) :=
    ⟨le_rfl, rfl, [], by simp, fun x hx => by simp [empty] at hx⟩
  erw [ProbOracleComp.runWith_eq_run_interpret] at hs
  suffices h : 0 ≤ q ∧ Covered t (q - 0) s by simpa using h.2
  apply ProbOracleComp.IsQueryBounded.run_interpret_invariant (kernel n t V κ)
    (fun rem st => rem ≤ q ∧ Covered t (q - rem) st) ?_ ?_ budget pre out s hs
  · intro r st h
    exact ⟨by omega, covered_mono h.2 (by omega)⟩
  · rintro rem ⟨c, ⟨u, x⟩ | w⟩ st ⟨hr, h⟩ ans st' hsupport
    · change (ans, st') ∈ (Machine.closeEval (ProbOracleComp.sample (read u x st))).support
        at hsupport
      rw [Machine.closeEval_sample] at hsupport
      exact ⟨by omega, covered_mono (covered_read x h ans st' hsupport) (by omega)⟩
    · change (ans, st') ∈ (PMF.pure (program c.val w st)).support at hsupport
      erw [PMF.support_pure, Set.mem_singleton_iff] at hsupport
      rw [show st' = _ from congrArg Prod.snd hsupport]
      have other := program_other c.val w st (t := t) c.property
      obtain ⟨free, xs, len, tracks⟩ := h
      exact ⟨by omega, other.2.trans free, xs, by omega,
        fun x hx => tracks x (by rwa [other.1] at hx)⟩

/-- After the authorized write, even an adaptive continuation with access to all
controllers (including the target) cannot reset the permission or change a fixed answer. -/
theorem after_program {α : Type} (t : Sid) (κ : ℕ)
    (client : ProbOracleComp (Stamped (Position Sid n) (Reply Sid V)) α)
    (s : State Sid V) (spent : s.spent t = true) (a : α) (s' : State Sid V)
    (hs : (a, s') ∈ (Machine.closeEval ((resource n Sid V κ).runFrom client s)).support) :
    s'.spent t = true ∧ ∀ x v, s.cells t x = some v → s'.cells t x = some v := by
  erw [Machine.closeEval_runFrom] at hs
  apply ProbOracleComp.runWith_invariant _
    (fun st : State Sid V => st.spent t = true ∧
      ∀ x v, s.cells t x = some v → st.cells t x = some v) ?_ client s
    ⟨spent, fun _ _ h => h⟩ a s' hs
  rintro ⟨c, ⟨u, x⟩ | w⟩ st h y r hr
  · change V x at y
    change State Sid V at r st
    change (y, r) ∈ (Machine.closeEval (ProbOracleComp.sample (read u x st))).support at hr
    rw [Machine.closeEval_sample] at hr
    cases hit : st.cells u x with
    | some v =>
      have eq : y = v ∧ r = st := by simpa [read, hit] using hr
      exact eq.2.symm ▸ h
    | none =>
      simp only [read, hit, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
      obtain ⟨_, _, he⟩ := hr
      cases he
      refine ⟨h.1, fun z v hv => ?_⟩
      rcases eq_or_ne t u with rfl | htu
      · have hzx : z ≠ x := by
          rintro rfl
          have bad := hit.symm.trans (h.2 _ _ hv)
          contradiction
        simpa only [Function.update_self, Function.update_of_ne hzx] using h.2 z v hv
      · simpa only [Function.update_of_ne htu] using h.2 z v hv
  · change (y, r) ∈ (PMF.pure (program c w st)).support at hr
    erw [PMF.support_pure, Set.mem_singleton_iff] at hr
    rw [show r = _ from congrArg Prod.snd hr]
    rcases eq_or_ne c (.component ⟨t, none⟩) with rfl | hne
    · simpa only [program, h.1, ↓reduceIte] using h
    · have he := program_other c w st hne
      exact ⟨he.2.trans h.1, fun z v hv => he.1.symm ▸ h.2 z v hv⟩

variable {In Out NQ NR AQ AR : Type} {D : Set (Position Sid n)} {t : Sid}

omit [DecidableEq Sid] in
/-- The context can use corrupted positions, but never the reserved functionality. -/
theorem outside_subset_others (ht : (⟨t, none⟩ : Position Sid n) ∈ D)
    (C : Finset (Fin n)) : outside D Position.party C ⊆ others n t := by
  rintro c hc he
  change c = .component ⟨t, none⟩ at he
  subst c
  exact no_access_of_unowned (owner := Position.party) (i := ⟨t, none⟩) rfl D C
    ((outside_iff_access ht Position.party C).mp hc)

omit [DecidableEq Sid] in
/-- Adversaries and simulators have no direct access to any controller position. -/
theorem access_subset_others (D : Set (Position Sid n)) (t : Sid) (C : Finset (Fin n)) :
    access D Position.party C ⊆ others n t := by
  rintro c hc he
  change c = .component ⟨t, none⟩ at he
  subst c
  exact no_access_of_unowned (owner := Position.party) (i := ⟨t, none⟩) rfl D C hc

/-- Reserve the functionality in both worlds. The real code uses the other positions. -/
@[expose] def realPort (D : Set (Position Sid n)) (t : Sid) :
    ↥(D \ {⟨t, none⟩}) × Request Sid V → ↥(others n t) × Request Sid V :=
  fun r => (⟨.component r.1.val, fun h => r.1.property.2 (Caller.component.inj h)⟩, r.2)

/-- Reserve the controller for ideal replacement without giving the real protocol a
connection to it. This is the real argument to `AuthEmulatesWithin` at reservation `D`. -/
@[expose] def reserve (t : Sid)
    (π : GlobalProtocol n In Out NQ NR (Inside (D \ {⟨t, none⟩}) (Reply Sid V))) :
    GlobalProtocol n In Out NQ NR (Inside D (Reply Sid V)) :=
  bindTarget (B := Inside D (Reply Sid V)) (Prod.map (Set.inclusion Set.sdiff_subset) id) π

variable (ht : (⟨t, none⟩ : Position Sid n) ∈ D)
    (π : GlobalProtocol n In Out NQ NR (Inside (D \ {⟨t, none⟩}) (Reply Sid V)))
    (A : ScopedAdv D Position.party AQ AR (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (Reply Sid V))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AQ AR (Inside (outside D Position.party C) (Reply Sid V)))
    (κ : ℕ) (z : List Bool)

/-- The real protocol, adversary and context linked before running the shared oracle.
Only the target functionality's position is missing from the resulting interface. -/
@[expose] def realClient : ProbOracleComp (Inside (others n t) (Reply Sid V)) Bool :=
  let B := Reply Sid V
  let O := Inside (others n t) B
  let adv := bindAdv (n := n) (B := O) (Prod.map (Set.inclusion (access_subset_others D t C)) id)
    (fun k _ => A k C)
  let env := bindEnv (B := O) (Prod.map (Set.inclusion (outside_subset_others ht C)) id) Z
  let proto := bindTarget (B := O) (realPort D t) π
  (shareRight (routeCorrupt C (proto κ C))).link (gAbsorbAdversary C adv env κ z)

/-- The ordinary execution is the first marginal of a run that also records the live
oracle state. Other controllers can still program their sessions during this run. -/
theorem globalExec_eq :
    (GlobalExec (resource n Sid V)
      (bindTarget (B := Stamped (Position Sid n) (Reply Sid V)) (inside D) (reserve t π))
      (routeAccess A) C (bindEnv (install (outside D Position.party C)) Z) κ z).eval =
      (ProbOracleComp.runWith (kernel n t V κ) (realClient ht π A C Z κ z) empty).map Prod.fst := by
  let B := Reply Sid V
  let R := Stamped (Position Sid n) B
  let O := Inside (others n t) B
  let adv := bindAdv (n := n) (B := O) (Prod.map (Set.inclusion (access_subset_others D t C)) id)
    (fun k _ => A k C)
  let env := bindEnv (B := O) (Prod.map (Set.inclusion (outside_subset_others ht C)) id) Z
  let proto := bindTarget (B := O) (realPort D t) π
  let f := install (others n t) (Q := Request Sid V)
  have frozen : GlobalExec (resource n Sid V)
      (bindTarget (B := R) (inside D) (reserve t π)) (routeAccess A) C
      (bindEnv (install (outside D Position.party C)) Z) κ z =
      GlobalExec (resource n Sid V) (bindTarget (B := R) f proto)
        (bindAdv (B := R) f adv) C (bindEnv f env) κ z := by
    unfold adv env reserve proto
    erw [bindTarget_comp, bindTarget_comp, bindAdv_comp, bindEnv_comp]
    rfl
  rw [frozen, gExec_eq_gExec_dummy]
  erw [absorbAdv_bind (B := R) f C adv env, gExec_dummyAdversary,
    Machine.eval_run_eq_bind_closeEval]
  have h : (resource n Sid V κ).init.eval = PMF.pure empty := rfl
  erw [h, PMF.pure_bind]
  have he := link_bindTarget (B := R) f proto C κ (gAbsorbAdversary C adv env κ z)
  erw [he, Machine.closeEval_runFrom, ProbOracleComp.runWith_simulate]
  simp only [show ∀ q : ↥(others n t) × Request Sid V,
    ProbOracleComp.runWith (fun a s => Machine.closeEval
      (((resource n Sid V κ).handle a).run s))
        (ProbOracleComp.query (spec := R) (f q)) = kernel n t V κ q from
    fun q => funext fun _ => ProbOracleComp.runWith_query _ _ _]
  rfl

/-- In the joint execution of `globalExec_eq`, the target write stays available and
only the bounded number of target addresses can be cached. The activation bounds
include private samples. The setup's work to process a batch is unrestricted. -/
theorem globalExec_covered {qπ qA qZ : ℕ}
    (hπ : (π κ C).IsBounded qπ) (hA : (A κ C).IsBounded qA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) {b : Bool} {s : State Sid V}
    (hs : (b, s) ∈
      (ProbOracleComp.runWith (kernel n t V κ) (realClient ht π A C Z κ z) empty).support) :
    Covered t (ucAbsorbBound (ucAbsorbBound qZ qA) qπ) s := by
  let B := Reply Sid V
  let O := Inside (others n t) B
  let adv := bindAdv (n := n) (B := O) (Prod.map (Set.inclusion (access_subset_others D t C)) id)
    (fun k _ => A k C)
  let env := bindEnv (B := O) (Prod.map (Set.inclusion (outside_subset_others ht C)) id) Z
  let proto := bindTarget (B := O) (realPort D t) π
  have ha : (adv κ C).IsBounded qA := by
    refine ⟨hA.1, fun i st => ?_⟩
    apply ProbOracleComp.isQueryBounded_simulate_withSamples _ (hA.2 i st)
    rintro (_ | _) <;> exact .query _
  have hz : OracleComp.IsQueryBounded (env κ z) qZ := by
    apply ProbOracleComp.isQueryBounded_simulate_withSamples _ hZ
    rintro (_ | _) <;> exact .query _
  have hp : (proto κ C).IsBounded qπ :=
    ⟨hπ.1, fun i st => ProbOracleComp.isQueryBounded_simulate_withSamples
      (handler := fun x => ProbOracleComp.query (spec := O) (realPort D t x))
      (fun _ => .query _) (hπ.2 i st)⟩
  have hpc := gAbsorbAdversary_isBounded_at C ha hz
  have hpr := isBounded_shareRight ((isBounded_routeCorrupt C hp).mono (Nat.le_succ _))
  apply covered_prefix t κ _ _ _ b s hs
  exact ((Machine.isQueryBounded_link hpr hpc).mono (le_of_eq (by dsimp [ucAbsorbBound]))).of_le
    (fun q => by cases q <;> simp only [Sum.elim_inl, Sum.elim_inr, Nat.zero_le, le_refl])

end Cslib.Crypto.Protocols.UC.ProgrammableRO
