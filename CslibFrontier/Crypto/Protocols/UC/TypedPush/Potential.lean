/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Machine.Potential
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.UniformRelabel

/-!
# Amortized Potential-Bounded Pull-to-Push Bridge for `UC.TypedPush`

Provides protocol-generic amortized external-query potential bounds (`ExtPotBound`),
pull-to-push output equivalences and zero-timeout completion for `ucTypedPushSystem`
(`eval_run_ucTypedPushSystem_of_pot`, `eval_exec_ucTypedPushSystem_of_pot`,
`eval_run_ucTypedPushSystem_of_pot_none_eq_zero`), and lower-bound helpers for exact
scheduler-step fuel sharpness (`MinExtQueriesInv`, `advQueryLoop`, `advQueryLoop_run_none`,
`eval_exec_advQueryLoop`, `fuelSharp_of_eval`).

All statements are original library infrastructure in the embedded pull-bridge,
static-corruption, single-token `ucTypedPushSystem` model (no equivalence with [Canetti2020]
interactive Turing machines is claimed). Private random draws cost `0`; external queries cost `1`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Amortized external-query potential bounds -/

/-- External-query budget with state potential `pot`: private samples cost `0`, external queries
cost `1`, and the total query count plus `pot y.2` is bounded by `b`. -/
abbrev ExtPotBound {ι : Type} {I : ι → Type} {S α : Type} (pot : S → ℕ)
    (p : ProbOracleComp I (α × S)) (b : ℕ) : Prop :=
  OracleComp.IsCostBoundedWithPotential (Sum.elim (fun _ => 0) fun _ => 1) (fun y => pot y.2) p b

/-- Lift a uniform external-query bound into `ExtPotBound` without changing the potential. -/
theorem extPotBound_bind_const {ι S α β : Type} {I : ι → Type} (pot : S → ℕ)
    {p : ProbOracleComp I α} {k : α → ProbOracleComp I (β × S)} {b c : ℕ}
    (hp : ProbOracleComp.IsQueryBounded p b) (hk : ∀ a, ExtPotBound pot (k a) c) :
    ExtPotBound pot (p >>= k) (b + c) :=
  (OracleComp.IsCostBoundedWithPotential.zero_iff.mpr hp).bind
    fun a => by simpa only [Nat.add_zero] using hk a

/-- `ProbOracleComp.simulate` preserves `ExtPotBound` for any single-query translation `g`. -/
theorem extPotBound_simulate {ι₁ ι₂ S α : Type} {I₂ : ι₂ → Type} {g : ι₁ → ι₂}
    {pot : S → ℕ} {p : ProbOracleComp (fun q => I₂ (g q)) (α × S)} {b : ℕ}
    (hp : ExtPotBound pot p b) :
    ExtPotBound pot
      (ProbOracleComp.simulate (fun q => ProbOracleComp.query (spec := I₂) (g q)) p) b := by
  induction hp with
  | pure y n h => exact .pure y n h
  | liftBind u cont n _ ih =>
    rcases u with k | q
    · rw [show OracleComp.query (Sum.inl k) = ProbOracleComp.sample (ProbComp.unifFin k) from rfl,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact .liftBind (Sum.inl k) _ n ih
    · rw [show OracleComp.query (Sum.inr q) = ProbOracleComp.query q from rfl,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      exact .liftBind (Sum.inr (g q)) _ n ih

/-- Running a `b`-query program against a potential-bounded machine `M` scales cost by `c`. -/
theorem extPotBound_comp {ι₁ ι₂ α S₂ : Type} {I₁ : ι₁ → Type} {I₂ : ι₂ → Type}
    (M : Machine I₁ I₂) {pot : M.State → ℕ} {c : ℕ}
    (hM : ∀ q s, ExtPotBound pot ((M.handle q).run s) (c + pot s))
    {p : ProbOracleComp I₂ (α × S₂)} {b : ℕ} (hp : ProbOracleComp.IsQueryBounded p b)
    (s₁ : M.State) :
    ExtPotBound (fun s : S₂ × M.State => pot s.2)
      (Equiv.prodAssoc α S₂ M.State <$> M.runFrom p s₁) (b * c + pot s₁) :=
  (Machine.isCostBoundedWithPotential_runFrom M (c := Sum.elim (fun _ => 0) fun _ => c)
    (fun _ => le_rfl) pot hM (hp.mul_of_le fun q => by cases q <;> simp) s₁).map
    (Equiv.prodAssoc α S₂ M.State)

/-- Running a potential-bounded program over a `1`-external-query-bounded inner machine `M`
preserves `ExtPotBound` with factor `1`. -/
theorem extPotBound_comp_one {ι₁ ι₂ α S₂ : Type} {I₁ : ι₁ → Type} {I₂ : ι₂ → Type}
    (M : Machine I₁ I₂) (hM : ∀ q s, ProbOracleComp.IsQueryBounded ((M.handle q).run s) 1)
    {pot : S₂ → ℕ} {p : ProbOracleComp I₂ (α × S₂)} {b : ℕ} (hp : ExtPotBound pot p b)
    (s₁ : M.State) :
    ExtPotBound (fun s : S₂ × M.State => pot s.1)
      (Equiv.prodAssoc α S₂ M.State <$> M.runFrom p s₁) b := by
  induction hp generalizing s₁ with
  | pure y n h => exact .pure (y.1, (y.2, s₁)) n h
  | liftBind u cont n _ ih =>
    rcases u with k | q
    · rw [show OracleComp.query (Sum.inl k) = ProbOracleComp.sample (ProbComp.unifFin k) from rfl,
        Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind]
      exact .liftBind (Sum.inl k) _ n fun a => ih a s₁
    · rw [show OracleComp.query (Sum.inr q) = ProbOracleComp.query q from rfl,
        Machine.runFrom_bind, Machine.runFrom_query, map_bind]
      exact (extPotBound_bind_const (fun s : S₂ × M.State => pot s.1) (hM q s₁)
        fun r => ih r.1 r.2).mono (by simp [Nat.add_comm])

/-- `liftSubNet` preserves `ExtPotBound` identically. -/
theorem extPotBound_liftSubNet {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR S α : Type}
    {pot : S → ℕ}
    {p : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) (α × S)} {b : ℕ}
    (hp : ExtPotBound pot p b) :
    ExtPotBound pot
      (liftSubNet (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) p) b := by
  induction hp with
  | pure y n h => exact .pure y n h
  | liftBind u cont n _ ih =>
    rcases u with k | q
    · rw [liftSubNet, OracleComp.interpret_bind, OracleComp.interpret_query]
      exact .liftBind (Sum.inl k) _ n ih
    · simp only [liftSubNet, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.sumHandler, map_eq_pure_bind, bind_assoc, pure_bind]
      exact .liftBind (Sum.inr (.inr (.inr q))) _ n fun r => ih (subReply r)

/-- Wrapping a potential-bounded subroutine simulator `S` in `hybridSim` preserves `ExtPotBound`
with factor `max 1 c`. -/
theorem extPotBound_hybridSim {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {κ c : ℕ} {C : Finset (Fin n)} {pot : (S κ C).State → ℕ}
    (hS : ∀ q s, ExtPotBound pot (((S κ C).handle q).run s) (c + pot s))
    (q : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁)) (s : (S κ C).State) :
    ExtPotBound pot
      (((hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S κ C).handle q).run s)
      (max 1 c + pot s) := by
  have hfwd (q' : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂)) :
      ExtPotBound pot ((fun r => (outerReply (Out := Out) (NetR := NetR)
        (OuterR₁ := RoutedNetR SubOut NR₁) (OuterR₂ := RoutedNetR SubOut NR₂) r, s)) <$>
        queryNet q') (max 1 c + pot s) := by
    have h1 : ExtPotBound pot
        (queryNet q' >>= fun r =>
          pure (outerReply (Out := Out) (NetR := NetR)
            (OuterR₁ := RoutedNetR SubOut NR₁) (OuterR₂ := RoutedNetR SubOut NR₂) r, s))
        (max 1 c + pot s) := by
      refine (OracleComp.IsCostBoundedWithPotential.liftBind
        (cost := Sum.elim (fun _ => 0) fun _ => 1)
        (Φ := fun x : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) × (S κ C).State => pot x.2)
        (Sum.inr q') _ (pot s) fun r => .pure _ _ le_rfl).mono ?_
      have hle : 1 ≤ max 1 c := le_max_left 1 c
      change pot s + 1 ≤ max 1 c + pot s
      omega
    simpa only [map_eq_pure_bind] using h1
  match q with
  | .inl p =>
    dsimp only [hybridSim, hybridSimMachine, StateT.run, StateT.lift]
    rw [bind_pure_comp, Functor.map_map]
    exact hfwd (.inl p)
  | .inr (.inl nq) =>
    dsimp only [hybridSim, hybridSimMachine, StateT.run, StateT.lift]
    rw [bind_pure_comp, Functor.map_map]
    exact hfwd (.inr (.inl nq))
  | .inr (.inr sq) =>
    let f : RoutedNetR SubOut NR₁ → RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) :=
      fun r => Sum.inr (Sum.inr r)
    change ExtPotBound pot (liftSubNet (((f <$> (S κ C).handle sq).run s))) (max 1 c + pot s)
    rw [StateT.run_map]
    exact (extPotBound_liftSubNet
      ((hS sq s).map (Prod.map f id))).mono
      (Nat.add_le_add_right (le_max_right 1 c) _)

/-! ### 2. Potential-bounded pull-to-push bridge -/

private theorem advance_query_bind {ι α : Type} {I : ι → Type} (q : ι)
    (k : I q → ProbOracleComp I α) :
    advance (OracleComp.query (.inr q) >>= k) = pure (.wait q k) := by
  rw [← PFunctor.FreeM.bind_eq_bind]
  exact advance_query q k

/-- Environment repeating adversary-port queries `qfn 0, ..., qfn (k - 1)` with `0` private coins
and returning `true`. -/
@[expose] def advQueryLoop {n : ℕ} {In Out AdvQ AdvR : Type} (k : ℕ) (qfn : ℕ → AdvQ) :
    ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool :=
  Nat.rec (pure true) (fun j ih => queryAdv (qfn j) >>= fun _ => ih) k

/-- `advQueryLoop k qfn` makes at most `k` total calls (`0` private coins). -/
theorem isQueryBounded_advQueryLoop {n : ℕ} {In Out AdvQ AdvR : Type} (k : ℕ) (qfn : ℕ → AdvQ) :
    OracleComp.IsQueryBounded (advQueryLoop (n := n) (In := In) (Out := Out)
      (AdvQ := AdvQ) (AdvR := AdvR) k qfn) k := by
  induction k with
  | zero => exact .pure _ 0
  | succ j ih => exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
      (Sum.inr (Sum.inr (qfn j)))).bind fun _ => ih).mono (by omega)

/-- Inductive lower bound witnessing that every execution path issues at least `m` external queries
and ends in a state satisfying `Post`. -/
inductive MinExtQueriesInv {ι : Type} {I : ι → Type} {S α : Type} (Post : S → Prop) :
    ProbOracleComp I (α × S) → ℕ → Prop
  /-- Pure return with postcondition `Post s` and `0` queries. -/
  | pure (r : α) (s : S) (h : Post s) : MinExtQueriesInv Post (Pure.pure (r, s)) 0
  /-- Private random sample does not consume an external query. -/
  | sample {k cont m} (ih : ∀ a, MinExtQueriesInv Post (cont a) m) :
      MinExtQueriesInv Post (OracleComp.query (.inl k) >>= cont) m
  /-- External query consumes `1` step toward the lower bound. -/
  | query (q : ι) (cont : I q → ProbOracleComp I (α × S)) (m : ℕ)
      (ih : ∀ r, MinExtQueriesInv Post (cont r) m) :
      MinExtQueriesInv Post (OracleComp.query (.inr q) >>= cont) (m + 1)

/-- `ProbOracleComp.simulate` preserves `MinExtQueriesInv` for any single-query translation `g`. -/
theorem minExtQueriesInv_simulate {ι₁ ι₂ S α : Type} {I₂ : ι₂ → Type} {g : ι₁ → ι₂}
    {Post : S → Prop} {p : ProbOracleComp (fun q => I₂ (g q)) (α × S)} {m : ℕ}
    (hp : MinExtQueriesInv Post p m) :
    MinExtQueriesInv Post
      (ProbOracleComp.simulate (fun q => ProbOracleComp.query (spec := I₂) (g q)) p) m := by
  induction hp with
  | pure r s h => exact .pure r s h
  | sample _ ih =>
    rw [show OracleComp.query (Sum.inl _) = ProbOracleComp.sample (ProbComp.unifFin _) from rfl,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    exact .sample ih
  | query q _ m _ ih =>
    rw [show OracleComp.query (Sum.inr q) = ProbOracleComp.query q from rfl,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    exact .query (g q) _ m ih

/-- Sequencing `k` external queries via `OracleComp.pi` adds `k` to `MinExtQueriesInv`. -/
theorem minExtQueriesInv_pi {ι : Type} {I : ι → Type} {S α β : Type} {Post : S → Prop}
    {k m : ℕ} (qfn : Fin k → ι) (g : ∀ i, I (qfn i) → β)
    {cont : (Fin k → β) → ProbOracleComp I (α × S)}
    (hcont : ∀ vs, MinExtQueriesInv Post (cont vs) m) :
    MinExtQueriesInv Post
      ((OracleComp.pi fun i => g i <$> ProbOracleComp.query (qfn i)) >>= cont) (k + m) := by
  induction k generalizing m with
  | zero => simpa only [OracleComp.pi_zero, pure_bind, Nat.zero_add] using hcont _
  | succ k ih =>
    simp only [OracleComp.pi_succ, ProbOracleComp.query, map_eq_pure_bind, bind_assoc, pure_bind,
      Nat.succ_add]
    exact .query (qfn 0) _ _ fun r =>
      ih (fun i => qfn i.succ) (fun i => g i.succ) (fun vs => hcont (Fin.cons (g 0 r) vs))

section BridgeEngine
variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
  (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ)

private abbrev PotSys (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State) :
    SystemState (ucTypedPushSystem π A C Z κ) := ⟨sE, fun i => PushRole.casesOn i sA sP⟩
private noncomputable def potRunEnv (f : ℕ)
    (ts : SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR))
    (st : SystemState (ucTypedPushSystem π A C Z κ))
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool) : ProbComp (Option Bool) :=
  (SchedulerState.output ∘ Prod.fst) <$> ((ucEnvAction <$> advance prog) >>= fun x =>
    runFrom (ucTypedPushSystem π A C Z κ) f
      (ts.stepEnv (ucWiring n In Out NetQ NetR AdvQ AdvR) x.1) { st with env := x.2 })
private noncomputable def potRunAdv (f : ℕ)
    (ts : SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR))
    (st : SystemState (ucTypedPushSystem π A C Z κ))
    (sub : ProbOracleComp (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
      (AdvR × (A κ C).State)) : ProbComp (Option Bool) :=
  (SchedulerState.output ∘ Prod.fst) <$> ((ucAdvAction <$> advance sub) >>= fun x =>
    runFrom (ucTypedPushSystem π A C Z κ) f
      (ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .adv x.1) (st.updateNode .adv x.2))
private theorem potSys_updAdv (sE) (sA sA' : UCAdvState n In Out NetQ NetR AdvR (A κ C).State)
    (sP : (π κ C).State) :
    (PotSys π A C Z κ sE sA sP).updateNode .adv sA' = PotSys π A C Z κ sE sA' sP :=
  congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)
private theorem potSys_updProto (sE) (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State)
    (sP : (π κ C).State) (sP' : (corruptRouter C (π κ C)).State) :
    (PotSys π A C Z κ sE sA sP).updateNode .proto sP' = PotSys π A C Z κ sE sA sP' :=
  congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)
private theorem potRunEnv_sample (f ts st k cont) :
    potRunEnv π A C Z κ f ts st (OracleComp.query (.inl k) >>= cont) =
      ProbComp.unifFin k >>= fun a => potRunEnv π A C Z κ f ts st (cont a) := by
  simp only [potRunEnv, map_bind]
  rfl
private theorem potRunAdv_sample (f ts st k kA) :
    potRunAdv π A C Z κ f ts st (OracleComp.query (.inl k) >>= kA) =
      ProbComp.unifFin k >>= fun a => potRunAdv π A C Z κ f ts st (kA a) := by
  simp only [potRunAdv, map_bind]
  rfl
private theorem potProto_handle (inp : PortInput (ucProtoSig n In Out NetQ NetR))
    (sP : (π κ C).State) :
    ((ucTypedPushSystem π A C Z κ).comp .proto).handle inp sP =
      match inp with
      | ⟨.partyQuery, (i, x)⟩ =>
        (fun y => (PushOutcome.emit PushProtoOut.partyReply y.1, y.2)) <$>
          Machine.closeProgram (((corruptRouter C (π κ C)).handle (.inl (i, x))).run sP)
      | ⟨.netQuery, rq⟩ =>
        (fun y => (PushOutcome.emit PushProtoOut.netReply y.1, y.2)) <$>
          Machine.closeProgram (((corruptRouter C (π κ C)).handle (.inr rq)).run sP) := by
  rcases inp with ⟨_ | _, _⟩ <;> simp only [ucTypedPushSystem, execSystem, ucProtoComp,
    bind_pure_comp]

private theorem potRunAdv_eq {pot : (A κ C).State → ℕ} {q cont sub bA b' tA f ts s₁ sP}
    (hsub : ExtPotBound pot sub bA)
    (houter : ∀ r f' ts' sE' sA' sP', ts'.output = none → ts'.halted = ∅ →
      2 * b' * (tA + 1) + 2 * pot sA' ≤ f' →
      potRunEnv π A C Z κ f' ts' (PotSys π A C Z κ sE' (.idle sA') sP') (cont r) =
        (some ∘ Prod.fst) <$>
          Machine.closeProgram ((execMachine π A κ C).runFrom (cont r) (sA', sP')))
    (ho : ts.output = none) (hh : ts.halted = ∅) (hf : 2 * bA + 1 + 2 * b' * (tA + 1) ≤ f) :
    potRunAdv π A C Z κ f ts (PotSys π A C Z κ (some ⟨.inr q, cont⟩) s₁ sP) sub =
      (some ∘ Prod.fst) <$> (Machine.closeProgram ((corruptRouter C (π κ C)).runFrom
          (liftNet sub) sP) >>= fun ⟨⟨r, sA'⟩, sP'⟩ =>
        Machine.closeProgram ((execMachine π A κ C).runFrom (cont r) (sA', sP'))) := by
  let S := ucTypedPushSystem π A C Z κ
  let R := corruptRouter C (π κ C)
  induction hsub generalizing f ts s₁ sP with
  | pure res b hpot =>
    obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ f)
    simp only [potRunAdv, advance_pure, map_pure, pure_bind, ucAdvAction, potSys_updAdv, liftNet]
    rw [runFrom_succ_env S f' (by exact ho) (by rfl)]
    exact houter res.1 f' _ _ res.2 sP ho hh (by omega)
  | liftBind u kA b _ ih =>
    rcases u with k | rq
    · rw [potRunAdv_sample, show R.runFrom (liftNet (OracleComp.query (.inl k) >>= kA)) sP = _ from
          liftRight_runFrom_sample (partySpec n In Out) R k kA sP,
        Machine.closeProgram_bind, Machine.closeProgram_sample, bind_assoc, map_bind]
      exact bind_congr fun a => ih a ho hh hf
    · simp only [Sum.elim_inr] at hf
      obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ f)
      rw [potRunAdv, advance_query_bind, map_pure, pure_bind, potSys_updAdv,
        runFrom_succ_node S (f' + 1) (by exact ho) (by rfl) (by simp [ucAdvAction, hh]),
        show (PotSys π A C Z κ _ _ sP).node .proto = sP from rfl,
        potProto_handle π A C Z κ ⟨.netQuery, rq⟩ sP]
      refine (congrArg (Functor.map (SchedulerState.output ∘ Prod.fst)) (bind_map_left ..)).trans ?_
      rw [map_bind, show R.runFrom (liftNet (OracleComp.query (.inr rq) >>= kA)) sP = _ from
          liftRight_runFrom_query (partySpec n In Out) R rq kA sP,
        Machine.closeProgram_bind, bind_assoc, map_bind]
      refine bind_congr fun y => ?_
      rw [potSys_updProto π A C Z κ _ _ sP y.2,
        runFrom_succ_node S f' (by exact ho) (by rfl) (by simp [ucAdvAction, hh])]
      exact ih y.1 ho (by simp [ucAdvAction, hh]) (by omega)

private theorem potRunEnv_eq {pot : (A κ C).State → ℕ} {tA prog bZ f ts sE sA sP}
    (hA : ∀ q s, ExtPotBound pot (((A κ C).handle q).run s) (tA + pot s))
    (hprog : ProbOracleComp.IsQueryBounded prog bZ) (ho : ts.output = none) (hh : ts.halted = ∅)
    (hf : 2 * bZ * (tA + 1) + 2 * pot sA ≤ f) :
    potRunEnv π A C Z κ f ts (PotSys π A C Z κ sE (.idle sA) sP) prog =
      (some ∘ Prod.fst) <$> Machine.closeProgram ((execMachine π A κ C).runFrom prog (sA, sP)) := by
  let S := ucTypedPushSystem π A C Z κ
  induction hprog generalizing f ts sE sA sP with
  | pure b _ =>
    simp only [potRunEnv, advance_pure, map_pure, pure_bind, ucEnvAction]
    rw [runFrom_of_output_isSome S f (by simp)]
    rfl
  | liftBind u cont b' _ ih =>
    rcases u with k | (⟨i, x⟩ | q)
    · rw [potRunEnv_sample, show (execMachine π A κ C).runFrom (OracleComp.query (.inl k) >>= cont)
          (sA, sP) = _ from machine_runFrom_sample (execMachine π A κ C) k cont (sA, sP),
        Machine.closeProgram_bind, Machine.closeProgram_sample, map_bind]
      exact bind_congr fun a => ih a ho hh hf
    · simp only [Sum.elim_inr] at hf
      obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' (by nlinarith : 2 ≤ f)
      rw [potRunEnv, advance_query_bind, map_pure, pure_bind,
        runFrom_succ_node S (f' + 1) (by exact ho) (by rfl) (by simp [ucEnvAction, hh]),
        show (PotSys π A C Z κ _ _ sP).node .proto = sP from rfl,
        potProto_handle π A C Z κ ⟨.partyQuery, (i, x)⟩ sP]
      refine (congrArg (Functor.map (SchedulerState.output ∘ Prod.fst)) (bind_map_left ..)).trans ?_
      rw [map_bind, show (execMachine π A κ C).runFrom
          (OracleComp.query (.inr (.inl (i, x))) >>= cont) (sA, sP) = _ from
          execMachine_runFrom_party .., Machine.closeProgram_bind, map_bind]
      refine bind_congr fun y => ?_
      rw [potSys_updProto π A C Z κ _ _ sP y.2, runFrom_succ_env S f' (by exact ho) (by rfl)]
      exact ih y.1 ho (by simp [ucEnvAction, hh]) (by nlinarith)
    · simp only [Sum.elim_inr] at hf
      obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' (by nlinarith : 1 ≤ f)
      rw [potRunEnv, advance_query_bind, map_pure, pure_bind,
        runFrom_succ_node S f' (by exact ho) (by rfl) (by simp [ucEnvAction, hh]),
        show (execMachine π A κ C).runFrom (OracleComp.query (.inr (.inr q)) >>= cont) (sA, sP) =
          _ from execMachine_runFrom_adv_split .., Machine.closeProgram_bind]
      exact potRunAdv_eq π A C Z κ (hA q sA) (fun r _ _ _ _ _ => ih r) ho
        (by simp [ucEnvAction, hh]) (by nlinarith)

/-- Amortized potential-bounded pull-to-push equivalence for `TypedPush.run` at fuel
`ucPullBridgeFuel bZ tA ≤ fuel`. -/
theorem eval_run_ucTypedPushSystem_of_pot {pot : (A κ C).State → ℕ} {bZ tA fuel : ℕ}
    (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hinit : ∀ sA ∈ (A κ C).init.eval.support, pot sA = 0)
    (hA : ∀ q s, ExtPotBound pot (((A κ C).handle q).run s) (tA + pot s))
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval = (UC.exec π A C Z κ z).eval.map some := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le hfuel).ne'
  simp only [eval_run, eval_init_ucTypedPushSystem π A C Z κ, eval_exec_eq_bind_closeProgram,
    pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun sA hsA =>
    congrArg ((π κ C).init.eval.bind) (funext fun sP => ?_)
  rw [← ProbComp.eval_map]
  change ((SchedulerState.output ∘ Prod.fst) <$> runFrom (ucTypedPushSystem π A C Z κ) (f + 1)
    (SchedulerState.initial z) (PotSys π A C Z κ none (.idle sA) sP)).eval = _
  rw [runFrom_succ_env (ucTypedPushSystem π A C Z κ) f (d := .start z) rfl rfl]
  refine (congrArg ProbComp.eval (potRunEnv_eq π A C Z κ hA hZ rfl rfl
    (by simpa [hinit sA hsA] using Nat.le_of_succ_le_succ hfuel))).trans ?_
  simp only [pmf_norm]

/-- Amortized potential-bounded pull-to-push equivalence for `TypedPush.exec`. -/
theorem eval_exec_ucTypedPushSystem_of_pot {pot : (A κ C).State → ℕ} {bZ tA fuel : ℕ}
    (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hinit : ∀ sA ∈ (A κ C).init.eval.support, pot sA = 0)
    (hA : ∀ q s, ExtPotBound pot (((A κ C).handle q).run s) (tA + pot s))
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (TypedPush.exec (ucTypedPushSystem π A C Z κ) z fuel).eval = (UC.exec π A C Z κ z).eval :=
  (TypedPush.eval_exec ..).trans ((congrArg (PMF.map _)
    (eval_run_ucTypedPushSystem_of_pot π A C Z κ z hZ hinit hA hfuel)).trans
    ((PMF.map_comp ..).trans (PMF.map_id _)))

/-- Zero timeout probability for a potential-bounded `ucTypedPushSystem` run. -/
theorem eval_run_ucTypedPushSystem_of_pot_none_eq_zero {pot : (A κ C).State → ℕ} {bZ tA fuel : ℕ}
    (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hinit : ∀ sA ∈ (A κ C).init.eval.support, pot sA = 0)
    (hA : ∀ q s, ExtPotBound pot (((A κ C).handle q).run s) (tA + pot s))
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval none = 0 := by
  rw [eval_run_ucTypedPushSystem_of_pot π A C Z κ z hZ hinit hA hfuel, PMF.map_apply]
  simp

private theorem minAdv_none {Post : (A κ C).State → Prop} {sub m tail f ts sE s₁ sP}
    (hsub : MinExtQueriesInv Post sub m) (ho : ts.output = none) (hh : ts.halted = ∅)
    (hf : f ≤ 2 * m + tail)
    (hnext : ∀ r sA' sP' ts' f', Post sA' → ts'.token = .env (.deliver ⟨.advReply, r⟩) →
      ts'.output = none → ts'.halted = ∅ → f' ≤ tail →
      ((SchedulerState.output ∘ Prod.fst) <$> runFrom (ucTypedPushSystem π A C Z κ) f' ts'
        (PotSys π A C Z κ sE (.idle sA') sP')).eval = PMF.pure none) :
    (potRunAdv π A C Z κ f ts (PotSys π A C Z κ sE s₁ sP) sub).eval = PMF.pure none := by
  let S := ucTypedPushSystem π A C Z κ
  induction hsub generalizing f ts s₁ sP with
  | @pure r sA' hp =>
    simp only [potRunAdv, advance_pure, map_pure, pure_bind, ucAdvAction, potSys_updAdv]
    exact hnext r sA' sP _ f hp rfl ho hh (by omega)
  | @sample k kA m _ ih =>
    rw [potRunAdv_sample, ProbComp.eval_bind]
    drop_uniform with a
    exact ih a ho hh hf
  | @query rq kA m _ ih =>
    rw [potRunAdv, advance_query_bind, map_pure, pure_bind, potSys_updAdv]
    rcases f with _ | f₁
    · simp [ucAdvAction, runFrom, ho]
    · rw [runFrom_succ_node S f₁ (by exact ho) (by rfl) (by simp [ucAdvAction, hh]),
        show (PotSys π A C Z κ _ _ sP).node .proto = sP from rfl,
        potProto_handle π A C Z κ ⟨.netQuery, rq⟩ sP]
      refine (congrArg (fun p => ProbComp.eval ((SchedulerState.output ∘ Prod.fst) <$> p))
        (bind_map_left ..)).trans ?_
      rw [map_bind, ProbComp.eval_bind]
      drop_uniform with y
      rcases f₁ with _ | f'
      · simp [ucAdvAction, runFrom, ho]
      · rw [potSys_updProto π A C Z κ _ _ sP y.2,
          runFrom_succ_node S f' (by exact ho) (by rfl) (by simp [ucAdvAction, hh])]
        exact ih y.1 ho (by simp [ucAdvAction, hh]) (by omega)

/-- Any `advQueryLoop bZ qfn` whose adversary activations satisfy `MinExtQueriesInv` with step
count `m` times out with probability `1` below `ucPullBridgeFuel bZ m`. -/
theorem advQueryLoop_run_none (bZ m fuel : ℕ) (qfn : ℕ → AdvQ) (z : List Bool)
    (Inv : ℕ → (A κ C).State → Prop) (hinit : ∀ sA ∈ (A κ C).init.eval.support, Inv bZ sA)
    (hAdv : ∀ j sA, j < bZ → Inv (j + 1) sA →
      MinExtQueriesInv (Inv j) (((A κ C).handle (qfn j)).run sA) m)
    (hfuel : fuel < ucPullBridgeFuel bZ m) :
    (run (ucTypedPushSystem π A C (fun _ _ => advQueryLoop bZ qfn) κ) z fuel).eval =
      PMF.pure none := by
  let Z' : Environment n In Out AdvQ AdvR := fun _ _ => advQueryLoop bZ qfn
  let S := ucTypedPushSystem π A C Z' κ
  have hloop : ∀ j f ts sE sA sP, j ≤ bZ → Inv j sA → ts.output = none → ts.halted = ∅ →
      f < 2 * j * (m + 1) →
      (potRunEnv π A C Z' κ f ts (PotSys π A C Z' κ sE (.idle sA) sP) (advQueryLoop j qfn)).eval =
        PMF.pure none := by
    intro j
    induction j with
    | zero => exact fun _ _ _ _ _ _ _ _ _ hf => absurd hf (by simp)
    | succ j ih =>
      intro f ts sE sA sP hj hInv ho hh hf
      rw [potRunEnv, show advQueryLoop (j + 1) qfn =
          (queryAdv (qfn j) >>= fun _ => advQueryLoop j qfn) from rfl, queryAdv,
        ProbOracleComp.query, advance_query_bind, map_pure]
      refine (congrArg (fun p => ProbComp.eval ((SchedulerState.output ∘ Prod.fst) <$> p))
        (pure_bind ..)).trans ?_
      rcases f with _ | f'
      · simp [ucEnvAction, runFrom, ho]
      · simp only [ucEnvAction]
        change ((SchedulerState.output ∘ Prod.fst) <$> runFrom S (f' + 1)
          (ts.stepEnv _ (.emit .advQuery (qfn j))) (PotSys π A C Z' κ
            (some ⟨.inr (qfn j), fun _ => advQueryLoop j qfn⟩) (.idle sA) sP)).eval = PMF.pure none
        rw [runFrom_succ_node S f' (by exact ho) (by rfl) (by simp [hh])]
        refine minAdv_none π A C Z' κ (tail := 2 * j * (m + 1)) (hAdv j sA (by omega) hInv) ho
          (by simp [hh]) (by nlinarith) fun _ sA' sP' ts' f'' hInv' ht' ho' hh' hf'' => ?_
        rcases f'' with _ | f'''
        · simp [runFrom, ho']
        · rw [runFrom_succ_env S f''' ho' ht']
          exact ih f''' ts' _ sA' sP' (by omega) hInv' ho' hh' (by omega)
  rw [eval_run, show ucTypedPushSystem π A C (fun _ _ => advQueryLoop bZ qfn) κ = S from rfl,
    eval_init_ucTypedPushSystem π A C Z' κ]
  simp only [pmf_norm]
  refine (PMF.bind_congr_on_support ((A κ C).init.eval) _ _ fun sA hsA => ?_).trans
    (PMF.bind_const _ _)
  drop_uniform with sP
  rw [show SystemState.mk (S := S) none (fun i => PushRole.casesOn i (UCAdvState.idle sA) sP) =
      PotSys π A C Z' κ none (.idle sA) sP from rfl, ← ProbComp.eval_map]
  rcases fuel with _ | f
  · simp [runFrom, SchedulerState.initial]
  · rw [runFrom_succ_env S f (d := .start z) rfl rfl]
    exact hloop bZ f (SchedulerState.initial z) none sA sP le_rfl (hinit sA hsA) rfl rfl
      (Nat.lt_of_succ_lt_succ hfuel)

/-- Every pull-model execution of `advQueryLoop k qfn` outputs `true` with probability `1`. -/
theorem eval_exec_advQueryLoop (z : List Bool) (k : ℕ) (qfn : ℕ → AdvQ) :
    (UC.exec π A C (fun _ _ => advQueryLoop k qfn) κ z).eval = PMF.pure true := by
  have hrun (s : (execMachine π A κ C).State) :
      (Machine.closeProgram ((execMachine π A κ C).runFrom (advQueryLoop k qfn) s)).eval.map
        Prod.fst = PMF.pure true := by
    induction k generalizing s with
    | zero => exact (congrArg (PMF.map Prod.fst) (ProbComp.eval_pure _)).trans (PMF.pure_map ..)
    | succ j ih =>
      rw [show advQueryLoop (j + 1) qfn = (queryAdv (qfn j) >>= fun _ => advQueryLoop j qfn)
          from rfl, queryAdv, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.closeProgram_bind, ProbComp.eval_bind, PMF.map_bind]
      drop_uniform with y
      exact ih y.2
  rw [UC.eval_exec_eq_bind_closeProgram]
  drop_uniform with sA
  drop_uniform with sP
  exact (ProbComp.eval_map ..).trans (hrun (sA, sP))

end BridgeEngine

/-- Package timeout at `f₁` and deterministic `some true` completion at `f₂` into advantage `1`. -/
theorem fuelSharp_of_eval {Node : Type} [DecidableEq Node] [FinEnum Node]
    {eSig : PortSig} {nSig : Node → PortSig} {sys : TypedSystem eSig nSig} {z : List Bool}
    {f₁ f₂ : ℕ} (h₁ : (run sys z f₁).eval = PMF.pure none)
    (h₂ : (run sys z f₂).eval = PMF.pure (some true)) :
    (run sys z f₁).eval = PMF.pure none ∧ (run sys z f₂).eval = PMF.pure (some true) ∧
      Game.advantage (typedPushGame sys z f₁) (typedPushGame sys z f₂) = 1 :=
  ⟨h₁, h₂, by simp only [typedPushGame, TypedPush.eval_exec, h₁, h₂, PMF.pure_map, Option.getD_none,
    Option.getD_some, Game.advantage_pure_false_left, Game.succProbability_pure_true]⟩

end Cslib.Crypto.Protocols.UC.TypedPush
