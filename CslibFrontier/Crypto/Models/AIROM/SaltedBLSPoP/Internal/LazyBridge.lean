/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.CDHGame
public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.LazyPlant
public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.LazySim
import CslibFrontier.Languages.Probabilistic.Oracle.LazyDraw
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform

/-!
# Presampling and Simulation Step Coupling for Salted PoP-BLS

Internal helper supplying `SimResp`, `empty_plantInv`, `runWith_blsTrackPlant_planted_eq`,
`runWith_blsTrackPlant_presample_y`, `runWith_blsTrackPlant_map_cache`,
`runWith_blsTrackPlant_forget`, the simulator program (`routeSimPop`, `runProgSim`,
`checkPoPsSim`, `compileSimWithPoP`), `simRel`, `simRel_insert_msg`, `simRel_planted_some_iff`,
`runProgSim_sample_bind`, `runProgSim_bind_query`, and single-step / program coupling inequalities
(`simStep_ro_le`, `simStep_pop_le`, `runProgSim_le`).
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

section PresampleAndSim

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

omit [AddCommGroup G₀] [AddCommGroup G₁] in
/-- Initial empty `BLSPlantState` satisfies `PlantInv`. -/
public theorem empty_plantInv (targetIdx : ℕ) :
    PlantInv targetIdx (⟨fun _ => none, [], [], none, false⟩ : BLSPlantState M G₁ G₀) := by
  refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ _ h => ?_, by simp, fun _ h => ?_, fun h => ?_⟩
  · simp at h
  · cases h
  · simp at h
  · simp at h
  · cases h

omit [AddCommGroup G₁] in
/-- Under `blsTrackPlant (PMF.pure y)`, any planted value stored in `st'.planted` equals `y`. -/
public theorem runWith_blsTrackPlant_planted_eq [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] {α : Type}
    (y : G₀) (targetIdx : ℕ) (p : ProbOracleComp (fun _ : PopQ M G₁ => G₀) α)
    (st : BLSPlantState M G₁ G₀) (h0 : ∀ m v, st.planted = some (m, v) → v = y)
    {res : α} {st' : BLSPlantState M G₁ G₀}
    (hmem : (res, st') ∈
      (ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) targetIdx) p st).support) :
    ∀ m v, st'.planted = some (m, v) → v = y := by
  induction p using OracleComp.induction generalizing st with
  | pure _ =>
    simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hmem.2 ▸ h0
  | query_bind q cont ih =>
    rcases q with n | x
    · rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont =
          ProbOracleComp.sample (ProbComp.unifFin n) >>= cont by
            rw [ProbOracleComp.sample_unifFin, PFunctor.FreeM.bind_eq_bind],
        runWith_sample_bind, PMF.mem_support_bind_iff] at hmem
      obtain ⟨u, _, hm⟩ := hmem
      exact ih u st h0 hm
    · change (res, st') ∈ (ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) targetIdx)
          (ProbOracleComp.query x >>= cont) st).support at hmem
      simp only [runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hmem
      obtain ⟨⟨u, s1⟩, hstep, hm⟩ := hmem
      refine ih u s1 ?_ hm
      rcases x with ⟨isS, x'⟩ | pk
      · cases isS
        · cases hc : st.cache (.inl x') with
          | some _ =>
            simp only [blsTrackPlant, hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
            exact hstep.2 ▸ h0
          | none =>
            by_cases hhit : st.planted.isNone ∧ st.roList.length = targetIdx
            · simp only [blsTrackPlant, hc, hhit, and_self, ↓reduceIte, PMF.pure_map,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
              intro m v hmv
              rw [hstep.2] at hmv
              cases hmv
              rfl
            · simp only [blsTrackPlant, hc, hhit, ↓reduceIte, PMF.mem_support_map_iff,
                Prod.mk.injEq] at hstep
              obtain ⟨_, _, _, rfl⟩ := hstep
              exact h0
        · cases hc : st.cache (.inl x') <;> simp only [blsTrackPlant, hc] at hstep
          · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
            obtain ⟨_, _, _, rfl⟩ := hstep
            exact h0
          · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
            exact hstep.2 ▸ h0
      · cases hc : st.cache (.inr pk) <;> simp only [blsTrackPlant, hc] at hstep
        · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
          obtain ⟨_, _, _, rfl⟩ := hstep
          exact h0
        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
          exact hstep.2 ▸ h0

omit [AddCommGroup G₁] in
/-- Presample the planted challenge element `y <- G0` ahead of `blsTrackPlant`. -/
public theorem runWith_blsTrackPlant_presample_y [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] {α : Type}
    (targetIdx : ℕ) (prog : ProbOracleComp (fun _ : PopQ M G₁ => G₀) α) :
    ProbOracleComp.runWith (blsTrackPlant (PMF.uniformOfFintype G₀) targetIdx) prog
        ⟨fun _ => none, [], [], none, false⟩ =
      (PMF.uniformOfFintype G₀).bind fun y =>
        ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) targetIdx) prog
          ⟨fun _ => none, [], [], none, false⟩ := by
  refine ProbOracleComp.runWith_presample_state (blsTrackPlant · targetIdx)
    (PMF.uniformOfFintype G₀) (fun st => st.planted.map Prod.snd)
    ⟨fun _ => none, [], [], none, false⟩ rfl (fun q st => ?_) prog
  rcases q with ⟨isS, m⟩ | pk
  · cases isS
    · cases hc : st.cache (.inl m) with
      | some _ =>
        cases hp : st.planted <;>
          simp [blsTrackPlant, hc, presampleRelate, hp, Function.comp_def, ← PMF.bind_pure_comp]
      | none =>
        by_cases hhit : st.planted.isNone ∧ st.roList.length = targetIdx
        · have hp : st.planted = none := Option.isNone_iff_eq_none.mp hhit.1
          simp [blsTrackPlant, hc, hhit, presampleRelate, hp, Function.comp_def, PMF.bind_map]
        · cases hp : st.planted with
          | some _ =>
            simp only [blsTrackPlant, hc, Option.isNone_some, Bool.false_eq_true, false_and,
              ↓reduceIte, presampleRelate, hp, Option.map_some, Function.comp_def,
              PMF.bind_bind, PMF.pure_bind, PMF.map]
          | none =>
            by_cases hlen : st.roList.length = targetIdx
            · simp [blsTrackPlant, hc, presampleRelate, hp, hlen, Function.comp_def]
            · simp only [blsTrackPlant, hc, Option.isNone_none, true_and, hlen, ↓reduceIte,
                presampleRelate, hp, Option.map_none, Function.comp_def, PMF.map,
                PMF.pure_bind, PMF.bind_bind]
              exact PMF.bind_comm _ _ _
    · cases hc : st.cache (.inl m) <;> cases hp : st.planted <;>
        simp only [blsTrackPlant, hc, presampleRelate, hp, Option.map_some, Option.map_none,
          Function.comp_def, PMF.map, PMF.pure_bind, PMF.bind_bind]
      · exact PMF.bind_comm _ _ _
  · cases hc : st.cache (.inr pk) <;> cases hp : st.planted <;>
      simp only [blsTrackPlant, hc, presampleRelate, hp, Option.map_some, Option.map_none,
        Function.comp_def, PMF.map, PMF.pure_bind, PMF.bind_bind]
    · exact PMF.bind_comm _ _ _

omit [AddCommGroup G₁] in
/-- Projecting `blsTrackPlant` to its cache matches `RandomOracle.answer (popDistNZ ...)`. -/
public theorem runWith_blsTrackPlant_map_cache [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] {α : Type}
    (targetIdx : ℕ) (prog : ProbOracleComp (fun _ : PopQ M G₁ => G₀) α)
    (st : BLSPlantState M G₁ G₀) :
    (ProbOracleComp.runWith (blsTrackPlant (PMF.uniformOfFintype G₀) targetIdx) prog st).map
        (fun (v, st') => (v, st'.cache)) =
      ProbOracleComp.runWith (RandomOracle.answer (popDistNZ M G₁ G₀))
        (ProbOracleComp.simulate (fun q => ProbOracleComp.query (collapsePopQ q)) prog)
        st.cache := by
  have h1 := ProbOracleComp.runWith_map_state
    (blsTrackPlant (PMF.uniformOfFintype G₀) targetIdx)
    (fun q c => RandomOracle.answer (popDistNZ M G₁ G₀) (collapsePopQ q) c)
    BLSPlantState.cache (fun q s => by
      rcases q with ⟨isS, m⟩ | pk
      · cases isS
        · cases hc : s.cache (.inl m) with
          | some _ => simp [blsTrackPlant, RandomOracle.answer, collapsePopQ, hc]
          | none =>
            by_cases hhit : s.planted = none ∧ s.roList.length = targetIdx <;>
              simp [blsTrackPlant, RandomOracle.answer, popDistNZ, collapsePopQ, hc, hhit,
                PMF.map_comp, Function.comp_def]
        · cases hc : s.cache (.inl m) <;>
            simp [blsTrackPlant, RandomOracle.answer, popDistNZ, collapsePopQ, hc,
              PMF.map_comp, Function.comp_def]
      · cases hc : s.cache (.inr pk) <;>
          simp [blsTrackPlant, RandomOracle.answer, popDistNZ, collapsePopQ, hc,
            PMF.map_comp, Function.comp_def])
    prog st
  refine h1.trans ?_
  generalize prog = p
  generalize st.cache = c
  induction p using OracleComp.induction generalizing c with
  | pure _ => simp [ProbOracleComp.simulate_pure, runWith_pure]
  | query_bind q cont ih =>
    rcases q with n | x
    · rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont =
          ProbOracleComp.sample (ProbComp.unifFin n) >>= cont by
            rw [ProbOracleComp.sample_unifFin, PFunctor.FreeM.bind_eq_bind],
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        runWith_sample_bind, runWith_sample_bind]
      exact congrArg (PMF.bind _) (funext fun u => ih u c)
    · rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr x)) cont =
          ProbOracleComp.query x >>= cont by
            rw [PFunctor.FreeM.bind_eq_bind]
            simp [ProbOracleComp.query],
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        runWith_bind, runWith_bind, runWith_query, runWith_query]
      exact congrArg (PMF.bind _) (funext fun ⟨u, c'⟩ => ih u c')

omit [AddCommGroup G₁] in
/-- Forgetting `planted` and `aborted` makes `blsTrackPlant` independent of the planting index. -/
public theorem runWith_blsTrackPlant_forget [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] {α : Type}
    (idx : ℕ) (prog : ProbOracleComp (fun _ : PopQ M G₁ => G₀) α)
    (st : BLSPlantState M G₁ G₀) :
    (ProbOracleComp.runWith (blsTrackPlant (PMF.uniformOfFintype G₀) idx) prog st).map
        (fun (v, st') => (v, st'.cache, st'.roList, st'.signed)) =
      (ProbOracleComp.runWith (blsTrackPlant (PMF.uniformOfFintype G₀) 0) prog st).map
        (fun (v, st') => (v, st'.cache, st'.roList, st'.signed)) := by
  let proj (s : BLSPlantState M G₁ G₀) := (s.cache, s.roList, s.signed)
  let h0 : PopQ M G₁ → StateT (RandomOracle.Cache (fun _ : M ⊕ G₁ => G₀) × List M × List M)
      PMF G₀ := fun q (c, ro, sg) =>
    match q, c (collapsePopQ q) with
    | .inl (true, m), some v => PMF.pure (v, (c, ro, m :: sg))
    | _, some v => PMF.pure (v, (c, ro, sg))
    | .inl (false, m), none => (PMF.uniformOfFintype G₀).map fun v =>
        (v, (Function.update c (.inl m) (some v), ro ++ [m], sg))
    | .inl (true, m), none => (PMF.uniformOfFintype G₀).map fun v =>
        (v, (Function.update c (.inl m) (some v), ro, m :: sg))
    | .inr pk, none => (popDistNZ M G₁ G₀ (.inr pk)).map fun v =>
        (v, (Function.update c (.inr pk) (some v), ro, sg))
  have hm (i : ℕ) : (ProbOracleComp.runWith (blsTrackPlant (PMF.uniformOfFintype G₀) i)
      prog st).map (fun (v, st') => (v, proj st')) =
      ProbOracleComp.runWith h0 prog (proj st) :=
    ProbOracleComp.runWith_map_state _ h0 proj (fun q s => by
      rcases q with ⟨isS, m⟩ | pk
      · cases isS
        · cases hc : s.cache (.inl m) with
          | some _ => simp [blsTrackPlant, h0, proj, collapsePopQ, hc]
          | none =>
            cases hp : s.planted <;> by_cases hlen : s.roList.length = i <;>
              simp [blsTrackPlant, h0, proj, collapsePopQ, hc, hp, hlen,
                PMF.map_comp, Function.comp_def]
        · cases hc : s.cache (.inl m) <;>
            simp [blsTrackPlant, h0, proj, collapsePopQ, hc, PMF.map_comp, Function.comp_def]
      · cases hc : s.cache (.inr pk) <;>
          simp [blsTrackPlant, h0, proj, collapsePopQ, hc, PMF.map_comp, Function.comp_def]) prog st
  exact (hm idx).trans (hm 0).symm

/-! ### Simulation Over `SimResp F M G1` -/

/-- Response family for the lazy simulator oracle: `F` on message hashes and `F*` on PoP hashes. -/
public abbrev SimResp (F : Type) [Monoid F] (M G₁ : Type) : M ⊕ G₁ → Type :=
  fun q => Sum.casesOn q (fun _ => F) (fun _ => Fˣ)

/-- `SimResp F M G1 q` is finite whenever `F` is finite. -/
public instance instFintypeSimResp [Fintype F] [DecidableEq F] (q : M ⊕ G₁) :
    Fintype (SimResp F M G₁ q) := by
  cases q <;> dsimp [SimResp] <;> infer_instance

/-- `SimResp F M G1 q` is nonempty for every field `F`. -/
public instance instNonemptySimResp (q : M ⊕ G₁) : Nonempty (SimResp F M G₁ q) := by
  cases q <;> dsimp [SimResp] <;> infer_instance

/-- Stateful simulator RO handler over `SimResp F M G1`. -/
@[expose] public noncomputable def routeSimPop [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁]
    (g₀ : G₀) (a : Salt) (pk₁ : G₁) (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F)
    (y : G₀) (idx : ℕ) :
    Salt × (M ⊕ G₁) → StateT (BLSSimState M) (ProbOracleComp (SimResp F M G₁)) G₀
  | (a', .inl m), sim =>
    if a' ≠ a then pure (H0 (a', .inl m), sim)
    else do
      let r ← ProbOracleComp.query (spec := SimResp F M G₁) (.inl m)
      match sim.planted with
      | some mt =>
        let sim' := if m ∈ sim.seen then sim else ⟨m :: sim.seen, sim.roCount + 1, some mt⟩
        pure (if m = mt then y else r • g₀, sim')
      | none =>
        if m ∈ sim.seen then pure (r • g₀, sim)
        else if sim.roCount = idx then pure (y, ⟨m :: sim.seen, sim.roCount + 1, some m⟩)
        else pure (r • g₀, ⟨m :: sim.seen, sim.roCount + 1, none⟩)
  | (a', .inr pk), sim =>
    if a' ≠ a then pure (H0 (a', .inr pk), sim)
    else if pk = pk₁ then pure (rStar • g₀, sim)
    else do
      let r ← ProbOracleComp.query (spec := SimResp F M G₁) (.inr pk)
      pure ((r : F) • y, sim)

/-- Interpret a probabilistic oracle computation using `routeSimPop`. -/
@[expose] public noncomputable def runProgSim [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁]
    {α : Type} (g₀ : G₀) (a : Salt) (pk₁ : G₁) (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F)
    (y : G₀) (idx : ℕ)
    (p : ProbOracleComp (fun _ : Salt × (M ⊕ G₁) => G₀) α)
    (sim : BLSSimState M) : ProbOracleComp (SimResp F M G₁) (α × BLSSimState M) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (routeSimPop g₀ a pk₁ H0 rStar y idx)) p).run sim

/-- Check cosigner PoP equations against the simulator oracle `SimResp`. -/
@[expose] public def checkPoPsSim [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (y : G₀) (pops : G₁ → G₀) :
    List G₁ → ProbOracleComp (SimResp F M G₁) Bool
  | [] => pure true
  | pk :: rest => do
    let r ← ProbOracleComp.query (spec := SimResp F M G₁) (.inr pk)
    let restOk ← checkPoPsSim pair g₁ y pops rest
    return decide (pair (pops pk) g₁ = pair ((r : F) • y) pk) && restOk

/-- Full simulated multi-signature loop over `SimResp F M G1`. -/
@[expose] public noncomputable def compileSimWithPoP
    [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁) (k : ℕ) (sk : F)
    (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F) (y : G₀) (idx : ℕ)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    ℕ → List M → Option (State × G₀) → BLSSimState M →
      ProbOracleComp (SimResp F M G₁) Bool
  | rem, log, st, sim => do
    let pk₁ := sk • g₁
    let (resp, sim') ← runProgSim g₀ a pk₁ H0 rStar y idx
      (B ⟨pk₁, rStar • (sk • g₀), a, st⟩) sim
    match resp with
    | .forge m signers sig pops =>
      let (h, sim'') ← routeSimPop g₀ a pk₁ H0 rStar y idx (a, .inl m) sim'
      let baseOk := decide (m ∉ log ∧ sig.salt = a ∧ pk₁ ∈ signers ∧ signers.Nodup ∧
        signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair h signers.sum ∧
        sim''.planted = some m)
      if baseOk then checkPoPsSim pair g₁ y pops (signers.erase pk₁)
      else return false
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        if sim'.planted = some m then return false
        else
          let r ← ProbOracleComp.query (spec := SimResp F M G₁) (.inl m)
          let sim'' : BLSSimState M := ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩
          compileSimWithPoP pair g₀ g₁ k sk a H0 rStar y idx B rem' (m :: log)
            (some (st', r • (sk • g₀))) sim''

/-- Coupling relation between `BLSPlantState`, the `SimResp` cache, and `BLSSimState`. -/
@[expose] public def simRel [DecidableEq M] (g₀ : G₀) (y : G₀) (s : BLSPlantState M G₁ G₀)
    (c : RandomOracle.Cache (SimResp F M G₁)) (sim : BLSSimState M) : Prop :=
  s.roList.length = sim.roCount ∧
  s.planted.map Prod.fst = sim.planted ∧
  (∀ m v, s.planted = some (m, v) → v = y) ∧
  (∀ m, sim.planted = some m → m ∈ sim.seen) ∧
  (∀ m, (s.cache (.inl m)).isSome ↔ m ∈ sim.seen) ∧
  (∀ m, (c (.inl m)).isSome ↔ m ∈ sim.seen) ∧
  (∀ m, m ∈ sim.seen →
    s.cache (.inl m) = if sim.planted = some m then some y else (c (.inl m)).map (· • g₀)) ∧
  (∀ pk, s.cache (.inr pk) = (c (.inr pk)).map fun r : Fˣ => (r : F) • y)

omit [AddCommGroup G₁] [Module F G₁] in
/-- Inserting a fresh message hash preserves `simRel`. -/
public theorem simRel_insert_msg [DecidableEq M] [DecidableEq G₁]
    {g₀ y : G₀} {s : BLSPlantState M G₁ G₀} {c : RandomOracle.Cache (SimResp F M G₁)}
    {sim : BLSSimState M} (hrel : simRel g₀ y s c sim)
    (m : M) (r : F) (v : G₀) (ro' : List M) (cnt' : ℕ) (plS : Option (M × G₀))
    (plSim : Option M) (ab' : Bool)
    (hro' : ro'.length = cnt') (hplf' : plS.map Prod.fst = plSim)
    (hply' : ∀ x w, plS = some (x, w) → w = y)
    (hpl_old : ∀ x, sim.planted = some x → plSim = some x)
    (hpl_new : ∀ x, plSim = some x → sim.planted = some x ∨ x = m)
    (hv : v = if plSim = some m then y else r • g₀)
    (hpl_mem : ∀ x, plSim = some x → x ∈ m :: sim.seen) :
    simRel g₀ y ⟨Function.update s.cache (.inl m) (some v), ro', s.signed, plS, ab'⟩
      (Function.update c (.inl m) (some r)) ⟨m :: sim.seen, cnt', plSim⟩ := by
  obtain ⟨_, _, _, _, hcs, hcc, hcv, hcp⟩ := hrel
  refine ⟨hro', hplf', hply', hpl_mem, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = m
    · subst hx
      simp
    · simp [hcs x, hx]
  · intro x
    by_cases hx : x = m
    · subst hx
      simp
    · simp [hcc x, hx]
  · intro x hx
    by_cases hxm : x = m
    · subst hxm
      by_cases hp : plSim = some x <;> simp [hv, hp]
    · have hxs : x ∈ sim.seen := (List.mem_cons.mp hx).resolve_left hxm
      have hsame : (plSim = some x) ↔ (sim.planted = some x) :=
        ⟨fun h => (hpl_new x h).resolve_right hxm, hpl_old x⟩
      have hne : (Sum.inl x : M ⊕ G₁) ≠ Sum.inl m := by simp [hxm]
      simp [Function.update_of_ne hne, hcv x hxs, hsame]
  · intro pk
    simp [hcp pk]

omit [AddCommGroup G₁] [Module F G₁] in
private theorem simStep_ro_fresh_le [Fintype F] [DecidableEq F] [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀]
    {g₀ : G₀} (hg₀ : Function.Bijective fun k : F => k • g₀) {y : G₀}
    (idx : ℕ) (m : M) (s : BLSPlantState M G₁ G₀)
    (c : RandomOracle.Cache (SimResp F M G₁)) (sim : BLSSimState M)
    (hrel : simRel g₀ y s c sim) (hm : m ∉ sim.seen)
    (f₁ : G₀ → BLSPlantState M G₁ G₀ → ENNReal)
    (f₂ : G₀ → RandomOracle.Cache (SimResp F M G₁) → BLSSimState M → ENNReal)
    (hf : ∀ v s' c' sim', simRel g₀ y s' c' sim' → s'.aborted = s.aborted →
      f₁ v s' ≤ f₂ v c' sim') :
    ∑' p : G₀ × BLSPlantState M G₁ G₀,
        blsTrackPlant (PMF.pure y) idx (.inl (false, m)) s p * f₁ p.1 p.2 ≤
      ∑' p : F × RandomOracle.Cache (SimResp F M G₁),
        RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)) (.inl m) c p *
          let res : G₀ × BLSSimState M := match sim.planted with
            | some mt => (if m = mt then y else p.1 • g₀,
                ⟨m :: sim.seen, sim.roCount + 1, some mt⟩)
            | none => if sim.roCount = idx then (y, ⟨m :: sim.seen, sim.roCount + 1, some m⟩)
                else (p.1 • g₀, ⟨m :: sim.seen, sim.roCount + 1, none⟩)
          f₂ res.1 p.2 res.2 := by
  obtain ⟨hro, hplf, hply, hps, hcs, hcc, hcv, hcp⟩ := hrel
  have hcs_none : s.cache (.inl m) = none := Option.not_isSome_iff_eq_none.mp (hm ∘ (hcs m).mp)
  have hcc_none : c (.inl m) = none := Option.not_isSome_iff_eq_none.mp (hm ∘ (hcc m).mp)
  simp only [blsTrackPlant, hcs_none, RandomOracle.answer, hcc_none, Probability.PMF.tsum_map_mul]
  cases hp0 : sim.planted with
  | some mt =>
    have hne : m ≠ mt := fun h => hm (h ▸ hps mt hp0)
    have hnot_hit : ¬ (s.planted.isNone ∧ s.roList.length = idx) := fun hh => by
      simp [Option.isNone_iff_eq_none.mp hh.1, hp0] at hplf
    simp only [ite_eq_right hnot_hit, hne, ↓reduceIte, Probability.PMF.tsum_map_mul]
    rw [← map_smul_eq_uniform hg₀, Probability.PMF.tsum_map_mul]
    exact tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (hf _ _ _ _
      (simRel_insert_msg ⟨hro, hplf, hply, hps, hcs, hcc, hcv, hcp⟩ m r (r • g₀)
        (s.roList ++ [m]) (sim.roCount + 1) s.planted (some mt) s.aborted
        (by simp [hro]) (by simpa [hp0] using hplf) hply (fun x hx => by rwa [hp0] at hx)
        (fun x hx => Or.inl (hp0.symm ▸ hx)) (by simp [hne.symm])
        (fun x hx => List.mem_cons_of_mem m (hps x (hp0.symm ▸ hx)))) rfl) zero_le
  | none =>
    have hp_eq_none : s.planted = none := by
      cases hs : s.planted with | none => rfl | some _ => simp [hs, hp0] at hplf
    by_cases hhit : s.roList.length = idx
    · have hhit' : sim.roCount = idx := by omega
      simp only [hp_eq_none, Option.isNone_none, hhit, hhit', and_self, ↓reduceIte,
        PMF.pure_map, Probability.PMF.tsum_pure_mul]
      rw [← one_mul (f₁ y _), ← PMF.tsum_coe (PMF.uniformOfFintype F), ← ENNReal.tsum_mul_right]
      exact tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (hf _ _ _ _ (by
        rw [← hhit']
        exact simRel_insert_msg ⟨hro, hplf, hply, hps, hcs, hcc, hcv, hcp⟩ m r y
          (s.roList ++ [m]) (sim.roCount + 1) (some (m, y)) (some m) s.aborted
          (by simp [hro]) rfl (fun _ _ hx => (Prod.mk.inj (Option.some.inj hx)).2.symm)
          (fun _ hx => by simp [hp0] at hx)
          (fun _ hx => Or.inr (Option.some.inj hx).symm) (by simp)
          (fun _ hx => Option.some.inj hx ▸ List.mem_cons_self)) rfl) zero_le
    · have hhit' : sim.roCount ≠ idx := by omega
      simp only [hp_eq_none, hhit, hhit', and_false, ↓reduceIte, Probability.PMF.tsum_map_mul]
      rw [← map_smul_eq_uniform hg₀, Probability.PMF.tsum_map_mul]
      exact tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (hf _ _ _ _
        (simRel_insert_msg ⟨hro, hplf, hply, hps, hcs, hcc, hcv, hcp⟩ m r (r • g₀)
          (s.roList ++ [m]) (sim.roCount + 1) none none s.aborted (by simp [hro]) rfl
          (fun _ _ hx => by cases hx) (fun _ hx => by simp [hp0] at hx)
          (fun _ hx => by cases hx) (by simp) (fun _ hx => by cases hx)) rfl) zero_le

omit [AddCommGroup G₁] [Module F G₁] in
/-- Single-step coupling for a non-sign message hash query. -/
public theorem simStep_ro_le [Fintype F] [DecidableEq F] [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀]
    {g₀ : G₀} (hg₀ : Function.Bijective fun k : F => k • g₀) {y : G₀}
    (idx : ℕ) (m : M) (s : BLSPlantState M G₁ G₀)
    (c : RandomOracle.Cache (SimResp F M G₁)) (sim : BLSSimState M)
    (hrel : simRel g₀ y s c sim)
    (f₁ : G₀ → BLSPlantState M G₁ G₀ → ENNReal)
    (f₂ : G₀ → RandomOracle.Cache (SimResp F M G₁) → BLSSimState M → ENNReal)
    (hf : ∀ v s' c' sim', simRel g₀ y s' c' sim' → s'.aborted = s.aborted →
      f₁ v s' ≤ f₂ v c' sim') :
    ∑' p : G₀ × BLSPlantState M G₁ G₀,
        blsTrackPlant (PMF.pure y) idx (.inl (false, m)) s p * f₁ p.1 p.2 ≤
      ∑' p : F × RandomOracle.Cache (SimResp F M G₁),
        RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)) (.inl m) c p *
          let res := match sim.planted with
            | some mt => (if m = mt then y else p.1 • g₀,
                if m ∈ sim.seen then sim else ⟨m :: sim.seen, sim.roCount + 1, some mt⟩)
            | none => if m ∈ sim.seen then (p.1 • g₀, sim)
                else if sim.roCount = idx then (y, ⟨m :: sim.seen, sim.roCount + 1, some m⟩)
                else (p.1 • g₀, ⟨m :: sim.seen, sim.roCount + 1, none⟩)
          f₂ res.1 p.2 res.2 := by
  by_cases hm : m ∈ sim.seen
  · obtain ⟨hro, hplf, hply, hps, hcs, hcc, hcv, hcp⟩ := hrel
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hcs m).mpr hm)
    obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp ((hcc m).mpr hm)
    have hveq : v = if sim.planted = some m then y else rv • g₀ := by
      have h := hcv m hm
      rw [hv, hrv] at h
      by_cases hp : sim.planted = some m <;> simpa [hp] using h
    simp only [blsTrackPlant, hv, RandomOracle.answer, hrv, Probability.PMF.tsum_pure_mul]
    have hr := hf v s c sim ⟨hro, hplf, hply, hps, hcs, hcc, hcv, hcp⟩ rfl
    cases hp0 : sim.planted with
    | none => simpa [hm, hp0] using (show v = rv • g₀ from by simpa [hp0] using hveq) ▸ hr
    | some mt =>
      by_cases hmt : m = mt
      · simpa [hmt ▸ hm, hp0, hmt] using (show v = y from by simpa [hp0, hmt] using hveq) ▸ hr
      · simpa [hm, hp0, hmt] using
          (show v = rv • g₀ from by simpa [hp0, Ne.symm hmt] using hveq) ▸ hr
  · simpa only [hm, ↓reduceIte] using
      simStep_ro_fresh_le hg₀ idx m s c sim hrel hm f₁ f₂ hf

omit [AddCommGroup G₁] [Module F G₁] in
/-- Single-step coupling for a cosigner PoP hash query. -/
public theorem simStep_pop_le [Fintype F] [DecidableEq F] [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀]
    {g₀ : G₀} (hg₀ : Function.Bijective fun k : F => k • g₀) {y : G₀} (hy : y ≠ 0)
    (idx : ℕ) (pk : G₁) (s : BLSPlantState M G₁ G₀)
    (c : RandomOracle.Cache (SimResp F M G₁)) (sim : BLSSimState M)
    (hrel : simRel g₀ y s c sim)
    (f₁ : G₀ → BLSPlantState M G₁ G₀ → ENNReal)
    (f₂ : G₀ → RandomOracle.Cache (SimResp F M G₁) → ENNReal)
    (hf : ∀ v s' c', simRel g₀ y s' c' sim → s'.aborted = s.aborted → f₁ v s' ≤ f₂ v c') :
    ∑' p : G₀ × BLSPlantState M G₁ G₀,
        blsTrackPlant (PMF.pure y) idx (.inr pk) s p * f₁ p.1 p.2 ≤
      ∑' p : Fˣ × RandomOracle.Cache (SimResp F M G₁),
        RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)) (.inr pk) c p *
          f₂ ((p.1 : F) • y) p.2 := by
  obtain ⟨hro, hplf, hply, hps, hcs, hcc, hcv, hcp⟩ := hrel
  cases hrc : c (.inr pk) with
  | some rv =>
    have hsc : s.cache (.inr pk) = some ((rv : F) • y) := by
      rw [hcp pk, hrc]
      rfl
    simp only [blsTrackPlant, hsc, RandomOracle.answer, hrc, Probability.PMF.tsum_pure_mul]
    exact hf _ s c ⟨hro, hplf, hply, hps, hcs, hcc, hcv, hcp⟩ rfl
  | none =>
    have hsc : s.cache (.inr pk) = none := by
      rw [hcp pk, hrc]
      rfl
    simp only [blsTrackPlant, hsc, RandomOracle.answer, hrc, Probability.PMF.tsum_map_mul]
    rw [← map_units_smul_eq_popDistNZ (M := M) (G₁ := G₁) hg₀ hy pk, Probability.PMF.tsum_map_mul]
    refine tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (hf _ _ _ ?_ rfl) zero_le
    refine ⟨hro, hplf, hply, hps,
      fun m => by simpa [Function.update_of_ne Sum.inl_ne_inr] using hcs m,
      fun m => by simpa [Function.update_of_ne Sum.inl_ne_inr] using hcc m,
      fun m hm => by simpa [Function.update_of_ne Sum.inl_ne_inr] using hcv m hm,
      fun p => by
        by_cases hp : p = pk
        · subst hp
          simp
        · have hne : (Sum.inr p : M ⊕ G₁) ≠ Sum.inr pk := by simp [hp]
          simp [Function.update_of_ne hne, hcp p]⟩

omit [AddCommGroup G₁] [Module F G₁] in
/-- Recover `s.planted = some (m, y)` from `sim.planted = some m` under `simRel`. -/
public theorem simRel_planted_some_iff [DecidableEq M] {g₀ : G₀} {y : G₀}
    {s : BLSPlantState M G₁ G₀} {c : RandomOracle.Cache (SimResp F M G₁)}
    {sim : BLSSimState M} (hrel : simRel g₀ y s c sim) (m : M) :
    s.planted = some (m, y) ↔ sim.planted = some m := by
  obtain ⟨_, hplf, hply, _⟩ := hrel
  rw [← hplf]
  constructor
  · intro hs
    rw [hs]
    rfl
  · intro hm
    cases hp : s.planted with
    | none => simp [hp] at hm
    | some p =>
      rcases p with ⟨x, w⟩
      have hx : x = m := by simpa [hp] using hm
      have hw : w = y := hply x w hp
      simp [hx, hw]

omit [AddCommGroup G₁] [Module F G₁] in
/-- Expand `runProgSim` on a `ProbComp.unifFin` sampling step. -/
public theorem runProgSim_sample_bind [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁]
    {β : Type} (g₀ : G₀) (a : Salt) (pk₁ : G₁) (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F)
    (y : G₀) (idx : ℕ) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : Salt × (M ⊕ G₁) => G₀) β)
    (sim : BLSSimState M) :
    runProgSim g₀ a pk₁ H0 rStar y idx (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) sim =
      ProbOracleComp.sample (ProbComp.unifFin n) >>= fun u =>
        runProgSim g₀ a pk₁ H0 rStar y idx (cont u) sim := by
  rw [ProbOracleComp.sample_unifFin]
  simp only [runProgSim, OracleComp.interpret_bind, OracleComp.interpret_query,
    StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, ProbOracleComp.sample_unifFin]

omit [AddCommGroup G₁] [Module F G₁] in
/-- Expand `runProgSim` on an oracle query step. -/
public theorem runProgSim_bind_query [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁]
    {β : Type} (g₀ : G₀) (a : Salt) (pk₁ : G₁) (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F)
    (y : G₀) (idx : ℕ) (x : Salt × (M ⊕ G₁))
    (cont : G₀ → ProbOracleComp (fun _ : Salt × (M ⊕ G₁) => G₀) β)
    (sim : BLSSimState M) :
    runProgSim g₀ a pk₁ H0 rStar y idx (PFunctor.FreeM.bind (OracleComp.query (Sum.inr x)) cont)
        sim =
      routeSimPop g₀ a pk₁ H0 rStar y idx x sim >>= fun p =>
        runProgSim g₀ a pk₁ H0 rStar y idx (cont p.1) p.2 := by
  rw [PFunctor.FreeM.bind_eq_bind]
  simp only [runProgSim, OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
  rfl

omit [AddCommGroup G₀] [AddCommGroup G₁] in
private theorem simulate_bind_query [DecidableEq Salt] [DecidableEq G₁] {β : Type}
    (a : Salt) (pk₁ : G₁) (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀) (x : Salt × (M ⊕ G₁))
    (cont : G₀ → ProbOracleComp (fun _ : Salt × (M ⊕ G₁) => G₀) β) :
    ProbOracleComp.simulate (routePopQ a pk₁ H0 hStar)
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr x)) cont) =
      routePopQ a pk₁ H0 hStar x >>= fun v =>
        ProbOracleComp.simulate (routePopQ a pk₁ H0 hStar) (cont v) := by
  rw [PFunctor.FreeM.bind_eq_bind]
  simp only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    OracleComp.interpret_bind, OracleComp.interpret_query]

omit [AddCommGroup G₁] [Module F G₁] in
/-- Program-level coupling between `routePopQ` under `blsTrackPlant` and `runProgSim`. -/
public theorem runProgSim_le [Fintype F] [DecidableEq F] [Fintype G₀] [Nonempty G₀]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] {α : Type}
    {g₀ : G₀} (hg₀ : Function.Bijective fun k : F => k • g₀) {y : G₀} (hy : y ≠ 0)
    (a : Salt) (pk₁ : G₁) (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F) (idx : ℕ)
    (p : ProbOracleComp (fun _ : Salt × (M ⊕ G₁) => G₀) α)
    (s : BLSPlantState M G₁ G₀) (c : RandomOracle.Cache (SimResp F M G₁))
    (sim : BLSSimState M) (hrel : simRel g₀ y s c sim)
    (f₁ : α → BLSPlantState M G₁ G₀ → ENNReal)
    (f₂ : α → RandomOracle.Cache (SimResp F M G₁) → BLSSimState M → ENNReal)
    (hf : ∀ v s' c' sim', simRel g₀ y s' c' sim' → s'.aborted = s.aborted →
      f₁ v s' ≤ f₂ v c' sim') :
    ∑' q : α × BLSPlantState M G₁ G₀,
        ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
          (ProbOracleComp.simulate (routePopQ a pk₁ H0 (rStar • g₀)) p) s q * f₁ q.1 q.2 ≤
      ∑' q : (α × BLSSimState M) × RandomOracle.Cache (SimResp F M G₁),
        ProbOracleComp.runWith
          (RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)))
          (runProgSim g₀ a pk₁ H0 rStar y idx p sim) c q *
          (match q with | ((v, sim'), c') => f₂ v c' sim') := by
  classical
  induction p using OracleComp.induction generalizing s c sim with
  | pure v =>
    simp only [ProbOracleComp.simulate_pure, runProgSim, OracleComp.interpret_pure,
      StateT.run_pure, runWith_pure, Probability.PMF.tsum_pure_mul]
    exact hf v s c sim hrel rfl
  | query_bind q cont ih =>
    rcases q with n | ⟨a', m | pk⟩
    · rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont =
          ProbOracleComp.sample (ProbComp.unifFin n) >>= cont by
            rw [ProbOracleComp.sample_unifFin, PFunctor.FreeM.bind_eq_bind],
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        runWith_sample_bind, Probability.PMF.tsum_bind_mul]
      refine (tsum_le_tsum fun u =>
        mul_le_mul_of_nonneg_left (ih u s c sim hrel hf) zero_le).trans_eq ?_
      rw [← Probability.PMF.tsum_bind_mul, ← runWith_sample_bind, ← runProgSim_sample_bind]
    · rw [simulate_bind_query, runProgSim_bind_query]
      by_cases ha : a' = a
      · subst ha
        simp only [routePopQ, routeSimPop, ne_eq, not_true_eq_false, ↓reduceIte,
          runWith_bind, runWith_query, Probability.PMF.tsum_bind_mul]
        refine (simStep_ro_le hg₀ idx m s c sim hrel _ _ fun v s' c' sim' hr hab => by
          simpa [Probability.PMF.tsum_pure_mul] using
            ih v s' c' sim' hr fun v' s'' c'' sim'' hr' hab' =>
              hf v' s'' c'' sim'' hr' (hab'.trans hab)).trans_eq ?_
        exact tsum_congr fun p => congrArg (_ * ·) (by
          cases sim.planted <;> dsimp only <;> split_ifs <;> simp [runWith_pure])
      · simp only [routePopQ, routeSimPop, ne_eq, ha, not_false_eq_true, ↓reduceIte,
          runWith_bind, runWith_pure, Probability.PMF.tsum_bind_mul,
          Probability.PMF.tsum_pure_mul]
        exact ih _ s c sim hrel hf
    · rw [simulate_bind_query, runProgSim_bind_query]
      by_cases ha : a' = a
      · subst ha
        by_cases hpk : pk = pk₁
        · subst hpk
          simp only [routePopQ, routeSimPop, ne_eq, not_true_eq_false, ↓reduceIte,
            runWith_bind, runWith_pure, Probability.PMF.tsum_bind_mul,
            Probability.PMF.tsum_pure_mul]
          exact ih _ s c sim hrel hf
        · simp only [routePopQ, routeSimPop, ne_eq, not_true_eq_false, hpk, ↓reduceIte,
            runWith_bind, runWith_query, Probability.PMF.tsum_bind_mul, runWith_pure,
            Probability.PMF.tsum_pure_mul]
          exact simStep_pop_le hg₀ hy idx pk s c sim hrel _ _ fun v s' c' hr hab => by
            simpa [Probability.PMF.tsum_pure_mul] using
              ih v s' c' sim hr fun v' s'' c'' sim'' hr' hab' =>
                hf v' s'' c'' sim'' hr' (hab'.trans hab)
      · simp only [routePopQ, routeSimPop, ne_eq, ha, not_false_eq_true, ↓reduceIte,
          runWith_bind, runWith_pure, Probability.PMF.tsum_bind_mul,
          Probability.PMF.tsum_pure_mul]
        exact ih _ s c sim hrel hf

end PresampleAndSim

end Cslib.Crypto.AIROM.SaltedBLSPoP
