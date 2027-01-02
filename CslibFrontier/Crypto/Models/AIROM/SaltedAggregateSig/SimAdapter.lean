/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Adapter
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform -- shake: keep
import Mathlib.Tactic.Ring

/-!
# Internal Co-CDH Target-Game Simulation Adapter

Internal proof scaffolding for `CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Reduction`
(not re-exported by the public umbrella `SaltedAggregateSig.lean`). Bridges the planted FDH target
game `SaltedFDH.saltedFdhSimLoop` (driven by `aggToFdh`) to the trapdoor-free co-CDH simulation
loop `saltedAggSimLoop` via scalar-table reparameterization `scalarTableEquiv`.
-/

namespace Cslib.Crypto.AIROM.SaltedAggregateSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped NNReal ENNReal

/-- Merge non-challenge scalar table `rOther` with challenge-key scalar table `rHon`. -/
@[expose] public def mergeTable {F G₁ M : Type} [DecidableEq G₁] (pk₁ : G₁)
    (rOther : SaltedAggEntry G₁ M → F) (rHon : M → F) : SaltedAggEntry G₁ M → F :=
  fun e => if e.pk = pk₁ then rHon e.msg else rOther e

/-- Merging independent uniform `(rOther, rHon)` via `mergeTable` yields a uniform scalar table. -/
public theorem bind_mergeTable {F G₁ M β : Type} [Fintype F] [Nonempty F] [Fintype G₁]
    [DecidableEq G₁] [Fintype M] [DecidableEq M] (pk₁ : G₁)
    (k : (SaltedAggEntry G₁ M → F) → PMF β) :
    (uniformOracle (SaltedAggEntry G₁ M) F).bind (fun rOther =>
      (uniformOracle M F).bind fun rHon => k (mergeTable pk₁ rOther rHon)) =
      (uniformOracle (SaltedAggEntry G₁ M) F).bind k := by
  let O_r : BitFixingOracle (SaltedAggEntry G₁ M) F 0 :=
    ⟨∅, le_rfl, fun _ => Classical.arbitrary F⟩
  have h := O_r.toPMF_bind_bind_extend (e := fun m : M => (⟨pk₁, m⟩ : SaltedAggEntry G₁ M))
    (fun _ _ hm => congrArg SaltedAggEntry.msg hm) (fun _ hm => by simp [O_r] at hm) k
  rw [BitFixingOracle.toPMF_empty_eq_uniformOracle] at h
  refine (congrArg (PMF.bind _) (funext fun rOther =>
    congrArg (PMF.bind _) (funext fun rHon => congrArg k ?_))).trans h
  funext e
  by_cases hpk : e.pk = pk₁
  · have he : e = ⟨pk₁, e.msg⟩ := by
      cases e
      cases hpk
      rfl
    have hinj : Function.Injective (fun m : M => (⟨pk₁, m⟩ : SaltedAggEntry G₁ M)) :=
      fun _ _ hm => congrArg SaltedAggEntry.msg hm
    rw [mergeTable, ite_eq_left hpk]
    conv_rhs => rw [he]
    exact (hinj.extend_apply rHon rOther e.msg).symm
  · have hnot : ¬ ∃ m : M, (⟨pk₁, m⟩ : SaltedAggEntry G₁ M) = e := by
      rintro ⟨_, hm⟩
      exact hpk (congrArg SaltedAggEntry.pk hm).symm
    rw [mergeTable, ite_eq_right hpk, Function.extend_apply' _ _ _ hnot]

section TargetEquiv

variable {F G₀ G₁ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]

/-- Bijection reparameterizing a scalar table `r : M -> F` to preimage values `r m * (sk * g0)`. -/
@[expose] public noncomputable def scalarTableEquiv (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (sk : Fˣ) : (M → F) ≃ (M → G₀) :=
  Equiv.arrowCongr (Equiv.refl M) ((Equiv.ofBijective (fun k : F => k • g₀) hg₀).trans
    (blsPerm sk).symm)

private theorem scalarTableEquiv_apply (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (sk : Fˣ) (r : M → F) (m : M) :
    scalarTableEquiv g₀ hg₀ sk r m = r m • ((sk : F) • g₀) := by
  rw [scalarTableEquiv, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_apply, Function.comp_apply, id_eq, Equiv.trans_apply, Equiv.ofBijective_apply,
    blsPerm, Equiv.coe_fn_symm_mk, ← mul_smul, mul_comm, mul_smul]

private theorem blsPerm_scalarTableEquiv (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (sk : Fˣ) (r : M → F) (m : M) :
    blsPerm sk (scalarTableEquiv g₀ hg₀ sk r m) = r m • g₀ := by
  rw [scalarTableEquiv_apply, blsPerm, Equiv.coe_fn_mk, ← mul_smul, ← mul_smul,
    mul_assoc, mul_comm (r m), ← mul_assoc, inv_mul_cancel₀ sk.ne_zero, one_mul]

omit [AddCommGroup G₁] [Module F G₁] in
private theorem runState_simulate_aggRoHandler [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    {α : Type} (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (pk₁ : G₁) (sk : Fˣ)
    (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
    (H0_fdh : Unit × M → G₀) (rHon : M → F) (y : G₀) (idx : ℕ)
    (p : ProbOracleComp (fun _ : Salt × SaltedAggEntry G₁ M => G₀) α) (sim : SaltedFdhSimState M) :
    ((p.simulate (aggRoHandler g₀ pk₁ a H0 rOther)).runState
        (saltedFdhPlantOracle (fun s => blsPerm s) sk () H0_fdh
          (scalarTableEquiv g₀ hg₀ sk rHon) y idx)).run sim =
      (p.runState (saltedAggPlantOracle g₀ pk₁ a H0 (mergeTable pk₁ rOther rHon) y idx)).run
        sim := by
  rw [runState, runState, interpret_simulate]
  congr 2
  funext q
  rcases q with _ | ⟨a', e⟩
  · rfl
  · funext s
    dsimp only [OracleComp.sumHandler, aggRoHandler, saltedAggPlantOracle]
    split_ifs with ha hpk
    · rfl
    · simp only [interpret_query, saltedFdhPlantOracle, mergeTable, ne_eq,
        not_true_eq_false, ↓reduceIte, blsPerm_scalarTableEquiv g₀ hg₀ sk]
    · simp only [mergeTable, hpk, ↓reduceIte]
      rfl

private noncomputable def aggFdhSimCont [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq G₀] (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg q : ℕ) (m0 : M) (sk : Fˣ) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
    (H0_fdh : Unit × M → G₀) (rHon : M → F) (y : G₀) (idx : ℕ)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (bRem : ℕ) :
    SaltedFdhQuery M Unit G₀ (AggFdhState M G₀ State) × SaltedFdhSimState M → ProbComp Bool
  | (.forge _ sig, _) => return decide (blsPerm sk sig.preimage = y)
  | (.sign m st', s') => match bRem + (maxAgg - 1) with
    | 0 => return false
    | k + 1 => saltedFdhSimLoop (fun s => blsPerm s) sk () H0_fdh
        (scalarTableEquiv g₀ hg₀ sk rHon) y idx
        (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B) k
        (some (st', ⟨(), scalarTableEquiv g₀ hg₀ sk rHon m⟩))
        ⟨m :: s'.seen, s'.roCount, s'.planted⟩

section SimLoopEquiv

variable [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M] [DecidableEq G₀]
  (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
  (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg q : ℕ) (m0 : M) (sk : Fˣ) (a : Salt)
  (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
  (H0_fdh : Unit × M → G₀) (rHon : M → F) (y : G₀) (idx : ℕ)
  (B : SaltedAggOnline G₁ Salt M G₀ State)

private theorem eval_fdhSimLoop_abort (dummy : M) :
    ∀ (r : ℕ) (sig : SaltedFdhSig Unit G₀) (sim : SaltedFdhSimState M),
      ProbComp.eval (saltedFdhSimLoop (fun s => blsPerm s) sk () H0_fdh
        (scalarTableEquiv g₀ hg₀ sk rHon) y idx
        (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B) r (some (.abort dummy, sig)) sim) =
        PMF.pure false
  | 0, _, _ => by
    rw [saltedFdhSimLoop, aggToFdh]
    simp [runState_pure, StateT.run_pure, ProbComp.eval_pure]
  | r' + 1, _, _ => by
    rw [saltedFdhSimLoop, aggToFdh]
    simp only [runState_pure, StateT.run_pure, pure_bind]
    exact eval_fdhSimLoop_abort dummy r' _ _

private theorem eval_fdhSimCont_abort (dummy : M) (n : ℕ) (s' : SaltedFdhSimState M) :
    PMF.pure false = ProbComp.eval (aggFdhSimCont g₀ hg₀ ψ g₁ maxAgg q m0 sk a H0 rOther H0_fdh rHon
      y idx B n (.sign dummy (.abort dummy), s')) := by
  dsimp only [aggFdhSimCont]
  cases n + (maxAgg - 1) with
  | zero => simp [ProbComp.eval_pure]
  | succ k =>
    exact (eval_fdhSimLoop_abort g₀ hg₀ ψ g₁ maxAgg q m0 sk a H0 rOther H0_fdh rHon y idx B
      dummy k _ _).symm

private theorem eval_fdhSimLoop_peel (target : M) :
    ∀ (pend : List M) (r : ℕ) (acc : G₀) (sig : SaltedFdhSig Unit G₀) (sim : SaltedFdhSimState M),
      pend.length ≤ r →
      ProbComp.eval (saltedFdhSimLoop (fun s => blsPerm s) sk () H0_fdh
        (scalarTableEquiv g₀ hg₀ sk rHon) y idx
        (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B) r (some (.peel target acc pend, sig)) sim) =
        PMF.pure (decide (blsPerm sk (acc - sig.preimage -
          (pend.map fun m => rHon m • ((sk : F) • g₀)).sum) = y))
  | [], _, _, _, _, _ => by
    rw [saltedFdhSimLoop, aggToFdh]
    simp [runState_pure, StateT.run_pure, ProbComp.eval_pure]
  | _ :: _, 0, _, _, _, hlen => by simp at hlen
  | m' :: rest, r' + 1, acc, sig, _, hlen => by
    rw [saltedFdhSimLoop, aggToFdh]
    simp only [runState_pure, StateT.run_pure, pure_bind, scalarTableEquiv_apply g₀ hg₀ sk]
    refine (eval_fdhSimLoop_peel target rest r' (acc - sig.preimage)
      ⟨(), rHon m' • ((sk : F) • g₀)⟩ _ (by simpa using hlen)).trans ?_
    simp [sub_sub, add_assoc]

omit [DecidableEq Salt] [DecidableEq G₀] in
private theorem sim_peel_eq (hψ_sk : ψ ((sk : F) • g₁) = (sk : F) • g₀)
    {signedLog : List (M × G₀)} (hinv : ∀ p ∈ signedLog, p.2 = rHon p.1 • ((sk : F) • g₀))
    (items : List (SaltedAggEntry G₁ M)) (mStar : M) (elem : G₀) :
    elem - aggOtherSum ψ ((sk : F) • g₁) rOther (items.erase ⟨(sk : F) • g₁, mStar⟩) -
      aggSignedSum ((sk : F) • g₁) signedLog (items.erase ⟨(sk : F) • g₁, mStar⟩) -
      ((aggExtraMsgs ((sk : F) • g₁) (signedLog.map Prod.fst)
        (items.erase ⟨(sk : F) • g₁, mStar⟩)).map fun m => rHon m • ((sk : F) • g₀)).sum =
      saltedAggPeel ψ (mergeTable ((sk : F) • g₁) rOther rHon) ((sk : F) • g₁) mStar items
        elem := by
  let pk₁ := (sk : F) • g₁
  let log := signedLog.map Prod.fst
  let rest := items.erase ⟨pk₁, mStar⟩
  let f : SaltedAggEntry G₁ M → G₀ := fun e => mergeTable pk₁ rOther rHon e • ψ e.pk
  have h1 : (rest.filter fun e => decide (e.pk ≠ pk₁)).map (fun e => rOther e • ψ e.pk) =
      (rest.filter fun e => decide (e.pk ≠ pk₁)).map f :=
    List.map_congr_left fun e he => by
      simp [f, mergeTable, of_decide_eq_true (List.mem_filter.mp he).2]
  have h2 : (rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∈ log)).map
      (fun e => lookupSig signedLog e.msg) =
      (rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∈ log)).map f :=
    List.map_congr_left fun e he => by
      have hc := of_decide_eq_true (List.mem_filter.mp he).2
      simp [f, mergeTable, hc.1, pk₁, hψ_sk,
        lookupSig_eq_of_inv (fun m => rHon m • ((sk : F) • g₀)) hinv hc.2]
  have h3 : (rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∉ log)).map
      (fun e => rHon e.msg • ((sk : F) • g₀)) =
      (rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∉ log)).map f :=
    List.map_congr_left fun e he => by
      simp [f, mergeTable, (of_decide_eq_true (List.mem_filter.mp he).2).1, pk₁, hψ_sk]
  rw [sub_sub, sub_sub, ← add_assoc, aggOtherSum, aggSignedSum, aggExtraMsgs, List.map_map,
    show (fun m => rHon m • ((sk : F) • g₀)) ∘ SaltedAggEntry.msg =
      fun e => rHon e.msg • ((sk : F) • g₀) from rfl,
    h1, h2, h3, ← List.sum_append, ← List.sum_append, ← List.map_append, ← List.map_append,
    (((perm_partition_three pk₁ log rest).map f).sum_eq).symm, saltedAggPeel]

private theorem eval_simForge_eq_fdhSim (hψ_sk : ψ ((sk : F) • g₁) = (sk : F) • g₀)
    (bRem : ℕ) {signedLog : List (M × G₀)}
    (hinv : ∀ p ∈ signedLog, p.2 = rHon p.1 • ((sk : F) • g₀))
    (sim' : SaltedFdhSimState M) (items : List (SaltedAggEntry G₁ M)) (sig : SaltedAggSig Salt G₀) :
    let pk₁ := (sk : F) • g₁
    let log := signedLog.map Prod.fst
    ProbComp.eval (do
        let out ← (if items.length ≤ maxAgg ∧ items.Nodup ∧ sig.salt = a then
          match saltedAggFindTarget pk₁ log items with
          | some mStar => pure (some (saltedAggPeel ψ (mergeTable pk₁ rOther rHon) pk₁ mStar
              items sig.elem))
          | none => pure none
        else pure none : ProbComp (Option G₀))
        return match out with | none => false | some w => decide (w = (sk : F) • y)) =
      ProbComp.eval ((ProbOracleComp.runState
          (pure (aggForgeQuery (State := State) ψ pk₁ maxAgg m0 a rOther signedLog items sig))
          (saltedFdhPlantOracle (fun s => blsPerm s) sk () H0_fdh
            (scalarTableEquiv g₀ hg₀ sk rHon) y idx)).run sim' >>=
        aggFdhSimCont g₀ hg₀ ψ g₁ maxAgg q m0 sk a H0 rOther H0_fdh rHon y idx B bRem) := by
  intro pk₁ log
  dsimp only [aggForgeQuery]
  by_cases hcond : items.length ≤ maxAgg ∧ items.Nodup ∧ sig.salt = a
  · rw [ite_eq_left hcond, ite_eq_left hcond]
    cases hfind : saltedAggFindTarget pk₁ log items with
    | none =>
      simp only [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure]
      exact eval_fdhSimCont_abort g₀ hg₀ ψ g₁ maxAgg q m0 sk a H0 rOther H0_fdh rHon y idx B m0 _
        sim'
    | some mStar =>
      obtain ⟨_, _, hfilLen, _⟩ := findTarget_some_props hcond.1 hcond.2.1 hfind
      dsimp only [log] at hfilLen
      have hpeel := sim_peel_eq g₀ ψ g₁ sk rOther rHon hψ_sk hinv items mStar sig.elem
      cases hextra : aggExtraMsgs pk₁ (signedLog.map Prod.fst) (items.erase ⟨pk₁, mStar⟩) with
      | nil =>
        simp only [runState_pure, StateT.run_pure, pure_bind, hextra, aggFdhSimCont,
          ProbComp.eval_pure]
        rw [hextra, List.map_nil, List.sum_nil, sub_zero] at hpeel
        rw [hpeel]
        exact congrArg PMF.pure (decide_eq_decide.mpr (blsPerm_eq_iff sk _ y))
      | cons m' pend =>
        have h1 := congrArg List.length hextra
        rw [List.length_cons] at h1
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bRem + (maxAgg - 1) ≠ 0)
        simp only [runState_pure, StateT.run_pure, pure_bind, hextra, aggFdhSimCont, hk,
          ProbComp.eval_pure, scalarTableEquiv_apply g₀ hg₀ sk]
        rw [eval_fdhSimLoop_peel g₀ hg₀ ψ g₁ maxAgg q m0 sk a H0 rOther H0_fdh rHon y idx B mStar
          pend k _ _ _ (by omega)]
        rw [hextra, List.map_cons, List.sum_cons, ← sub_sub] at hpeel
        rw [hpeel]
        exact congrArg PMF.pure (decide_eq_decide.mpr (blsPerm_eq_iff sk _ y))
  · rw [ite_eq_right hcond, ite_eq_right hcond]
    simp only [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure]
    exact eval_fdhSimCont_abort g₀ hg₀ ψ g₁ maxAgg q m0 sk a H0 rOther H0_fdh rHon y idx B m0 _
      sim'

private theorem eval_simLoop_eq_fdhSimCont (hψ_sk : ψ ((sk : F) • g₁) = (sk : F) • g₀) :
    ∀ (bRem : ℕ) (signedLog : List (M × G₀)) (bReply : Option (State × G₀))
      (sim : SaltedFdhSimState M),
      (∀ p ∈ signedLog, p.2 = rHon p.1 • ((sk : F) • g₀)) →
      ProbComp.eval (do
          let out ← saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0
            (mergeTable ((sk : F) • g₁) rOther rHon) y idx B bRem (signedLog.map Prod.fst) bReply
            sim
          return match out with | none => false | some w => decide (w = (sk : F) • y)) =
        ProbComp.eval ((ProbOracleComp.runState
            (aggStepToFdh g₀ ψ ((sk : F) • g₁) maxAgg m0 a H0 rOther B bRem signedLog bReply)
            (saltedFdhPlantOracle (fun s => blsPerm s) sk () H0_fdh
              (scalarTableEquiv g₀ hg₀ sk rHon) y idx)).run sim >>=
          aggFdhSimCont g₀ hg₀ ψ g₁ maxAgg q m0 sk a H0 rOther H0_fdh rHon y idx B bRem)
  | bRem, signedLog, bReply, sim, hinv => by
    rw [saltedAggSimLoop, aggStepToFdh, runState_bind, StateT.run_bind,
      runState_simulate_aggRoHandler g₀ hg₀ ((sk : F) • g₁) sk, bind_assoc, bind_assoc,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun (resp, sim') => ?_)
    cases resp with
    | forge items sig =>
      exact eval_simForge_eq_fdhSim g₀ hg₀ ψ g₁ maxAgg q m0 sk a H0 rOther H0_fdh rHon y idx B
        hψ_sk bRem hinv sim' items sig
    | sign m st' =>
      cases bRem with
      | zero =>
        simp only [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure]
        exact eval_fdhSimCont_abort g₀ hg₀ ψ g₁ maxAgg q m0 sk a H0 rOther H0_fdh rHon y idx B m _
          sim'
      | succ bRem' =>
        simp only [runState_pure, StateT.run_pure, pure_bind, mergeTable, ↓reduceIte]
        dsimp only [aggFdhSimCont]
        rw [show bRem' + 1 + (maxAgg - 1) = (bRem' + (maxAgg - 1)) + 1 by omega]
        simp only [scalarTableEquiv_apply g₀ hg₀ sk]
        rw [saltedFdhSimLoop, aggToFdh]
        refine (eval_simLoop_eq_fdhSimCont hψ_sk bRem' ((m, rHon m • ((sk : F) • g₀)) :: signedLog)
          (some (st', rHon m • ((sk : F) • g₀)))
          ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩
          fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hinv p)).trans ?_
        congr 2
        funext ⟨resp', s'⟩
        cases resp' with
        | forge _ _ => rfl
        | sign _ _ =>
          dsimp only [aggFdhSimCont]
          cases (bRem' + (maxAgg - 1)) <;> rfl

end SimLoopEquiv

/-- Exact initial-state distributional equivalence between the trapdoor-free co-CDH simulation loop
`saltedAggSimLoop` and the planted FDH simulation loop `saltedFdhSimLoop` driven by `aggToFdh`. -/
public theorem eval_simLoop_eq_fdhSim [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq G₀] {g₀ : G₀} (hg₀ : Function.Bijective fun k : F => k • g₀) {g₁ : G₁}
    {ψ : G₁ →ₗ[F] G₀} (maxAgg q : ℕ) (m0 : M) (sk : Fˣ) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
    (H0_fdh : Unit × M → G₀) (rHon : M → F) (y : G₀) (idx : ℕ)
    (B : SaltedAggOnline G₁ Salt M G₀ State)
    (hψ_sk : ψ ((sk : F) • g₁) = (sk : F) • g₀) :
    ProbComp.eval (do
        let out ← saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0
          (mergeTable ((sk : F) • g₁) rOther rHon) y idx B q [] none ⟨[], 0, none⟩
        return match out with | none => false | some w => decide (w = (sk : F) • y)) =
      ProbComp.eval (saltedFdhSimLoop (fun s => blsPerm s) sk () H0_fdh
        (scalarTableEquiv g₀ hg₀ sk rHon) y idx (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B)
        (q + (maxAgg - 1)) none ⟨[], 0, none⟩) := by
  rw [saltedFdhSimLoop, aggToFdh]
  refine (eval_simLoop_eq_fdhSimCont g₀ hg₀ ψ g₁ maxAgg q m0 sk a H0 rOther H0_fdh rHon y idx B
    hψ_sk q [] none ⟨[], 0, none⟩ (by simp)).trans ?_
  congr 2
  funext ⟨resp, s'⟩
  cases resp with
  | forge _ _ => simp [aggFdhSimCont]
  | sign _ _ =>
    dsimp only [aggFdhSimCont]
    cases (q + (maxAgg - 1)) <;> rfl

/-- Under uniform `rOther`, `saltedFdhTargetInvertGame` on `aggToFdh` equals uniform `idx` over
`(q + (maxAgg - 1) + 1) * T` followed by `saltedAggSimLoop`. -/
public theorem saltedFdhTarget_aggToFdh_eq [Fintype G₁] [DecidableEq G₁] [Fintype G₀]
    [DecidableEq G₀] [Fintype M] [DecidableEq M] [DecidableEq Salt]
    [Fintype F] [DecidableEq F] (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (hψ : ∀ s : F, ψ (s • g₁) = s • g₀)
    (maxAgg q T : ℕ) (hT : 0 < T) (m0 : M) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (B : SaltedAggOnline G₁ Salt M G₀ State) :
    (uniformOracle (SaltedAggEntry G₁ M) F).bind (fun rOther =>
      saltedFdhTargetInvertGame (fun s => blsPerm s) (q + (maxAgg - 1)) T
        (⟨∅, Finset.card_empty.le, fun _ => 0⟩ : BitFixingOracle (Unit × M) G₀ 0)
        (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B)) =
      (@PMF.uniformOfFintype (Fin ((q + (maxAgg - 1) + 1) * T)) _
        ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩).bind fun idx =>
        (PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype G₀).bind fun y =>
          (uniformOracle (SaltedAggEntry G₁ M) F).bind fun r =>
            ProbComp.eval do
              let out ← saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0 r y
                idx.val B q [] none ⟨[], 0, none⟩
              return match out with | none => false | some w => decide (w = (sk : F) • y) := by
  have hQ : 0 < (q + (maxAgg - 1) + 1) * T := Nat.mul_pos (Nat.succ_pos _) hT
  let uIdx := @PMF.uniformOfFintype (Fin ((q + (maxAgg - 1) + 1) * T)) _
    ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
  let k (sk : Fˣ) (y : G₀) (idx : Fin ((q + (maxAgg - 1) + 1) * T))
      (r : SaltedAggEntry G₁ M → F) : PMF Bool :=
    ProbComp.eval do
      let out ← saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0 r y idx.val B
        q [] none ⟨[], 0, none⟩
      return match out with | none => false | some w => decide (w = (sk : F) • y)
  have hre :
      (uniformOracle (SaltedAggEntry G₁ M) F).bind (fun rOther =>
        saltedFdhTargetInvertGame (fun s => blsPerm s) (q + (maxAgg - 1)) T
          (⟨∅, Finset.card_empty.le, fun _ => 0⟩ : BitFixingOracle (Unit × M) G₀ 0)
          (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B)) =
        (uniformOracle (SaltedAggEntry G₁ M) F).bind fun rOther =>
          (PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype G₀).bind fun y =>
            (uniformOracle M F).bind fun rHon => uIdx.bind fun idx =>
              k sk y idx (mergeTable ((sk : F) • g₁) rOther rHon) := by
    refine congrArg (PMF.bind _) (funext fun rO => ?_)
    simp only [saltedFdhTargetInvertGame, dite_eq_left hQ,
      Probability.PMF.uniformOfFintype_unit, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun y => ?_))
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => _) fun H0_fdh _ => ?_).trans
      (PMF.bind_const _ _)
    rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv (scalarTableEquiv g₀ hg₀ sk),
      PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun rHon =>
      congrArg (PMF.bind uIdx) (funext fun idx => ?_))
    exact (eval_simLoop_eq_fdhSim hg₀ maxAgg q m0 sk a H0 rO H0_fdh rHon y idx.val B
      (hψ (sk : F))).symm
  rw [hre, PMF.bind_comm (uniformOracle (SaltedAggEntry G₁ M) F)]
  refine (congrArg (PMF.bind (PMF.uniformOfFintype Fˣ)) (funext fun sk =>
    (PMF.bind_comm (uniformOracle (SaltedAggEntry G₁ M) F) (PMF.uniformOfFintype G₀) _).trans
      (congrArg (PMF.bind (PMF.uniformOfFintype G₀)) (funext fun y =>
        ((congrArg (PMF.bind (uniformOracle (SaltedAggEntry G₁ M) F)) (funext fun rO =>
          PMF.bind_comm (uniformOracle M F) uIdx _)).trans
          (PMF.bind_comm (uniformOracle (SaltedAggEntry G₁ M) F) uIdx _)).trans
          (congrArg (PMF.bind uIdx) (funext fun idx =>
            bind_mergeTable ((sk : F) • g₁) (k sk y idx))))))).trans ?_
  exact (congrArg (PMF.bind (PMF.uniformOfFintype Fˣ)) (funext fun sk =>
    PMF.bind_comm (PMF.uniformOfFintype G₀) uIdx _)).trans
    (PMF.bind_comm (PMF.uniformOfFintype Fˣ) uIdx _)

end TargetEquiv

section Unplanted

variable {F G₀ G₁ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]

omit [AddCommGroup G₁] [Module F G₁] in
private theorem saltedAggPlantOracle_eq_of_lt (g₀ : G₀) (pk₁ : G₁) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (r : SaltedAggEntry G₁ M → F) (y : G₀)
    (targetIdx : ℕ) (a' : Salt) (e : SaltedAggEntry G₁ M) {sim : SaltedFdhSimState M}
    (hpl : sim.planted = none) (hlt : sim.roCount < targetIdx) :
    saltedAggPlantOracle g₀ pk₁ a H0 r y targetIdx (a', e) sim =
      pure (if a' ≠ a then H0 (a', e) else r e • g₀,
        if a' ≠ a ∨ e.pk ≠ pk₁ ∨ e.msg ∈ sim.seen then sim
        else ⟨e.msg :: sim.seen, sim.roCount + 1, none⟩) := by
  dsimp only [saltedAggPlantOracle, saltedFdhPlantOracle]
  by_cases ha : a' ≠ a
  · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, true_or]
  · by_cases hpk : e.pk = pk₁
    · have hr : r ⟨pk₁, e.msg⟩ = r e := by cases e; cases hpk; rfl
      have hne : sim.roCount ≠ targetIdx := Nat.ne_of_lt hlt
      by_cases hm : e.msg ∈ sim.seen
      · simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte, hpk, hpl, hm, hr, or_true]
      · simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte, hpk, hpl, hm, hne, hr, or_self]
    · simp only [ha, ne_eq, ↓reduceIte, hpk, not_false_eq_true, true_or, or_true]

omit [AddCommGroup G₁] [Module F G₁] in
private theorem runState_saltedAggPlantOracle_inl {α : Type}
    (g₀ : G₀) (pk₁ : G₁) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (r : SaltedAggEntry G₁ M → F) (y : G₀) (targetIdx : ℕ) (d : ℕ)
    (cont : Fin (d + 1) → ProbOracleComp (fun _ : Salt × SaltedAggEntry G₁ M => G₀) α)
    (sim : SaltedFdhSimState M) :
    (ProbOracleComp.runState (OracleComp.query (Sum.inl d) >>= cont)
        (saltedAggPlantOracle g₀ pk₁ a H0 r y targetIdx)).run sim =
      ProbComp.unifFin d >>= fun c => (ProbOracleComp.runState (cont c)
        (saltedAggPlantOracle g₀ pk₁ a H0 r y targetIdx)).run sim := by
  rw [runState_bind]
  rfl

omit [AddCommGroup G₁] [Module F G₁] in
private theorem runState_saltedAggPlantOracle_inr {α : Type}
    (g₀ : G₀) (pk₁ : G₁) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (r : SaltedAggEntry G₁ M → F) (y : G₀) (targetIdx : ℕ)
    (x : Salt × SaltedAggEntry G₁ M)
    (cont : G₀ → ProbOracleComp (fun _ : Salt × SaltedAggEntry G₁ M => G₀) α)
    (sim : SaltedFdhSimState M) (hpl : sim.planted = none) (hlt : sim.roCount < targetIdx) :
    (ProbOracleComp.runState (OracleComp.query (Sum.inr x) >>= cont)
        (saltedAggPlantOracle g₀ pk₁ a H0 r y targetIdx)).run sim =
      (ProbOracleComp.runState
        (cont (if x.1 ≠ a then H0 x else r x.2 • g₀))
        (saltedAggPlantOracle g₀ pk₁ a H0 r y targetIdx)).run
        (if x.1 ≠ a ∨ x.2.pk ≠ pk₁ ∨ x.2.msg ∈ sim.seen then sim
         else ⟨x.2.msg :: sim.seen, sim.roCount + 1, none⟩) := by
  rcases x with ⟨a', e⟩
  change (ProbOracleComp.runState
    (ProbOracleComp.query (spec := fun _ : Salt × SaltedAggEntry G₁ M => G₀) (a', e) >>= cont)
    _).run sim = _
  rw [runState_bind, runState_query, StateT.run_bind]
  dsimp only [StateT.run]
  rw [saltedAggPlantOracle_eq_of_lt g₀ pk₁ a H0 r y targetIdx a' e hpl hlt, pure_bind]

omit [AddCommGroup G₁] [Module F G₁] in
private theorem runState_saltedAggPlantOracle_const_y {α : Type}
    (g₀ : G₀) (pk₁ : G₁) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (r : SaltedAggEntry G₁ M → F) (y : G₀) (targetIdx : ℕ) :
    ∀ {k : ℕ} {p : ProbOracleComp (fun _ : Salt × SaltedAggEntry G₁ M => G₀) α},
      p.IsQueryBounded k →
      ∀ sim : SaltedFdhSimState M,
        sim.planted = none → sim.roCount + k ≤ targetIdx →
        (ProbOracleComp.runState p
            (saltedAggPlantOracle g₀ pk₁ a H0 r y targetIdx)).run sim =
          (ProbOracleComp.runState p
            (saltedAggPlantOracle g₀ pk₁ a H0 r 0 targetIdx)).run sim
  | k, p, hp, sim, hpl, hle => by
    induction hp generalizing sim with
    | pure _ _ => rfl
    | liftBind q cont m _ ih =>
      cases q with
      | inl d =>
        rw [runState_saltedAggPlantOracle_inl g₀ pk₁ a H0 r y targetIdx d cont sim,
          runState_saltedAggPlantOracle_inl g₀ pk₁ a H0 r 0 targetIdx d cont sim]
        exact congrArg (_ >>= ·) (funext fun c => ih c sim hpl (by omega))
      | inr x =>
        dsimp only [Sum.elim_inr] at hle
        rw [runState_saltedAggPlantOracle_inr g₀ pk₁ a H0 r y targetIdx x cont sim hpl
            (by omega),
          runState_saltedAggPlantOracle_inr g₀ pk₁ a H0 r 0 targetIdx x cont sim hpl
            (by omega)]
        by_cases hcond : x.1 ≠ a ∨ x.2.pk ≠ pk₁ ∨ x.2.msg ∈ sim.seen
        · simp only [hcond, ↓reduceIte]
          exact ih _ sim hpl (by omega)
        · simp only [hcond, ↓reduceIte]
          exact ih _ ⟨x.2.msg :: sim.seen, sim.roCount + 1, none⟩ rfl (by dsimp only; omega)

omit [AddCommGroup G₁] [Module F G₁] in
private theorem saltedAggPlantOracle_planted_none {α : Type}
    (g₀ : G₀) (pk₁ : G₁) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (r : SaltedAggEntry G₁ M → F) (y : G₀) (targetIdx : ℕ) :
    ∀ {k : ℕ} {p : ProbOracleComp (fun _ : Salt × SaltedAggEntry G₁ M => G₀) α},
      p.IsQueryBounded k →
      ∀ sim : SaltedFdhSimState M,
        sim.planted = none → sim.roCount + k ≤ targetIdx →
        ∀ v sim', (v, sim') ∈ (ProbComp.eval ((ProbOracleComp.runState p
            (saltedAggPlantOracle g₀ pk₁ a H0 r y targetIdx)).run sim)).support →
          sim'.planted = none
  | k, p, hp, sim, hpl, hle, v, sim', hmem => by
    induction hp generalizing sim with
    | pure _ _ =>
      simp only [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      exact hmem.2 ▸ hpl
    | liftBind q cont m _ ih =>
      cases q with
      | inl d =>
        rw [runState_saltedAggPlantOracle_inl g₀ pk₁ a H0 r y targetIdx d cont sim,
          ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
        rcases hmem with ⟨c, _, h2⟩
        exact ih c sim hpl (by omega) h2
      | inr x =>
        dsimp only [Sum.elim_inr] at hle
        rw [runState_saltedAggPlantOracle_inr g₀ pk₁ a H0 r y targetIdx x cont sim hpl
          (by omega)] at hmem
        by_cases hcond : x.1 ≠ a ∨ x.2.pk ≠ pk₁ ∨ x.2.msg ∈ sim.seen
        · simp only [hcond, ↓reduceIte] at hmem
          exact ih _ sim hpl (by omega) hmem
        · simp only [hcond, ↓reduceIte] at hmem
          exact ih _ ⟨x.2.msg :: sim.seen, sim.roCount + 1, none⟩ rfl (by dsimp only; omega) hmem

omit [AddCommGroup G₁] [Module F G₁] in
private theorem saltedAggPlantOracle_roCount_le {α : Type}
    (g₀ : G₀) (pk₁ : G₁) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (r : SaltedAggEntry G₁ M → F) (y : G₀) (targetIdx : ℕ) {k : ℕ}
    {p : ProbOracleComp (fun _ : Salt × SaltedAggEntry G₁ M => G₀) α}
    (hp : p.IsQueryBounded k) (sim : SaltedFdhSimState M) (v : α) (sim' : SaltedFdhSimState M)
    (hmem : (v, sim') ∈ (ProbComp.eval ((ProbOracleComp.runState p
        (saltedAggPlantOracle g₀ pk₁ a H0 r y targetIdx)).run sim)).support) :
    sim'.roCount ≤ sim.roCount + k :=
  ProbOracleComp.measure_runState_le hp (saltedAggPlantOracle g₀ pk₁ a H0 r y targetIdx)
    SaltedFdhSimState.roCount (fun ⟨a', e⟩ s z hz => by
      dsimp only [saltedAggPlantOracle, saltedFdhPlantOracle, StateT.run] at hz
      cases hs : s.planted <;> simp only [hs] at hz
      · split_ifs at hz <;> simp_all [ProbComp.eval_pure]
      · split_ifs at hz <;> simp_all [ProbComp.eval_pure]) sim (v, sim') hmem

private theorem eval_saltedAggSimLoop_const_y {T : ℕ}
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (pk₀ : G₀) (pk₁ : G₁) (maxAgg : ℕ) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (r : SaltedAggEntry G₁ M → F) (y : G₀)
    (targetIdx : ℕ) {B : SaltedAggOnline G₁ Salt M G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀)) (sim : SaltedFdhSimState M),
      sim.planted = none → sim.roCount + (rem + 1) * T ≤ targetIdx →
      ProbComp.eval (saltedAggSimLoop g₀ ψ pk₀ pk₁ maxAgg a H0 r y targetIdx B rem log st sim) =
        ProbComp.eval (saltedAggSimLoop g₀ ψ pk₀ pk₁ maxAgg a H0 r 0 targetIdx B rem log st sim)
  | rem, log, st, sim, hpl, hle => by
    rw [saltedAggSimLoop, saltedAggSimLoop, ProbComp.eval_bind, ProbComp.eval_bind]
    have hTle : T ≤ (rem + 1) * T := Nat.le_mul_of_pos_left T (Nat.succ_pos rem)
    rw [← runState_saltedAggPlantOracle_const_y g₀ pk₁ a H0 r y targetIdx
      (hB ⟨pk₁, a, st⟩) sim hpl (by omega)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨resp, sim'⟩ hmem => ?_
    have hpl' := saltedAggPlantOracle_planted_none g₀ pk₁ a H0 r y targetIdx
      (hB ⟨pk₁, a, st⟩) sim hpl (by omega) resp sim' hmem
    have hro' := saltedAggPlantOracle_roCount_le g₀ pk₁ a H0 r y targetIdx
      (hB ⟨pk₁, a, st⟩) sim resp sim' hmem
    cases resp with
    | forge _ _ => rfl
    | sign m st' =>
      cases rem with
      | zero => rfl
      | succ rem' =>
        exact eval_saltedAggSimLoop_const_y g₀ ψ pk₀ pk₁ maxAgg a H0 r y targetIdx hB rem'
          (m :: log) _ ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩ hpl' (by
            dsimp only
            have hstep : (rem' + 1) * T + T = (rem' + 1 + 1) * T := by ring
            omega)

/-- When `targetIdx >= (q + 1) * T`, `y` is never planted in `saltedAggSimLoop`, so the
co-CDH success probability averaged over `y <- G0` is at most `1 / |G0|`. -/
public theorem saltedAggSimLoop_unplanted_avg_le [Fintype G₀] [DecidableEq G₀] {T : ℕ}
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg q : ℕ) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (r : SaltedAggEntry G₁ M → F)
    (sk : Fˣ) {B : SaltedAggOnline G₁ Salt M G₀ State} (hB : ∀ c, (B c).IsQueryBounded T)
    (targetIdx : ℕ) (hidx : (q + 1) * T ≤ targetIdx) :
    Game.succProbability ((PMF.uniformOfFintype G₀).bind fun y => ProbComp.eval do
        let out ← saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0 r y
          targetIdx B q [] none ⟨[], 0, none⟩
        return match out with | none => false | some w => decide (w = (sk : F) • y)) ≤
      (Fintype.card G₀ : ℝ≥0)⁻¹ := by
  let p := ProbComp.eval (saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0 r 0
    targetIdx B q [] none ⟨[], 0, none⟩)
  have hconst (y : G₀) :
      (ProbComp.eval do
          let out ← saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0 r y
            targetIdx B q [] none ⟨[], 0, none⟩
          return match out with | none => false | some w => decide (w = (sk : F) • y)) true =
        ∑' o : Option G₀, p o * (match o with
          | none => 0
          | some w => if w = (sk : F) • y then (1 : ℝ≥0∞) else 0) := by
    rw [ProbComp.eval_bind, PMF.bind_apply,
      eval_saltedAggSimLoop_const_y g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0 r y
        targetIdx hB q [] none ⟨[], 0, none⟩ rfl (by simpa using hidx)]
    refine tsum_congr fun o => ?_
    cases o <;> simp [p, ProbComp.eval_pure, PMF.pure_apply]
  have hsum_eq :
      (∑ y : G₀, (ProbComp.eval do
          let out ← saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0 r y
            targetIdx B q [] none ⟨[], 0, none⟩
          return match out with | none => false | some w => decide (w = (sk : F) • y)) true) =
        ∑ y : G₀, ∑ o : Option G₀, p o * (match o with
          | none => 0
          | some w => if w = (sk : F) • y then (1 : ℝ≥0∞) else 0) :=
    Finset.sum_congr rfl fun y _ => (hconst y).trans (tsum_fintype _)
  rw [Game.succProbability, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
    PMF.bind_apply, tsum_fintype]
  simp_rw [PMF.uniformOfFintype_apply, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((hsum_eq.trans Finset.sum_comm).trans_le ?_)
    (zero_le (α := ℝ≥0∞))).trans_eq (mul_one _)
  calc ∑ o : Option G₀, ∑ y : G₀, p o * (match o with
        | none => 0
        | some w => if w = (sk : F) • y then (1 : ℝ≥0∞) else 0)
      = ∑ o : Option G₀, p o * (match o with | none => (0 : ℝ≥0∞) | some _ => 1) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [← Finset.mul_sum]
        cases o with
        | none => simp only [Finset.sum_const_zero, mul_zero]
        | some w =>
          have hcon : (∑ y : G₀, if w = (sk : F) • y then (1 : ℝ≥0∞) else 0) =
              ∑ y : G₀, if y = (sk : F)⁻¹ • w then (1 : ℝ≥0∞) else 0 :=
            Finset.sum_congr rfl fun y _ => by
              by_cases hy : y = (sk : F)⁻¹ • w
              · simp only [hy, ← mul_smul, mul_inv_cancel₀ sk.ne_zero, one_smul, ↓reduceIte]
              · simp only [hy, ↓reduceIte, show w ≠ (sk : F) • y from fun h =>
                  hy (by rw [h, ← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul])]
          rw [hcon, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte, mul_one]
    _ ≤ ∑ o : Option G₀, p o := Finset.sum_le_sum fun o _ => by cases o <;> simp
    _ = 1 := by simpa [tsum_fintype] using p.tsum_coe

end Unplanted

end Cslib.Crypto.AIROM.SaltedAggregateSig
