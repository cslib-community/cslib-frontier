/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Adapter

/-!
# Internal Co-CDH Target-Game Simulation Adapter

Internal proof scaffolding for `CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Reduction`
(not re-exported by the public umbrella `SaltedAggregateSig.lean`). Bridges the planted FDH target
game `SaltedFDH.saltedFdhSimLoop` (driven by `aggToFdh`) to the trapdoor-free co-CDH simulation
loop `saltedAggSimLoop` via scalar-table reparameterization `scalarTableEquiv`.
-/

namespace Cslib.Crypto.AIROM.SaltedAggregateSig

open Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH

/-- Merge non-challenge scalar table `rOther` with challenge-key scalar table `rHon`. -/
@[expose] public def mergeTable {F G₁ M : Type} [DecidableEq G₁] (pk₁ : G₁)
    (rOther : SaltedAggEntry G₁ M → F) (rHon : M → F) : SaltedAggEntry G₁ M → F :=
  fun e => if e.pk = pk₁ then rHon e.msg else rOther e

/-- Merging independent uniform `(rOther, rHon)` via `mergeTable` yields a uniform scalar table. -/
public theorem bind_mergeTable {F G₁ M β : Type} [Fintype F] [Zero F] [Fintype G₁] [DecidableEq G₁]
    [Fintype M] [DecidableEq M] (pk₁ : G₁) (k : (SaltedAggEntry G₁ M → F) → PMF β) :
    (uniformOracle (SaltedAggEntry G₁ M) F).bind (fun rOther =>
      (uniformOracle M F).bind fun rHon => k (mergeTable pk₁ rOther rHon)) =
      (uniformOracle (SaltedAggEntry G₁ M) F).bind k := by
  let O_r : BitFixingOracle (SaltedAggEntry G₁ M) F 0 := ⟨∅, le_rfl, fun _ => 0⟩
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

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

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

private theorem eval_fdhSimLoop_abort [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq G₀] (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg q : ℕ) (m0 : M) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (sk : Fˣ) (H0_fdh : Unit × M → G₀)
    (rG : M → G₀) (y : G₀) (idx : ℕ) (dummy : M) :
    ∀ (r : ℕ) (sig : SaltedFdhSig Unit G₀) (sim : SaltedFdhSimState M),
      ProbComp.eval (saltedFdhSimLoop (fun s => blsPerm s) sk () H0_fdh rG y idx
        (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B) r (some (.abort dummy, sig)) sim) =
        PMF.pure false
  | 0, _, _ => by
    rw [saltedFdhSimLoop, aggToFdh]
    simp [runState_pure, StateT.run_pure, ProbComp.eval_pure]
  | r' + 1, _, _ => by
    rw [saltedFdhSimLoop, aggToFdh]
    simp only [runState_pure, StateT.run_pure, pure_bind]
    exact eval_fdhSimLoop_abort g₀ ψ g₁ maxAgg q m0 a H0 rOther B sk H0_fdh rG y idx dummy r' _ _

private theorem eval_fdhSimCont_abort [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq G₀] (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg q : ℕ) (m0 : M) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (sk : Fˣ) (H0_fdh : Unit × M → G₀)
    (rG : M → G₀) (y : G₀) (idx : ℕ) (dummy : M) (n : ℕ) (s' : SaltedFdhSimState M) :
    PMF.pure false = ProbComp.eval (match n with
      | 0 => pure false
      | k + 1 => saltedFdhSimLoop (fun s => blsPerm s) sk () H0_fdh rG y idx
          (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B) k
          (some (.abort dummy, ⟨(), rG dummy⟩)) ⟨dummy :: s'.seen, s'.roCount, s'.planted⟩) := by
  cases n with
  | zero => simp [ProbComp.eval_pure]
  | succ k => exact (eval_fdhSimLoop_abort g₀ ψ g₁ maxAgg q m0 a H0 rOther B sk H0_fdh rG y idx
      dummy k _ _).symm

private theorem eval_fdhSimLoop_peel [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq G₀] (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg q : ℕ) (m0 : M) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (sk : Fˣ) (H0_fdh : Unit × M → G₀)
    (rHon : M → F) (y : G₀) (idx : ℕ) (target : M) :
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
    refine (eval_fdhSimLoop_peel g₀ hg₀ ψ g₁ maxAgg q m0 a H0 rOther B sk H0_fdh rHon y idx target
      rest r' (acc - sig.preimage) ⟨(), rHon m' • ((sk : F) • g₀)⟩ _ (by simpa using hlen)).trans ?_
    dsimp only
    simp only [List.map_cons, List.sum_cons, sub_sub, add_assoc]

private theorem sim_peel_eq [DecidableEq G₁] [DecidableEq M]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    {ψ : G₁ →ₗ[F] G₀} (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (sk : Fˣ) (rOther : SaltedAggEntry G₁ M → F) (rHon : M → F)
    {signedLog : List (M × G₀)} (hinv : ∀ p ∈ signedLog, p.2 = rHon p.1 • ((sk : F) • g₀))
    (items : List (SaltedAggEntry G₁ M)) (mStar : M) (elem : G₀) :
    elem -
      (((items.erase ⟨(sk : F) • g₁, mStar⟩).filter fun e => decide (e.pk ≠ (sk : F) • g₁)).map
        fun e => rOther e • ψ e.pk).sum -
      (((items.erase ⟨(sk : F) • g₁, mStar⟩).filter fun e =>
        decide (e.pk = (sk : F) • g₁ ∧ e.msg ∈ signedLog.map Prod.fst)).map
        fun e => lookupSig signedLog e.msg).sum -
      ((((items.erase ⟨(sk : F) • g₁, mStar⟩).filter fun e =>
        decide (e.pk = (sk : F) • g₁ ∧ e.msg ∉ signedLog.map Prod.fst)).map
        SaltedAggEntry.msg).map fun m => rHon m • ((sk : F) • g₀)).sum =
      saltedAggPeel ψ (mergeTable ((sk : F) • g₁) rOther rHon) ((sk : F) • g₁) mStar items
        elem := by
  let pk₁ := (sk : F) • g₁
  let log := signedLog.map Prod.fst
  let rest := items.erase ⟨pk₁, mStar⟩
  let f : SaltedAggEntry G₁ M → G₀ := fun e => mergeTable pk₁ rOther rHon e • ψ e.pk
  have hpsi : ψ pk₁ = (sk : F) • g₀ := psi_smul_g₁ hpair hψ (sk : F)
  have h1 : (rest.filter fun e => decide (e.pk ≠ pk₁)).map (fun e => rOther e • ψ e.pk) =
      (rest.filter fun e => decide (e.pk ≠ pk₁)).map f :=
    List.map_congr_left fun e he => by
      simp [f, mergeTable, of_decide_eq_true (List.mem_filter.mp he).2]
  have h2 : (rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∈ log)).map
      (fun e => lookupSig signedLog e.msg) =
      (rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∈ log)).map f :=
    List.map_congr_left fun e he => by
      have hc : e.pk = pk₁ ∧ e.msg ∈ log := of_decide_eq_true (List.mem_filter.mp he).2
      rw [lookupSig_eq_of_inv (fun m => rHon m • ((sk : F) • g₀)) hinv hc.2]
      simp [f, mergeTable, hc.1, hpsi]
  have h3 : (rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∉ log)).map
      (fun e => rHon e.msg • ((sk : F) • g₀)) =
      (rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∉ log)).map f :=
    List.map_congr_left fun e he => by
      simp [f, mergeTable, (of_decide_eq_true (List.mem_filter.mp he).2).1, hpsi]
  rw [sub_sub, sub_sub, ← add_assoc, List.map_map,
    show (fun m => rHon m • ((sk : F) • g₀)) ∘ SaltedAggEntry.msg =
      fun e => rHon e.msg • ((sk : F) • g₀) from rfl,
    h1, h2, h3, ← List.sum_append, ← List.sum_append, ← List.map_append, ← List.map_append,
    (((perm_partition_three pk₁ log rest).map f).sum_eq).symm, saltedAggPeel]

private theorem eval_simForge_eq_fdhSim [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq G₀] {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀}
    (hg₀ : Function.Bijective fun k : F => k • g₀) {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    {ψ : G₁ →ₗ[F] G₀} (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (maxAgg q : ℕ) (m0 : M) (sk : Fˣ) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (rOther : SaltedAggEntry G₁ M → F) (H0_fdh : Unit × M → G₀) (rHon : M → F) (y : G₀) (idx : ℕ)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (bRem : ℕ) {signedLog : List (M × G₀)}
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
      ProbComp.eval (do
        let (resp, s') ← (ProbOracleComp.runState
          (pure (aggForgeQuery (State := State) ψ pk₁ maxAgg m0 a rOther signedLog items sig))
          (saltedFdhPlantOracle (fun s => blsPerm s) sk () H0_fdh
            (scalarTableEquiv g₀ hg₀ sk rHon) y idx)).run sim'
        match resp with
        | .forge _ s => return decide (blsPerm sk s.preimage = y)
        | .sign m st' => match bRem + (maxAgg - 1) with
          | 0 => return false
          | k + 1 =>
            saltedFdhSimLoop (fun s => blsPerm s) sk () H0_fdh
              (scalarTableEquiv g₀ hg₀ sk rHon) y idx
              (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B) k
              (some (st', ⟨(), scalarTableEquiv g₀ hg₀ sk rHon m⟩))
              ⟨m :: s'.seen, s'.roCount, s'.planted⟩) := by
  intro pk₁ log
  dsimp only [aggForgeQuery]
  by_cases hcond : items.length ≤ maxAgg ∧ items.Nodup ∧ sig.salt = a
  · rw [ite_eq_left hcond, ite_eq_left hcond]
    rcases hcond with ⟨hlenI, hnodupI, _⟩
    cases hfind : saltedAggFindTarget pk₁ log items with
    | none =>
      simp only [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure]
      exact eval_fdhSimCont_abort g₀ ψ g₁ maxAgg q m0 a H0 rOther B sk H0_fdh _ y idx m0 _ sim'
    | some mStar =>
      obtain ⟨_, _, hfilLen, _⟩ := findTarget_some_props hlenI hnodupI hfind
      dsimp only [log] at hfilLen
      have hpeel := sim_peel_eq hpair hψ sk rOther rHon hinv items mStar sig.elem
      cases hextra : ((items.erase ⟨pk₁, mStar⟩).filter fun e =>
          decide (e.pk = pk₁ ∧ e.msg ∉ signedLog.map Prod.fst)).map SaltedAggEntry.msg with
      | nil =>
        simp only [runState_pure, StateT.run_pure, pure_bind, hextra, ProbComp.eval_pure]
        rw [hextra, List.map_nil, List.sum_nil, sub_zero] at hpeel
        rw [hpeel]
        exact congrArg PMF.pure (decide_eq_decide.mpr (blsPerm_eq_iff sk _ y))
      | cons m' pend =>
        have h1 := congrArg List.length hextra
        rw [List.length_map, List.length_cons] at h1
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bRem + (maxAgg - 1) ≠ 0)
        rw [hk]
        simp only [runState_pure, StateT.run_pure, pure_bind, hextra, ProbComp.eval_pure,
          scalarTableEquiv_apply g₀ hg₀ sk]
        rw [eval_fdhSimLoop_peel g₀ hg₀ ψ g₁ maxAgg q m0 a H0 rOther B sk H0_fdh rHon y idx mStar
          pend k _ _ _ (by omega)]
        rw [hextra, List.map_cons, List.sum_cons, ← sub_sub] at hpeel
        rw [hpeel]
        exact congrArg PMF.pure (decide_eq_decide.mpr (blsPerm_eq_iff sk _ y))
  · rw [ite_eq_right hcond, ite_eq_right hcond]
    simp only [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure]
    exact eval_fdhSimCont_abort g₀ ψ g₁ maxAgg q m0 a H0 rOther B sk H0_fdh _ y idx m0 _ sim'

/-- Exact distributional equivalence between the trapdoor-free co-CDH simulation loop
`saltedAggSimLoop` and the planted FDH simulation loop `saltedFdhSimLoop` driven by `aggToFdh`. -/
public theorem eval_simLoop_eq_fdhSim [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq G₀] {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀}
    (hg₀ : Function.Bijective fun k : F => k • g₀) {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    {ψ : G₁ →ₗ[F] G₀} (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (maxAgg q : ℕ) (m0 : M) (sk : Fˣ) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (rOther : SaltedAggEntry G₁ M → F) (H0_fdh : Unit × M → G₀) (rHon : M → F) (y : G₀) (idx : ℕ)
    (B : SaltedAggOnline G₁ Salt M G₀ State) :
    ∀ (bRem : ℕ) (signedLog : List (M × G₀)) (bReply : Option (State × G₀))
      (sim : SaltedFdhSimState M),
      (∀ p ∈ signedLog, p.2 = rHon p.1 • ((sk : F) • g₀)) →
      ProbComp.eval (do
          let out ← saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0
            (mergeTable ((sk : F) • g₁) rOther rHon) y idx B bRem (signedLog.map Prod.fst) bReply
            sim
          return match out with | none => false | some w => decide (w = (sk : F) • y)) =
        ProbComp.eval (do
          let (resp, sim') ← (ProbOracleComp.runState
            (aggStepToFdh g₀ ψ ((sk : F) • g₁) maxAgg m0 a H0 rOther B bRem signedLog bReply)
            (saltedFdhPlantOracle (fun s => blsPerm s) sk () H0_fdh
              (scalarTableEquiv g₀ hg₀ sk rHon) y idx)).run sim
          match resp with
          | .forge _ sig => return decide (blsPerm sk sig.preimage = y)
          | .sign m st' => match bRem + (maxAgg - 1) with
            | 0 => return false
            | k + 1 =>
              saltedFdhSimLoop (fun s => blsPerm s) sk () H0_fdh
                (scalarTableEquiv g₀ hg₀ sk rHon) y idx
                (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B) k
                (some (st', ⟨(), scalarTableEquiv g₀ hg₀ sk rHon m⟩))
                ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩)
  | bRem, signedLog, bReply, sim, hinv => by
    rw [saltedAggSimLoop, aggStepToFdh, runState_bind, StateT.run_bind,
      runState_simulate_aggRoHandler g₀ hg₀ ((sk : F) • g₁) sk, bind_assoc, bind_assoc,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun (resp, sim') => ?_)
    cases resp with
    | forge items sig =>
      exact eval_simForge_eq_fdhSim hg₀ hpair hψ maxAgg q m0 sk a H0 rOther H0_fdh rHon y idx B
        bRem hinv sim' items sig
    | sign m st' =>
      cases bRem with
      | zero =>
        simp only [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure]
        exact eval_fdhSimCont_abort g₀ ψ g₁ maxAgg q m0 a H0 rOther B sk H0_fdh _ y idx m _ sim'
      | succ bRem' =>
        rw [show bRem' + 1 + (maxAgg - 1) = (bRem' + (maxAgg - 1)) + 1 by omega]
        simp only [runState_pure, StateT.run_pure, pure_bind, mergeTable, ↓reduceIte,
          scalarTableEquiv_apply g₀ hg₀ sk]
        rw [saltedFdhSimLoop, aggToFdh]
        refine (eval_simLoop_eq_fdhSim hg₀ hpair hψ maxAgg q m0 sk a H0 rOther H0_fdh rHon y idx B
          bRem' ((m, rHon m • ((sk : F) • g₀)) :: signedLog)
          (some (st', rHon m • ((sk : F) • g₀)))
          ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩
          fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hinv p)).trans ?_
        congr 2
        funext ⟨resp', s'⟩
        cases resp' with
        | forge _ _ => rfl
        | sign _ _ => cases (bRem' + (maxAgg - 1)) <;> rfl

end TargetEquiv

end Cslib.Crypto.AIROM.SaltedAggregateSig
