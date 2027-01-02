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
private theorem bind_mergeTable {F G₁ M β : Type} [Fintype F] [Nonempty F] [Fintype G₁]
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
  · have he : e = ⟨pk₁, e.msg⟩ := match e, hpk with | ⟨_, _⟩, rfl => rfl
    have hinj : Function.Injective (fun m : M => (⟨pk₁, m⟩ : SaltedAggEntry G₁ M)) :=
      fun _ _ hm => congrArg SaltedAggEntry.msg hm
    rw [mergeTable, ite_eq_left hpk]
    conv_rhs => rw [he]
    exact (hinj.extend_apply rHon rOther e.msg).symm
  · have hnot : ¬ ∃ m : M, (⟨pk₁, m⟩ : SaltedAggEntry G₁ M) = e := fun ⟨_, hm⟩ =>
      hpk (congrArg SaltedAggEntry.pk hm).symm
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

private theorem scalarTableEquiv_apply (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (sk : Fˣ) (r : M → F) (m : M) : scalarTableEquiv g₀ hg₀ sk r m = r m • ((sk : F) • g₀) := by
  rw [scalarTableEquiv, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_apply, Function.comp_apply, id_eq, Equiv.trans_apply, Equiv.ofBijective_apply,
    blsPerm, Equiv.coe_fn_symm_mk, ← mul_smul, mul_comm, mul_smul]

omit [AddCommGroup G₁] [Module F G₁] in
private theorem runState_simulate_aggRoHandler [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    {α : Type} (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (pk₁ : G₁) (sk : Fˣ)
    (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
    (H0_fdh : Unit × M → G₀) (rHon : M → F) (y : G₀) (idx : ℕ) (p : ProbOracleComp (fun _ : Salt ×
      SaltedAggEntry G₁ M => G₀) α) (sim : SaltedFdhSimState M) : ((p.simulate (aggRoHandler g₀ pk₁
        a H0 rOther)).runState (saltedFdhPlantOracle (fun s => blsPerm s) sk () H0_fdh
          (scalarTableEquiv g₀ hg₀ sk rHon) y idx)).run sim = (p.runState (saltedAggPlantOracle g₀
            pk₁ a H0 (mergeTable pk₁ rOther rHon) y idx)).run sim := by
  rw [runState, runState, interpret_simulate]
  refine congrArg (fun h => StateT.run (OracleComp.interpret h p) sim) (funext fun q => ?_)
  rcases q with _ | ⟨a', e⟩
  · rfl
  · funext s
    dsimp only [OracleComp.sumHandler, aggRoHandler, saltedAggPlantOracle]
    split_ifs with ha hpk
    · rfl
    · simp only [interpret_query, saltedFdhPlantOracle, mergeTable, ne_eq, not_true_eq_false,
        ↓reduceIte, scalarTableEquiv_apply g₀ hg₀ sk, blsPerm, Equiv.coe_fn_mk, ← mul_smul,
        mul_comm (rHon e.msg), ← mul_assoc, inv_mul_cancel₀ sk.ne_zero, one_mul]
    · simp only [mergeTable, hpk, ↓reduceIte]
      rfl

section SimLoopEquiv

variable [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M] [DecidableEq G₀]
  (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁)
  (maxAgg q : ℕ) (m0 : M) (sk : Fˣ) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
  (rOther : SaltedAggEntry G₁ M → F) (H0_fdh : Unit × M → G₀) (rHon : M → F) (y : G₀)
  (idx : ℕ) (B : SaltedAggOnline G₁ Salt M G₀ State)

local notation "fdhB" => aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B
local notation "rSim" => scalarTableEquiv g₀ hg₀ sk rHon
local notation "pkSk" => (sk : F) • g₁
local notation "pk₀" => (sk : F) • g₀
local notation "mTbl" => mergeTable pkSk rOther rHon
local notation "fdhS" => saltedFdhSimLoop (fun s => blsPerm s) sk () H0_fdh rSim y idx fdhB

private theorem eval_fdhSimLoop_abort (dummy : M) : ∀ (r : ℕ) (sig : SaltedFdhSig Unit G₀) (sim :
    SaltedFdhSimState M), ProbComp.eval (fdhS r (some (.abort dummy, sig)) sim) = PMF.pure false
  | 0, _, _ => by
    simp [saltedFdhSimLoop, aggToFdh, runState_pure, StateT.run_pure, ProbComp.eval_pure]
  | r' + 1, _, _ => by
    rw [saltedFdhSimLoop, aggToFdh]
    simpa [runState_pure, StateT.run_pure, pure_bind] using eval_fdhSimLoop_abort dummy r' _ _

private theorem eval_fdhSimLoop_peel (target : M) : ∀ (pend : List M) (r : ℕ) (acc : G₀) (sig :
    SaltedFdhSig Unit G₀) (sim : SaltedFdhSimState M), pend.length ≤ r → ProbComp.eval
      (fdhS r (some (.peel target acc pend, sig)) sim) = PMF.pure (decide (blsPerm sk (acc -
        sig.preimage - (pend.map fun m => rHon m • pk₀).sum) = y))
  | [], _, _, _, _, _ => by
    rw [saltedFdhSimLoop, aggToFdh]
    simp [fdhPeelQuery, runState_pure, StateT.run_pure, ProbComp.eval_pure]
  | _ :: _, 0, _, _, _, hlen => by simp at hlen
  | m' :: rest, r' + 1, acc, sig, _, hlen => by
    rw [saltedFdhSimLoop, aggToFdh]
    simp only [fdhPeelQuery, runState_pure, StateT.run_pure, pure_bind,
      scalarTableEquiv_apply g₀ hg₀ sk]
    simpa [sub_sub, add_assoc] using eval_fdhSimLoop_peel target rest r' (acc - sig.preimage) ⟨(),
      rHon m' • pk₀⟩ _ (by simpa using hlen)

private theorem eval_simLoop_eq_fdhSimAux (hψ_sk : ψ pkSk = pk₀) : ∀ (bRem : ℕ) (signedLog : List
    (M × G₀)) (bReply : Option (State × G₀)) (fdhReply : Option (AggFdhState M G₀ State × _))
    (sim : SaltedFdhSimState M), (∀ p ∈ signedLog, p.2 = rHon p.1 • pk₀) → fdhB ⟨sk, (), fdhReply⟩
      = aggStepToFdh g₀ ψ pkSk maxAgg m0 a H0 rOther B bRem signedLog bReply → ProbComp.eval (do
      let out ← saltedAggSimLoop g₀ ψ pk₀ pkSk maxAgg a H0 mTbl y idx B bRem (signedLog.map
        Prod.fst) bReply sim
      return match out with | none => false | some w => decide (w = (sk : F) • y)) =
    ProbComp.eval (fdhS (bRem + (maxAgg - 1)) fdhReply sim)
  | bRem, signedLog, bReply, fdhReply, sim, hinv, hstep => by
    rw [saltedAggSimLoop, saltedFdhSimLoop, hstep, aggStepToFdh, runState_bind, StateT.run_bind,
      runState_simulate_aggRoHandler g₀ hg₀ pkSk sk, bind_assoc, bind_assoc, ProbComp.eval_bind,
      ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun (resp, sim') => ?_)
    cases resp with
    | sign m st' => cases bRem with
      | zero => cases maxAgg - 1 <;> simp [runState_pure, StateT.run_pure, pure_bind,
          ProbComp.eval_pure, eval_fdhSimLoop_abort]
      | succ bRem' =>
        simp only [runState_pure, StateT.run_pure, pure_bind, mergeTable, ↓reduceIte, show bRem' + 1
          + (maxAgg - 1) = (bRem' + (maxAgg - 1)) + 1 by omega, scalarTableEquiv_apply g₀ hg₀ sk]
        exact eval_simLoop_eq_fdhSimAux hψ_sk bRem' ((m, rHon m • pk₀) :: signedLog) _ _ ⟨m ::
          sim'.seen, sim'.roCount, sim'.planted⟩ (fun p hp => (List.mem_cons.mp hp).elim (fun h =>
            h ▸ rfl) (hinv p)) rfl
    | forge items sig =>
      simp only [runState_pure, StateT.run_pure, pure_bind, aggForgeQuery]
      by_cases hcond : items.length ≤ maxAgg ∧ items.Nodup ∧ sig.salt = a
      · rw [ite_eq_left hcond, ite_eq_left hcond]
        cases hfind : saltedAggFindTarget pkSk (signedLog.map Prod.fst) items with
        | none => cases bRem + (maxAgg - 1) <;> simp [ProbComp.eval_pure, eval_fdhSimLoop_abort]
        | some mStar =>
          obtain ⟨_, _, hfilLen, _⟩ := findTarget_some_props hcond.1 hcond.2.1 hfind
          have hpeel := eval_fdhSimLoop_peel g₀ hg₀ ψ g₁ maxAgg q m0 sk a H0 rOther H0_fdh rHon y
            idx B mStar (aggExtraMsgs pkSk (signedLog.map Prod.fst) (items.erase ⟨pkSk, mStar⟩))
            (bRem + (maxAgg - 1)) (aggForgeAcc ψ pkSk rOther signedLog (items.erase ⟨pkSk, mStar⟩)
              sig.elem) ⟨(), 0⟩ sim' (by omega)
          rw [saltedFdhSimLoop, aggToFdh] at hpeel
          simp only [sub_zero, runState_pure, StateT.run_pure, pure_bind] at hpeel
          have hsum := aggSplitSum_eq (AddMonoidHom.id G₀) ψ pkSk rOther signedLog (fun m => rHon m
            • pk₀) hinv (fun e => mTbl e • ψ e.pk) (fun e hne => by simp [mergeTable, hne])
            (fun e heq => by simp [mergeTable, heq, hψ_sk]) (items.erase ⟨pkSk, mStar⟩)
          dsimp only [AddMonoidHom.id_apply] at hsum
          simp only [pure_bind, ProbComp.eval_pure, hpeel]
          rw [aggForgeAcc, sub_sub, sub_sub, ← add_assoc, hsum, ← saltedAggPeel]
          exact congrArg PMF.pure (decide_eq_decide.mpr (blsPerm_eq_iff sk _ y))
      · rw [ite_eq_right hcond, ite_eq_right hcond]
        cases bRem + (maxAgg - 1) <;> simp [ProbComp.eval_pure, eval_fdhSimLoop_abort]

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
        (q + (maxAgg - 1)) none ⟨[], 0, none⟩) :=
  eval_simLoop_eq_fdhSimAux g₀ hg₀ ψ g₁ maxAgg q m0 sk a H0 rOther H0_fdh rHon y idx B
    hψ_sk q [] none none ⟨[], 0, none⟩ (by simp) rfl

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
  let uIdx := @PMF.uniformOfFintype (Fin ((q + (maxAgg - 1) + 1) * T)) _
    ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
  let k (sk : Fˣ) (y : G₀) (idx : Fin ((q + (maxAgg - 1) + 1) * T))
      (r : SaltedAggEntry G₁ M → F) : PMF Bool := ProbComp.eval do
    let out ← saltedAggSimLoop g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁) maxAgg a H0 r y idx.val B
      q [] none ⟨[], 0, none⟩
    return match out with | none => false | some w => decide (w = (sk : F) • y)
  have hre : (uniformOracle (SaltedAggEntry G₁ M) F).bind (fun rOther =>
        saltedFdhTargetInvertGame (fun s => blsPerm s) (q + (maxAgg - 1)) T
          (⟨∅, Finset.card_empty.le, fun _ => 0⟩ : BitFixingOracle (Unit × M) G₀ 0)
          (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B)) =
      (uniformOracle (SaltedAggEntry G₁ M) F).bind fun rOther =>
        (PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype G₀).bind fun y =>
          (uniformOracle M F).bind fun rHon => uIdx.bind fun idx =>
            k sk y idx (mergeTable ((sk : F) • g₁) rOther rHon) := by
    refine congrArg (PMF.bind _) (funext fun rO => ?_)
    simp only [saltedFdhTargetInvertGame, dite_eq_left (Nat.mul_pos (Nat.succ_pos _) hT),
      Probability.PMF.uniformOfFintype_unit, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun y => ?_))
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => _) fun H0_fdh _ => ?_).trans
      (PMF.bind_const _ _)
    rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv (scalarTableEquiv g₀ hg₀ sk),
      PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun rHon => congrArg (PMF.bind uIdx) (funext fun idx =>
      (eval_simLoop_eq_fdhSim hg₀ maxAgg q m0 sk a H0 rO H0_fdh rHon y idx.val B
        (hψ (sk : F))).symm))
  rw [hre, PMF.bind_comm (uniformOracle (SaltedAggEntry G₁ M) F)]
  refine (congrArg (PMF.bind (PMF.uniformOfFintype Fˣ)) (funext fun sk => (PMF.bind_comm
    (uniformOracle (SaltedAggEntry G₁ M) F) (PMF.uniformOfFintype G₀) _).trans (congrArg
      (PMF.bind (PMF.uniformOfFintype G₀)) (funext fun y => ((congrArg (PMF.bind
        (uniformOracle _ F)) (funext fun rO => PMF.bind_comm (uniformOracle M F) uIdx _)).trans
          (PMF.bind_comm (uniformOracle _ F) uIdx _)).trans (congrArg (PMF.bind uIdx) (funext fun
            idx => bind_mergeTable ((sk : F) • g₁) (k sk y idx))))))).trans ((congrArg (PMF.bind _)
              (funext fun sk => PMF.bind_comm (PMF.uniformOfFintype G₀) uIdx _)).trans
                (PMF.bind_comm (PMF.uniformOfFintype Fˣ) uIdx _))

end TargetEquiv

section Unplanted

variable {F G₀ G₁ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]

omit [AddCommGroup G₁] [Module F G₁] in
private theorem runState_eval_eq_of_isQueryBounded {Query α σ : Type} {spec : Query → Type}
    (O₁ O₂ : (q : Query) → StateT σ ProbComp (spec q)) (inv : ℕ → σ → Prop)
    (hmono : ∀ {m n s}, m ≤ n → inv n s → inv m s)
    (hstep : ∀ q s n, inv (n + 1) s →
      ProbComp.eval ((O₁ q).run s) = ProbComp.eval ((O₂ q).run s) ∧
        ∀ z ∈ (ProbComp.eval ((O₁ q).run s)).support, inv n z.2)
    {p : ProbOracleComp spec α} {k : ℕ} (hp : p.IsQueryBounded k) :
    ∀ (n : ℕ) (s : σ), inv (n + k) s →
      ProbComp.eval ((p.runState O₁).run s) = ProbComp.eval ((p.runState O₂).run s) ∧
        ∀ z ∈ (ProbComp.eval ((p.runState O₁).run s)).support, inv n z.2 := by
  simp_rw [eval_runState]
  induction hp with
  | pure v m =>
    intro n s hs
    exact ⟨rfl, fun z hz => by
      rw [runWith_pure, PMF.mem_support_pure_iff] at hz
      exact hz ▸ hmono (Nat.le_add_right n m) hs⟩
  | liftBind q cont m _ ih =>
    intro n s hs
    cases q with
    | inl d =>
      rw [← sample_unifFin d, runWith_sample_bind, runWith_sample_bind]
      refine ⟨Probability.PMF.bind_congr_on_support _ _ _ fun c _ => (ih c n s hs).1,
        fun w hw => ?_⟩
      rcases (PMF.mem_support_bind_iff ..).mp hw with ⟨c, _, hw'⟩
      exact (ih c n s hs).2 w hw'
    | inr x =>
      obtain ⟨heq, hpost⟩ := hstep x s (n + m) (by simpa [Nat.add_assoc] using hs)
      dsimp only [StateT.run] at heq hpost
      rw [show (OracleComp.query (Sum.inr x) : ProbOracleComp spec _) = query x from rfl,
        runWith_bind, runWith_bind, runWith_query, runWith_query, heq]
      refine ⟨Probability.PMF.bind_congr_on_support _ _ _ fun z hz =>
        (ih z.1 n z.2 (hpost z (heq ▸ hz))).1, fun w hw => ?_⟩
      rcases (PMF.mem_support_bind_iff ..).mp hw with ⟨z, hz, hw'⟩
      exact (ih z.1 n z.2 (hpost z (heq ▸ hz))).2 w hw'

private theorem eval_saltedAggSimLoop_const_y {T : ℕ}
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (pk₀ : G₀) (pk₁ : G₁) (maxAgg : ℕ) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (r : SaltedAggEntry G₁ M → F) (y : G₀)
    (targetIdx : ℕ) {B : SaltedAggOnline G₁ Salt M G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀)) (sim : SaltedFdhSimState M),
      sim.planted = none → sim.roCount + (rem + 1) * T ≤ targetIdx →
      ProbComp.eval (saltedAggSimLoop g₀ ψ pk₀ pk₁ maxAgg a H0 r y targetIdx B rem log st sim) =
        ProbComp.eval (saltedAggSimLoop g₀ ψ pk₀ pk₁ maxAgg a H0 r 0 targetIdx B rem log st sim)
  | rem, log, st, sim, hpl, hle => by
    have hstep (q : Salt × SaltedAggEntry G₁ M) (s : SaltedFdhSimState M) (n : ℕ)
        (hs : s.planted = none ∧ s.roCount + (n + 1) ≤ targetIdx) :
        ProbComp.eval ((saltedAggPlantOracle g₀ pk₁ a H0 r y targetIdx q).run s) =
          ProbComp.eval ((saltedAggPlantOracle g₀ pk₁ a H0 r 0 targetIdx q).run s) ∧
          ∀ z ∈ (ProbComp.eval ((saltedAggPlantOracle g₀ pk₁ a H0 r y targetIdx q).run s)).support,
            z.2.planted = none ∧ z.2.roCount + n ≤ targetIdx := by
      rcases q with ⟨a', e⟩
      dsimp only [saltedAggPlantOracle, saltedFdhPlantOracle, StateT.run]
      by_cases ha : a' ≠ a
      · simp [ha, ProbComp.eval_pure, hs.1, show s.roCount + n ≤ targetIdx by omega]
      · by_cases hpk : e.pk = pk₁
        · by_cases hm : e.msg ∈ s.seen <;> simp [ha, hpk, hs.1, hm,
            Nat.ne_of_lt (by omega : s.roCount < targetIdx), ProbComp.eval_pure,
            show s.roCount + 1 + n ≤ targetIdx by omega, show s.roCount + n ≤ targetIdx by omega]
        · simp [ha, hpk, ProbComp.eval_pure, hs.1, show s.roCount + n ≤ targetIdx by omega]
    have hinv := runState_eval_eq_of_isQueryBounded
      (saltedAggPlantOracle g₀ pk₁ a H0 r y targetIdx)
      (saltedAggPlantOracle g₀ pk₁ a H0 r 0 targetIdx)
      (fun n s => s.planted = none ∧ s.roCount + n ≤ targetIdx)
      (fun hmn hs => ⟨hs.1, le_trans (Nat.add_le_add_left hmn _) hs.2⟩)
      hstep (hB ⟨pk₁, a, st⟩) (rem * T) sim ⟨hpl, by
        simpa only [Nat.add_one_mul, Nat.add_assoc] using hle⟩
    rw [saltedAggSimLoop, saltedAggSimLoop, ProbComp.eval_bind, ProbComp.eval_bind, ← hinv.1]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨resp, sim'⟩ hmem => ?_
    obtain ⟨hpl', hro'⟩ := hinv.2 (resp, sim') hmem
    cases resp with
    | forge _ _ => rfl
    | sign m st' =>
      cases rem with
      | zero => rfl
      | succ rem' =>
        exact eval_saltedAggSimLoop_const_y g₀ ψ pk₀ pk₁ maxAgg a H0 r y targetIdx hB rem'
          (m :: log) _ ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩ hpl' hro'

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
  rw [Game.succProbability, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  simp_rw [ProbComp.eval_bind, eval_saltedAggSimLoop_const_y g₀ ψ ((sk : F) • g₀) ((sk : F) • g₁)
    maxAgg a H0 r _ targetIdx hB q [] none ⟨[], 0, none⟩ rfl (by simpa using hidx),
    ProbComp.eval_pure]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_le_on_support p fun o _ => ?_
  cases o with
  | none => simp [PMF.bind_const]
  | some w =>
    let e : G₀ ≃ G₀ :=
      { toFun := fun y => (sk : F) • y
        invFun := fun z => ((sk⁻¹ : Fˣ) : F) • z
        left_inv := fun y => by simp [← mul_smul]
        right_inv := fun z => by simp [← mul_smul] }
    change ((PMF.uniformOfFintype G₀).bind fun y => PMF.pure (decide (w = e y))) true ≤ _
    rw [Probability.PMF.uniformOfFintype_bind_equiv e fun z => PMF.pure (decide (w = z)),
      PMF.bind_apply, tsum_fintype, Finset.sum_eq_single w]
    · simp [PMF.uniformOfFintype_apply]
    · intro z _ hne
      simp [Ne.symm hne]
    · exact fun h => absurd (Finset.mem_univ _) h

end Unplanted

end Cslib.Crypto.AIROM.SaltedAggregateSig
