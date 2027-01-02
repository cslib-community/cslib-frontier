/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHAdapter
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Internal Bridge from Salted FDH Target Inversion to `saltedThreshOPRFCDHGame`

Internal proof-scaffolding module (not re-exported by `SaltedThresholdOPRF.lean`):
proves that averaging `SaltedFDH.saltedFdhTargetInvertGame` of `oprfToFdh` over `H_aux <- O.toPMF`
and `idxOut <- Fin ((q + 2) * T)` is bounded above by `Pr[saltedThreshOPRFCDHGame] + 1 / |G|`
(exact equality for every nonzero CDH target `y != 0`, plus `Pr[y = 0] = 1 / |G|`), recombining
`H_in0 <- (restrictHashIn O).toPMF` and `H_aux <- O.toPMF` into a single `H0 <- O.toPMF` via
`toPMF_bind_restrictHashIn_combine`.

**Scope disclosure:** Internal scaffolding for intermediate conditional CDH/target-hitting
reduction steps (and their conditional `AI-ROM`, pure-ROM, and asymptotic lifts) without an
adversary efficiency class; standalone computational CDH hardness is tracked separately in `#25914`.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.ThresholdPRF
open scoped ENNReal Probability

section TargetBridge

variable {F Party G Salt X Out State : Type}
  [Field F] [Fintype Party] [DecidableEq Party] [AddCommGroup G] [Module F G]

private theorem plantOracle_eq [DecidableEq Salt] [DecidableEq X] (g : G)
    (hg : Function.Bijective fun k : F => k • g) (sk : Fˣ) (a : Salt)
    (H_in0 : Salt × X → G) (r : X → F) (y : G) (idx : ℕ) :
    saltedFdhPlantOracle (fun s => blsPerm s) sk a H_in0 (scalarTableEquiv g hg sk r) y idx =
      saltedFdhPlantOracle (PK := Unit) (fun _ v => v) () a H_in0 (fun x => r x • g) y idx := by
  funext ⟨a', x⟩ sim
  simp only [saltedFdhPlantOracle, blsPerm_scalarTableEquiv g hg sk]

private theorem plantOracle_mem_seen [DecidableEq Salt] [DecidableEq X] (g : G) (a : Salt)
    (H_in0 : Salt × X → G) (r : X → F) (y : G) (idx : ℕ) (x : X) (sim : SaltedFdhSimState X) :
    (saltedFdhPlantOracle (PK := Unit) (fun _ v => v) () a H_in0 (fun u => r u • g) y idx
      (a, x)).run ⟨x :: sim.seen, sim.roCount, sim.planted⟩ =
      pure (if sim.planted = some x then y else r x • g,
        ⟨x :: sim.seen, sim.roCount, sim.planted⟩) := by
  dsimp only [StateT.run]
  unfold saltedFdhPlantOracle
  cases hp : sim.planted with
  | none => simp
  | some mt =>
    by_cases hmt : x = mt
    · simp [hmt]
    · simp [hmt, Ne.symm hmt]

private noncomputable def fdhSimCont [Fintype F] [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g : G) (hg : Function.Bijective fun k : F => k • g) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (sk : Fˣ) (a : Salt) (H_in0 : Salt × X → G) (r : X → F) (y : G) (idx : ℕ)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) (rem : ℕ)
    (resp : SaltedFdhQuery X Salt G (OprfFdhSt F Party X G State I J))
    (fdh' : SaltedFdhSimState X) : ProbComp Bool :=
  match resp with
  | .forge _ sig => pure (decide (blsPerm sk sig.preimage = y))
  | .sign m st' => match rem with
    | 0 => pure false
    | k + 1 =>
      saltedFdhSimLoop (fun s => blsPerm s) sk a H_in0 (scalarTableEquiv g hg sk r) y idx
        (oprfToFdh params I J hIJ g q H_aux idxOut xDummy B) k
        (some (st', ⟨a, scalarTableEquiv g hg sk r m⟩)) ⟨m :: fdh'.seen, fdh'.roCount, fdh'.planted⟩

private theorem decide_cand_eq_of_ne_zero [DecidableEq G] (sk : Fˣ) {y : G} (hy : y ≠ 0)
    (o : Option G) :
    (match o with | none => false | some w => decide (w = (sk : F) • y)) =
      decide (blsPerm sk (o.getD 0) = y) := by
  cases o with
  | none =>
    simp only [Option.getD_none, blsPerm_zero]
    exact (decide_eq_false hy.symm).symm
  | some w =>
    simp only [Option.getD_some, decide_eq_decide]
    exact blsPerm_eq_iff sk w y

private theorem eval_postSimLoop_eq_fdhSim [Fintype F] [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g : G) (hg : Function.Bijective fun k : F => k • g) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (sk : Fˣ) (a : Salt) (H_in0 : Salt × X → G) (σ_J : J → F) (r : X → F) {y : G} (hy : y ≠ 0)
    (idx : ℕ) (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I)
    (xStar : X) (evalLog : List X) :
    ∀ (rem : ℕ) (st : Option (State × (G ⊕ Out))) (sim : SaltedThreshOPRFSimState X G),
      ProbComp.eval (do
        let out ← saltedThreshOPRFPostSimLoop params I J hIJ g ((sk : F) • g) a
          (combineOracle H_in0 H_aux) σ_J r y idx idxOut B xStar rem st sim
        return match out with | none => false | some w => decide (w = (sk : F) • y)) =
      ProbComp.eval (do
        let (resp, fdh') ← (ProbOracleComp.runState
          (oprfPostStepToFdh params I J hIJ g H_aux idxOut B σ_J ((sk : F) • g) a xStar rem
            evalLog sim.outLog st)
          (saltedFdhPlantOracle (PK := Unit) (fun _ v => v) () a H_in0 (fun u => r u • g) y
            idx)).run sim.fdh
        fdhSimCont params I J hIJ g hg q H_aux idxOut xDummy sk a H_in0 r y idx B rem resp fdh')
  | rem, st, sim => by
    rw [saltedThreshOPRFPostSimLoop, oprfPostStepToFdh, runState_bind, StateT.run_bind, bind_assoc,
      bind_assoc, ProbComp.eval_bind, ProbComp.eval_bind,
      eval_runState_simOprfRo_eq_plant g a H_aux H_in0 r y idx (B _) sim.fdh sim.outLog,
      PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨resp, sim'⟩ => ?_)
    dsimp only [Function.comp_apply]
    cases resp with
    | guess _ =>
      simp [fdhSimCont, runState_pure, StateT.run_pure, ProbComp.eval_pure,
        decide_cand_eq_of_ne_zero sk hy]
    | challenge _ _ =>
      simp [fdhSimCont, runState_pure, StateT.run_pure, ProbComp.eval_pure,
        decide_cand_eq_of_ne_zero sk hy]
    | eval server x blind st' =>
      cases rem with
      | zero =>
        simp [fdhSimCont, runState_pure, StateT.run_pure, ProbComp.eval_pure,
          decide_cand_eq_of_ne_zero sk hy]
      | succ rem' =>
        by_cases hx : x = xStar
        · simp [hx, fdhSimCont, runState_pure, StateT.run_pure, ProbComp.eval_pure,
            decide_cand_eq_of_ne_zero sk hy]
        · simp only [hx, ↓reduceIte, runState_pure, StateT.run_pure, pure_bind, fdhSimCont]
          rw [saltedFdhSimLoop, oprfToFdh]
          dsimp only
          rw [plantOracle_eq g hg sk, runState_bind, runState_query, StateT.run_bind, bind_assoc,
            plantOracle_mem_seen, pure_bind, scalarTableEquiv_apply g hg sk]
          refine (eval_postSimLoop_eq_fdhSim params I J hIJ g hg q H_aux idxOut xDummy sk a H_in0
            σ_J r hy idx B xStar evalLog rem' _ ⟨⟨x :: sim'.fdh.seen, sim'.fdh.roCount,
              sim'.fdh.planted⟩, sim'.outLog⟩).trans ?_
          congr 2
          funext ⟨resp', f'⟩
          cases resp' <;> [cases rem' <;> rfl; rfl]

private theorem eval_simLoop_eq_fdhSim [Fintype F] [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g : G) (hg : Function.Bijective fun k : F => k • g) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (sk : Fˣ) (a : Salt) (H_in0 : Salt × X → G) (σ_J : J → F) (r : X → F) {y : G} (hy : y ≠ 0)
    (idx : ℕ) (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    ∀ (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out)))
      (sim : SaltedThreshOPRFSimState X G),
      ProbComp.eval (do
        let out ← saltedThreshOPRFSimLoop params I J hIJ g ((sk : F) • g) a
          (combineOracle H_in0 H_aux) σ_J r y idx idxOut B rem evalLog st sim
        return match out with | none => false | some w => decide (w = (sk : F) • y)) =
      ProbComp.eval (do
        let (resp, fdh') ← (ProbOracleComp.runState
          (oprfPreStepToFdh params I J hIJ g H_aux idxOut xDummy B σ_J ((sk : F) • g) a rem
            evalLog sim.outLog st)
          (saltedFdhPlantOracle (PK := Unit) (fun _ v => v) () a H_in0 (fun u => r u • g) y
            idx)).run sim.fdh
        fdhSimCont params I J hIJ g hg q H_aux idxOut xDummy sk a H_in0 r y idx B rem resp fdh')
  | rem, evalLog, st, sim => by
    rw [saltedThreshOPRFSimLoop, oprfPreStepToFdh, runState_bind, StateT.run_bind, bind_assoc,
      bind_assoc, ProbComp.eval_bind, ProbComp.eval_bind,
      eval_runState_simOprfRo_eq_plant g a H_aux H_in0 r y idx (B _) sim.fdh sim.outLog,
      PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨resp, sim'⟩ => ?_)
    dsimp only [Function.comp_apply]
    cases resp with
    | guess _ =>
      simp [fdhSimCont, runState_pure, StateT.run_pure, ProbComp.eval_pure,
        decide_eq_false hy.symm]
    | challenge xStar stStar =>
      by_cases hm : xStar ∈ evalLog
      · simp [hm, fdhSimCont, runState_pure, StateT.run_pure, ProbComp.eval_pure,
          decide_eq_false hy.symm]
      · simp only [hm, ↓reduceIte, runState_bind, runState_sample, StateT.run_bind, StateT.run_lift,
          pure_bind, bind_assoc, ProbComp.eval_bind]
        refine congrArg (PMF.bind _) (funext fun yStar => ?_)
        simpa only [ProbComp.eval_bind] using eval_postSimLoop_eq_fdhSim params I J hIJ g hg q
          H_aux idxOut xDummy sk a H_in0 σ_J r hy idx B xStar evalLog rem
          (some (stStar, .inr yStar)) sim'
    | eval server x blind st' =>
      cases rem with
      | zero =>
        simp [fdhSimCont, runState_pure, StateT.run_pure, ProbComp.eval_pure,
          decide_eq_false hy.symm]
      | succ rem' =>
        simp only [runState_pure, StateT.run_pure, pure_bind, fdhSimCont]
        rw [saltedFdhSimLoop, oprfToFdh]
        dsimp only
        rw [plantOracle_eq g hg sk, runState_bind, runState_query, StateT.run_bind, bind_assoc,
          plantOracle_mem_seen, pure_bind, scalarTableEquiv_apply g hg sk]
        refine (eval_simLoop_eq_fdhSim params I J hIJ g hg q H_aux idxOut xDummy sk a H_in0 σ_J r
          hy idx B rem' (x :: evalLog) _ ⟨⟨x :: sim'.fdh.seen, sim'.fdh.roCount,
            sim'.fdh.planted⟩, sim'.outLog⟩).trans ?_
        congr 2
        funext ⟨resp', f'⟩
        cases resp' <;> [cases rem' <;> rfl; rfl]

private theorem bind_comm_triple {α β γ δ ε : Type}
    (μ : PMF α) (ν₁ : PMF β) (ν₂ : PMF γ) (ν₃ : PMF δ) (f : α → β → γ → δ → PMF ε) :
    μ.bind (fun a => ν₁.bind fun b => ν₂.bind fun c => ν₃.bind fun d => f a b c d) =
      ν₁.bind fun b => ν₂.bind fun c => ν₃.bind fun d => μ.bind fun a => f a b c d := by
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun c => PMF.bind_comm _ _ _)

private theorem uniform_bind_le_add_inv_of_ne_zero [Fintype G]
    {f g : G → Game} (h : ∀ y : G, y ≠ 0 → f y = g y) :
    ((PMF.uniformOfFintype G).bind f) true ≤
      ((PMF.uniformOfFintype G).bind g) true + (Fintype.card G : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
  refine (Finset.sum_le_sum (g := fun y => PMF.uniformOfFintype G y * g y true +
      if y = 0 then (Fintype.card G : ℝ≥0∞)⁻¹ else 0) fun y _ => ?_).trans_eq (by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp)
  by_cases hy : y = 0
  · rw [ite_eq_left hy, PMF.uniformOfFintype_apply]
    exact (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)).trans le_add_self
  · rw [ite_eq_right hy, add_zero, h y hy]

private theorem eval_saltedFdhSimLoop_init_eq [Fintype F] [Fintype Out] [Nonempty Out]
    [DecidableEq Salt] [DecidableEq X] [DecidableEq G]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g : G) (hg : Function.Bijective fun k : F => k • g) (q : ℕ)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (idxOut : ℕ) (xDummy : X)
    (sk : Fˣ) (a : Salt) (H_in0 : Salt × X → G) (r : X → F) {y : G} (hy : y ≠ 0) (idx : ℕ)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    ProbComp.eval (saltedFdhSimLoop (fun s => blsPerm s) sk a H_in0 (scalarTableEquiv g hg sk r)
        y idx (oprfToFdh params I J hIJ g q H_aux idxOut xDummy B) q none ⟨[], 0, none⟩) =
      (PMF.uniformOfFintype (J → F)).bind fun σ_J => ProbComp.eval (do
        let out ← saltedThreshOPRFSimLoop params I J hIJ g ((sk : F) • g) a
          (combineOracle H_in0 H_aux) σ_J r y idx idxOut B q [] none ⟨⟨[], 0, none⟩, []⟩
        return match out with | none => false | some w => decide (w = (sk : F) • y)) := by
  rw [saltedFdhSimLoop, oprfToFdh]
  dsimp only
  rw [plantOracle_eq g hg sk, runState_bind, runState_sample, StateT.run_bind, StateT.run_lift,
    bind_assoc, bind_assoc]
  simp only [pure_bind]
  rw [ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun σ_J => ?_)
  refine (congrArg (fun k => ProbComp.eval (_ >>= k)) (funext fun ⟨resp', f'⟩ => ?_)).trans
    (eval_simLoop_eq_fdhSim params I J hIJ g hg q H_aux idxOut xDummy sk a H_in0 σ_J r hy idx B
      q [] none ⟨⟨[], 0, none⟩, []⟩).symm
  cases resp' with
  | forge _ _ => rfl
  | sign _ _ => cases q <;> rfl

private theorem avg_fdhTarget_pmf_eq [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out]
    {P q T : ℕ} (hT : 0 < T) (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g : G) (hg : Function.Bijective fun k : F => k • g) (xDummy : X)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    haveI : Nonempty (Fin ((q + 1) * (3 * T))) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos q) (by omega)⟩⟩
    haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos (q + 1)) hT⟩⟩
    ((PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idxOut =>
      O.toPMF.bind fun H_aux =>
        saltedFdhTargetInvertGame (fun s => blsPerm s) q (3 * T) (restrictHashIn O)
          (oprfToFdh params I J hIJ g q H_aux idxOut.val xDummy B)) =
      (PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype G).bind fun y =>
        (PMF.uniformOfFintype Salt).bind fun a => O.toPMF.bind fun H_aux =>
          (restrictHashIn O).toPMF.bind fun H_in0 => (uniformOracle X F).bind fun r =>
            (PMF.uniformOfFintype (Fin ((q + 1) * (3 * T)))).bind fun idx =>
              (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idxOut =>
                ProbComp.eval (saltedFdhSimLoop (fun s => blsPerm s) sk a H_in0
                  (scalarTableEquiv g hg sk r) y idx.val
                  (oprfToFdh params I J hIJ g q H_aux idxOut.val xDummy B) q none
                  ⟨[], 0, none⟩) := by
  have hQ : 0 < (q + 1) * (3 * T) := Nat.mul_pos (Nat.succ_pos q) (by omega)
  have : Nonempty (Fin ((q + 1) * (3 * T))) := ⟨⟨0, hQ⟩⟩
  have : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos (q + 1)) hT⟩⟩
  unfold saltedFdhTargetInvertGame
  simp_rw [dite_eq_left hQ]
  refine (congrArg (PMF.bind _) (funext fun _ => bind_comm_triple O.toPMF _ _ _ _)).trans ?_
  rw [bind_comm_triple (PMF.uniformOfFintype (Fin ((q + 2) * T)))]
  refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun y =>
    congrArg (PMF.bind _) (funext fun a => ?_)))
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun H_aux => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun H_in0 => ?_)
  rw [PMF.bind_comm, uniformOracle,
    ← Probability.PMF.uniformOfFintype_map_equiv (scalarTableEquiv g hg sk), PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun r => PMF.bind_comm _ _ _)

private theorem cdhGame_pmf_eq [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out]
    {P q T : ℕ} (hT : 0 < T) (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g : G) (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    haveI : Nonempty (Fin ((q + 1) * (3 * T))) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos q) (by omega)⟩⟩
    haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos (q + 1)) hT⟩⟩
    saltedThreshOPRFCDHGame params I J hIJ g q T O B =
      (PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype G).bind fun y =>
        (PMF.uniformOfFintype Salt).bind fun a => O.toPMF.bind fun H_aux =>
          (restrictHashIn O).toPMF.bind fun H_in0 => (uniformOracle X F).bind fun r =>
            (PMF.uniformOfFintype (Fin ((q + 1) * (3 * T)))).bind fun idx =>
              (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idxOut =>
                (PMF.uniformOfFintype (J → F)).bind fun σ_J => ProbComp.eval (do
                  let out ← saltedThreshOPRFSimLoop params I J hIJ g ((sk : F) • g) a
                    (combineOracle H_in0 H_aux) σ_J r y idx.val idxOut.val B q [] none
                    ⟨⟨[], 0, none⟩, []⟩
                  return match out with | none => false | some w => decide (w = (sk : F) • y)) := by
  unfold saltedThreshOPRFCDHGame
  rw [dite_eq_left hT]
  refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun y =>
    congrArg (PMF.bind _) (funext fun a => ?_)))
  conv_lhs => rw [← toPMF_bind_restrictHashIn_combine O]
  simp only [PMF.bind_bind, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun H_aux => congrArg (PMF.bind _) (funext fun H_in0 => ?_))
  dsimp only [Function.comp_apply]
  exact bind_comm_triple (PMF.uniformOfFintype (J → F)) _ _ _ _

/-- Averaging `SaltedFDH.saltedFdhTargetInvertGame` of `oprfToFdh` over `H_aux <- O.toPMF` and
`idxOut : Fin ((q + 2) * T)` is bounded above by `Pr[saltedThreshOPRFCDHGame] + 1 / |G|`. -/
public theorem avg_fdhTarget_le_cdhGame [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out]
    {P q T : ℕ} (hT : 0 < T) (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g : G) (hg : Function.Bijective fun k : F => k • g) (xDummy : X)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos (q + 1)) hT⟩⟩
    (((q + 2) * T : ℕ) : ℝ)⁻¹ * ∑ idxOut : Fin ((q + 2) * T),
        ∑ H_aux, (O.toPMF H_aux).toReal *
          (Game.succProbability (saltedFdhTargetInvertGame (fun s => blsPerm s) q (3 * T)
            (restrictHashIn O) (oprfToFdh params I J hIJ g q H_aux idxOut.val xDummy B)) : ℝ) ≤
      (Game.succProbability (saltedThreshOPRFCDHGame params I J hIJ g q T O B) : ℝ) +
        1 / (Fintype.card G : ℝ) := by
  have : Nonempty (Fin ((q + 1) * (3 * T))) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos q) (by omega)⟩⟩
  have : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos (q + 1)) hT⟩⟩
  let μ_fdh : Game :=
    (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idxOut =>
      O.toPMF.bind fun H_aux =>
        saltedFdhTargetInvertGame (fun s => blsPerm s) q (3 * T) (restrictHashIn O)
          (oprfToFdh params I J hIJ g q H_aux idxOut.val xDummy B)
  have hlhs : (μ_fdh true).toReal =
      (((q + 2) * T : ℕ) : ℝ)⁻¹ * ∑ idxOut : Fin ((q + 2) * T),
        ∑ H_aux, (O.toPMF H_aux).toReal *
          (Game.succProbability (saltedFdhTargetInvertGame (fun s => blsPerm s) q (3 * T)
            (restrictHashIn O) (oprfToFdh params I J hIJ g q H_aux idxOut.val xDummy B)) : ℝ) := by
    simp only [μ_fdh, Probability.PMF.bind_apply_toReal,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin, ← Finset.mul_sum,
      Game.coe_succProbability]
  rw [← hlhs, Game.coe_succProbability]
  have hcomb : μ_fdh true ≤
      (saltedThreshOPRFCDHGame params I J hIJ g q T O B) true + (Fintype.card G : ℝ≥0∞)⁻¹ := by
    rw [show μ_fdh = _ from avg_fdhTarget_pmf_eq hT params I J hIJ g hg xDummy O B,
      cdhGame_pmf_eq hT params I J hIJ g O B]
    refine Probability.PMF.bind_apply_le_add_const_on_support _ true fun sk _ =>
      uniform_bind_le_add_inv_of_ne_zero fun y hy => ?_
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun H_aux =>
      congrArg (PMF.bind _) (funext fun H_in0 => congrArg (PMF.bind _) (funext fun r =>
        congrArg (PMF.bind _) (funext fun idx => congrArg (PMF.bind _) (funext fun idxOut =>
          eval_saltedFdhSimLoop_init_eq params I J hIJ g hg q H_aux idxOut.val xDummy sk a H_in0
            r hy idx.val B))))))
  have hinv : (Fintype.card G : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hinv⟩) hcomb
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hinv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← one_div] at hreal
  exact hreal

end TargetBridge

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
