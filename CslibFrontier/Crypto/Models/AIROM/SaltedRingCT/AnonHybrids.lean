/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonDefs
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.AnonSim
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Positivity

/-!
# Hybrid Definitions and Slice Bounds for Salted RingCT Anonymity

Defines the per-slice real, simulated, and random-key-image anonymity hybrids under `Internal` and
proves the real-vs-simulated fixed-slice bound (`real_vs_sim_fixed_slice`) and simulated-vs-random
DDH identity (`sim_sub_rand_eq_n_mul_ddh`) consumed by `Anon.lean`.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section AnonHybrids

variable {q n k : ℕ} {Salt G M State : Type} [Fact q.Prime]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
  [Fintype M] [DecidableEq M] [NeZero n]

/-- Continuation law for stage 2 of the anonymity experiment with fixed slice `(a, H0, hp)`. -/
@[expose] public noncomputable def stage2Law (e : G ≃ ZMod q) (a : Salt) (pks : Fin n → G)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (B : RingCTAnonOnline Salt G M State q n k) (st : State)
    (y : RingCTSig Salt G q n × (RingCTChalInput G M q n k → ZMod q)) : Game :=
  ProbComp.eval ((B ⟨a, pks, some (st, y.1)⟩).run
    (fun d => pure (combineSlice e a H0 hp y.2 d))) >>=
    fun r2 => match r2 with | .guess b => PMF.pure b | .sign _ _ => PMF.pure false

/-- Simulated anonymity slice replacing the real signer's MLSAG proof with `runSimAnon`. -/
@[expose] public noncomputable def anonSimSlice (g h : G) (e : G ≃ ZMod q) (side : Bool) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (B : RingCTAnonOnline Salt G M State q n k) : Game :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun x =>
  let pks : Fin n → G := fun i => x i • g
  (PMF.uniformOfFintype (G → G)).bind fun hp =>
  (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
  ProbComp.eval ((B ⟨a, pks, none⟩).run (fun d => pure (combineSlice e a H0 hp hc d))) >>= fun r1 =>
    match r1 with
    | .guess b => PMF.pure b
    | .sign req st =>
      if ringCTAnonReqValid g h req then
        let π := if side then req.i1 else req.i0
        let tx : RingCTTx G M q n k := ⟨fun i => ⟨pks i, req.comms i⟩, req.outs, req.fee, req.msg⟩
        runSimAnon g h e a pks H0 hp hc (x π • hp (pks π)) B st tx
      else PMF.pure false

/-- Random-key-image anonymity slice independent of `side`. -/
@[expose] public noncomputable def anonRandSlice (g h : G) (e : G ≃ ZMod q) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (B : RingCTAnonOnline Salt G M State q n k) : Game :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun x =>
  let pks : Fin n → G := fun i => x i • g
  (PMF.uniformOfFintype (G → G)).bind fun hp =>
  (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
  (PMF.uniformOfFintype G).bind fun I =>
  ProbComp.eval ((B ⟨a, pks, none⟩).run (fun d => pure (combineSlice e a H0 hp hc d))) >>= fun r1 =>
    match r1 with
    | .guess b => PMF.pure b
    | .sign req st =>
      if ringCTAnonReqValid g h req then
        let tx : RingCTTx G M q n k := ⟨fun i => ⟨pks i, req.comms i⟩, req.outs, req.fee, req.msg⟩
        runSimAnon g h e a pks H0 hp hc I B st tx
      else PMF.pure false

/-- Real anonymity slice conditioned on salt `a`. -/
@[expose] public noncomputable def anonRealSlice {P : ℕ} (g h : G) (e : G ≃ ZMod q)
    (side : Bool) (a : Salt)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTAnonOnline Salt G M State q n k) : Game :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun x =>
  let pks : Fin n → G := fun i => x i • g
  O.toPMF.bind fun H =>
  ProbComp.eval ((B ⟨a, pks, none⟩).run (fun d => pure (H d))) >>= fun r1 =>
    match r1 with
    | .guess b => PMF.pure b
    | .sign req st =>
      if ringCTAnonReqValid g h req then
        let π := if side then req.i1 else req.i0
        let z := if side then req.z1 else req.z0
        let tx : RingCTTx G M q n k := ⟨fun i => ⟨pks i, req.comms i⟩, req.outs, req.fee, req.msg⟩
        ProbComp.eval ((mlsagSignOracle g h e a tx π (x π) z).run (fun d => pure (H d))) >>=
          fun σ => ProbComp.eval ((B ⟨a, pks, some (st, σ)⟩).run (fun d => pure (H d))) >>=
            fun r2 => match r2 with | .guess b => PMF.pure b | .sign _ _ => PMF.pure false
      else PMF.pure false

/-- Fixed-salt DDH game conditioned on `a`. -/
@[expose] public noncomputable def ringCTDDHSlice {P : ℕ} (g h : G) (e : G ≃ ZMod q)
    (side ddhSide : Bool) (a : Salt) (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTAnonOnline Salt G M State q n k) : Game :=
  (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun x =>
  let pks : Fin n → G := fun i => x i • g
  (PMF.uniformOfFintype (Fin n)).bind fun πStar =>
  O.toPMF.bind fun H0 =>
  (PMF.uniformOfFintype (G → G)).bind fun hp0 =>
  (PMF.uniformOfFintype G).bind fun bPt =>
  let hp := Function.update hp0 (pks πStar) bPt
  (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
  (if ddhSide then PMF.uniformOfFintype G else PMF.pure (x πStar • bPt)).bind fun C =>
  ProbComp.eval ((B ⟨a, pks, none⟩).run (fun d => pure (combineSlice e a H0 hp hc d))) >>=
    fun r1 => match r1 with
    | .guess _ => PMF.pure false
    | .sign req st =>
      if ringCTAnonReqValid g h req && decide ((if side then req.i1 else req.i0) = πStar) then
        runSimAnon g h e a pks H0 hp hc C B st
          ⟨fun i => ⟨pks i, req.comms i⟩, req.outs, req.fee, req.msg⟩
      else PMF.pure false

omit [Nonempty Salt] in
/-- Commute `O.toPMF` inside `x` for `anonSimSlice`. -/
public theorem anonSimSlice_comm {P : ℕ} (g h : G) (e : G ≃ ZMod q) (side : Bool) (a : Salt)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTAnonOnline Salt G M State q n k) :
    (O.toPMF.bind fun H0 => anonSimSlice g h e side a H0 B) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun x =>
      O.toPMF.bind fun H0 =>
      (PMF.uniformOfFintype (G → G)).bind fun hp =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      ProbComp.eval ((B ⟨a, fun i => x i • g, none⟩).run
        (fun d => pure (combineSlice e a H0 hp hc d))) >>= fun r1 =>
        match r1 with
        | .guess b => PMF.pure b
        | .sign req st =>
          if ringCTAnonReqValid g h req then
            let π := if side then req.i1 else req.i0
            runSimAnon g h e a (fun i => x i • g) H0 hp hc (x π • hp (x π • g)) B st
              ⟨fun i => ⟨x i • g, req.comms i⟩, req.outs, req.fee, req.msg⟩
          else PMF.pure false := by
  simp only [anonSimSlice]; exact PMF.bind_comm O.toPMF _ _

private theorem uniform_update_eq_uniform {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [Nonempty β] (y : α) :
    (PMF.uniformOfFintype (α → β)).bind (fun f =>
      (PMF.uniformOfFintype β).map fun b => Function.update f y b) =
      PMF.uniformOfFintype (α → β) := by
  classical
  ext g
  have hβ0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβt : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
    Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single (g y) (fun b _ hne =>
    Finset.sum_eq_zero fun f _ => by
      have hne' : g ≠ Function.update f y b := fun h => hne (by simpa using congrFun h.symm y)
      simp [hne']) (by simp)]
  have hcard : (Finset.univ.filter fun f : α → β => g = Function.update f y (g y)).card =
      Fintype.card β := by
    have heq : (Finset.univ.filter fun f : α → β => g = Function.update f y (g y)) =
        Finset.univ.image (fun v : β => Function.update g y v) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hf => ⟨f y, funext fun z => ?_⟩, fun ⟨_, hv⟩ => funext fun z => ?_⟩
      · by_cases hz : z = y
        · subst hz; simp
        · simpa [hz] using congrFun hf z
      · rw [← hv]; by_cases hz : z = y <;> simp [hz]
    rw [heq, Finset.card_image_of_injective _ fun _ _ h => by
      have := congrFun h y; simpa using this, Finset.card_univ]
  simp only [mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  rw [hcard, mul_comm (Fintype.card β : ℝ≥0∞), mul_assoc, ENNReal.inv_mul_cancel hβ0 hβt, mul_one]

omit [Fintype Salt] [Nonempty Salt] [AddCommGroup G] [Module (ZMod q) G] [NeZero n] in
private theorem anon_stage1_memo_rw (e : G ≃ ZMod q) (a : Salt) (pks : Fin n → G)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (B : RingCTAnonOnline Salt G M State q n k)
    (Φ : RingCTAnonQuery G M State q n k → (RingCTChalInput G M q n k → ZMod q) → PMF Bool) :
    ((PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      ProbComp.eval ((B ⟨a, pks, none⟩).run (fun d => pure (combineSlice e a H0 hp hc d))) >>=
        fun r1 => Φ r1 hc) =
    (coinLaw (B ⟨a, pks, none⟩)).bind fun ω =>
      ((OracleComp.interpret OracleComp.countingUniform
        (ringCTMemoRun e a H0 hp (fixCoins (B ⟨a, pks, none⟩) ω))).run 0).bind fun p =>
        (RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
          (RandomOracle.ofList p.1.2)).bind fun hc => Φ p.1.1 hc := by
  have hcomp0 : RandomOracle.complete
      (fun _ : RingCTChalInput G M q n k => PMF.uniformOfFintype (ZMod q))
      (RandomOracle.ofList []) =
      PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q) := by
    rw [show RandomOracle.ofList ([] : List (RingCTChalInput G M q n k × ZMod q)) =
      fun _ => none from rfl, RandomOracle.complete_empty, Probability.PMF.pi_uniformOfFintype]
  have hrw : ((PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      ProbComp.eval ((B ⟨a, pks, none⟩).run (fun d => pure (combineSlice e a H0 hp hc d))) >>=
        fun r1 => Φ r1 hc) =
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
        (coinLaw (B ⟨a, pks, none⟩)).bind fun ω =>
          (OracleComp.interpret (fun d => PMF.pure (combineSlice e a H0 hp hc d))
            (fixCoins (B ⟨a, pks, none⟩) ω)).bind fun r1 => Φ r1 hc := by
    refine congrArg (PMF.bind _) (funext fun hc => ?_)
    have hb := bind_interpret_fixCoins (B ⟨a, pks, none⟩) (combineSlice e a H0 hp hc)
    have hrun : ProbComp.eval
        ((B ⟨a, pks, none⟩).run (fun d => pure (combineSlice e a H0 hp hc d))) =
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          fun d => PMF.pure (combineSlice e a H0 hp hc d)) (B ⟨a, pks, none⟩) := by
      rw [ProbOracleComp.eval_run]
      exact congrArg (fun h => OracleComp.interpret h (B ⟨a, pks, none⟩))
        (funext fun s => by cases s <;> simp [OracleComp.sumHandler, ProbComp.eval_pure])
    rw [PMF.monad_bind_eq_bind, hrun, ← hb, PMF.bind_bind]
  rw [hrw, PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ω => ?_)
  have hlaw := eval_memo_complete_eq e a H0 hp (fixCoins (B ⟨a, pks, none⟩) ω) []
  rw [hcomp0] at hlaw
  have hm := congrArg (fun μ => μ.bind fun (r1, hc) => Φ r1 hc) hlaw.symm
  simpa only [PMF.bind_bind, PMF.bind_map, ringCTMemoRun, Function.comp_def] using hm

end AnonHybrids

section SliceCongr

variable {q n k : ℕ} {Salt G M : Type} [DecidableEq Salt]
  [AddCommGroup G] [Module (ZMod q) G] [NeZero n]

omit [DecidableEq Salt] in
private theorem mlsagWalk_congr_slice [Fact q.Prime] (g h : G) (e : G ≃ ZMod q) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q) (tx : RingCTTx G M q n k) (I : G)
    (sK sB : Fin n → ZMod q) (start : Fin n) (cStart : ZMod q) :
    ∀ j : ℕ,
      mlsagWalk g h (hashToPoint (combineSlice e a H0 hp hc))
        (hashToChal e (combineSlice e a H0 hp hc)) a tx I sK sB start cStart j =
      mlsagWalk g h (fun d => hp d.2) (fun d => hc d.2) a tx I sK sB start cStart j
  | 0 => rfl
  | j + 1 => by
    change mlsagStep g h (hashToPoint (combineSlice e a H0 hp hc))
        (hashToChal e (combineSlice e a H0 hp hc)) a tx I _ _ _ _ =
      mlsagStep g h (fun d => hp d.2) (fun d => hc d.2) a tx I _ _ _ _
    rw [mlsagWalk_congr_slice g h e a H0 hp hc tx I sK sB start cStart j]
    simp only [mlsagStep, hashToPoint, hashToChal, combineSlice_inl, combineSlice_inr,
      Equiv.apply_symm_apply]

omit [DecidableEq Salt] in
private theorem mlsagSign_congr_slice [Fact q.Prime] (g h : G) (e : G ≃ ZMod q) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q) (tx : RingCTTx G M q n k) (π : Fin n)
    (x z uK uB : ZMod q) (sK sB : Fin n → ZMod q) :
    mlsagSign g h (hashToPoint (combineSlice e a H0 hp hc))
      (hashToChal e (combineSlice e a H0 hp hc)) a tx π x z uK uB sK sB =
    mlsagSign g h (fun d => hp d.2) (fun d => hc d.2) a tx π x z uK uB sK sB := by
  simp only [mlsagSign, mlsagSignChal, mlsagWalk_congr_slice, hashToPoint, hashToChal,
    combineSlice_inl, combineSlice_inr, Equiv.apply_symm_apply]

end SliceCongr

section AnonHybrids

variable {q n k : ℕ} {Salt G M State : Type} [Fact q.Prime]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
  [Fintype M] [DecidableEq M] [NeZero n]

omit [Fintype Salt] [Nonempty Salt] in
private theorem real_vs_sim_on_support {T : ℕ} (g h : G) (hg : g ≠ 0) (e : G ≃ ZMod q)
    (side : Bool) (a : Salt) (x : Fin n → ZMod q) (H0 : RingCTDomain Salt G M q n k → G)
    (hp : G → G) (B : RingCTAnonOnline Salt G M State q n k)
    (hB : ∀ c, (B c).IsQueryBounded T)
    (ω : Coins (B ⟨a, fun i => x i • g, none⟩))
    (p : (RingCTAnonQuery G M State q n k × List (RingCTChalInput G M q n k × ZMod q)) × ℕ)
    (hp_mem : p ∈ ((OracleComp.interpret OracleComp.countingUniform
      (ringCTMemoRun e a H0 hp (fixCoins (B ⟨a, fun i => x i • g, none⟩) ω))).run 0).support) :
    let pks : Fin n → G := fun i => x i • g
    (Game.advantage
      ((RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
        (RandomOracle.ofList p.1.2)).bind fun hc =>
        match p.1.1 with
        | .guess b => PMF.pure b
        | .sign req st =>
          if ringCTAnonReqValid g h req then
            let π := if side then req.i1 else req.i0
            let z := if side then req.z1 else req.z0
            let tx : RingCTTx G M q n k :=
              ⟨fun i => ⟨pks i, req.comms i⟩, req.outs, req.fee, req.msg⟩
            ProbComp.eval ((mlsagSignOracle g h e a tx π (x π) z).run
                (fun d => pure (combineSlice e a H0 hp hc d))) >>=
              fun σ => stage2Law e a pks H0 hp B st (σ, hc)
          else PMF.pure false)
      ((RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q))
        (RandomOracle.ofList p.1.2)).bind fun hc =>
        match p.1.1 with
        | .guess b => PMF.pure b
        | .sign req st =>
          if ringCTAnonReqValid g h req then
            let π := if side then req.i1 else req.i0
            let tx : RingCTTx G M q n k :=
              ⟨fun i => ⟨pks i, req.comms i⟩, req.outs, req.fee, req.msg⟩
            runSimAnon g h e a pks H0 hp hc (x π • hp (pks π)) B st tx
          else PMF.pure false) : ℝ) ≤
      ((n * T + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
  rcases p with ⟨⟨r1, tbl⟩, cnt⟩
  intro pks
  have hCard : Fintype.card G = q := by rw [Fintype.card_congr e, ZMod.card]
  cases r1 with
  | guess b => simp only [Game.advantage_self, NNReal.coe_zero]; positivity
  | sign req st =>
    by_cases hv : ringCTAnonReqValid g h req = true
    · simp only [hv, ↓reduceIte]
      have hlen_le : tbl.length ≤ T := by
        have hqb := isQueryBounded_ringCTMemoRun e a H0 hp
          (isQueryBounded_fixCoins (hB ⟨a, pks, none⟩) ω)
        rw [OracleComp.run_interpret_countingUniform_eq (0 : ZMod q) _ hqb] at hp_mem
        obtain ⟨ans, _, heq⟩ := (PMF.mem_support_map_iff ..).mp hp_mem
        have ⟨_, _, _, hlen⟩ := ringCTMemo_table_props e a H0 hp
          (fixCoins (B ⟨a, pks, none⟩) ω) [] (List.ofFn ans) (by simp)
        have hqle := hqb.length_runWithAnswers_le (0 : ZMod q) (List.ofFn ans)
        have htbl : tbl = (OracleComp.runWithAnswers (0 : ZMod q)
            (ringCTMemoRun e a H0 hp (fixCoins (B ⟨a, pks, none⟩) ω)) (List.ofFn ans)).1.2 :=
          congrArg (fun u => u.1.2) heq.symm
        dsimp only [ringCTMemoRun] at hqle htbl
        rw [htbl]; exact hlen.le.trans (by simpa using hqle)
      let Q := (tbl.map Prod.fst).toFinset
      have hQcard : Q.card ≤ T := (List.toFinset_card_le _).trans (by simpa using hlen_le)
      have hQ : ∀ d, (RandomOracle.ofList tbl d).isSome = true → d ∈ Q := fun d hd => by
        rw [RandomOracle.ofList] at hd
        cases hlk : tbl.lookup d with
        | none => simp [hlk] at hd
        | some v =>
          rw [List.mem_toFinset]
          obtain ⟨l1, l2, hl, _⟩ := List.lookup_eq_some_iff.mp hlk
          exact List.mem_map.mpr ⟨(d, v), by simp [hl], rfl⟩
      simp only [ringCTAnonReqValid, decide_eq_true_eq] at hv
      let π := if side then req.i1 else req.i0
      let z := if side then req.z1 else req.z0
      let tx : RingCTTx G M q n k := ⟨fun i => ⟨pks i, req.comms i⟩, req.outs, req.fee, req.msg⟩
      have hbal : balanceDiff g tx π = z • h := by cases side <;> simp [π, z, tx, balanceDiff, hv]
      have hadv := real_sim_stage2_adv_le hCard g h hg a hp tx π (x π) z rfl hbal
        (RandomOracle.ofList tbl) Q hQ (stage2Law e a pks H0 hp B st)
      have hreal_eq : ∀ hc, ProbComp.eval ((mlsagSignOracle g h e a tx π (x π) z).run
          (fun d => pure (combineSlice e a H0 hp hc d))) =
          (PMF.uniformOfFintype (ZMod q)).bind fun uK =>
          (PMF.uniformOfFintype (ZMod q)).bind fun uB =>
          (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun sK =>
          (PMF.uniformOfFintype (Fin n → ZMod q)).map fun sB =>
            mlsagSign g h (fun d => hp d.2) (fun d => hc d.2) a tx π (x π) z uK uB sK sB :=
        fun hc => by
          simpa only [mlsagSign_congr_slice] using
            eval_mlsagSignOracle_eq g h e a tx π (x π) z (combineSlice e a H0 hp hc)
      simp only [hreal_eq, runSimAnon, stage2Law, PMF.bind_bind, PMF.bind_map, tx, π, z, pks,
        Function.comp_def, PMF.monad_bind_eq_bind] at hadv ⊢
      exact hadv.trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left n hQcard) _))
        (Nat.cast_nonneg _))
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, Game.advantage_self, NNReal.coe_zero]
      positivity

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] in
/-- Real-vs-simulated fixed-slice bound for a single `(x, H0, hp)` slice. -/
public theorem real_vs_sim_fixed_slice {T : ℕ} (g h : G) (hg : g ≠ 0) (e : G ≃ ZMod q)
    (side : Bool) (a : Salt) (x : Fin n → ZMod q) (H0 : RingCTDomain Salt G M q n k → G)
    (hp : G → G) (B : RingCTAnonOnline Salt G M State q n k)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let pks : Fin n → G := fun i => x i • g
    (Game.advantage
      ((PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
        ProbComp.eval ((B ⟨a, pks, none⟩).run (fun d => pure (combineSlice e a H0 hp hc d))) >>=
          fun r1 => match r1 with
          | .guess b => PMF.pure b
          | .sign req st =>
            if ringCTAnonReqValid g h req then
              let π := if side then req.i1 else req.i0
              let z := if side then req.z1 else req.z0
              let tx : RingCTTx G M q n k :=
                ⟨fun i => ⟨pks i, req.comms i⟩, req.outs, req.fee, req.msg⟩
              ProbComp.eval ((mlsagSignOracle g h e a tx π (x π) z).run
                  (fun d => pure (combineSlice e a H0 hp hc d))) >>=
                fun σ => stage2Law e a pks H0 hp B st (σ, hc)
            else PMF.pure false)
      ((PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
        ProbComp.eval ((B ⟨a, pks, none⟩).run (fun d => pure (combineSlice e a H0 hp hc d))) >>=
          fun r1 => match r1 with
          | .guess b => PMF.pure b
          | .sign req st =>
            if ringCTAnonReqValid g h req then
              let π := if side then req.i1 else req.i0
              let tx : RingCTTx G M q n k :=
                ⟨fun i => ⟨pks i, req.comms i⟩, req.outs, req.fee, req.msg⟩
              runSimAnon g h e a pks H0 hp hc (x π • hp (pks π)) B st tx
            else PMF.pure false) : ℝ) ≤
      ((n * T + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
  classical
  intro pks
  rw [anon_stage1_memo_rw, anon_stage1_memo_rw]
  refine Game.advantage_bind_le (coinLaw (B ⟨a, pks, none⟩)) _ _ fun ω => ?_
  let ε : ℝ≥0 := ⟨((n * T + n.choose 2 : ℕ) : ℝ) / (Fintype.card G : ℝ), by positivity⟩
  exact_mod_cast Game.advantage_bind_le_of_support _ _ _ (ε := ε) fun p hp_mem =>
    NNReal.coe_le_coe.mp (real_vs_sim_on_support g h hg e side a x H0 hp B hB ω p hp_mem)

omit [Nonempty Salt] in
private theorem ringCTDDHSlice_eq {P : ℕ} (g h : G) (e : G ≃ ZMod q)
    (side ddhSide : Bool) (a : Salt) (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTAnonOnline Salt G M State q n k) :
    ringCTDDHSlice g h e side ddhSide a O B =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun x =>
      let pks : Fin n → G := fun i => x i • g
      O.toPMF.bind fun H0 =>
      (PMF.uniformOfFintype (G → G)).bind fun hp =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      ProbComp.eval ((B ⟨a, pks, none⟩).run (fun d => pure (combineSlice e a H0 hp hc d))) >>=
        fun r1 =>
        (PMF.uniformOfFintype (Fin n)).bind fun πStar =>
        match r1 with
        | .guess _ => PMF.pure false
        | .sign req st =>
          if ringCTAnonReqValid g h req && decide ((if side then req.i1 else req.i0) = πStar) then
            (if ddhSide then PMF.uniformOfFintype G
              else PMF.pure (x πStar • hp (pks πStar))).bind fun C =>
              runSimAnon g h e a pks H0 hp hc C B st
                ⟨fun i => ⟨pks i, req.comms i⟩, req.outs, req.fee, req.msg⟩
          else PMF.pure false := by
  simp only [ringCTDDHSlice]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype (Fin n)) O.toPMF]
  refine congrArg (PMF.bind _) (funext fun H0 => ?_)
  let K (hp : G → G) (πStar : Fin n) (C : G) (hc : RingCTChalInput G M q n k → ZMod q) :=
    ProbComp.eval ((B ⟨a, fun i => x i • g, none⟩).run
      (fun d => pure (combineSlice e a H0 hp hc d))) >>= fun r1 =>
      match r1 with
      | .guess _ => PMF.pure false
      | .sign req st =>
        if ringCTAnonReqValid g h req && decide ((if side then req.i1 else req.i0) = πStar) then
          runSimAnon g h e a (fun i => x i • g) H0 hp hc C B st
            ⟨fun i => ⟨x i • g, req.comms i⟩, req.outs, req.fee, req.msg⟩
        else PMF.pure false
  have hpi : ((PMF.uniformOfFintype (Fin n)).bind fun πStar =>
      (PMF.uniformOfFintype (G → G)).bind fun hp0 =>
      (PMF.uniformOfFintype G).bind fun bPt =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      (if ddhSide then PMF.uniformOfFintype G else PMF.pure (x πStar • bPt)).bind fun C =>
      K (Function.update hp0 (x πStar • g) bPt) πStar C hc) =
      (PMF.uniformOfFintype (Fin n)).bind fun πStar =>
      (PMF.uniformOfFintype (G → G)).bind fun hp =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      (if ddhSide then PMF.uniformOfFintype G
        else PMF.pure (x πStar • hp (x πStar • g))).bind fun C => K hp πStar C hc := by
    refine congrArg (PMF.bind _) (funext fun πStar => ?_)
    have hu := congrArg (fun ν => ν.bind fun hp =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      (if ddhSide then PMF.uniformOfFintype G
        else PMF.pure (x πStar • hp (x πStar • g))).bind fun C => K hp πStar C hc)
      (uniform_update_eq_uniform (α := G) (β := G) (x πStar • g))
    simpa only [PMF.bind_bind, PMF.bind_map, Function.update_self, Function.comp_def] using hu
  rw [hpi, PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun hp => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun hc => ?_)
  have hswap : ((PMF.uniformOfFintype (Fin n)).bind fun πStar =>
      (if ddhSide then PMF.uniformOfFintype G
        else PMF.pure (x πStar • hp (x πStar • g))).bind fun C => K hp πStar C hc) =
      (PMF.uniformOfFintype (Fin n)).bind fun πStar =>
      ProbComp.eval ((B ⟨a, fun i => x i • g, none⟩).run
        (fun d => pure (combineSlice e a H0 hp hc d))) >>= fun r1 =>
        match r1 with
        | .guess _ => PMF.pure false
        | .sign req st =>
          if ringCTAnonReqValid g h req && decide ((if side then req.i1 else req.i0) = πStar) then
            (if ddhSide then PMF.uniformOfFintype G
              else PMF.pure (x πStar • hp (x πStar • g))).bind fun C =>
              runSimAnon g h e a (fun i => x i • g) H0 hp hc C B st
                ⟨fun i => ⟨x i • g, req.comms i⟩, req.outs, req.fee, req.msg⟩
          else PMF.pure false := by
    refine congrArg (PMF.bind _) (funext fun πStar => ?_)
    dsimp only [K]; simp only [PMF.monad_bind_eq_bind]; rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun r1 => ?_)
    cases r1 with
    | guess _ => simp [PMF.bind_const]
    | sign req st =>
      by_cases hcond : ringCTAnonReqValid g h req &&
          decide ((if side then req.i1 else req.i0) = πStar) <;> simp [hcond, PMF.bind_const]
  rw [hswap]
  exact PMF.bind_comm _ _ _

omit [Nonempty Salt] in
private theorem ringCTDDHSlice_apply_true {P : ℕ} (g h : G) (e : G ≃ ZMod q)
    (side ddhSide : Bool) (a : Salt) (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTAnonOnline Salt G M State q n k) :
    (ringCTDDHSlice g h e side ddhSide a O B) true =
    (n : ℝ≥0∞)⁻¹ *
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun x =>
        let pks : Fin n → G := fun i => x i • g
        O.toPMF.bind fun H0 =>
        (PMF.uniformOfFintype (G → G)).bind fun hp =>
        (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
        ProbComp.eval ((B ⟨a, pks, none⟩).run (fun d => pure (combineSlice e a H0 hp hc d))) >>=
          fun r1 => match r1 with
          | .guess _ => PMF.pure false
          | .sign req st =>
            if ringCTAnonReqValid g h req then
              let π := if side then req.i1 else req.i0
              (if ddhSide then PMF.uniformOfFintype G
                else PMF.pure (x π • hp (pks π))).bind fun C =>
                runSimAnon g h e a pks H0 hp hc C B st
                  ⟨fun i => ⟨pks i, req.comms i⟩, req.outs, req.fee, req.msg⟩
            else PMF.pure false) true) := by
  rw [ringCTDDHSlice_eq]
  have hinner (x : Fin n → ZMod q) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
      (hc : RingCTChalInput G M q n k → ZMod q) (r1 : RingCTAnonQuery G M State q n k) :
      ((PMF.uniformOfFintype (Fin n)).bind fun πStar =>
        match r1 with
        | .guess _ => PMF.pure false
        | .sign req st =>
          if ringCTAnonReqValid g h req && decide ((if side then req.i1 else req.i0) = πStar) then
            (if ddhSide then PMF.uniformOfFintype G
              else PMF.pure (x πStar • hp (x πStar • g))).bind fun C =>
              runSimAnon g h e a (fun i => x i • g) H0 hp hc C B st
                ⟨fun i => ⟨x i • g, req.comms i⟩, req.outs, req.fee, req.msg⟩
          else PMF.pure false) true =
      (n : ℝ≥0∞)⁻¹ *
        ((match r1 with
        | .guess _ => PMF.pure false
        | .sign req st =>
          if ringCTAnonReqValid g h req then
            let π := if side then req.i1 else req.i0
            (if ddhSide then PMF.uniformOfFintype G
              else PMF.pure (x π • hp (x π • g))).bind fun C =>
              runSimAnon g h e a (fun i => x i • g) H0 hp hc C B st
                ⟨fun i => ⟨x i • g, req.comms i⟩, req.outs, req.fee, req.msg⟩
          else PMF.pure false) true) := by
    rw [PMF.bind_apply, tsum_fintype]
    cases r1 with
    | guess _ => simp
    | sign req st =>
      by_cases hv : ringCTAnonReqValid g h req = true
      · simp only [hv, Bool.true_and, ↓reduceIte, decide_eq_true_eq,
          PMF.uniformOfFintype_apply, Fintype.card_fin]
        rw [Finset.sum_eq_single (if side then req.i1 else req.i0)
          (fun _ _ hne => by simp [Ne.symm hne]) (by simp)]
        simp
      · simp [hv]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_apply, hinner]
  have hpull {α : Type} (c : ℝ≥0∞) (f g : α → ℝ≥0∞) (h : ∀ y, f y = c * g y) :
      (∑' y, f y) = c * ∑' y, g y := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr h
  have hpush {α : Type} (w c : ℝ≥0∞) (f g : α → ℝ≥0∞) (h : ∀ y, f y = c * g y) :
      w * (∑' y, f y) = c * (w * ∑' y, g y) := by
    rw [hpull c f g h, mul_left_comm]
  exact hpull (n : ℝ≥0∞)⁻¹ _ _ fun _ => hpush _ (n : ℝ≥0∞)⁻¹ _ _ fun _ =>
    hpush _ (n : ℝ≥0∞)⁻¹ _ _ fun _ => hpush _ (n : ℝ≥0∞)⁻¹ _ _ fun _ =>
      hpush _ (n : ℝ≥0∞)⁻¹ _ _ fun _ => by rw [mul_left_comm]

omit [Nonempty Salt] [NeZero n] in
private theorem split_guess_sign {P : ℕ} (g : G) (e : G ≃ ZMod q) (a : Salt)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTAnonOnline Salt G M State q n k)
    (f : RingCTAnonReq G M q n k → State → (Fin n → ZMod q) →
      (RingCTDomain Salt G M q n k → G) → (G → G) →
      (RingCTChalInput G M q n k → ZMod q) → PMF Bool) :
    (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun x =>
      O.toPMF.bind fun H0 =>
      (PMF.uniformOfFintype (G → G)).bind fun hp =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      ProbComp.eval ((B ⟨a, fun i => x i • g, none⟩).run
        (fun d => pure (combineSlice e a H0 hp hc d))) >>= fun r1 =>
        match r1 with | .guess b => PMF.pure b | .sign req st => f req st x H0 hp hc)
      true).toReal =
    (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun x =>
      O.toPMF.bind fun H0 =>
      (PMF.uniformOfFintype (G → G)).bind fun hp =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      ProbComp.eval ((B ⟨a, fun i => x i • g, none⟩).run
        (fun d => pure (combineSlice e a H0 hp hc d))) >>= fun r1 =>
        match r1 with | .guess _ => PMF.pure false | .sign req st => f req st x H0 hp hc)
      true).toReal +
    (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun x =>
      O.toPMF.bind fun H0 =>
      (PMF.uniformOfFintype (G → G)).bind fun hp =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      ProbComp.eval ((B ⟨a, fun i => x i • g, none⟩).run
        (fun d => pure (combineSlice e a H0 hp hc d))) >>= fun r1 =>
        match r1 with | .guess b => PMF.pure b | .sign _ _ => PMF.pure false) true).toReal := by
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  congr 1
  simp only [PMF.monad_bind_eq_bind, PMF.bind_apply, ← tsum_add, ← mul_add]
  refine tsum_congr fun x => congrArg _ (tsum_congr fun H0 => congrArg _
    (tsum_congr fun hp => congrArg _ (tsum_congr fun hc => congrArg _
    (tsum_congr fun r1 => congrArg _ ?_))))
  cases r1 <;> simp

omit [Nonempty Salt] in
/-- Exact relation between the simulated-vs-random anonymity gap and `n` times the DDH advantage on
a fixed salt `a`. -/
public theorem sim_sub_rand_eq_n_mul_ddh {P : ℕ} (g h : G) (e : G ≃ ZMod q)
    (side : Bool) (a : Salt) (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTAnonOnline Salt G M State q n k) :
    ((O.toPMF.bind fun H0 => anonSimSlice g h e side a H0 B) true).toReal -
      ((O.toPMF.bind fun H0 => anonRandSlice g h e a H0 B) true).toReal =
    (n : ℝ) * (((ringCTDDHSlice g h e side false a O B) true).toReal -
      ((ringCTDDHSlice g h e side true a O B) true).toReal) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hrand0 : (O.toPMF.bind fun H0 => anonRandSlice g h e a H0 B) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun x =>
      O.toPMF.bind fun H0 =>
      (PMF.uniformOfFintype (G → G)).bind fun hp =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
      ProbComp.eval ((B ⟨a, fun i => x i • g, none⟩).run
        (fun d => pure (combineSlice e a H0 hp hc d))) >>= fun r1 =>
        match r1 with
        | .guess b => PMF.pure b
        | .sign req st =>
          if ringCTAnonReqValid g h req then
            (PMF.uniformOfFintype G).bind fun I =>
              runSimAnon g h e a (fun i => x i • g) H0 hp hc I B st
                ⟨fun i => ⟨x i • g, req.comms i⟩, req.outs, req.fee, req.msg⟩
          else PMF.pure false := by
    simp only [anonRandSlice]; rw [PMF.bind_comm O.toPMF]
    refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun H0 =>
      congrArg (PMF.bind _) (funext fun hp => congrArg (PMF.bind _) (funext fun hc => ?_))))
    simp only [PMF.monad_bind_eq_bind]
    rw [PMF.bind_comm (PMF.uniformOfFintype G)]
    refine congrArg (PMF.bind _) (funext fun r1 => ?_)
    cases r1 with
    | guess b => simp [PMF.bind_const]
    | sign req st => by_cases hv : ringCTAnonReqValid g h req <;> simp [hv, PMF.bind_const]
  have hsim_sp := split_guess_sign g e a O B fun req st x H0 hp hc =>
    if ringCTAnonReqValid g h req then
      let π := if side then req.i1 else req.i0
      runSimAnon g h e a (fun i => x i • g) H0 hp hc (x π • hp (x π • g)) B st
        ⟨fun i => ⟨x i • g, req.comms i⟩, req.outs, req.fee, req.msg⟩
    else PMF.pure false
  have hrand_sp := split_guess_sign g e a O B fun req st x H0 hp hc =>
    if ringCTAnonReqValid g h req then
      (PMF.uniformOfFintype G).bind fun I =>
        runSimAnon g h e a (fun i => x i • g) H0 hp hc I B st
          ⟨fun i => ⟨x i • g, req.comms i⟩, req.outs, req.fee, req.msg⟩
    else PMF.pure false
  rw [anonSimSlice_comm, hrand0, hsim_sp, hrand_sp,
    ringCTDDHSlice_apply_true, ringCTDDHSlice_apply_true,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
  ring

end AnonHybrids

end Cslib.Crypto.AIROM.SaltedRingCT.Internal
