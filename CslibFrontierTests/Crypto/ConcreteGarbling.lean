/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Primitives.Garbling.Concrete
import CslibFrontier.Tactic.PPT

/-!
# Checked tests for conditional concrete garbling transfers and control budgets

Exercises `CslibFrontier.Crypto.Primitives.Garbling.Concrete`,
`CslibFrontier.Crypto.Game.TwoStageControl`, and
`CslibFrontier.Computability.Probabilistic.ControlTime`:
1. Finite-control two-stage budgets (`TwoStageControlWithin`), `ComputesInControlTimeOn`,
   an input- and parameter-reading stage-2 witness (`viewLenSimAdv`) across parameters,
   `TwoStage.IsPPT` polynomial-schedule projection (`twoStage_exists_polyControlSchedule`), and
   zero-control-state rejections (`not_twoStageControlWithin_choose_zero_states`,
   `not_twoStageControlWithin_guess_zero_states`).
2. Conditional BHR12 concrete transfers (`prvIndWithin_of_prvSimWithin_of_reduction_le`,
   `prvSimWithin_of_prvIndWithin_of_reduction_le`, `obvIndWithin_of_obvSimWithin_of_reduction_le`,
   `obvSimWithin_of_obvIndWithin_of_reduction_le`, `prvSimWithin_of_prv1Within_of_reduction_le`,
   `prvIndWithin_of_prv1Within_of_reduction_le`) and finite-control asymptotic recovery
   (`prvIndSecure_of_prvSimWithinControl`) on `constZeroScheme`.
3. Non-vacuous concrete query certificates (`CCR.IsTweakUnique.isQueryBounded` over empty `M`,
   `HalfGates.isQueryBounded_adapt_prvSimReduction`,
   `FreeXOR.isQueryBounded_adapt_prvSimReduction_of_gateCap`,
   `FreeXOR.isQueryBounded_adapt_prvSimReduction`) and caller-parameterized conditional transfer
   steps (`PointPermute.prvSimAdvantage_le_of_prf`, `PointPermute.prvSimWithin_of_reduction_le`,
   `PointPermute.prvIndWithin_of_reduction_le`, `HalfGates.prvSimWithin_of_reduction_le`,
   `FreeXOR.prvSimWithin_of_reduction_le`).
4. Concrete witness refutations (`PointPermute.not_autWithin_flipForger`,
   `Game.IndistinguishableWithin.not_of_lt`) breaking authenticity on `PointPermute.scheme` and
   privacy/obliviousness on `leakyZeroScheme`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteGarbling

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Finite-control budgets, input-reading witness, and zero-state rejection -/

/-- Input- and parameter-reading `prv.sim` adversary: stage 2 returns `true` on `some v` iff
`k ≤ v.fn.length`, and `false` on `none`. -/
private def viewLenSimAdv : ℕ → PrvSimAdversary Unit Unit := fun k =>
  { choose := fun _ => pure (⟨(), []⟩, ())
    guess := fun _ view => pure (view.elim false fun v => decide (k ≤ v.fn.length)) }

/-- Stage 2 of `viewLenSimAdv` inspects both the security parameter `k` and its input view `v`. -/
private theorem viewLenSimAdv_guess_spec (k : ℕ) :
    (viewLenSimAdv k).guess () none = pure false ∧
      (viewLenSimAdv k).guess () (some ⟨List.replicate k false, [], []⟩) = pure true ∧
      (viewLenSimAdv (k + 1)).guess () (some ⟨List.replicate k false, [], []⟩) = pure false := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [viewLenSimAdv]

/-- `viewLenSimAdv` is uniform strict PPT in both stages across all parameters `k`. -/
private theorem isPPT_viewLenSimAdv :
    TwoStage.IsPPT encUnit (encQuery Unit encUnit) (encSilentOption encPrvView) encBool encUnit
      viewLenSimAdv := by
  refine ⟨by simp only [viewLenSimAdv]; ppt, ?_⟩
  simp only [viewLenSimAdv]
  have hfnLen : ComputableInPolyTime (fun p : (ℕ × Unit × Option PrvView) × PrvView =>
      p.2.fn.length)
      (encProd (encProd encUnary (encProd encUnit (encSilentOption encPrvView))) encPrvView)
      encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.length_bits_comp (by polytime))
  have hk : ComputableInPolyTime (fun p : (ℕ × Unit × Option PrvView) × PrvView => p.1.1)
      (encProd (encProd encUnary (encProd encUnit (encSilentOption encPrvView))) encPrvView)
      encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hdec : ComputableInPolyTime
      (fun p : (ℕ × Unit × Option PrvView) × PrvView => decide (p.1.1 ≤ p.2.fn.length))
      (encProd (encProd encUnary (encProd encUnit (encSilentOption encPrvView))) encPrvView)
      encBool :=
    ComputableInPolyTime.binary_le' hk hfnLen
  have hguess : ComputableInPolyTime
      (fun x : ℕ × Unit × Option PrvView => x.2.2.elim false fun v => decide (x.1 ≤ v.fn.length))
      (encProd encUnary (encProd encUnit (encSilentOption encPrvView))) encBool :=
    (by polytime : ComputableInPolyTime (fun x : ℕ × Unit × Option PrvView => x.2.2)
        (encProd encUnary (encProd encUnit (encSilentOption encPrvView)))
        (encSilentOption encPrvView)).optionElimWithInput
      (ComputableInPolyTime.const false) hdec
  ppt

/-- Extract a polynomial finite-control schedule for `viewLenSimAdv` and check monotonicity on both
`TwoStageControlWithin` and `ComputesInControlTimeOn`. -/
private theorem twoStageControlWithin_viewLenSimAdv :
    ∃ budget : ℕ → TwoStageControlBudget,
      TwoStageControlBudget.IsPolynomial budget ∧
      ∀ k, TwoStageControlWithin encUnit (encQuery Unit encUnit) (encSilentOption encPrvView)
        encBool encUnit k
        ⟨⟨(budget k).choose.tapes + 1, (budget k).choose.states + 1, (budget k).choose.steps + 1⟩,
          ⟨(budget k).guess.tapes, (budget k).guess.states, (budget k).guess.coeff + 1,
            (budget k).guess.degree⟩⟩
        viewLenSimAdv := by
  obtain ⟨budget, hpoly, hwithin⟩ := twoStage_exists_polyControlSchedule isPPT_viewLenSimAdv
  refine ⟨budget, hpoly, fun k => (hwithin k).mono ⟨?_, ?_⟩⟩
  · exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩
  · exact ⟨le_rfl, le_rfl, Nat.le_succ _, le_rfl⟩

/-- Non-vacuity check: `TwoStageControlWithin` rejects zero stage-1 and stage-2 control states on
`viewLenSimAdv`, and a `ComputesInControlTimeOn` witness yields `ComputesInTimeOn`. -/
private theorem controlTime_witness_checks (k : ℕ) :
    ¬ TwoStageControlWithin encUnit (encQuery Unit encUnit) (encSilentOption encPrvView)
        encBool encUnit k ⟨⟨2, 0, 100⟩, ⟨2, 4, 1, 1⟩⟩ viewLenSimAdv ∧
      ¬ TwoStageControlWithin encUnit (encQuery Unit encUnit) (encSilentOption encPrvView)
        encBool encUnit k ⟨⟨2, 4, 100⟩, ⟨2, 0, 1, 1⟩⟩ viewLenSimAdv :=
  ⟨not_twoStageControlWithin_choose_zero_states k 2 100 ⟨2, 4, 1, 1⟩ viewLenSimAdv,
    not_twoStageControlWithin_guess_zero_states k ⟨2, 4, 100⟩ 2 1 1 viewLenSimAdv⟩

private theorem computesInTimeOn_of_viewLenSimAdv :
    ∃ (states : ℕ) (T : ℕ × Unit × Option PrvView → ℕ),
      ComputesInTimeOn (encProd encUnary (encProd encUnit (encSilentOption encPrvView))) encBool
        T (fun ⟨n, state, view⟩ => (viewLenSimAdv n).guess state view) ∧
      0 < states := by
  obtain ⟨budget, _, hwithin⟩ := twoStageControlWithin_viewLenSimAdv
  obtain ⟨_, ⟨T₂, _, hctrl₂⟩⟩ := hwithin 0
  refine ⟨(budget 0).guess.states, T₂, hctrl₂.computesInTimeOn, ?_⟩
  by_contra hzero
  have h0 : (budget 0).guess.states = 0 := by omega
  rw [h0] at hctrl₂
  exact not_computesInControlTimeOn_zero_states hctrl₂

/-! ### 2. Checked constant scheme and BHR12 conditional/asymptotic transfers -/

/-- Valid zero-leakage garbling scheme computing `[] ↦ [false]`. -/
private def constZeroScheme : Scheme Unit where
  inLen _ := 0
  outLen _ := 1
  size _ := 0
  ev _ _ := [false]
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [], []⟩
  encode _ _ := []
  evalGarbled _ _ := [false]
  decode _ _ := some [false]

/-- Trivial compatible side-information map `Unit → Unit`. -/
private def constSideInfo : SideInfo Unit Unit where
  phi _ := ()
  inLen _ := 0
  outLen _ := 1
  size _ := 0

private theorem constSideInfo_compatible (G : Scheme Unit)
    (hin : ∀ f, G.inLen f = 0) (hout : ∀ f, G.outLen f = 1) (hsize : ∀ f, G.size f = 0) :
    constSideInfo.Compatible G := fun f => ⟨(hin f).symm, (hout f).symm, (hsize f).symm⟩

private theorem constZeroScheme_efficient : constZeroScheme.IsEfficient encUnit where
  inLen := ComputableInPolyTime.const 0
  outLen := ComputableInPolyTime.const 1
  ev := ComputableInPolyTime.const [false]
  coins := ComputableInPolyTime.const 0
  gb := ComputableInPolyTime.const (⟨[], [], []⟩ : Scheme.Garbled)
  encode := ComputableInPolyTime.const []
  evalGarbled := ComputableInPolyTime.const [false]
  decode := ComputableInPolyTime.const (some [false] : Option (List Bool))

/-- Constant `prv.sim` simulator matching `constZeroScheme`. -/
private def constZeroPrvSim : PrvSimulator Unit := fun _ _ => pure ⟨[], [], []⟩

/-- Constant `obv.sim` simulator matching `constZeroScheme`. -/
private def constZeroObvSim : ObvSimulator Unit := fun _ => pure ⟨[], []⟩

/-- Constant `prv1` stateful simulator matching `constZeroScheme`. -/
private def constZeroPrv1Sim : Prv1Simulator Unit Unit :=
  { garble := fun _ => pure (⟨[], []⟩, ())
    input := fun _ _ => pure [] }

/-- Constant `ev`-inverter matching `constZeroScheme`. -/
private def constZeroEvInv : Unit → List Bool → Query Unit := fun _ _ => ⟨(), []⟩

private theorem constSideInfo_isEvInverter :
    constSideInfo.IsEvInverter constZeroScheme constZeroEvInv :=
  fun _ _ _ => ⟨rfl, rfl, rfl⟩

private theorem constZeroScheme_prvSimWithin_zero {σ : Type} {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → PrvSimAdversary Unit σ) → Prop) :
    Game.IndistinguishableWithin
      (prvSimGame constZeroScheme constSideInfo (fun _ => constZeroPrvSim) false)
      (prvSimGame constZeroScheme constSideInfo (fun _ => constZeroPrvSim) true)
      Within (fun _ _ => 0) := by
  intro k _ B _
  have hreal : prvSimGame constZeroScheme constSideInfo (fun _ => constZeroPrvSim) false B k =
      prvSimGame constZeroScheme constSideInfo (fun _ => constZeroPrvSim) true B k := by
    simp only [prvSimGame, prvSimExperiment, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨q, st⟩ => ?_)
    split_ifs <;> simp [constZeroScheme, constZeroPrvSim, Scheme.prvView, Scheme.garble,
      Scheme.coins, ProbComp.eval_bind]
  rw [hreal, Game.advantage_self]

private theorem constZeroScheme_obvSimWithin_zero {σ : Type} {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ObvSimAdversary Unit σ) → Prop) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval
        (obvSimExperiment constZeroScheme constSideInfo k constZeroObvSim (B k) false))
      (fun B k => ProbComp.eval
        (obvSimExperiment constZeroScheme constSideInfo k constZeroObvSim (B k) true))
      Within (fun _ _ => 0) := by
  intro k _ B _
  suffices hreal : ProbComp.eval (obvSimExperiment constZeroScheme constSideInfo k constZeroObvSim
      (B k) false) =
      ProbComp.eval (obvSimExperiment constZeroScheme constSideInfo k constZeroObvSim
      (B k) true) by
    dsimp only
    rw [hreal, Game.advantage_self]
  simp only [obvSimExperiment, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨q, st⟩ => ?_)
  split_ifs <;> simp [constZeroScheme, constZeroObvSim, Scheme.obvView, Scheme.garble,
    Scheme.coins, ProbComp.eval_bind]

private theorem constZeroScheme_prv1Within_zero {σ τ : Type} {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → Prv1Adversary Unit σ τ) → Prop) :
    Game.IndistinguishableWithin
      (fun A k => ProbComp.eval
        (prv1Experiment constZeroScheme constSideInfo k constZeroPrv1Sim (A k) false))
      (fun A k => ProbComp.eval
        (prv1Experiment constZeroScheme constSideInfo k constZeroPrv1Sim (A k) true))
      Within (fun _ _ => 0) := by
  intro k _ A _
  have hreal : ProbComp.eval (prv1Experiment constZeroScheme constSideInfo k constZeroPrv1Sim
      (A k) false) =
      ProbComp.eval (prv1Experiment constZeroScheme constSideInfo k constZeroPrv1Sim
      (A k) true) := by
    simp [prv1Experiment, constZeroScheme, constZeroPrv1Sim, Scheme.garble, Scheme.coins,
      constSideInfo]
  dsimp only
  rw [hreal, Game.advantage_self]

/-- Exercise `prvIndWithin_of_prvSimWithin_of_reduction_le`,
`prvSimWithin_of_prvIndWithin_of_reduction_le`, `obvIndWithin_of_obvSimWithin_of_reduction_le`,
`obvSimWithin_of_obvIndWithin_of_reduction_le`, `prvSimWithin_of_prv1Within_of_reduction_le`,
`prvIndWithin_of_prv1Within_of_reduction_le`, and `prvIndSecure_of_prvSimWithinControl`. -/
private theorem constZeroScheme_bhr12_transfers {σ : Type} :
    Game.IndistinguishableWithin
        (fun (A : ℕ → PrvIndAdversary Unit σ) k =>
          ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) false))
        (fun A k => ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) true))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (prvSimGame (σ := σ) constZeroScheme constSideInfo
          (fun k => prvSimFromInverter constZeroScheme k constZeroEvInv) false)
        (prvSimGame (σ := σ) constZeroScheme constSideInfo
          (fun k => prvSimFromInverter constZeroScheme k constZeroEvInv) true)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (fun (A : ℕ → ObvIndAdversary Unit σ) k =>
          ProbComp.eval (obvIndExperiment constZeroScheme constSideInfo k (A k) false))
        (fun A k => ProbComp.eval (obvIndExperiment constZeroScheme constSideInfo k (A k) true))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (fun (B : ℕ → ObvSimAdversary Unit σ) k => ProbComp.eval
          (obvSimExperiment constZeroScheme constSideInfo k
            (obvSimFromInverter constZeroScheme k fun _ => ()) (B k) false))
        (fun B k => ProbComp.eval (obvSimExperiment constZeroScheme constSideInfo k
          (obvSimFromInverter constZeroScheme k fun _ => ()) (B k) true))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (prvSimGame (σ := σ) constZeroScheme constSideInfo
          (fun _ => prv1SimulatorToPrv constZeroPrv1Sim) false)
        (prvSimGame (σ := σ) constZeroScheme constSideInfo
          (fun _ => prv1SimulatorToPrv constZeroPrv1Sim) true)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      constZeroScheme.PrvIndSecure constSideInfo encUnit := by
  have hCompat := constSideInfo_compatible constZeroScheme (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)
  have hPrvInd : Game.IndistinguishableWithin
      (fun (A : ℕ → PrvIndAdversary Unit σ) k =>
        ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) false))
      (fun A k => ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) true))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
    simpa only [mul_zero] using prvIndWithin_of_prvSimWithin_of_reduction_le hCompat
      (fun _ => constZeroPrvSim) (constZeroScheme_prvSimWithin_zero (fun _ (_ : Unit) _ => True))
      (fun _ _ => ()) (fun _ _ _ _ => trivial)
  have hObvInd : Game.IndistinguishableWithin
      (fun (A : ℕ → ObvIndAdversary Unit σ) k =>
        ProbComp.eval (obvIndExperiment constZeroScheme constSideInfo k (A k) false))
      (fun A k => ProbComp.eval (obvIndExperiment constZeroScheme constSideInfo k (A k) true))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
    simpa only [mul_zero] using obvIndWithin_of_obvSimWithin_of_reduction_le hCompat
      (fun _ => constZeroObvSim) (constZeroScheme_obvSimWithin_zero (fun _ (_ : Unit) _ => True))
      (fun _ _ => ()) (fun _ _ _ _ => trivial)
  refine ⟨hPrvInd, ?_, hObvInd, ?_, ?_, ?_⟩
  · exact prvSimWithin_of_prvIndWithin_of_reduction_le hCompat constSideInfo_isEvInverter hPrvInd
      (fun _ _ => ()) (fun _ _ _ _ => trivial)
  · exact obvSimWithin_of_obvIndWithin_of_reduction_le hCompat (fun _ => rfl) hObvInd
      (fun _ _ => ()) (fun _ _ _ _ => trivial)
  · exact prvSimWithin_of_prv1Within_of_reduction_le (fun _ => constZeroPrv1Sim)
      (constZeroScheme_prv1Within_zero (fun _ (_ : Unit) _ => True)) (fun _ _ => ())
      (fun _ _ _ _ => trivial)
  · exact prvIndSecure_of_prvSimWithinControl hCompat constZeroScheme_efficient
      (ComputableInPolyTime.const (encOut := encUnit) ()) (fun _ => constZeroPrvSim)
      (fun _ => constZeroScheme_prvSimWithin_zero _) (fun _ _ => negligible_zero)

private theorem constZeroScheme_prvInd_of_prv1 {σ : Type} :
    Game.IndistinguishableWithin
      (fun (A : ℕ → PrvIndAdversary Unit σ) k =>
        ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) false))
      (fun A k => ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) true))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  have hCompat := constSideInfo_compatible constZeroScheme (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)
  simpa only [mul_zero] using prvIndWithin_of_prv1Within_of_reduction_le hCompat
    (fun _ => constZeroPrv1Sim) (constZeroScheme_prv1Within_zero (fun _ (_ : Unit) _ => True))
    (fun _ _ => ()) (fun _ _ _ _ => trivial)

/-! ### 3. Query certificates and conditional scheme transfer steps -/

/-- Exercise `CCR.IsTweakUnique.isQueryBounded` even when the output type `M` is uninhabited
(`Empty`), confirming removal of `[Nonempty M]`. -/
private theorem ccr_isTweakUnique_empty_output {L T : Type} [Fintype T] [DecidableEq T]
    {A : CCR.Adversary L T Empty} (h : CCR.IsTweakUnique A) :
    A.IsQueryBounded (Fintype.card T) :=
  h.isQueryBounded

/-- Checked `128`-bit concrete `prv.sim` instantiation for a fixed adversary `B` against
`PointPermute.scheme family`:
- **Instantiated:** `wireCap := 4`, `dyadicSize 4 = 8`, `8 * 4 ≤ 2 ^ 128`.
- **Assumed:** fixed-reduction bound `PRF.advantage (PRF.atLevel family 129) ... ≤ (2 ^ 128)⁻¹`. -/
private theorem pointPermute_128 {σ : Type}
    (family : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (hcap : ∀ query state, (query, state) ∈ (ProbComp.eval ((B 128).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ 4)
    (hprf : PRF.advantage (PRF.atLevel family (128 + 1))
      (ProbOracleComp.simulate PRF.labelQuery
        ((labelCodec 128).adapt (PointPermute.prvSimReduction family B (fun _ => 4) 128 []))) ≤
      (2 ^ 128 : ℝ≥0)⁻¹) :
    prvSimAdvantage (PointPermute.scheme family) phiTopo 128
      (PointPermute.simWord family 128) (B 128) ≤ 8 * (2 ^ 128 : ℝ≥0)⁻¹ := by
  have hlog : Nat.log 2 4 = 2 := by
    rw [Nat.log_eq_iff (by norm_num)]
    norm_num
  have hdy : Probability.dyadicSize 4 = 8 := by
    rw [Probability.dyadicSize, hlog]
    norm_num
  have hk : 8 * 4 ≤ 2 ^ 128 := by
    calc
      8 * 4 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h := PointPermute.prvSimAdvantage_le_of_prf family B 4 128 hcap hk hprf
  rw [hdy, Nat.cast_ofNat] at h
  exact h

/-- Exercise caller-parameterized `PointPermute.prvSimWithin_of_reduction_le` and
`PointPermute.prvIndWithin_of_reduction_le`. -/
private theorem pointPermute_within_checks {σ : Type}
    (family : List Bool → List Bool → List Bool) {SourceRes TargetRes : Type*}
    {WithinPRF : ℕ → SourceRes → OracleDistinguisher → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvIndAdversary ValidCircuit σ) → Prop}
    (wireCap : ℕ → TargetRes → ℕ) {ε : ℕ → SourceRes → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun W k => ProbComp.eval (PRF.realExperiment (PRF.label (PRF.atLevel family (k + 1)))
        ((labelCodec k).adapt (W k []))))
      (fun W k => ProbComp.eval (PRF.idealExperiment ((labelCodec k).adapt (W k []))))
      WithinPRF ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hbound : ∀ k r A, WithinTgt k r A →
      (∀ query state, (query, state) ∈ (ProbComp.eval
          ((prvIndToSim (PointPermute.scheme family) phiTopo (A k)).choose ())).support →
        query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ wireCap k r) ∧
      8 * wireCap k r ≤ 2 ^ k)
    (hwithin : ∀ k r A, WithinTgt k r A →
      WithinPRF k (mapRes k r) (PointPermute.prvSimReduction family
        (fun j => prvIndToSim (PointPermute.scheme family) phiTopo (A j))
        (fun j => wireCap j r))) :
    Game.IndistinguishableWithin
      (fun A k => ProbComp.eval
        (prvIndExperiment (PointPermute.scheme family) phiTopo k (A k) false))
      (fun A k => ProbComp.eval
        (prvIndExperiment (PointPermute.scheme family) phiTopo k (A k) true))
      WithinTgt (fun k r => 2 * (Probability.dyadicSize (wireCap k r) * ε k (mapRes k r))) :=
  PointPermute.prvIndWithin_of_reduction_le family wireCap hprf mapRes hbound hwithin

/-- Exercise caller-parameterized `HalfGates.prvSimWithin_of_reduction_le` alongside
`HalfGates.isQueryBounded_adapt_prvSimReduction`. -/
private theorem halfGates_within_checks {σ : Type}
    (hash : List Bool → List Bool → List Bool) {SourceRes TargetRes : Type*}
    {WithinCCR : ℕ → SourceRes → OracleDistinguisher → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary XorAndCircuit σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hccr : Game.IndistinguishableWithin
      (fun W k => ProbComp.eval
        (PRF.realExperiment (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset)
          ((CCR.codec k).adapt (W k []))))
      (fun W k => ProbComp.eval (PRF.idealExperiment ((CCR.codec k).adapt (W k []))))
      (fun k r W => WithinCCR k r W ∧ CCR.IsTweakUnique ((CCR.codec k).adapt (W k []))) ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hbound : ∀ k r B, WithinTgt k r B →
      ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
        query.input.length = query.fn.circuit.n → 2 * query.fn.circuit.q ≤ 2 ^ k)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinCCR k (mapRes k r) (HalfGates.prvSimReduction hash B)) :
    Game.IndistinguishableWithin
        (prvSimGame (HalfGates.scheme hash) (SideInfo.circ (HalfGates.scheme hash))
          (HalfGates.simWord hash) false)
        (prvSimGame (HalfGates.scheme hash) (SideInfo.circ (HalfGates.scheme hash))
          (HalfGates.simWord hash) true)
        WithinTgt (fun k r => ε k (mapRes k r)) ∧
      ∀ (B : ℕ → PrvSimAdversary XorAndCircuit σ) k,
        ((CCR.codec k).adapt (HalfGates.prvSimReduction hash B k [])).IsQueryBounded (2 ^ k) :=
  ⟨HalfGates.prvSimWithin_of_reduction_le hash hccr mapRes hbound hwithin,
    HalfGates.isQueryBounded_adapt_prvSimReduction hash⟩

/-- Exercise caller-parameterized `FreeXOR.prvSimWithin_of_reduction_le` alongside both
`FreeXOR.isQueryBounded_adapt_prvSimReduction_of_gateCap` and
`FreeXOR.isQueryBounded_adapt_prvSimReduction`. -/
private theorem freeXOR_within_checks {σ : Type}
    (hash : List Bool → List Bool → List Bool) {SourceRes TargetRes : Type*}
    {WithinCCR : ℕ → SourceRes → OracleDistinguisher → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary ValidCircuit σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hccr : Game.IndistinguishableWithin
      (fun W k => ProbComp.eval
        (PRF.realExperiment (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset)
          ((CCR.codec k).adapt (W k []))))
      (fun W k => ProbComp.eval (PRF.idealExperiment ((CCR.codec k).adapt (W k []))))
      (fun k r W => WithinCCR k r W ∧ CCR.IsTweakUnique ((CCR.codec k).adapt (W k []))) ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hbound : ∀ k r B, WithinTgt k r B →
      ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
        query.input.length = query.fn.val.n → 8 * query.fn.val.q ≤ 2 ^ k)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinCCR k (mapRes k r) (FreeXOR.prvSimReduction hash B)) :
    Game.IndistinguishableWithin
        (prvSimGame (FreeXOR.scheme hash) FreeXOR.phiXor (FreeXOR.simWord hash) false)
        (prvSimGame (FreeXOR.scheme hash) FreeXOR.phiXor (FreeXOR.simWord hash) true)
        WithinTgt (fun k r => ε k (mapRes k r)) ∧
      (∀ (B : ℕ → PrvSimAdversary ValidCircuit σ) k gateCap
        (_ : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
          query.input.length = query.fn.val.n → query.fn.val.q ≤ gateCap),
        ((CCR.codec k).adapt (FreeXOR.prvSimReduction hash B k [])).IsQueryBounded
          (8 * gateCap)) ∧
      ∀ (B : ℕ → PrvSimAdversary ValidCircuit σ) k,
        ((CCR.codec k).adapt (FreeXOR.prvSimReduction hash B k [])).IsQueryBounded (2 ^ k) :=
  ⟨FreeXOR.prvSimWithin_of_reduction_le hash hccr mapRes hbound hwithin,
    fun B k gateCap hgate =>
      FreeXOR.isQueryBounded_adapt_prvSimReduction_of_gateCap hash B k gateCap hgate,
    FreeXOR.isQueryBounded_adapt_prvSimReduction hash⟩

/-! ### 4. Concrete non-vacuity witness refutations -/

private theorem pointPermute_not_autWithin (family : List Bool → List Bool → List Bool) :
    ¬ Game.SuccWithin
      (fun (A : ℕ → AutAdversary ValidCircuit Unit) k =>
        ProbComp.eval (autExperiment (PointPermute.scheme family) k (A k)))
      (fun _ (_ : Unit) A => A 0 = PointPermute.flipForger family)
      (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  PointPermute.not_autWithin_flipForger (k := 0) (r := ()) rfl (by norm_num)

/-- Leaky `1`-bit garbling scheme that exposes the plaintext input inside `encode`. -/
private def leakyZeroScheme : Scheme Unit where
  inLen _ := 1
  outLen _ := 1
  size _ := 0
  ev _ _ := [false]
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [], []⟩
  encode _ x := x
  evalGarbled _ _ := [false]
  decode _ _ := some [false]

/-- Compatible side information for `leakyZeroScheme` (`inLen = 1`). -/
private def leakySideInfo : SideInfo Unit Unit where
  phi _ := ()
  inLen _ := 1
  outLen _ := 1
  size _ := 0

/-- Witness `prv.ind` adversary for `leakyZeroScheme`. -/
private def leakyPrvIndAdv : PrvIndAdversary Unit Unit :=
  { choose := fun _ => pure (⟨⟨(), [false]⟩, ⟨(), [true]⟩⟩, ())
    guess := fun _ v => pure (v == some ⟨[], [true], []⟩) }

/-- Witness `prv.sim` adversary for `leakyZeroScheme`. -/
private def leakyPrvSimAdv : PrvSimAdversary Unit Unit :=
  { choose := fun _ => pure (⟨(), [true]⟩, ())
    guess := fun _ v => pure (v == some ⟨[], [true], []⟩) }

/-- Witness `obv.ind` adversary for `leakyZeroScheme`. -/
private def leakyObvIndAdv : ObvIndAdversary Unit Unit :=
  { choose := fun _ => pure (⟨⟨(), [false]⟩, ⟨(), [true]⟩⟩, ())
    guess := fun _ v => pure (v == some ⟨[], [true]⟩) }

/-- Witness `prv1` adversary for `leakyZeroScheme`. -/
private def leakyPrv1Adv : Prv1Adversary Unit Unit Unit :=
  { chooseFn := pure ((), ())
    chooseInput := fun _ _ => pure ([true], ())
    guess := fun _ v => pure (v == some [true]) }

private theorem advantage_eq_one_of_pure {g₀ g₁ : Game}
    (h₀ : g₀ = PMF.pure false) (h₁ : g₁ = PMF.pure true) :
    Game.advantage g₀ g₁ = 1 := by
  rw [h₀, h₁, Game.advantage_comm, Game.advantage_pure_false, Game.succProbability]
  simp

private theorem leaky_prvInd_witness :
    prvIndAdvantage leakyZeroScheme leakySideInfo 0 leakyPrvIndAdv = 1 :=
  advantage_eq_one_of_pure
    (by
      have hbeq : (({ fn := [], input := [false], decInfo := [] } : PrvView) ==
          { fn := [], input := [true], decInfo := [] }) = false := by decide
      simp [prvIndExperiment, prvIndValid, leakyPrvIndAdv, leakyZeroScheme, leakySideInfo,
        MessagePair.select, Scheme.prvView, Scheme.garble, Scheme.coins, hbeq])
    (by
      simp [prvIndExperiment, prvIndValid, leakyPrvIndAdv, leakyZeroScheme, leakySideInfo,
        MessagePair.select, Scheme.prvView, Scheme.garble, Scheme.coins])

private theorem leaky_prvSim_witness :
    prvSimAdvantage leakyZeroScheme leakySideInfo 0 constZeroPrvSim leakyPrvSimAdv = 1 :=
  advantage_eq_one_of_pure
    (by
      have hbeq : (({ fn := [], input := [], decInfo := [] } : PrvView) ==
          { fn := [], input := [true], decInfo := [] }) = false := by decide
      simp [prvSimExperiment, leakyPrvSimAdv, leakyZeroScheme, constZeroPrvSim, hbeq])
    (by
      simp [prvSimExperiment, leakyPrvSimAdv, leakyZeroScheme, Scheme.prvView, Scheme.garble,
        Scheme.coins])

private theorem leaky_obvInd_witness :
    obvIndAdvantage leakyZeroScheme leakySideInfo 0 leakyObvIndAdv = 1 :=
  advantage_eq_one_of_pure
    (by
      have hbeq : (({ fn := [], input := [false] } : ObvView) ==
          { fn := [], input := [true] }) = false := by decide
      simp [obvIndExperiment, obvIndValid, leakyObvIndAdv, leakyZeroScheme, leakySideInfo,
        MessagePair.select, Scheme.obvView, Scheme.garble, Scheme.coins, hbeq])
    (by
      simp [obvIndExperiment, obvIndValid, leakyObvIndAdv, leakyZeroScheme, leakySideInfo,
        MessagePair.select, Scheme.obvView, Scheme.garble, Scheme.coins])

private theorem leaky_prv1_witness :
    prv1Advantage leakyZeroScheme leakySideInfo 0 constZeroPrv1Sim leakyPrv1Adv = 1 :=
  advantage_eq_one_of_pure
    (by simp [prv1Experiment, leakyPrv1Adv, leakyZeroScheme, leakySideInfo, constZeroPrv1Sim])
    (by simp [prv1Experiment, leakyPrv1Adv, leakyZeroScheme, Scheme.garble, Scheme.coins])

/-- Checked refutations of concrete `prv.ind`, `prv.sim`, `obv.ind`, and `prv1` security at
bound `1 / 2` on `leakyZeroScheme` using `Game.IndistinguishableWithin.not_of_lt`. -/
private theorem leakyZeroScheme_refutations :
    ¬ Game.IndistinguishableWithin
        (fun A k => ProbComp.eval (prvIndExperiment leakyZeroScheme leakySideInfo k (A k) false))
        (fun A k => ProbComp.eval (prvIndExperiment leakyZeroScheme leakySideInfo k (A k) true))
        (fun _ (_ : Unit) (A : ℕ → PrvIndAdversary Unit Unit) => A 0 = leakyPrvIndAdv)
        (fun _ _ => (2 : ℝ≥0)⁻¹) ∧
      ¬ Game.IndistinguishableWithin
        (prvSimGame leakyZeroScheme leakySideInfo (fun _ => constZeroPrvSim) false)
        (prvSimGame leakyZeroScheme leakySideInfo (fun _ => constZeroPrvSim) true)
        (fun _ (_ : Unit) (B : ℕ → PrvSimAdversary Unit Unit) => B 0 = leakyPrvSimAdv)
        (fun _ _ => (2 : ℝ≥0)⁻¹) ∧
      ¬ Game.IndistinguishableWithin
        (fun A k => ProbComp.eval (obvIndExperiment leakyZeroScheme leakySideInfo k (A k) false))
        (fun A k => ProbComp.eval (obvIndExperiment leakyZeroScheme leakySideInfo k (A k) true))
        (fun _ (_ : Unit) (A : ℕ → ObvIndAdversary Unit Unit) => A 0 = leakyObvIndAdv)
        (fun _ _ => (2 : ℝ≥0)⁻¹) ∧
      ¬ Game.IndistinguishableWithin
        (fun A k => ProbComp.eval
          (prv1Experiment leakyZeroScheme leakySideInfo k constZeroPrv1Sim (A k) false))
        (fun A k => ProbComp.eval
          (prv1Experiment leakyZeroScheme leakySideInfo k constZeroPrv1Sim (A k) true))
        (fun _ (_ : Unit) (A : ℕ → Prv1Adversary Unit Unit Unit) => A 0 = leakyPrv1Adv)
        (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  ⟨Game.IndistinguishableWithin.not_of_lt 0 () (fun _ => leakyPrvIndAdv) rfl
      (by
        change (2 : ℝ≥0)⁻¹ < prvIndAdvantage leakyZeroScheme leakySideInfo 0 leakyPrvIndAdv
        rw [leaky_prvInd_witness]
        norm_num),
    Game.IndistinguishableWithin.not_of_lt 0 () (fun _ => leakyPrvSimAdv) rfl
      (by
        change (2 : ℝ≥0)⁻¹ <
          prvSimAdvantage leakyZeroScheme leakySideInfo 0 constZeroPrvSim leakyPrvSimAdv
        rw [leaky_prvSim_witness]
        norm_num),
    Game.IndistinguishableWithin.not_of_lt 0 () (fun _ => leakyObvIndAdv) rfl
      (by
        change (2 : ℝ≥0)⁻¹ < obvIndAdvantage leakyZeroScheme leakySideInfo 0 leakyObvIndAdv
        rw [leaky_obvInd_witness]
        norm_num),
    Game.IndistinguishableWithin.not_of_lt 0 () (fun _ => leakyPrv1Adv) rfl
      (by
        change (2 : ℝ≥0)⁻¹ <
          prv1Advantage leakyZeroScheme leakySideInfo 0 constZeroPrv1Sim leakyPrv1Adv
        rw [leaky_prv1_witness]
        norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteGarbling
