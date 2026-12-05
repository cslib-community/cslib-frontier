/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
-- upstream: local-only (test)

import CslibFrontier.Crypto.Primitives.Garbling.Concrete
import CslibFrontier.Tactic.PPT

/-!
# Checked tests for concrete `(t, q, ε)` garbling security

Exercises `CslibFrontier.Crypto.Primitives.Garbling.Concrete`:
1. Finite-control two-stage budgets (`TwoStageControlWithin`), `TwoStage.IsPPT` polynomial-schedule
   projection (`twoStage_exists_polyControlSchedule`), and zero-control-state rejections
   (`not_twoStageControlWithin_choose_zero_states`, `not_twoStageControlWithin_guess_zero_states`).
2. Concrete BHR12 transfers (`prvIndWithin_of_prvSimWithin_of_reduction_le`,
   `prvSimWithin_of_prvIndWithin_of_reduction_le`, `obvIndWithin_of_obvSimWithin_of_reduction_le`,
   `obvSimWithin_of_obvIndWithin_of_reduction_le`, `prvSimWithin_of_prv1Within_of_reduction_le`,
   `prvIndWithin_of_prv1Within_of_reduction_le`) plus finite-control asymptotic recovery
   (`prvIndSecure_of_prvSimWithinControl`) on a checked constant garbling scheme `constZeroScheme`.
3. Concrete `128`-bit (`k = 128`) instantiations explicitly separating proved-in-Lean circuit and
   query bounds from parameterized PRF/CCR hardness hypotheses across Yao (`Privacy`),
   `PointPermute`, `HalfGates`, and `FreeXOR` (where keeping the assumed `2 ^ (-128)` hardness
   bound non-vacuous against a concrete finite `F`/`hash` relies on finite-control or idealized
   PRF/CCR assumptions rather than unbounded-time key search).
4. Non-vacuity witness refutations for `PointPermute.not_autWithin_flipForger` and `leakyZeroScheme`
   breaking `prvIndExperiment`, `prvSimExperiment`, `obvIndExperiment`, and `prv1Experiment`
   indistinguishability.
-/

namespace CslibFrontierTests.Crypto.ConcreteGarbling

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability Cslib.Circuits Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Finite-control two-stage resource budgets and zero-state rejection -/

/-- Constant-output `prv.sim` adversary choosing `((), [])` and always guessing `true`. -/
def constTrueSimAdv : ℕ → PrvSimAdversary Unit Unit := fun _ =>
  { choose := fun _ => pure (⟨(), []⟩, ())
    guess := fun _ _ => pure true }

/-- `constTrueSimAdv` is uniform strict PPT in both stages. -/
theorem isPPT_constTrueSimAdv :
    TwoStage.IsPPT encUnit (encQuery Unit encUnit) (encSilentOption encPrvView) encBool encUnit
      constTrueSimAdv := by
  refine ⟨?_, ?_⟩ <;> simp only [constTrueSimAdv] <;> ppt

/-- Extract an explicit finite-control polynomial schedule for `constTrueSimAdv` and check
monotonicity under `TwoStageControlWithin.mono`. -/
theorem twoStageControlWithin_constTrueSimAdv :
    ∃ budget : ℕ → TwoStageControlBudget,
      TwoStageControlBudget.IsPolynomial budget ∧
      ∀ k, TwoStageControlWithin encUnit (encQuery Unit encUnit) (encSilentOption encPrvView)
        encBool encUnit k
        ⟨⟨(budget k).choose.tapes + 1, (budget k).choose.states + 1, (budget k).choose.steps + 1⟩,
          ⟨(budget k).guess.tapes, (budget k).guess.states, (budget k).guess.coeff + 1,
            (budget k).guess.degree⟩⟩
        constTrueSimAdv := by
  obtain ⟨budget, hpoly, hwithin⟩ := twoStage_exists_polyControlSchedule isPPT_constTrueSimAdv
  refine ⟨budget, hpoly, fun k => (hwithin k).mono ⟨?_, ?_⟩⟩
  · exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩
  · exact ⟨le_rfl, le_rfl, Nat.le_succ _, le_rfl⟩

/-- Non-vacuity check: `TwoStageControlWithin` rejects zero stage-1 control states. -/
example (k : ℕ) :
    ¬ TwoStageControlWithin encUnit (encQuery Unit encUnit) (encSilentOption encPrvView)
      encBool encUnit k ⟨⟨2, 0, 100⟩, ⟨2, 4, 1, 1⟩⟩ constTrueSimAdv :=
  not_twoStageControlWithin_choose_zero_states k 2 100 ⟨2, 4, 1, 1⟩ constTrueSimAdv

/-- Non-vacuity check: `TwoStageControlWithin` rejects zero stage-2 control states. -/
example (k : ℕ) :
    ¬ TwoStageControlWithin encUnit (encQuery Unit encUnit) (encSilentOption encPrvView)
      encBool encUnit k ⟨⟨2, 4, 100⟩, ⟨2, 0, 1, 1⟩⟩ constTrueSimAdv :=
  not_twoStageControlWithin_guess_zero_states k ⟨2, 4, 100⟩ 2 1 1 constTrueSimAdv

/-! ### 2. Checked constant scheme and BHR12 concrete/asymptotic transfers -/

/-- Valid zero-leakage garbling scheme computing the constant function `[] ↦ [false]`. -/
def constZeroScheme : Scheme Unit where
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
def constSideInfo : SideInfo Unit Unit where
  phi _ := ()
  inLen _ := 0
  outLen _ := 1
  size _ := 0

theorem constSideInfo_compatible (G : Scheme Unit)
    (hin : ∀ f, G.inLen f = 0) (hout : ∀ f, G.outLen f = 1) (hsize : ∀ f, G.size f = 0) :
    constSideInfo.Compatible G := fun f => ⟨(hin f).symm, (hout f).symm, (hsize f).symm⟩

theorem constZeroScheme_efficient : constZeroScheme.IsEfficient encUnit where
  inLen := ComputableInPolyTime.const 0
  outLen := ComputableInPolyTime.const 1
  ev := ComputableInPolyTime.const [false]
  coins := ComputableInPolyTime.const 0
  gb := ComputableInPolyTime.const (⟨[], [], []⟩ : Scheme.Garbled)
  encode := ComputableInPolyTime.const []
  evalGarbled := ComputableInPolyTime.const [false]
  decode := ComputableInPolyTime.const (some [false] : Option (List Bool))

/-- Constant `prv.sim` simulator matching `constZeroScheme`. -/
def constZeroPrvSim : PrvSimulator Unit := fun _ _ => pure ⟨[], [], []⟩

/-- Constant `obv.sim` simulator matching `constZeroScheme`. -/
def constZeroObvSim : ObvSimulator Unit := fun _ => pure ⟨[], []⟩

/-- Constant `prv1` stateful simulator matching `constZeroScheme`. -/
def constZeroPrv1Sim : Prv1Simulator Unit Unit :=
  { garble := fun _ => pure (⟨[], []⟩, ())
    input := fun _ _ => pure [] }

/-- Constant `ev`-inverter matching `constZeroScheme`. -/
def constZeroEvInv : Unit → List Bool → Query Unit := fun _ _ => ⟨(), []⟩

theorem constSideInfo_isEvInverter : constSideInfo.IsEvInverter constZeroScheme constZeroEvInv :=
  fun _ _ _ => ⟨rfl, rfl, rfl⟩

theorem constZeroScheme_prvSimWithin_zero {σ : Type} {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → PrvSimAdversary Unit σ) → Prop) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval
        (prvSimExperiment constZeroScheme constSideInfo k constZeroPrvSim (B k) false))
      (fun B k => ProbComp.eval
        (prvSimExperiment constZeroScheme constSideInfo k constZeroPrvSim (B k) true))
      Within (fun _ _ => 0) := by
  intro k _ B _
  have hreal : ProbComp.eval (prvSimExperiment constZeroScheme constSideInfo k constZeroPrvSim
      (B k) false) =
      ProbComp.eval (prvSimExperiment constZeroScheme constSideInfo k constZeroPrvSim
      (B k) true) := by
    simp only [prvSimExperiment, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨q, st⟩ => ?_)
    split_ifs <;> simp [constZeroScheme, constZeroPrvSim, Scheme.prvView, Scheme.garble,
      Scheme.coins, ProbComp.eval_bind]
  dsimp only
  rw [hreal, Game.advantage_self]

theorem constZeroScheme_obvSimWithin_zero {σ : Type} {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ObvSimAdversary Unit σ) → Prop) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval
        (obvSimExperiment constZeroScheme constSideInfo k constZeroObvSim (B k) false))
      (fun B k => ProbComp.eval
        (obvSimExperiment constZeroScheme constSideInfo k constZeroObvSim (B k) true))
      Within (fun _ _ => 0) := by
  intro k _ B _
  have hreal : ProbComp.eval (obvSimExperiment constZeroScheme constSideInfo k constZeroObvSim
      (B k) false) =
      ProbComp.eval (obvSimExperiment constZeroScheme constSideInfo k constZeroObvSim
      (B k) true) := by
    simp only [obvSimExperiment, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨q, st⟩ => ?_)
    split_ifs <;> simp [constZeroScheme, constZeroObvSim, Scheme.obvView, Scheme.garble,
      Scheme.coins, ProbComp.eval_bind]
  dsimp only
  rw [hreal, Game.advantage_self]

theorem constZeroScheme_prv1Within_zero {σ τ : Type} {Resource : Type*}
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

/-- Exercise `prvIndWithin_of_prvSimWithin_of_reduction_le`, `prvSimWithin_of_prvIndWithin`,
`obvIndWithin`, `obvSimWithin`, `prvSimWithin_of_prv1Within`, and `prvIndSecure` recovery. -/
theorem constZeroScheme_bhr12_transfers {σ : Type} :
    Game.IndistinguishableWithin
        (fun (A : ℕ → PrvIndAdversary Unit σ) k =>
          ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) false))
        (fun A k => ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) true))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (fun (B : ℕ → PrvSimAdversary Unit σ) k => ProbComp.eval
          (prvSimExperiment constZeroScheme constSideInfo k
            (prvSimFromInverter constZeroScheme k constZeroEvInv) (B k) false))
        (fun B k => ProbComp.eval (prvSimExperiment constZeroScheme constSideInfo k
          (prvSimFromInverter constZeroScheme k constZeroEvInv) (B k) true))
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
        (fun (B : ℕ → PrvSimAdversary Unit σ) k => ProbComp.eval
          (prvSimExperiment constZeroScheme constSideInfo k
            (prv1SimulatorToPrv constZeroPrv1Sim) (B k) false))
        (fun B k => ProbComp.eval (prvSimExperiment constZeroScheme constSideInfo k
          (prv1SimulatorToPrv constZeroPrv1Sim) (B k) true))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (fun (A : ℕ → PrvIndAdversary Unit σ) k =>
          ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) false))
        (fun A k => ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) true))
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
  have hPrvSimFromInd : Game.IndistinguishableWithin
      (fun (B : ℕ → PrvSimAdversary Unit σ) k => ProbComp.eval
        (prvSimExperiment constZeroScheme constSideInfo k
          (prvSimFromInverter constZeroScheme k constZeroEvInv) (B k) false))
      (fun B k => ProbComp.eval (prvSimExperiment constZeroScheme constSideInfo k
        (prvSimFromInverter constZeroScheme k constZeroEvInv) (B k) true))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    prvSimWithin_of_prvIndWithin_of_reduction_le hCompat constSideInfo_isEvInverter
      (constZeroScheme_bhr12_helper hCompat) (fun _ _ => ()) (fun _ _ _ _ => trivial)
  have hObvInd : Game.IndistinguishableWithin
      (fun (A : ℕ → ObvIndAdversary Unit σ) k =>
        ProbComp.eval (obvIndExperiment constZeroScheme constSideInfo k (A k) false))
      (fun A k => ProbComp.eval (obvIndExperiment constZeroScheme constSideInfo k (A k) true))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
    simpa only [mul_zero] using obvIndWithin_of_obvSimWithin_of_reduction_le hCompat
      (fun _ => constZeroObvSim) (constZeroScheme_obvSimWithin_zero (fun _ (_ : Unit) _ => True))
      (fun _ _ => ()) (fun _ _ _ _ => trivial)
  have hObvSimFromInd : Game.IndistinguishableWithin
      (fun (B : ℕ → ObvSimAdversary Unit σ) k => ProbComp.eval
        (obvSimExperiment constZeroScheme constSideInfo k
          (obvSimFromInverter constZeroScheme k fun _ => ()) (B k) false))
      (fun B k => ProbComp.eval (obvSimExperiment constZeroScheme constSideInfo k
        (obvSimFromInverter constZeroScheme k fun _ => ()) (B k) true))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    obvSimWithin_of_obvIndWithin_of_reduction_le hCompat (fun _ => rfl) hObvInd
      (fun _ _ => ()) (fun _ _ _ _ => trivial)
  have hPrvSimFrom1 : Game.IndistinguishableWithin
      (fun (B : ℕ → PrvSimAdversary Unit σ) k => ProbComp.eval
        (prvSimExperiment constZeroScheme constSideInfo k
          (prv1SimulatorToPrv constZeroPrv1Sim) (B k) false))
      (fun B k => ProbComp.eval (prvSimExperiment constZeroScheme constSideInfo k
        (prv1SimulatorToPrv constZeroPrv1Sim) (B k) true))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    prvSimWithin_of_prv1Within_of_reduction_le (fun _ => constZeroPrv1Sim)
      (constZeroScheme_prv1Within_zero (fun _ (_ : Unit) _ => True)) (fun _ _ => ())
      (fun _ _ _ _ => trivial)
  have hPrvIndFrom1 : Game.IndistinguishableWithin
      (fun (A : ℕ → PrvIndAdversary Unit σ) k =>
        ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) false))
      (fun A k => ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) true))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
    simpa only [mul_zero] using prvIndWithin_of_prv1Within_of_reduction_le hCompat
      (fun _ => constZeroPrv1Sim)
      (constZeroScheme_prv1Within_zero (fun _ (_ : Unit) _ => True)) (fun _ _ => ())
      (fun _ _ _ _ => trivial)
  have hAsymp : constZeroScheme.PrvIndSecure constSideInfo encUnit :=
    prvIndSecure_of_prvSimWithinControl hCompat constZeroScheme_efficient
      (ComputableInPolyTime.const (encOut := encUnit) ()) (fun _ => constZeroPrvSim)
      (fun encτ => constZeroScheme_prvSimWithin_zero _)
      (fun _ _ => negligible_zero)
  exact ⟨hPrvInd, hPrvSimFromInd, hObvInd, hObvSimFromInd, hPrvSimFrom1, hPrvIndFrom1, hAsymp⟩
where
  constZeroScheme_bhr12_helper (hCompat : constSideInfo.Compatible constZeroScheme) :
      Game.IndistinguishableWithin
        (fun (A : ℕ → PrvIndAdversary Unit σ) k =>
          ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) false))
        (fun A k => ProbComp.eval (prvIndExperiment constZeroScheme constSideInfo k (A k) true))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
    simpa only [mul_zero] using prvIndWithin_of_prvSimWithin_of_reduction_le hCompat
      (fun _ => constZeroPrvSim) (constZeroScheme_prvSimWithin_zero (fun _ (_ : Unit) _ => True))
      (fun _ _ => ()) (fun _ _ _ _ => trivial)

/-! ### 3. Concrete 128-bit instantiations (Instantiated vs. Assumed separation) -/

/-- One-gate AND conventional circuit (`2` inputs, `1` output, `1` gate). -/
def andConv : ConventionalCircuit := ⟨2, 1, 1, ![1], ![2], ![(· && ·)]⟩

/-- Valid one-gate AND circuit (`n + q = 3`). -/
def validAnd : ValidCircuit := ⟨andConv, by decide⟩

/-- Checked slot count for the compiled Yao circuit of `validAnd`: `8` slots (`2 * 4`). -/
theorem card_slot_validAnd :
    Fintype.card (Slot (ConventionalCircuit.toCircuit validAnd).topology) = 8 := by
  have hsz : (ConventionalCircuit.toCircuit validAnd).size = 1 :=
    ConventionalCircuit.size_toCircuit validAnd
  have harity : ∀ g : Fin (ConventionalCircuit.toCircuit validAnd).size,
      (ConventionalCircuit.toCircuit validAnd).topology.arity g = 2 :=
    ConventionalCircuit.arity_topology_toCircuit validAnd
  calc
    Fintype.card (Slot (ConventionalCircuit.toCircuit validAnd).topology)
        = Fintype.card (Row (ConventionalCircuit.toCircuit validAnd).topology × Bool) := rfl
    _ = (∑ g : Fin (ConventionalCircuit.toCircuit validAnd).size,
          2 ^ (ConventionalCircuit.toCircuit validAnd).topology.arity g) * 2 := by
        rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
        simp
    _ = 8 := by
        simp [harity, hsz]

/-- Checked concrete privacy bound for abstract Yao garbling on `validAnd`:
- **Instantiated:** circuit topology (`n = 2`, `size = 1`, `8` slots) and `8`-query reduction.
- **Assumed:** arbitrary `8`-query PRF bound `ε` on `F`.
Resulting concrete advantage bound: `3 * ε`. -/
theorem yao_validAnd_bound {K T : Type} [Fintype K] [Nonempty K] [AddCommGroup K]
    [Fintype T] [DecidableEq T]
    (F : K → T → K × Bool) (tw : Slot (ConventionalCircuit.toCircuit validAnd).topology → T)
    (htw : Function.Injective tw) (x : Fin 2 → Bool)
    (D : View (ConventionalCircuit.toCircuit validAnd).topology K → ProbComp Bool) {ε : ℝ≥0}
    (hprf : ∀ R : PRF.Adversary T (K × Bool), R.IsQueryBounded 8 → PRF.advantage F R ≤ ε) :
    Game.advantage (realGame (ConventionalCircuit.toCircuit validAnd) fullInterpretation F tw x D)
      (simGame (ConventionalCircuit.toCircuit validAnd) fullInterpretation F tw x D) ≤
      3 * ε := by
  have h := advantage_realGame_simGame_le_of_queryBounded
    (ConventionalCircuit.toCircuit validAnd) fullInterpretation F tw htw x D
    fun R hR => hprf R (card_slot_validAnd ▸ hR)
  refine le_trans h (le_of_eq ?_)
  have hn : validAnd.val.n = 2 := rfl
  have hsz : (ConventionalCircuit.toCircuit validAnd).size = 1 :=
    (ConventionalCircuit.size_toCircuit validAnd).trans rfl
  have hthree : (2 : ℝ≥0) + 1 = 3 := by norm_num
  rw [hsz, hn, Nat.cast_ofNat, Nat.cast_one, hthree]

/-- Checked `128`-bit concrete `prv.sim` instantiation for a fixed adversary `B` against
`PointPermute.scheme family`:
- **Instantiated:** `wireCap := 4`, `dyadicSize 4 = 8`, `8 * 4 ≤ 2 ^ 128`.
- **Assumed:** fixed-reduction bound `PRF.advantage (PRF.atLevel family 129) ... ≤ (2 ^ 128)⁻¹`
  (non-vacuous for efficient `B` or an idealized PRF). -/
theorem pointPermute_128 {σ : Type}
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

/-- Checked concrete `prvSimExperiment` instantiation for `HalfGates.scheme hash`:
- **Instantiated:** `HalfGates.isQueryBounded_adapt_prvSimReduction` (`≤ 2 ^ k`),
  `HalfGates.isTweakUnique_prvSimReduction`, and `2 * q ≤ 2 ^ k` for `q ≤ 4` when `3 ≤ k`.
- **Assumed:** arbitrary `hash` meeting abstract tweak-unique `(2 ^ k)`-query CCR bound `ε k`. -/
theorem halfGates_smallCircuits_ccr {σ : Type}
    (hash : List Bool → List Bool → List Bool) {ε : ℕ → ℝ≥0}
    (hccr : Game.IndistinguishableWithin
      (fun (R : ∀ k, CCR.Adversary (BitString (k + 1) × Bool) (BitString k)
          (BitString (k + 1) × Bool)) k =>
        ProbComp.eval (PRF.realExperiment (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset)
          (R k)))
      (fun R k => ProbComp.eval (PRF.idealExperiment (R k)))
      (fun k (_ : Unit) R => (R k).IsQueryBounded (2 ^ k) ∧ CCR.IsTweakUnique (R k))
      (fun k (_ : Unit) => ε k)) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval (prvSimExperiment (HalfGates.scheme hash)
        (SideInfo.circ (HalfGates.scheme hash)) k (HalfGates.simWord hash k) (B k) false))
      (fun B k => ProbComp.eval (prvSimExperiment (HalfGates.scheme hash)
        (SideInfo.circ (HalfGates.scheme hash)) k (HalfGates.simWord hash k) (B k) true))
      (fun k (_ : Unit) (B : ℕ → PrvSimAdversary XorAndCircuit σ) => 3 ≤ k ∧
        ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
        query.input.length = query.fn.circuit.n → query.fn.circuit.q ≤ 4)
      (fun k _ => ε k) := by
  refine HalfGates.prvSimWithin_withinTweakUniqueQueries hash hccr
    fun k _ B ⟨hk, hq⟩ query state hmem hx => ?_
  have h4 : query.fn.circuit.q ≤ 4 := hq query state hmem hx
  have hpow : 8 ≤ 2 ^ k := by
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

/-- Checked `k = 128` concrete `FreeXOR` bound (`gateCap := 4`, `32`-query tweak-unique CCR):
- **Instantiated:** `8 * 4 = 32 ≤ 2 ^ 128`, `IsQueryBounded 32`, `IsTweakUnique`.
- **Assumed:** `CCR.advantage (CCR.atLevel hash 128) ... R ≤ ε` for `32`-query tweak-unique
  adversaries. -/
theorem freeXOR_smallCircuits_bound {σ : Type}
    (hash : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (hgate : ∀ query state, (query, state) ∈ (ProbComp.eval ((B 128).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.q ≤ 4)
    {ε : ℝ≥0}
    (hccr : ∀ R : CCR.Adversary (BitString 129 × Bool) (BitString 128) (BitString 129 × Bool),
      R.IsQueryBounded 32 → CCR.IsTweakUnique R →
      CCR.advantage (CCR.atLevel hash 128) CCR.offset CCR.offset R ≤ ε) :
    prvSimAdvantage (FreeXOR.scheme hash) FreeXOR.phiXor 128 (FreeXOR.simWord hash 128) (B 128) ≤
      ε := by
  have hk : 8 * 4 ≤ 2 ^ 128 := by
    calc
      8 * 4 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  exact FreeXOR.prvSimAdvantage_le_of_ccr hash B 128 4 hgate hk hccr

/-! ### 4. Concrete non-vacuity refutations (`aut`, `prv.ind`, `prv.sim`, `obv.ind`, `prv1`) -/

/-- Built-in concrete authenticity break for `PointPermute.scheme family` at threshold `1 / 2`. -/
theorem pointPermute_not_autWithin (family : List Bool → List Bool → List Bool) :
    ¬ Game.SuccWithin
      (fun (A : ℕ → AutAdversary ValidCircuit Unit) k =>
        ProbComp.eval (autExperiment (PointPermute.scheme family) k (A k)))
      (fun _ (_ : Unit) A => A 0 = PointPermute.flipForger family)
      (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  PointPermute.not_autWithin_flipForger (k := 0) (r := ()) rfl (by norm_num)

/-- Leaky `1`-bit garbling scheme that exposes the plaintext input inside `encode`. -/
def leakyZeroScheme : Scheme Unit where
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
def leakySideInfo : SideInfo Unit Unit where
  phi _ := ()
  inLen _ := 1
  outLen _ := 1
  size _ := 0

/-- Witness `prv.ind` adversary for `leakyZeroScheme`. -/
def leakyPrvIndAdv : PrvIndAdversary Unit Unit :=
  { choose := fun _ => pure (⟨⟨(), [false]⟩, ⟨(), [true]⟩⟩, ())
    guess := fun _ v => pure (v == some ⟨[], [true], []⟩) }

/-- Witness `prv.sim` adversary for `leakyZeroScheme`. -/
def leakyPrvSimAdv : PrvSimAdversary Unit Unit :=
  { choose := fun _ => pure (⟨(), [true]⟩, ())
    guess := fun _ v => pure (v == some ⟨[], [true], []⟩) }

/-- Witness `obv.ind` adversary for `leakyZeroScheme`. -/
def leakyObvIndAdv : ObvIndAdversary Unit Unit :=
  { choose := fun _ => pure (⟨⟨(), [false]⟩, ⟨(), [true]⟩⟩, ())
    guess := fun _ v => pure (v == some ⟨[], [true]⟩) }

/-- Witness `prv1` adversary for `leakyZeroScheme`. -/
def leakyPrv1Adv : Prv1Adversary Unit Unit Unit :=
  { chooseFn := pure ((), ())
    chooseInput := fun _ _ => pure ([true], ())
    guess := fun _ v => pure (v == some [true]) }

theorem leaky_prvInd_witness :
    prvIndAdvantage leakyZeroScheme leakySideInfo 0 leakyPrvIndAdv = 1 := by
  have hfalse : ProbComp.eval (prvIndExperiment leakyZeroScheme leakySideInfo 0
      leakyPrvIndAdv false) = PMF.pure false := by
    simp [prvIndExperiment, prvIndValid, leakyPrvIndAdv, leakyZeroScheme, leakySideInfo,
      MessagePair.select, Scheme.prvView, Scheme.garble, Scheme.coins]
    congr 1
  have htrue : ProbComp.eval (prvIndExperiment leakyZeroScheme leakySideInfo 0
      leakyPrvIndAdv true) = PMF.pure true := by
    simp [prvIndExperiment, prvIndValid, leakyPrvIndAdv, leakyZeroScheme, leakySideInfo,
      MessagePair.select, Scheme.prvView, Scheme.garble, Scheme.coins]
  rw [prvIndAdvantage, Experiment.advantage, hfalse, htrue, Game.advantage_comm,
    Game.advantage_pure_false, Game.succProbability]
  simp

theorem leaky_prvSim_witness :
    prvSimAdvantage leakyZeroScheme leakySideInfo 0 constZeroPrvSim leakyPrvSimAdv = 1 := by
  have hfalse : ProbComp.eval (prvSimExperiment leakyZeroScheme leakySideInfo 0 constZeroPrvSim
      leakyPrvSimAdv false) = PMF.pure false := by
    simp [prvSimExperiment, leakyPrvSimAdv, leakyZeroScheme, constZeroPrvSim]
    congr 1
  have htrue : ProbComp.eval (prvSimExperiment leakyZeroScheme leakySideInfo 0 constZeroPrvSim
      leakyPrvSimAdv true) = PMF.pure true := by
    simp [prvSimExperiment, leakyPrvSimAdv, leakyZeroScheme, Scheme.prvView, Scheme.garble,
      Scheme.coins]
  rw [prvSimAdvantage, Experiment.advantage, hfalse, htrue, Game.advantage_comm,
    Game.advantage_pure_false, Game.succProbability]
  simp

theorem leaky_obvInd_witness :
    obvIndAdvantage leakyZeroScheme leakySideInfo 0 leakyObvIndAdv = 1 := by
  have hfalse : ProbComp.eval (obvIndExperiment leakyZeroScheme leakySideInfo 0
      leakyObvIndAdv false) = PMF.pure false := by
    simp [obvIndExperiment, obvIndValid, leakyObvIndAdv, leakyZeroScheme, leakySideInfo,
      MessagePair.select, Scheme.obvView, Scheme.garble, Scheme.coins]
    congr 1
  have htrue : ProbComp.eval (obvIndExperiment leakyZeroScheme leakySideInfo 0
      leakyObvIndAdv true) = PMF.pure true := by
    simp [obvIndExperiment, obvIndValid, leakyObvIndAdv, leakyZeroScheme, leakySideInfo,
      MessagePair.select, Scheme.obvView, Scheme.garble, Scheme.coins]
  rw [obvIndAdvantage, Experiment.advantage, hfalse, htrue, Game.advantage_comm,
    Game.advantage_pure_false, Game.succProbability]
  simp

theorem leaky_prv1_witness :
    prv1Advantage leakyZeroScheme leakySideInfo 0 constZeroPrv1Sim leakyPrv1Adv = 1 := by
  have hfalse : ProbComp.eval (prv1Experiment leakyZeroScheme leakySideInfo 0 constZeroPrv1Sim
      leakyPrv1Adv false) = PMF.pure false := by
    simp [prv1Experiment, leakyPrv1Adv, leakyZeroScheme, leakySideInfo, constZeroPrv1Sim]
  have htrue : ProbComp.eval (prv1Experiment leakyZeroScheme leakySideInfo 0 constZeroPrv1Sim
      leakyPrv1Adv true) = PMF.pure true := by
    simp [prv1Experiment, leakyPrv1Adv, leakyZeroScheme, Scheme.garble, Scheme.coins]
  rw [prv1Advantage, Experiment.advantage, hfalse, htrue, Game.advantage_comm,
    Game.advantage_pure_false, Game.succProbability]
  simp

/-- Checked refutations of concrete `prv.ind`, `prv.sim`, `obv.ind`, and `prv1` security at
bound `1 / 2` on `leakyZeroScheme`. -/
theorem leakyZeroScheme_refutations :
    ¬ Game.IndistinguishableWithin
        (fun A k => ProbComp.eval (prvIndExperiment leakyZeroScheme leakySideInfo k (A k) false))
        (fun A k => ProbComp.eval (prvIndExperiment leakyZeroScheme leakySideInfo k (A k) true))
        (fun _ (_ : Unit) (A : ℕ → PrvIndAdversary Unit Unit) => A 0 = leakyPrvIndAdv)
        (fun _ _ => (2 : ℝ≥0)⁻¹) ∧
      ¬ Game.IndistinguishableWithin
        (fun B k => ProbComp.eval
          (prvSimExperiment leakyZeroScheme leakySideInfo k constZeroPrvSim (B k) false))
        (fun B k => ProbComp.eval
          (prvSimExperiment leakyZeroScheme leakySideInfo k constZeroPrvSim (B k) true))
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
        (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_prvIndWithin_of_witness (A := fun _ => leakyPrvIndAdv) (k := 0) (r := ()) rfl
      (by simpa [leaky_prvInd_witness] using (by norm_num : (2 : ℝ≥0)⁻¹ < 1))
  · exact not_prvSimWithin_of_witness (B := fun _ => leakyPrvSimAdv) (k := 0) (r := ()) rfl
      (by simpa [leaky_prvSim_witness] using (by norm_num : (2 : ℝ≥0)⁻¹ < 1))
  · exact not_obvIndWithin_of_witness (A := fun _ => leakyObvIndAdv) (k := 0) (r := ()) rfl
      (by simpa [leaky_obvInd_witness] using (by norm_num : (2 : ℝ≥0)⁻¹ < 1))
  · exact not_prv1Within_of_witness (A := fun _ => leakyPrv1Adv) (k := 0) (r := ()) rfl
      (by simpa [leaky_prv1_witness] using (by norm_num : (2 : ℝ≥0)⁻¹ < 1))

end CslibFrontierTests.Crypto.ConcreteGarbling
