/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalitionConcrete
import Mathlib.Tactic.NormNum

/-!
# Checked concrete security tests for `Cslib.Crypto.Protocols.MPC.EmptyCoalitionConcrete`

Exercises zero-assumption concrete instantiations, non-trivial resource budgets, PPT certificates,
and sharp separation witnesses against `Cslib.Crypto.Protocols.MPC.EmptyCoalitionConcrete`:
1. Zero-coin cost specialization (`isCostBounded_emptySimulator`) and concrete output-marginal
   identities (`realJoint_empty_eq_map_outputs`, `idealJoint_empty_eq_map_outputs`).
2. `wrongOutputEncoding` PPT witness for `wrongOutputEnv`, positive `CloseTo` / `SemiHonestWithin`
   (`≤ 1`) output-closeness lifts, and `< 1` refutations against a `(stateLen, suppCard)` budget.
3. Non-trivial `(stateLen, suppCard)` budget transfers through `forgetViews` across distinct
   resource types (`ℕ × ℕ` and `ℕ × ℕ × ℕ`) on `leakyCorrectFamily 0`, plus the `k = 0` boundary.
4. `IsPPT` certificates for `leakyFixedEnv k` and `leakyZeroSim k` together with the `= 1`
   fixed-simulator separation under `(stateLen, suppCard)`.
5. Non-lifting separations for `leakyCorrectFamily k` (`0` at `∅` vs `1 / 2` for `k = 1` and
   `3 / 4` for `k = 3`, refuting `1 / 3` and `2 / 3`), plus `0`-error output closeness for `k = 2`.
-/

namespace CslibFrontierTests.Crypto.ConcreteMpcEmptyCoalition

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.ProbComp
  Turing.MultiTapeTM
open scoped ENNReal NNReal

-- Coin-free empty-simulator cost bound and concrete `∅`-joint output marginals.
example (n : ℕ) (d : (leakyCorrectFamily 2).Desc) (xI : (i : (∅ : Finset (Fin 2))) → Fin 3)
    (yI : (i : (∅ : Finset (Fin 2))) → Fin 3) (d0 : wrongOutputFamily.Desc)
    (S : SimulatorFamily wrongOutputFamily ∅) :
    OracleComp.IsCostBounded (fun _ => 7)
        (SimulatorFamily.empty (leakyCorrectFamily 2) n d xI yI) 5 ∧
      ((leakyCorrectFamily 2).protocol 1 d).realJoint
          ((leakyCorrectFamily 2).world 1 d) ∅ ![1, 2] =
        PMF.pure (fun i => isEmptyElim i, ![1, 0]) ∧
      ProbComp.eval
          (idealJoint (wrongOutputFamily.functionality 1 d0) ∅ (S 1 d0)
            (show (i : Fin 2) → wrongOutputFamily.In 1 d0 i from ![true, false])) =
        PMF.pure (fun i => isEmptyElim i, ![true, true]) := by
  cases d
  refine ⟨(isCostBounded_emptySimulator (leakyCorrectFamily 2) n () xI yI (fun _ => 7)).mono
      (Nat.zero_le 5), ?_, ?_⟩
  · dsimp only [leakyCorrectFamily]
    rw [ProtocolFamily.realJoint_empty_eq_map_outputs, Protocol.realJoint, Protocol.evalWith_eq]
    simp only [Steps.evalWith_message, Steps.evalWith_done, Protocol.outputOfView,
      Steps.outputAt, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
    have hconst : (fun i : Fin 2 => if i = 0 then (![1, 2] : Fin 2 → Fin 3) i else 0) =
        ![1, 0] := by
      funext i; fin_cases i <;> rfl
    simp [hconst]
  · rw [ProtocolFamily.idealJoint_empty_eq_map_outputs]
    cases d0
    simp only [wrongOutputFamily, Functionality.ofDeterministic, ProbComp.eval_pure, PMF.pure_map]
    congr 2
    funext j
    fin_cases j <;> rfl

-- `wrongOutputFamily`: certified PPT `wrongOutputEnv`.
example :
    let wrongOutputEncoding : wrongOutputFamily.Encoding :=
      { desc := encUnit
        input := { Rep := fun _ => Bool, enc := fun _ => encBool, rep := fun _ _ _ => .refl _ }
        output := { Rep := fun _ => Bool, enc := fun _ => encBool, rep := fun _ _ _ => .refl _ }
        view :=
          { Rep := fun _ => Bool, enc := fun _ => encBool
            rep := fun _ _ _ => ⟨fun v => v.input, fun u v h => by cases u; cases v; congr 1⟩ } }
    wrongOutputEnv.IsPPT wrongOutputEncoding := by
  intro wrongOutputEncoding
  have ho : ComputableInPolyTime (fun y : GuessInput wrongOutputFamily ∅ =>
      fun i => wrongOutputEncoding.output.rep y.secParam y.desc i (y.outputs i))
      (encGuessInput wrongOutputEncoding) (encDPi wrongOutputEncoding.output.enc) :=
    (encGuessInput_outputs_polyTime wrongOutputEncoding .id').of_enc_eq fun _ => rfl
  refine ⟨(ComputableInPolyTime.const (encIn := encProd encUnary wrongOutputEncoding.desc)
      (encOut := encProd (encDPi wrongOutputEncoding.input.enc) encBits)
      ((fun i : Fin 2 => show wrongOutputEncoding.input.Rep i from false),
        ([] : List Bool))).isPPTOn.congr fun ⟨_, _⟩ => ?_,
    ((ComputableInPolyTime.dpi_apply _ 0).comp ho).isPPTOn.congr fun _ => ?_⟩
  · dsimp only [wrongOutputEncoding]
    simp only [wrongOutputEnv, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_map]
    exact congrArg PMF.pure (Prod.ext (funext fun _ => rfl) rfl)
  · dsimp only [wrongOutputEncoding]
    simp only [wrongOutputEnv, ProbComp.eval_pure]
    exact congrArg PMF.pure rfl

-- `wrongOutputFamily`: output-closeness `≤ 1` and `< 1` concrete refutation against
-- `(stateLen, suppCard)` budget.
example (S : SimulatorFamily wrongOutputFamily ∅) :
    let unitSetup : ℕ → PMF Unit := fun _ => PMF.pure ()
    let wrongOutputEncoding : wrongOutputFamily.Encoding :=
      { desc := encUnit
        input := { Rep := fun _ => Bool, enc := fun _ => encBool, rep := fun _ _ _ => .refl _ }
        output := { Rep := fun _ => Bool, enc := fun _ => encBool, rep := fun _ _ _ => .refl _ }
        view :=
          { Rep := fun _ => Bool, enc := fun _ => encBool
            rep := fun _ _ _ => ⟨fun v => v.input, fun u v h => by cases u; cases v; congr 1⟩ } }
    let withinBudget : ℕ → ℕ × ℕ → Environment wrongOutputFamily ∅ → Prop := fun n r Z =>
      (∀ d c, c ∈ (ProbComp.eval (Z.choose n d)).support → c.state.length ≤ r.1) ∧
        (∀ d, (ProbComp.eval (Z.choose n d)).support.ncard ≤ r.2)
    wrongOutputFamily.SemiHonestWithin unitSetup ∅ wrongOutputEncoding withinBudget
        (fun _ _ => 1) ∧
      CloseTo (wrongOutputFamily.realGame unitSetup ∅ wrongOutputEnv 2)
        (wrongOutputFamily.idealGame unitSetup ∅ (SimulatorFamily.empty wrongOutputFamily)
          wrongOutputEnv 2) 1 ∧
      ¬ Game.IndistinguishableWithin (wrongOutputFamily.realGame unitSetup ∅)
        (wrongOutputFamily.idealGame unitSetup ∅ S) withinBudget
        (fun n (r : ℕ × ℕ) => ((n + r.2 + 1 : ℕ) : ℝ≥0)⁻¹) ∧
      ¬ wrongOutputFamily.SemiHonestWithin unitSetup ∅ wrongOutputEncoding withinBudget
        (fun n (r : ℕ × ℕ) => ((n + r.2 + 1 : ℕ) : ℝ≥0)⁻¹) := by
  intro unitSetup wrongOutputEncoding withinBudget
  have hwithin : withinBudget 2 (0, 1) wrongOutputEnv := by
    refine ⟨fun _ c hc => ?_, fun _ => by simp [wrongOutputEnv, ProbComp.eval_pure]⟩
    have hm : c = ⟨fun _ => false, []⟩ := by simpa [wrongOutputEnv] using hc
    subst hm; simp
  have hsemi : wrongOutputFamily.SemiHonestWithin unitSetup ∅ wrongOutputEncoding withinBudget
      (fun _ _ => 1) :=
    ProtocolFamily.semiHonestWithin_empty_of_output_closeTo (P := wrongOutputFamily) unitSetup
      wrongOutputEncoding withinBudget (fun _ => 1)
      fun _ _ _ => CloseTo.of_one_sub_mul_le fun _ => by simp
  have hclose : CloseTo (wrongOutputFamily.realGame unitSetup ∅ wrongOutputEnv 2)
      (wrongOutputFamily.idealGame unitSetup ∅ (SimulatorFamily.empty wrongOutputFamily)
        wrongOutputEnv 2) 1 :=
    ProtocolFamily.closeTo_emptyGame_of_output_closeTo (P := wrongOutputFamily)
      (setup := unitSetup) (fun _ _ => CloseTo.of_one_sub_mul_le fun _ => by simp) wrongOutputEnv
  have href : ∀ S', ¬ Game.IndistinguishableWithin (wrongOutputFamily.realGame unitSetup ∅)
      (wrongOutputFamily.idealGame unitSetup ∅ S') withinBudget
      (fun n (r : ℕ × ℕ) => ((n + r.2 + 1 : ℕ) : ℝ≥0)⁻¹) := by
    intro S'
    refine Game.IndistinguishableWithin.not_of_lt 2 (0, 1) wrongOutputEnv hwithin ?_
    rw [advantage_wrongOutputFamily_empty_eq_one]
    norm_num
  exact ⟨hsemi, hclose, href S, fun ⟨S', _, hind⟩ => href S' hind⟩

-- `leakyCorrectFamily 0`: `forgetViews` advantage, `CloseTo`, `IndistinguishableWithin`, and
-- `SemiHonestWithin` transfers across distinct `(ℕ × ℕ)` / `(ℕ × ℕ × ℕ)` budgets.
example (Z0 : Environment (leakyCorrectFamily 0) ∅) :
    let unitSetup : ℕ → PMF Unit := fun _ => PMF.pure ()
    let enc0 : (leakyCorrectFamily 0).Encoding :=
      { desc := encUnit
        input :=
          { Rep := fun _ => Unit, enc := fun _ => encUnit
            rep := fun _ _ _ => ⟨fun _ => (), fun a b _ => by
              dsimp only [leakyCorrectFamily] at a b
              exact Fin.ext (by omega)⟩ }
        output :=
          { Rep := fun _ => Unit, enc := fun _ => encUnit
            rep := fun _ _ _ => ⟨fun _ => (), fun a b _ => by
              dsimp only [leakyCorrectFamily] at a b
              exact Fin.ext (by omega)⟩ }
        view :=
          { Rep := fun _ => Unit, enc := fun _ => encUnit
            rep := fun _ _ _ => ⟨fun _ => (), fun a b _ => by
              dsimp only [leakyCorrectFamily] at a b
              cases a; cases b
              congr 1
              · exact Fin.ext (by omega)
              · exact Prod.ext (funext fun _ => Fin.ext (by omega)) rfl⟩ } }
    let withinEmpty : ℕ → ℕ × ℕ → Environment (leakyCorrectFamily 0) ∅ → Prop := fun n r Z =>
      (∀ d c, c ∈ (ProbComp.eval (Z.choose n d)).support → c.state.length ≤ r.1) ∧
        (∀ d, (ProbComp.eval (Z.choose n d)).support.ncard ≤ r.2)
    (Game.advantage ((leakyCorrectFamily 0).realGame unitSetup ∅ Z0 3)
        ((leakyCorrectFamily 0).idealGame unitSetup ∅
          (SimulatorFamily.empty (leakyCorrectFamily 0)) Z0 3) = 0 ∧
      CloseTo ((leakyCorrectFamily 0).realGame unitSetup ∅ Z0 3)
        ((leakyCorrectFamily 0).idealGame unitSetup ∅
          (SimulatorFamily.empty (leakyCorrectFamily 0)) Z0 3) 0) ∧
      Game.IndistinguishableWithin ((leakyCorrectFamily 0).realGame unitSetup ∅)
        ((leakyCorrectFamily 0).idealGame unitSetup ∅
          (SimulatorFamily.empty (leakyCorrectFamily 0)))
        withinEmpty (fun _ _ => 0) ∧
      (leakyCorrectFamily 0).SemiHonestWithin unitSetup ∅ enc0 withinEmpty (fun _ _ => 0) := by
  intro unitSetup enc0 withinEmpty
  let withinI : ℕ → ℕ × ℕ × ℕ → Environment (leakyCorrectFamily 0) {1} → Prop := fun n r Z =>
    (∀ d c, c ∈ (ProbComp.eval (Z.choose n d)).support → c.state.length ≤ r.1) ∧
      (∀ d, (ProbComp.eval (Z.choose n d)).support.ncard ≤ r.2.1 + r.2.2)
  have hgame (Z : Environment (leakyCorrectFamily 0) {1}) (n : ℕ) :
      (leakyCorrectFamily 0).realGame unitSetup {1} Z n =
        (leakyCorrectFamily 0).idealGame unitSetup {1} (leakyZeroSim 0) Z n := by
    simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame, PMF.monad_bind_eq_bind]
    refine congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun c => ?_))
    have hfin (a b : Fin (0 + 1)) : a = b :=
      Fin.ext (by have := a.isLt; have := b.isLt; omega)
    let tgt : ((i : ({1} : Finset (Fin 2))) →
        PartyView ((leakyCorrectFamily 0).In n d) ((leakyCorrectFamily 0).Coins n d)
          ((leakyCorrectFamily 0).sc n d) i) × ((i : Fin 2) → (leakyCorrectFamily 0).Out n d i) :=
      (fun _ => ⟨(show (leakyCorrectFamily 0).In n d 1 from (0 : Fin 1)), (),
        (fun _ => show Fin (0 + 1) from 0, ())⟩,
        fun _ => show (leakyCorrectFamily 0).Out n d _ from (0 : Fin 1))
    have hr : ((leakyCorrectFamily 0).protocol n d).realJoint
          ((leakyCorrectFamily 0).world n d) {1} c.inputs = PMF.pure tgt := by
      cases d
      dsimp only [leakyCorrectFamily] at c tgt ⊢
      rw [Protocol.realJoint, Protocol.evalWith_eq]
      simp only [Steps.evalWith_message, Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt,
        PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
      refine (congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure ?_)).trans
        (PMF.bind_const _ _)
      refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun _ => hfin _ _)
      obtain rfl := Finset.mem_singleton.mp hi
      dsimp only [Finset.restrict, tgt]
      congr 1
      · exact hfin _ _
      · exact Prod.ext (funext fun _ => hfin _ _) rfl
    have hi : ProbComp.eval (idealJoint ((leakyCorrectFamily 0).functionality n d) {1}
          (leakyZeroSim 0 n d) c.inputs) = PMF.pure tgt := by
      cases d
      rw [eval_idealJoint]
      dsimp only [leakyCorrectFamily, Functionality.ofDeterministic, leakyZeroSim, tgt]
      simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun _ => hfin _ _))
      obtain rfl := Finset.mem_singleton.mp hi
      rfl
    rw [hr, hi]
  have hindI : Game.IndistinguishableWithin ((leakyCorrectFamily 0).realGame unitSetup {1})
      ((leakyCorrectFamily 0).idealGame unitSetup {1} (leakyZeroSim 0))
      withinI (fun _ _ => 0) := fun n _ Z _ => by
    rw [hgame Z n, Game.advantage_self]
  have hforget (n : ℕ) (r : ℕ × ℕ) (Z : Environment (leakyCorrectFamily 0) ∅)
      (hZ : withinEmpty n r Z) : withinI n (r.1, r.2, n) (Z.forgetViews {1}) :=
    ⟨hZ.1, fun d => (hZ.2 d).trans (Nat.le_add_right _ _)⟩
  refine ⟨⟨?_, ProtocolFamily.closeTo_emptyGame_of_forgetViews (I := {1}) (S := leakyZeroSim 0)
        (by rw [hgame]; exact CloseTo.refl _)⟩,
    ProtocolFamily.indistinguishableWithin_empty_of_forgetViews (fun n r => (r.1, r.2, n))
      hforget hindI,
    ProtocolFamily.semiHonestWithin_empty_of_forgetViews enc0 (fun n r => (r.1, r.2, n))
      hforget hindI⟩
  rw [ProtocolFamily.advantage_empty_eq_forgetViews unitSetup (leakyZeroSim 0) Z0 3, hgame]
  exact Game.advantage_self _

-- `leakyFixedEnv k` and `leakyZeroSim k` PPT certificates plus `= 1` fixed-simulator refutation
-- and `k = 0` singleton boundary.
example (k : ℕ) (S0 : SimulatorFamily (leakyCorrectFamily 0) {1}) :
    let unitSetup : ℕ → PMF Unit := fun _ => PMF.pure ()
    let finEmb : Fin (k + 1) ↪ List Bool :=
      ⟨fun a => List.replicate a.val true,
        fun _ _ h => Fin.ext (by simpa using congrArg List.length h)⟩
    let finPairEmb : Fin (k + 1) × Fin (k + 1) ↪ List Bool := encProd finEmb finEmb
    let encK : (leakyCorrectFamily k).Encoding :=
      { desc := encUnit
        input := { Rep := fun _ => Fin (k + 1), enc _ := finEmb, rep _ _ _ := .refl _ }
        output := { Rep := fun _ => Fin (k + 1), enc _ := finEmb, rep _ _ _ := .refl _ }
        view :=
          { Rep := fun _ => Fin (k + 1) × Fin (k + 1), enc _ := finPairEmb
            rep _ _ i := ⟨fun v => (v.input, if h : i = 1 then v.received.1 h else 0),
              fun u v huv => by
                dsimp only [leakyCorrectFamily] at u v ⊢
                cases u; cases v; congr 1
                · exact (Prod.mk.inj huv).1
                · fin_cases i
                  · exact Prod.ext (funext fun h => False.elim (by simp at h))
                      (Subsingleton.elim _ _)
                  · exact Prod.ext (funext fun _ => by simpa using (Prod.mk.inj huv).2)
                      (Subsingleton.elim _ _)⟩ } }
    let within1 : ℕ → ℕ × ℕ → Environment (leakyCorrectFamily 1) {1} → Prop := fun n r Z =>
      (∀ d c, c ∈ (ProbComp.eval (Z.choose n d)).support → c.state.length ≤ r.1) ∧
        (∀ d, (ProbComp.eval (Z.choose n d)).support.ncard ≤ r.2)
    (leakyFixedEnv k).IsPPT encK ∧
      (leakyZeroSim k).IsPPT encK ∧
      (∀ n, Game.advantage ((leakyCorrectFamily 0).realGame unitSetup {1} (leakyCorrectEnv 0) n)
        ((leakyCorrectFamily 0).idealGame unitSetup {1} S0 (leakyCorrectEnv 0) n) = 0) ∧
      ¬ Game.IndistinguishableWithin ((leakyCorrectFamily 1).realGame unitSetup {1})
        ((leakyCorrectFamily 1).idealGame unitSetup {1} (leakyZeroSim 1))
        within1 (fun n _ => ((n + 1 : ℕ) : ℝ≥0)⁻¹) := by
  intro unitSetup finEmb finPairEmb encK within1
  let recvParty : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩
  have hviews : ComputableInPolyTime (fun y : GuessInput (leakyCorrectFamily k) {1} =>
      fun i : ({1} : Finset (Fin 2)) => encK.view.rep y.secParam y.desc i (y.views i))
      (encGuessInput encK) (encDPi fun i : ({1} : Finset (Fin 2)) => encK.view.enc i) :=
    (encGuessInput_views_polyTime encK .id').of_enc_eq fun _ => rfl
  have hfixedWithin : within1 1 (0, 1) (leakyFixedEnv 1) := by
    refine ⟨fun _ c hc => ?_, fun _ => by simp [leakyFixedEnv, ProbComp.eval_pure]⟩
    have hm : c = ⟨![⟨1 % 2, Nat.mod_lt _ (Nat.succ_pos 1)⟩, 0], []⟩ := by
      simpa [leakyFixedEnv] using hc
    subst hm; simp
  refine ⟨{ choose := (ComputableInPolyTime.const
              (encIn := encProd encUnary encK.desc)
              (encOut := encProd (encDPi encK.input.enc) encBits)
              ((fun i : Fin 2 =>
                show encK.input.Rep i from
                  if i = 0 then ⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ else 0),
                ([] : List Bool))).isPPTOn.congr fun ⟨_, _⟩ => by
              dsimp only [encK]
              simp only [leakyFixedEnv, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_map]
              refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) rfl)
              fin_cases i <;> rfl
            guess := ((ComputableInPolyTime.of_finite (encIn := finPairEmb)
              (fun p : Fin (k + 1) × Fin (k + 1) =>
                decide (p.2 = ⟨1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩))).comp
              ((ComputableInPolyTime.dpi_apply _ recvParty).comp hviews)).isPPTOn.congr
              fun y => by
                dsimp only [encK]
                simp [leakyFixedEnv, recvParty] },
    (ComputableInPolyTime.const
      (encIn := encSimInput encK)
      (encOut := encDPi fun i : ({1} : Finset (Fin 2)) => encK.view.enc i)
      (fun i : ({1} : Finset (Fin 2)) =>
        show encK.view.Rep i from ((0 : Fin (k + 1)), (0 : Fin (k + 1))))).isPPTOn.congr
      (fun x => by
        dsimp only [encK]
        simp only [leakyZeroSim, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
        refine congrArg PMF.pure (funext fun ⟨i, hi⟩ => ?_)
        obtain rfl := Finset.mem_singleton.mp hi
        rfl),
    fun n => by simpa using advantage_leakyCorrectEnv_eq 0 unitSetup S0 n, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 1 (0, 1) (leakyFixedEnv 1) hfixedWithin ?_
  rw [advantage_leakyFixedEnv_zeroSim_eq_one (le_refl 1)]
  norm_num

-- Universal non-lifting separations on `leakyCorrectFamily k` (`k = 1, 2, 3`) with concrete
-- `(stateLen, suppCard)` budgets.
example (S1 : SimulatorFamily (leakyCorrectFamily 1) {1}) :
    let unitSetup : ℕ → PMF Unit := fun _ => PMF.pure ()
    let encM : (m : ℕ) → (leakyCorrectFamily m).Encoding := fun m =>
      let fe : Fin (m + 1) ↪ List Bool :=
        ⟨fun a => List.replicate a.val true,
          fun _ _ h => Fin.ext (by simpa using congrArg List.length h)⟩
      { desc := encUnit
        input := { Rep := fun _ => Fin (m + 1), enc _ := fe, rep _ _ _ := .refl _ }
        output := { Rep := fun _ => Fin (m + 1), enc _ := fe, rep _ _ _ := .refl _ }
        view :=
          { Rep := fun _ => Fin (m + 1) × Fin (m + 1), enc _ := encProd fe fe
            rep _ _ i := ⟨fun v => (v.input, if h : i = 1 then v.received.1 h else 0),
              fun u v huv => by
                dsimp only [leakyCorrectFamily] at u v ⊢
                cases u; cases v; congr 1
                · exact (Prod.mk.inj huv).1
                · fin_cases i
                  · exact Prod.ext (funext fun h => False.elim (by simp at h))
                      (Subsingleton.elim _ _)
                  · exact Prod.ext (funext fun _ => by simpa using (Prod.mk.inj huv).2)
                      (Subsingleton.elim _ _)⟩ } }
    let within : {m : ℕ} → {I : Finset (Fin 2)} → ℕ → ℕ × ℕ →
        Environment (leakyCorrectFamily m) I → Prop := fun n r Z =>
      (∀ d c, c ∈ (ProbComp.eval (Z.choose n d)).support → c.state.length ≤ r.1) ∧
        (∀ d, (ProbComp.eval (Z.choose n d)).support.ncard ≤ r.2)
    (leakyCorrectFamily 2).SemiHonestWithin unitSetup ∅ (encM 2) within (fun _ _ => 0) ∧
      (leakyCorrectFamily 1).SemiHonestWithin unitSetup ∅ (encM 1) within (fun _ _ => 0) ∧
      (Game.succProbability
          ((leakyCorrectFamily 1).idealGame unitSetup {1} S1 (leakyCorrectEnv 1) 0) =
        (1 / 2 : ℝ≥0) ∧
        Game.succProbability
          ((leakyCorrectFamily 1).realGame unitSetup {1} (leakyCorrectEnv 1) 0) -
          Game.succProbability
            ((leakyCorrectFamily 1).idealGame unitSetup {1} S1 (leakyCorrectEnv 1) 0) =
          (1 / 2 : ℝ≥0) ∧
        Game.advantage ((leakyCorrectFamily 1).realGame unitSetup {1} (leakyCorrectEnv 1) 0)
          ((leakyCorrectFamily 1).idealGame unitSetup {1} S1 (leakyCorrectEnv 1) 0) =
          (1 / 2 : ℝ≥0)) ∧
      ¬ (leakyCorrectFamily 1).SemiHonestWithin unitSetup {1} (encM 1) within
        (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      ((leakyCorrectFamily 3).SemiHonestWithin unitSetup ∅ (encM 3) within (fun _ _ => 0) ∧
        ¬ (leakyCorrectFamily 3).SemiHonestWithin unitSetup {1} (encM 3) within
          (fun _ _ => (2 / 3 : ℝ≥0))) := by
  intro unitSetup encM within
  have hwithin : ∀ (k : ℕ), within 0 (0, k + 1) (leakyCorrectEnv k) := fun k => by
    have heval (d : Unit) :
        ProbComp.eval ((leakyCorrectEnv k).choose 0 d) =
          (PMF.uniformOfFintype (Fin (k + 1))).map fun b => ⟨![b, 0], []⟩ := by
      simp only [leakyCorrectEnv, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      rw [← PMF.bind_pure_comp]
      rfl
    refine ⟨fun d c hc => ?_, fun d => ?_⟩ <;> rw [heval d, PMF.support_map] at *
    · obtain ⟨b, -, rfl⟩ := hc; simp
    · exact (Set.ncard_image_le (Set.toFinite _)).trans
        ((Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Nat.card_eq_fintype_card]))
  refine ⟨leakyCorrectFamily_empty_semiHonestWithin_zero 2 unitSetup (encM 2) _,
    leakyCorrectFamily_empty_semiHonestWithin_zero 1 unitSetup (encM 1) _,
    ⟨by rw [idealGame_leakyCorrectEnv_succProbability]; norm_num,
      by rw [realGame_leakyCorrectEnv_eq_pure_true, idealGame_leakyCorrectEnv_succProbability]
         exact tsub_eq_of_eq_add (by norm_num [Game.succProbability]),
      by rw [advantage_leakyCorrectEnv_eq]; norm_num⟩, ?_,
    leakyCorrectFamily_empty_semiHonestWithin_zero 3 unitSetup (encM 3) _, ?_⟩
  · rintro ⟨S, _, hind⟩
    refine Game.IndistinguishableWithin.not_of_lt 0 (0, 2) (leakyCorrectEnv 1)
      (hwithin 1) ?_ hind
    rw [advantage_leakyCorrectEnv_eq]; norm_num
  · rintro ⟨S, _, hind⟩
    refine Game.IndistinguishableWithin.not_of_lt 0 (0, 4) (leakyCorrectEnv 3)
      (hwithin 3) ?_ hind
    rw [advantage_leakyCorrectEnv_eq]; norm_num

end CslibFrontierTests.Crypto.ConcreteMpcEmptyCoalition
