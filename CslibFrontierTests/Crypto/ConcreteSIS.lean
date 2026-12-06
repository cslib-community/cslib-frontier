/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.SIS.Ajtai.Concrete
import CslibFrontier.Crypto.Computational.SIS.Ell2.Concrete
import CslibFrontier.Crypto.Computational.SIS.SelfTargetFork.Concrete
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete Boundary Attacks, Gap Witnesses, and Asymptotic Refutations for SIS

Exercises the concrete boundary games, exposed attack solvers, non-constant error refutations at
arbitrary security parameters `κ`, and asymptotic `¬ SIS` / `¬ SISEll2` converses across
`Ajtai.Concrete`, `Ell2.Concrete`, and `SelfTargetFork.Concrete`, without `import all` or exported
test declarations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteSIS

open Cslib Cslib.Crypto Cslib.Probability
open scoped _root_.Matrix NNReal ENNReal

/-! ### `q ≤ β` concrete and asymptotic refutations -/

/-- Uniformly valid `κ`-varying SIS parameter family hitting the trivial `q ≤ β` boundary (`m = κ +
1`, `q = 3`, `β = 3`), used to exercise `isPPT_qBasisSolver`, `not_sis_of_q_le_beta`, and
`not_sisEll2_of_q_le_beta`. -/
private def qLeBetaParams : SISParams where
  n _ := 1
  m κ := κ + 1
  q _ := 3
  β _ := 3
  hq _ := inferInstance

/-- Unfolding exposed `qBasisFixedSolver` externally under `module`: fixed `q = 3 ≤ β = 3` breaks
`sisFixedGame` at nonzero `κ = 2` against a non-constant resource bound `ε`. -/
example : ¬ Game.SuccWithin (sisFixedGame 3 1 2 3)
    (fun _ (budget : ℕ) S => ∃ A₀ : Matrix (Fin 1) (Fin 2) (ZMod 3), S A₀ = pure (qBasisVec 3 2)
      ∧ budget ≥ 1)
    (fun κ budget => if budget = 1 then (3 : ℝ≥0) / (κ + 4) else 1) :=
  not_sisFixed_succWithin_of_q_le_beta 2 1 (by decide) (by decide)
    ⟨0, rfl, le_rfl⟩ (by norm_num)

/-- Family `q ≤ β` refutation at nonzero `κ = 5` against non-constant `ε` (`κ / (κ + 6) < 1`)
for arbitrary admitting `Within`. -/
example : ¬ Game.SuccWithin (sisConcreteGame qLeBetaParams)
    (fun _ (_ : Unit) S => S = qBasisSolver qLeBetaParams)
    (fun κ _ => (κ : ℝ≥0) / (κ + 6)) :=
  not_sisConcreteGame_succWithin_of_q_le_beta qLeBetaParams 5 () (by simp [qLeBetaParams])
    (by simp [qLeBetaParams]) rfl (by norm_num)

/-- Asymptotic `¬ SIS` converse via `isPPT_qBasisSolver` and `not_sis_of_q_le_beta`. -/
example : ¬ SIS qLeBetaParams := by
  have hm : Turing.MultiTapeTM.ComputableInPolyTime qLeBetaParams.m
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun κ => κ + 1) _ _
    polytime
  have hq : Turing.MultiTapeTM.ComputableInPolyTime qLeBetaParams.q
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun _ => 3) _ _
    exact .const 3
  exact not_sis_of_q_le_beta qLeBetaParams hm hq
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun κ =>
      ⟨Nat.succ_pos κ, by simp [qLeBetaParams]⟩))

/-- Asymptotic `¬ SISEll2` converse for the same `q ≤ β` parameter family. -/
example : ¬ SISEll2 qLeBetaParams := by
  have hm : Turing.MultiTapeTM.ComputableInPolyTime qLeBetaParams.m
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun κ => κ + 1) _ _
    polytime
  have hq : Turing.MultiTapeTM.ComputableInPolyTime qLeBetaParams.q
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun _ => 3) _ _
    exact .const 3
  exact not_sisEll2_of_q_le_beta qLeBetaParams hm hq
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun κ =>
      ⟨Nat.succ_pos κ, by simp [qLeBetaParams]⟩))

/-! ### Compressing Ajtai pigeonhole refutation -/

private def compressingParams : SISParams where
  n _ := 1
  m κ := κ + 2
  q _ := 2
  β _ := 1
  hq _ := inferInstance

/-- Compressing `2 ^ 1 < 2 ^ (κ + 2)` breaks `ajtaiWordCollisionGame` at `κ = 3` against a
non-constant bound `κ / (κ + 1) < 1`. -/
example : ¬ Game.SuccWithin (ajtaiWordCollisionGame compressingParams)
    (fun _ (_ : Unit) F => F = compressingAjtaiCollider compressingParams)
    (fun κ _ => (κ : ℝ≥0) / (κ + 1)) :=
  not_ajtaiWordCollision_succWithin_of_compressing compressingParams 3 ()
    (by simp [compressingParams]) rfl (by norm_num)

/-! ### `ℓ₂`-SIS MR07 threshold and `ℓ_∞`/`ℓ₂` gap witness -/

/-- Unconditional MR07 Lemma 5.2 threshold refutation (`√2 · 3^{1/2} = √6 ≤ 3`) on
`sisEll2FixedGame` at `κ = 4` and non-constant `ε`. -/
example : ¬ Game.SuccWithin (sisEll2FixedGame 3 1 2 3)
    (fun _ (_ : Unit) S => S = pigeonholeEll2FixedSolver 3 1 2 3)
    (fun κ _ => (κ : ℝ≥0) / (κ + 2)) := by
  have hmr : Real.sqrt (2 : ℕ) * ((3 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / (2 : ℕ)) ≤ 3 := by
    norm_num only
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    calc Real.sqrt (2 * 3) ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 := Real.sqrt_sq (by norm_num)
  exact not_sisEll2Fixed_succWithin_of_pigeonhole 4 () (by decide) hmr rfl (by norm_num)

private def mr07ToyParams : SISParams where
  n _ := 1
  m _ := 2
  q _ := 3
  β _ := 3
  hq _ := inferInstance

/-- Family MR07 Lemma 5.2 threshold refutation on `sisEll2ConcreteGame` at `κ = 2`. -/
example : ¬ Game.SuccWithin (sisEll2ConcreteGame mr07ToyParams)
    (fun _ (_ : Unit) S => S = pigeonholeEll2Solver mr07ToyParams)
    (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hmr : Real.sqrt (mr07ToyParams.m 2) *
      (mr07ToyParams.q 2 : ℝ) ^ ((mr07ToyParams.n 2 : ℝ) / mr07ToyParams.m 2) ≤
      (mr07ToyParams.β 2 : ℝ) := by
    change Real.sqrt (2 : ℕ) * ((3 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / (2 : ℕ)) ≤ 3
    norm_num only
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    calc Real.sqrt (2 * 3) ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 := Real.sqrt_sq (by norm_num)
  exact not_sisEll2Concrete_succWithin_of_pigeonhole mr07ToyParams 2 () (by decide) hmr rfl
    (by norm_num)

/-- Concrete `ℓ₂`-SIS witness on `n = 1, m = 2, q = 3, β = √2` against `ε = 1 / 4 < 1 / 3`:
`![1, 1]` has `‖![1, 1]‖_∞ = 1` (hence `‖![1, 1]‖₂ ≤ √2`) and solves `A` whenever
`A 0 0 + A 0 1 = 0` (`3` of `9` matrices). -/
example : ¬ Game.SuccWithin (sisEll2FixedGame 3 1 2 (Real.sqrt 2))
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro h
  classical
  have hle := h 0 () (fun _ => pure ![1, 1]) trivial
  have hsol : ∀ A : Matrix (Fin 1) (Fin 2) (ZMod 3),
      SIS.IsEll2Solution A (Real.sqrt 2) ![1, 1] ↔ A 0 0 + A 0 1 = 0 := by
    intro A
    constructor
    · intro ⟨_, _, hker⟩
      have h0 := congrFun hker 0
      simpa [InKernelLattice, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · intro hsum
      have hinf : SIS.IsSolution A 1 ![1, 1] := by
        refine ⟨by decide, fun i => by fin_cases i <;> decide, ?_⟩
        ext i
        fin_cases i
        simpa [InKernelLattice, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hsum
      simpa using hinf.isEll2Solution
  have hprob : Game.succProbability (sisEll2FixedGame 3 1 2 (Real.sqrt 2)
      (fun _ => pure ![1, 1]) 0) = (3 : ℝ≥0)⁻¹ := by
    rw [sisEll2FixedGame, sisEll2Experiment, Game.succProbability]
    have heq : (ProbComp.eval do
        let A ← ProbComp.uniform (Matrix (Fin 1) (Fin 2) (ZMod 3))
        let z ← (pure (![1, 1] : Fin 2 → ℤ))
        return @decide (SIS.IsEll2Solution A (Real.sqrt 2) z) (Classical.propDecidable _)) true =
        ((3 : ℝ≥0∞)⁻¹) := by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        ProbComp.eval_uniform]
      rw [PMF.bind_apply]
      have hcond : (∑' A : Matrix (Fin 1) (Fin 2) (ZMod 3),
          PMF.uniformOfFintype (Matrix (Fin 1) (Fin 2) (ZMod 3)) A *
            PMF.pure (@decide (SIS.IsEll2Solution A (Real.sqrt 2) ![1, 1])
              (Classical.propDecidable _)) true) =
          ∑ A : Matrix (Fin 1) (Fin 2) (ZMod 3),
            if A 0 0 + A 0 1 = 0 then (9 : ℝ≥0∞)⁻¹ else 0 := by
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun A _ => ?_
        have hcard : Fintype.card (Matrix (Fin 1) (Fin 2) (ZMod 3)) = 9 := by decide
        by_cases ha : A 0 0 + A 0 1 = 0
        · have hs : SIS.IsEll2Solution A (Real.sqrt 2) ![1, 1] := (hsol A).mpr ha
          simp [PMF.uniformOfFintype_apply, hcard, ha, hs]
        · have hs : ¬ SIS.IsEll2Solution A (Real.sqrt 2) ![1, 1] := mt (hsol A).mp ha
          simp [PMF.uniformOfFintype_apply, hcard, ha, hs]
      rw [hcond]
      have hcnt : (Finset.univ.filter fun A : Matrix (Fin 1) (Fin 2) (ZMod 3) =>
          A 0 0 + A 0 1 = 0).card = 3 := by decide
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcnt,
        Nat.cast_ofNat]
      have h9 : (9 : ℝ≥0∞) = 3 * 3 := by norm_num
      rw [h9, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    rw [heq]
    change (((((3 : ℝ≥0) : ℝ≥0∞)⁻¹)).toNNReal) = _
    rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_coe]
  rw [hprob] at hle
  exact not_lt_of_ge hle (by norm_num)

/-! ### `SelfTargetMSIS` `0`-query guessing and `1`-query zero-matrix witnesses -/

private def toyChallengeEncode : ZMod 5 ↪ (Fin 1 → ZMod 5) :=
  ⟨fun c _ => c, fun _ _ h => congrFun h 0⟩

/-- Unconditional `0`-query guessing lower bound refuting non-constant `ε κ Q = Q / 5` at
`Q = 0` (`0 < 1 / 5`) under query-bounded adversaries. -/
example (matrices : PMF (Matrix (Fin 1) (Fin 2) (Fin 1 → ZMod 5))) :
    ¬ Game.SuccWithin
        (ModuleSIS.SelfTarget.selfTargetGame (some ∘ toyChallengeEncode) 1 matrices (PMF.pure ()))
        (fun (_ Q : ℕ) adv => ∀ A s, (adv A s).IsQueryBounded Q)
        (fun _ Q => (Q : ℝ≥0) / 5) :=
  ModuleSIS.SelfTarget.not_selfTarget_succWithin_of_zeroQueryGuess (some ∘ toyChallengeEncode) 1
    matrices (PMF.pure ()) 3 0 0 (congrArg some (funext fun _ => rfl))
    ModuleSIS.SelfTarget.isQueryBounded_zeroQueryGuessAdversary (by norm_num)

open ModuleSIS.SelfTarget in
private theorem not_selfTarget_oneQuery_succWithin_zeroMat {d k n q : ℕ} [NeZero q]
    {C Coins : Type} [Fintype C] [Nonempty C]
    (encode : C → Fin n → ZMod q) (radius : ℕ) (hradius : q / 2 ≤ radius)
    (coins : PMF Coins) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.SuccWithin
        (selfTargetGame (some ∘ encode) radius
          (PMF.pure (0 : Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q))) coins)
        (fun (_ Q : ℕ) adv => ∀ A s, (adv A s).IsQueryBounded Q) (fun _ _ => ε) := by
  intro h
  classical
  let pt0 : Point d n q := ([], 0)
  let y : C → Fin (k + 1) → Fin n → ℤ := fun c i j =>
    if i = Fin.last k then (encode c j).valMinAbs else 0
  let adv : Adversary d k n q C Coins := fun _ _ => do
    let c ← OracleComp.query (spec := fun _ : Point d n q => C) pt0
    return ([], y c)
  have hQ : ∀ A s, (adv A s).IsQueryBounded 1 := fun _ _ =>
    .liftBind pt0 _ 0 (fun _ => .pure _ 0)
  have hzero_prod (v : Fin (k + 1) → Fin n → ℤ) :
      product (0 : Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)) v = 0 := by
    ext i j
    simp [product, moduleSISMap, negacyclicMul]
  have hbd (c : C) (i : Fin (k + 1)) (j : Fin n) : |y c i j| ≤ (radius : ℤ) := by
    dsimp only [y]
    split_ifs
    · have hlt := (encode c j).val_lt
      rw [ZMod.valMinAbs_def_pos, abs_le]
      split_ifs <;> constructor <;> omega
    · simp
  have hfresh : Protocols.ROMSignature.oracle C pt0 [] =
      (PMF.uniformOfFintype C).bind fun c => PMF.pure (c, [(pt0, c)]) :=
    Protocols.ROMSignature.run_oracle_of_lookup_eq_none rfl
  have hconst (c : C) :
      (Protocols.ROMSignature.oracle C ([], product (0 : Matrix (Fin d) (Fin (k + 1))
        (Fin n → ZMod q)) (y c)) [(pt0, c)]).bind
          (fun r => PMF.pure (accepts (some ∘ encode) radius (y c) r.1)) = PMF.pure true := by
    rw [hzero_prod]
    have hrun_some : Protocols.ROMSignature.oracle C pt0 [(pt0, c)] =
        PMF.pure (c, [(pt0, c)]) :=
      Protocols.ROMSignature.run_oracle_of_lookup_eq_some (by simp)
    change (Protocols.ROMSignature.oracle C pt0 [(pt0, c)]).bind _ = _
    rw [hrun_some, PMF.pure_bind]
    simp [accepts, hbd, y, ZMod.coe_valMinAbs]
  have hgame : game (some ∘ encode) radius coins adv 0 = PMF.pure true := by
    simp only [game, adv, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, PMF.bind_bind, PMF.pure_bind]
    change (coins.bind fun _ => (Protocols.ROMSignature.oracle C pt0 []).bind fun p =>
      (Protocols.ROMSignature.oracle C ([], product (0 : Matrix (Fin d) (Fin (k + 1))
        (Fin n → ZMod q)) (y p.1)) p.2).bind
        fun r => PMF.pure (accepts (some ∘ encode) radius (y p.1) r.1)) = PMF.pure true
    rw [hfresh]
    simp only [PMF.bind_bind, PMF.pure_bind, hconst, PMF.bind_const]
  have h1 : Game.succProbability
      (selfTargetGame (some ∘ encode) radius
        (PMF.pure (0 : Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q))) coins adv 0) = 1 := by
    simp [selfTargetGame, Game.succProbability, PMF.pure_bind, hgame, PMF.pure_apply]
  exact not_lt_of_ge (h1 ▸ h 0 1 adv hQ) hε

/-- Unconditional `1`-query adaptive forgery break on `PMF.pure 0` at `q = 5, radius = 2 ≥ 5 / 2`.
-/
example : ¬ Game.SuccWithin
    (ModuleSIS.SelfTarget.selfTargetGame (some ∘ toyChallengeEncode) 2
      (PMF.pure (0 : Matrix (Fin 1) (Fin 2) (Fin 1 → ZMod 5))) (PMF.pure ()))
    (fun (_ Q : ℕ) adv => ∀ A s, (adv A s).IsQueryBounded Q) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_selfTarget_oneQuery_succWithin_zeroMat toyChallengeEncode 2
    (by decide) (PMF.pure ()) (by norm_num)

end CslibFrontierTests.Crypto.ConcreteSIS
