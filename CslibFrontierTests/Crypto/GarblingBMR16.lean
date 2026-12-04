/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

import CslibFrontier.Crypto.Primitives.Garbling.BMR16
import CslibFrontier.Crypto.Primitives.Garbling.BMR16.Asymptotic
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PolyTime

/-! # BMR16 garbling of mixed-modulus circuits: checked instances

Clients of the BMR16 API under module encapsulation, with ordinary imports. A two-gate circuit
with a projection `ℤ₂ → ℤ₃` followed by an addition modulo `3`, evaluated by computation; the
number of ciphertexts of a projection gate; correctness, simulator correctness, legality of the
reduction and the reduction identity instantiated with injective tweaks; the mixed-modulus CCR
games on an adversary that makes no query, which has advantage `0`; and a legal one-query adversary
with advantage `1 / 2` against the constant zero hash. -/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.GarblingBMR16

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Crypto.Garbling.MixedModulus
  Cslib.Crypto.Garbling.BMR16

/-- Two sorts, of moduli `2` and `3`. -/
def μ : Fin 2 → ℕ := ![2, 3]

instance (i : Fin 2) : NeZero (μ i) := ⟨by fin_cases i <;> simp [μ]⟩

/-- One key coordinate per label. -/
def ℓ : Fin 2 → ℕ := fun _ => 1

/-- `y = x₀ + x₁ mod 3` for `x₀ ∈ ℤ₂` and `x₁ ∈ ℤ₃`: a projection `ℤ₂ → ℤ₃` lifts `x₀`, then an
addition modulo `3`. -/
def crossC : MixedModulusCircuit μ (Projection μ) [0, 1] [1] :=
  .proj (i := 0) (j := 1) .here (fun x => (x.val : ZMod (μ 1))) <|
    .add [.here, .there (.there .here)] <|
      .output (Env.cons .here PUnit.unit)

/-- The input `(x₀, x₁)`. -/
def input (x₀ : ZMod (μ 0)) (x₁ : ZMod (μ 1)) : Env (Residue μ) [0, 1] :=
  Env.cons x₀ (Env.cons x₁ PUnit.unit)

/-- The output `y`. -/
def output (y : ZMod (μ 1)) : Env (Residue μ) [1] := Env.cons y PUnit.unit

-- The circuit adds its inputs modulo `3`.
example : crossC.eval (input 1 1) = output 2 := rfl

example : crossC.eval (input 1 2) = output 0 := rfl

example : crossC.eval (input 0 2) = output 2 := rfl

example : crossC.size = 2 := rfl

-- The garbled tables of the circuit: one label of sort `1` per non-zero colour of the projection's
-- input in `ℤ₂`, so `2 - 1 = 1` ciphertext; the addition gate has none.
example : Tables ℓ crossC = (({c : ZMod (μ 0) // c ≠ 0} → Label μ ℓ 1) × PUnit) := rfl

example : Fintype.card {c : ZMod (μ 0) // c ≠ 0} = 1 := by decide

/-- A toy tweakable hash. It is not correlation robust; it only makes the statements concrete. -/
def toyH : MixedModulusHash (Fin 2) μ ℓ := fun t _ W j =>
  (fun _ => ((W.2.val + t.val : ℕ) : ZMod (μ j)), ((2 * W.2.val + t.val + 1 : ℕ) : ZMod (μ j)))

/-- Gate `k` has tweak `k mod 2`. -/
def tw (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩

theorem tw_injOn : Set.InjOn tw (Set.Iio crossC.size) := by
  intro a ha b hb h
  change a < 2 at ha
  change b < 2 at hb
  have h' := congrArg Fin.val h
  simp only [tw, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact h'

-- Correctness, for every offset and zero labels.
example (δ : ∀ i, Fin (ℓ i) → ZMod (μ i)) (E : Env (Label μ ℓ) [0, 1])
    (x : Env (Residue μ) [0, 1]) :
    (Garbled.ofKeys toyH tw δ crossC E).run toyH tw x = crossC.eval x :=
  Garbled.run_ofKeys toyH tw δ crossC E x

-- Simulated views decode to the requested output.
example (y : Env (Residue μ) [1]) (A : Env (Label μ ℓ) [0, 1]) (R : Tables ℓ crossC) :
    (simulateWith toyH tw crossC y A R).run toyH tw = y :=
  View.run_simulateWith toyH tw crossC y A R

-- The reduction is a legal mixed-modulus CCR adversary.
example (x : Env (Residue μ) [0, 1]) (D : View ℓ crossC → ProbComp Bool) :
    (reduction toyH tw crossC x D).IsLegal :=
  reduction_isLegal toyH tw crossC x D tw_injOn

-- The reduction identity applies to the circuit with injective tweaks, for every distinguisher;
-- with the toy hash the right side is not small.
example (x : Env (Residue μ) [0, 1]) (D : View ℓ crossC → ProbComp Bool) :
    Game.advantage (realGame toyH tw crossC x D) (simGame toyH tw crossC x D) =
      ccrAdvantage toyH (reduction toyH tw crossC x D) :=
  advantage_realGame_simGame toyH tw crossC x D tw_injOn

-- An adversary that makes no query is legal and has advantage zero.
example (b : Bool) : CCRAdversary.IsLegal (pure b : CCRAdversary (Fin 2) μ ℓ) := by
  rintro requests b' ⟨rfl, -⟩
  simp [CCRLegal]

example (b : Bool) : ccrAdvantage toyH (pure b : CCRAdversary (Fin 2) μ ℓ) = 0 := by
  have h₁ : ccrRealGame toyH (pure b : CCRAdversary (Fin 2) μ ℓ) = PMF.pure b := by
    simp only [ccrRealGame, OracleComp.interpret_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_const]
  have h₂ : ccrIdealGame (pure b : CCRAdversary (Fin 2) μ ℓ) = PMF.pure b := by
    simp only [ccrIdealGame, OracleComp.interpret_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_const]
  rw [ccrAdvantage, h₁, h₂, Game.advantage_self]

/-- An adversary asking a query with multiplier `a = 0`. -/
def zeroQuery : CCRAdversary (Fin 2) μ ℓ := do
  let _ ← ProbOracleComp.query (spec := ccrSpec (Fin 2) μ ℓ) (0, ⟨0, 0, 0, 0, 0⟩)
  pure true

-- It is not legal.
example : ¬ zeroQuery.IsLegal := fun h =>
  (h [.inr (0, ⟨0, 0, 0, 0, 0⟩)] true ⟨0, [], rfl, rfl, rfl⟩).1 (0, ⟨0, 0, 0, 0, 0⟩) (by simp) rfl

/-- An adversary that asks two queries differing only in `b` when two private coins differ. -/
def twoCoins : CCRAdversary (Fin 2) μ ℓ := do
  let r₁ ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let r₂ ← ProbOracleComp.sample (ProbComp.unifFin 1)
  if r₁ = r₂ then pure true else do
    let _ ← ProbOracleComp.query (spec := ccrSpec (Fin 2) μ ℓ) (0, ⟨0, 0, 0, 1, 0⟩)
    let _ ← ProbOracleComp.query (spec := ccrSpec (Fin 2) μ ℓ) (0, ⟨0, 0, 0, 1, 1⟩)
    pure true

-- It is not legal: along the run whose coins differ, two calls with the same coin request get
-- different replies.
example : ¬ twoCoins.IsLegal := by
  intro h
  have hrun : IsRun twoCoins [.inl 1, .inl 1, .inr (0, ⟨0, 0, 0, 1, 0⟩), .inr (0, ⟨0, 0, 0, 1, 1⟩)]
      true := ⟨0, _, rfl, 1, _, rfl, 0, _, rfl, 0, _, rfl, rfl, rfl⟩
  have heq := (h _ _ hrun).2 (0, ⟨0, 0, 0, 1, 0⟩) (by simp) (0, ⟨0, 0, 0, 1, 1⟩) (by simp) rfl
  revert heq
  decide

/-! ### A legal adversary with advantage `1 / 2` against the zero hash

The real oracle answers `(g, X, a, b)` with `H(g, X + a Δ_i) + b Δ_j`. For the zero hash and
`b = 0` this is `0`, whatever the offsets, while the ideal oracle's answer has a uniform colour. -/

/-- The hash that ignores its tweak and label and returns the zero label. -/
def zeroH : MixedModulusHash (Fin 2) μ ℓ := fun _ _ _ _ => 0

/-- The query `(g, X, a, b) = (0, 0, 1, 0)` from sort `0` to sort `0`. -/
private abbrev colourQuery : Fin 2 × CCRInput μ ℓ := (0, ⟨0, 0, 0, 1, 0⟩)

/-- Ask `colourQuery` once and accept when the colour of the reply is `0`. -/
def colourTest : CCRAdversary (Fin 2) μ ℓ := do
  let reply ← ProbOracleComp.query (spec := ccrSpec (Fin 2) μ ℓ) colourQuery
  pure (decide (reply.2 = 0))

/-- One query with `a = 1` is legal. -/
private theorem colourTest_isLegal : colourTest.IsLegal := by
  rintro requests b ⟨r, rest, rfl, rfl, -⟩
  exact ⟨by decide, by simp⟩

/-- Against the zero hash the real reply is `0`, so `colourTest` always accepts. -/
private theorem ccrRealGame_zeroH_colourTest :
    ccrRealGame zeroH colourTest = PMF.pure true := by
  simp only [ccrRealGame, ccrOracle, zeroH, CCRInput.b, zero_add, colourTest, Fin.isValue,
    bind_pure_comp, OracleComp.interpret_map, ProbOracleComp.interpret_query, zero_smul, map_pure,
    Prod.snd_zero, decide_true, ProbComp.eval_map, ProbComp.eval_uniform]
  exact PMF.map_const _ _

/-- The ideal reply is uniform, so its colour is `0` with probability `1 / 2`. -/
private theorem ccrIdealGame_colourTest :
    ccrIdealGame colourTest = Probability.PMF.uniformOfFintype Bool := by
  simp only [ccrIdealGame, colourTest, Fin.isValue, bind_pure_comp, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, map_pure, ProbComp.eval_map, ProbComp.eval_uniform]
  have h0 : (Probability.PMF.uniformOfFintype (Fin 2 → CCRTable μ ℓ)).map (fun f => f 0) =
      Probability.PMF.uniformOfFintype (CCRTable μ ℓ) := by
    rw [← @Probability.PMF.pi_uniformOfFintype (Fin 2) _ (fun _ => CCRTable μ ℓ) _ _
      (fun _ => inferInstance) _]
    exact Probability.PMF.pi_map_eval _ _
  have h1 : (Probability.PMF.uniformOfFintype (CCRTable μ ℓ)).map (fun t => t colourQuery.2) =
      Probability.PMF.uniformOfFintype (Label μ ℓ 0) := by
    rw [← Probability.PMF.pi_uniformOfFintype (α := fun r : CCRInput μ ℓ => Label μ ℓ r.target)]
    exact Probability.PMF.pi_map_eval _ _
  have h2 : (Probability.PMF.uniformOfFintype (ZMod (μ 0))).map (fun c => decide (c = 0)) =
      Probability.PMF.uniformOfFintype Bool :=
    Probability.PMF.uniformOfFintype_map_equiv
      (⟨fun c => decide (c = 0), fun b => if b then 0 else 1, fun c => by revert c; decide,
        fun b => by revert b; decide⟩ : ZMod (μ 0) ≃ Bool)
  rw [show (fun f : Fin 2 → CCRTable μ ℓ => decide ((f 0 colourQuery.2).2 = 0)) =
      (fun c => decide (c = 0)) ∘ Prod.snd ∘ (fun t : CCRTable μ ℓ => t colourQuery.2) ∘
        (fun f => f 0) from rfl, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, h0, h1,
    Probability.PMF.uniformOfFintype_prod_map_snd, h2]

/-- **The zero hash is broken by a legal adversary**: the one-query adversary `colourTest` is legal
and has mixed-modulus CCR advantage `1 / 2` against the zero hash. -/
theorem isLegal_colourTest_and_ccrAdvantage_zeroH :
    colourTest.IsLegal ∧ ccrAdvantage zeroH colourTest = 2⁻¹ := by
  refine ⟨colourTest_isLegal, ?_⟩
  rw [ccrAdvantage, ccrRealGame_zeroH_colourTest, ccrIdealGame_colourTest,
    Game.advantage_pure_true_left]
  simp [Game.failProbability, Probability.PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]

/-! ### Asymptotic word-level BMR16 garbling and `MixedModulusCCR` tests -/

section Asymptotic

open Probability Turing.MultiTapeTM

/-- Concrete 3-gate mixed-modulus word circuit `(x₀, x₁) ↦ 2 * ((x₀ mod 3) + x₁) mod 3` for
`x₀ ∈ ℤ₂`, `x₁ ∈ ℤ₃`, exercising `proj` (`kind = 2`), `add` (`kind = 0`), and `mul` (`kind = 1`). -/
def wordCrossMulC : WordBMRCircuit where
  inputSorts := [0, 1]
  gates :=
    [ ⟨2, 1, [], 0, 0, [0, 1]⟩,
      ⟨0, 1, [0, 2], 0, 0, []⟩,
      ⟨1, 0, [], 2, 0, []⟩ ]
  outputs := [0]

theorem wordCrossMulC_admissible_and_eval :
    admissibleBMR 2 [2, 3] ⟨wordCrossMulC, [1, 2]⟩ = true ∧
      evalOutputsWord [2, 3] ⟨wordCrossMulC, [1, 2]⟩ = [0] ∧
      evalOutputsWord [2, 3] ⟨wordCrossMulC, [1, 1]⟩ = [1] ∧
      evalOutputsWord [2, 3] ⟨wordCrossMulC, [0, 2]⟩ = [1] := by
  decide

theorem wordCrossMulC_garble_eval_correct :
    let h := fun (a b : List Bool) => [a.headD false != b.headD false]
    let ms := [2, 3]
    let ks := [1, 1]
    let δs := [[1], [2]]
    let E := [[1, 1], [2, 1]]
    evalGarbledWord h 2 ms ks wordCrossMulC.shape
        (garbleViewFromCoins h 2 ms ks ⟨wordCrossMulC, [1, 2]⟩ δs E) = [0] ∧
      evalGarbledWord h 2 ms ks wordCrossMulC.shape
        (garbleViewFromCoins h 2 ms ks ⟨wordCrossMulC, [1, 1]⟩ δs E) = [1] ∧
      evalGarbledWord h 2 ms ks wordCrossMulC.shape
        (garbleViewFromCoins h 2 ms ks ⟨wordCrossMulC, [0, 2]⟩ δs E) = [1] := by
  decide

theorem wordCrossMulC_negative_boundaries :
    admissibleBMR 2 [2, 3] ⟨wordCrossMulC, [2, 0]⟩ = false ∧
      admissibleBMR 1 [2, 3] ⟨wordCrossMulC, [1, 2]⟩ = false ∧
      (admissibleGates [2, 3] [0, 1]
        [⟨2, 1, [], 0, 0, [0, 1]⟩, ⟨0, 1, [1, 2], 0, 0, []⟩]).1 = false ∧
      admissibleGate [2, 3] [1, 1, 0, 1] ⟨1, 0, [], 3, 0, []⟩ = false ∧
      admissibleGate [2, 3] [0, 1] ⟨2, 1, [], 0, 0, [0]⟩ = false ∧
      validBMRQueryWord 2 [2, 3] [1, 1] ⟨[true, true], 0, 1, [0, 1], 2, 0⟩ = false := by
  decide

private def testModuli : ℕ → List ℕ := fun _ => [2, 3]

private def testKeyLens : ℕ → List ℕ := fun k => [k + 1, k + 1]

private def testWordHash : List Bool → List Bool → List Bool := fun a _ => a

private theorem computableInPolyTime_testModuli :
    ComputableInPolyTime testModuli encUnary (encList encUnary) :=
  ComputableInPolyTime.const [2, 3]

private theorem computableInPolyTime_testKeyLens :
    ComputableInPolyTime testKeyLens encUnary (encList encUnary) := by
  polytime [testKeyLens]

private theorem computableInPolyTime_testWordHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => testWordHash p.1 p.2)
      (encProd encBits encBits) encBits := by
  simpa [testWordHash] using ComputableInPolyTime.fst encBits encBits

/-- Concrete strict-PPT instantiation of `simulateWord` on schedule `(testModuli, testKeyLens)`. -/
theorem test_isPPTOn_simulateWord :
    IsPPTOn encBMRSimInput encBMRView (simulateWord testWordHash testModuli testKeyLens) :=
  isPPTOn_simulateWord computableInPolyTime_testModuli computableInPolyTime_testKeyLens
    computableInPolyTime_testWordHash

/-- A concrete two-stage adversary returning a valid mixed-modulus challenge and `false`. -/
private noncomputable def noopBMRAdversary : ℕ → BMRAdversary Unit := fun _ =>
  ⟨fun _ => pure (⟨wordCrossMulC, [1, 2]⟩, ()), fun _ _ => pure false⟩

private theorem isPPT_noopBMRAdversary :
    TwoStage.IsPPT encUnit encBMRChallenge (encOption encBMRView) encBool encUnit
      noopBMRAdversary := by
  refine ⟨?_, ?_⟩
  · exact (ComputableInPolyTime.const (⟨wordCrossMulC, [1, 2]⟩, ())).isPPTOn.congr fun _ => rfl
  · exact (ComputableInPolyTime.const false).isPPTOn.congr fun _ => rfl

/-- Concrete strict oracle-PPT and CCR-legality certificate for `bmr16Reduction` on
`noopBMRAdversary`. -/
theorem test_reduction_ppt_and_legal (k : ℕ) :
    IsOraclePPT encBool (bmr16Reduction testWordHash testModuli testKeyLens noopBMRAdversary) ∧
      CCRAdversary.IsLegal
        ((bmrCodec k (testModuli k) (testKeyLens k)).adapt
          (bmr16Reduction testWordHash testModuli testKeyLens noopBMRAdversary k [])) :=
  ⟨isOraclePPT_bmr16Reduction computableInPolyTime_testModuli computableInPolyTime_testKeyLens
      computableInPolyTime_testWordHash isPPT_noopBMRAdversary,
    isLegal_bmr16Reduction testWordHash testModuli testKeyLens noopBMRAdversary k⟩

/-- Unconditional concrete advantage computation: `noopBMRAdversary` always guesses `false`, so
its BMR16 simulation-privacy advantage against every simulator is `0`. -/
theorem test_noopBMRAdversary_bmr16Advantage_zero
    (S : (ℕ × List ℕ × WordBMRShape) → ProbComp BMRView) (k : ℕ) :
    bmr16Advantage testWordHash testModuli testKeyLens S noopBMRAdversary k = 0 := by
  have hreal : bmr16RealGame testWordHash testModuli testKeyLens noopBMRAdversary k =
      PMF.pure false := by
    simp only [bmr16RealGame, noopBMRAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
    split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  have hsim : bmr16SimGame testModuli S noopBMRAdversary k = PMF.pure false := by
    simp only [bmr16SimGame, noopBMRAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
    split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  rw [bmr16Advantage, hreal, hsim, Game.advantage_self]

/-- Non-vacuity instantiation on concrete schedule `(testModuli, testKeyLens)`: the constant
empty word hash cannot satisfy `MixedModulusCCR`. -/
theorem test_not_mixedModulusCCR_constEmpty :
    ¬ MixedModulusCCR testModuli testKeyLens (fun _ _ => []) :=
  not_mixedModulusCCR_constEmpty

/-- Specialization of `MixedModulusCCR.bmr16Secure` to concrete schedule `(testModuli, testKeyLens)`
and `noopBMRAdversary`. -/
theorem test_bmr16Secure_noop
    (h : MixedModulusCCR testModuli testKeyLens testWordHash) :
    ∃ S : (ℕ × List ℕ × WordBMRShape) → ProbComp BMRView,
      IsPPTOn encBMRSimInput encBMRView S ∧
        Negligible fun k =>
          bmr16Advantage testWordHash testModuli testKeyLens S noopBMRAdversary k := by
  obtain ⟨S, hS, hneg⟩ := h.bmr16Secure
  exact ⟨S, hS, hneg Unit encUnit noopBMRAdversary isPPT_noopBMRAdversary⟩

/--
info: '_private.CslibFrontierTests.Crypto.GarblingBMR16.0.CslibFrontierTests.GarblingBMR16.wordCrossMulC_admissible_and_eval' depends on axioms: [propext,
 Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms wordCrossMulC_admissible_and_eval

/--
info: '_private.CslibFrontierTests.Crypto.GarblingBMR16.0.CslibFrontierTests.GarblingBMR16.wordCrossMulC_garble_eval_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wordCrossMulC_garble_eval_correct

/--
info: '_private.CslibFrontierTests.Crypto.GarblingBMR16.0.CslibFrontierTests.GarblingBMR16.wordCrossMulC_negative_boundaries' depends on axioms: [propext,
 Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms wordCrossMulC_negative_boundaries

/--
info: '_private.CslibFrontierTests.Crypto.GarblingBMR16.0.CslibFrontierTests.GarblingBMR16.test_isPPTOn_simulateWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms test_isPPTOn_simulateWord

/--
info: '_private.CslibFrontierTests.Crypto.GarblingBMR16.0.CslibFrontierTests.GarblingBMR16.test_reduction_ppt_and_legal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms test_reduction_ppt_and_legal

/--
info: '_private.CslibFrontierTests.Crypto.GarblingBMR16.0.CslibFrontierTests.GarblingBMR16.test_noopBMRAdversary_bmr16Advantage_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms test_noopBMRAdversary_bmr16Advantage_zero

/--
info: '_private.CslibFrontierTests.Crypto.GarblingBMR16.0.CslibFrontierTests.GarblingBMR16.test_not_mixedModulusCCR_constEmpty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms test_not_mixedModulusCCR_constEmpty

/--
info: '_private.CslibFrontierTests.Crypto.GarblingBMR16.0.CslibFrontierTests.GarblingBMR16.test_bmr16Secure_noop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms test_bmr16Secure_noop

/--
info: 'Cslib.Crypto.Garbling.BMR16.MixedModulusCCR.bmr16Secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MixedModulusCCR.bmr16Secure

/--
info: 'Cslib.Crypto.Garbling.BMR16.not_mixedModulusCCR_constEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_mixedModulusCCR_constEmpty

end Asymptotic

end CslibFrontierTests.GarblingBMR16
