/-
Copyright (c) 2026 Karn Seth, Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Mayank Rathee, Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Garbling.Arithmetic.BitComposition
import CslibFrontier.Crypto.Primitives.Garbling.Arithmetic.CRT
import CslibFrontier.Crypto.Primitives.Garbling.BinaryToOneHotObliviousness
import CslibFrontier.Crypto.Primitives.Garbling.BinaryToOneHot.Asymptotic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Crypto.Primitives.Garbling.BMR16
import CslibFrontier.Crypto.Primitives.Garbling.BMR16.Word
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Crypto.Primitives.Garbling.WRK17
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Arithmetic, One-Hot, BMR16 Mixed-Modulus, and WRK17 Authenticated Garbling Tests

Consolidated concrete, boundary, and tightness tests for arithmetic garbling gadgets,
one-hot conversion, BMR16 mixed-modulus garbling, and WRK17 authenticated garbling.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.GarblingArithmetic

open Cslib Cslib.Crypto.Garbling.Arithmetic

/-- A slope over `ℤ/5` whose last coordinate is the unit `1`, as in Li and Liu's offsets. -/
def slope : Fin 2 → ZMod 5 := ![3, 1]

-- Free addition and constant multiplication, by computation.
example : affineLabel ![1, 2] slope 2 + affineLabel ![4, 4] slope 4 =
    affineLabel ![0, 1] slope 1 := by
  decide

example : (3 : ZMod 5) • affineLabel ![1, 2] slope 2 = affineLabel ![3, 1] slope 1 := by
  decide

-- Perfect privacy over `ℤ/5`: the encoding of `3 * 4` is simulated from the label of `2`.
example :
    (mulEncode slope ![2, 0] 3 4).eval = (mulSimulate (affineLabel ![2, 0] slope 2)).eval := by
  rw [eval_mulEncode, show (3 : ZMod 5) * 4 = 2 by decide]

-- Base-`3` digits of `7 = 1 + 2 * 3`, each written with `⌈log₂ 3⌉ = 2` bits.
example : digitWidth 3 = 2 := by decide

example : Radix.digit 3 7 0 = 1 ∧ Radix.digit 3 7 1 = 2 := by decide

-- Remainder by `3` in `ℤ/2^7` on the input `7 < 2^3`.
example : constMod 2 3 3 (7 : ZMod (2 ^ (2 * 3 + 1))) = 1 := by
  rw [constMod_eq_mod (by decide) (by decide) (by decide)]
  rfl

-- The multiplier for `p = 2`, `k = 3`, `N = 3` is `⌈2^5 / 3⌉ = 11 ≤ 2^4`.
example : Nat.constDivMultiplier 2 3 3 = 11 := by decide

/-- Two coprime moduli with product `36`. -/
def moduli : Fin 2 → ℕ := ![4, 9]

theorem moduli_pos : ∀ i, 0 < moduli i := by decide

theorem moduli_coprime : Pairwise (Function.onFun Nat.Coprime moduli) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

example : ∏ i, moduli i = 36 := by simp [moduli, Fin.prod_univ_two]

-- Reconstruction of `23 mod 36` in `ℤ/2^23`, since `36 ^ 2 ≤ 2 ^ 11`.
example : constMod 2 11 (∏ i, moduli i) (crtSum moduli 23 : ZMod (2 ^ (2 * 11 + 1))) =
    ((23 % ∏ i, moduli i : ℕ) : ZMod (2 ^ (2 * 11 + 1))) :=
  constMod_crtSum moduli_pos moduli_coprime (by decide) (by decide) 23

end CslibFrontierTests.GarblingArithmetic

end

section


namespace CslibFrontierTests.GarblingOneHot

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Crypto.Garbling.BinaryToOneHot

/-- A two-row table with two output bits: row `0` is `(true, false)` and row `1` is
`(true, true)`. -/
def tab : Fin 2 → Fin 2 → Bool := ![![true, false], ![true, true]]

-- The product with a one-hot vector reads the selected row, by computation.
example : tableMulBits tab (oneHot 0) = tab 0 ∧ tableMulBits tab (oneHot 1) = tab 1 := by
  decide

/-- A toy hash on one-bit labels; it ignores the tweak and is not correlation robust. -/
def toyH (g : ZMod 2) (_ : Unit) : ZMod 2 := g + 1

/-- The only tweak. -/
def toyTw (t : ℕ) (_ : Fin (t + 1) → Bool) : Unit := ()

-- With two input bits and one ciphertext, the evaluator obtains the labels of the one-hot vector
-- of its input on every input and every choice of zero-labels and offset, by computation.
example : ∀ (Δ : ZMod 2) (X : Fin 2 → ZMod 2) (x : Fin 2 → Bool) (j : Fin 2 → Bool),
    evaluate toyH toyTw 1 x (fun t => X t + bitOffset Δ (x t)) (garble toyH toyTw Δ 1 X).2 j =
      (garble toyH toyTw Δ 1 X).1 j + bitOffset Δ (oneHot x j) := by
  decide

/-- A toy tweakable hash on one-bit labels, with tweaks in `Fin 2`. -/
def toyH2 (g : ZMod 2) (τ : Fin 2) : ZMod 2 := g + (τ.val : ZMod 2)

/-- Step `t` uses tweak `t mod 2` at every position, so the two steps of a three-input gadget use
different tweaks. -/
def stepTw (t : ℕ) (_ : Fin (t + 1) → Bool) : Fin 2 := Fin.ofNat 2 t

theorem stepTw_separated : ∀ t t' (j : Fin (t + 1) → Bool) (j' : Fin (t' + 1) → Bool),
    t < 2 → t' < 2 → stepTw t j = stepTw t' j' → t = t' := by
  intro t t' j j' ht ht' h
  have := congrArg Fin.val h
  simp only [stepTw, Fin.val_ofNat] at this
  omega

/- ### Asymptotic word-level obliviousness -/

section AsymptoticTests

open Probability Turing.MultiTapeTM

/-- A word-level toy hash: XOR the label with three copies of the tweak. -/
def toyWordHash (x t : List Bool) : List Bool := List.zipWith xor x (t ++ t ++ t)

/-- The word-level toy hash is computed in polynomial time. -/
theorem toyWordHash_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => toyWordHash p.1 p.2)
    (Cslib.Encoding.encProd encBits encBits) encBits := by
  unfold toyWordHash
  polytime

/-- A constant width schedule. -/
def constWidth (n : ℕ) : ℕ → ℕ := fun _ => n

/-- Every constant width schedule is computable in unary polynomial time. -/
theorem constWidth_polyTime (n : ℕ) : ComputableInPolyTime (constWidth n) encUnary encUnary :=
  ComputableInPolyTime.const n

/-- Every constant width schedule has polynomially bounded `2 ^ width k`. -/
theorem pow_constWidth_polyBounded (n : ℕ) :
    PolynomiallyBounded fun k => 2 ^ constWidth n k := by
  refine ⟨1, (Filter.eventually_ge_atTop (2 ^ n)).mono fun k hk => ?_⟩
  simpa [constWidth] using hk

/-- A logarithmic width schedule: `Nat.clog 2 (k + 1)`. -/
def logWidth (k : ℕ) : ℕ := Nat.clog 2 (k + 1)

-- Concrete checks of `logWidth`.
example : logWidth 0 = 0 ∧ logWidth 3 = 2 ∧ logWidth 4 = 3 := by decide

/-- `logWidth` is computable in unary polynomial time via `binary_clog_two`. -/
theorem logWidth_polyTime : ComputableInPolyTime logWidth encUnary encUnary := by
  have hinc : ComputableInPolyTime (fun k : ℕ => k + 1) encUnary encUnary := by polytime
  exact ComputableInPolyTime.binary_clog_two.comp (ComputableInPolyTime.unary_to_binary.comp hinc)

/-- `fun k => 2 ^ logWidth k` is polynomially bounded (`≤ k ^ 2` for `k ≥ 4`). -/
theorem pow_logWidth_polyBounded : PolynomiallyBounded fun k => 2 ^ logWidth k := by
  refine ⟨2, (Filter.eventually_ge_atTop 4).mono fun k hk => ?_⟩
  have hcpos : 0 < Nat.clog 2 (k + 1) := Nat.clog_pos (by decide) (by omega)
  have hlt : 2 ^ (Nat.clog 2 (k + 1) - 1) < k + 1 :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt hcpos Nat.zero_lt_one)
  calc 2 ^ logWidth k
      = 2 ^ (Nat.clog 2 (k + 1) - 1 + 1) := by simp [logWidth, Nat.sub_add_cancel hcpos]
    _ = 2 * 2 ^ (Nat.clog 2 (k + 1) - 1) := by rw [pow_succ']
    _ ≤ 2 * k := by omega
    _ ≤ k * k := Nat.mul_le_mul_right k (by omega)
    _ = k ^ 2 := (sq k).symm

/-- A uniform adversary choosing the all-false bit list of length `w k + 1` and guessing the first
bit of the view word (or `false` on `none`). -/
def wordAdv (w : ℕ → ℕ) : ℕ → OneHotAdversary Unit := fun k =>
  ⟨fun () => pure (List.replicate (w k + 1) false, ()),
    fun () view => pure ((view.getD []).getD 0 false)⟩

/-- For any unary-polytime width schedule `w`, `wordAdv w` is uniform strict PPT. -/
theorem wordAdv_isPPT {w : ℕ → ℕ} (hw : ComputableInPolyTime w encUnary encUnary) :
    TwoStage.IsPPT encUnit encBits (encSilentOption encBits) encBool encUnit (wordAdv w) where
  choose := by
    have hw1 : ComputableInPolyTime (fun p : ℕ × Unit => w p.1 + 1)
        (Cslib.Encoding.encProd encUnary encUnit) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((hw.comp (ComputableInPolyTime.fst encUnary encUnit)).prod (ComputableInPolyTime.const 1))
    exact (((ComputableInPolyTime.bitsReplicate false).comp hw1).prod
      (ComputableInPolyTime.const ())).isPPTOn
  guess := (by polytime : ComputableInPolyTime
    (fun p : ℕ × (Unit × Option (List Bool)) => (p.2.2.getD []).getD 0 false)
    (Cslib.Encoding.encProd encUnary (Cslib.Encoding.encProd encUnit (encSilentOption encBits)))
    encBool).isPPTOn

-- The word simulator samples the expected bit length.
example : (oneHotSimWord 2 2).eval = BitString.uniformList 20 := by
  simp [oneHotSimWord, BitString.eval_sampleList]

-- Exact finite CCR identity at `k = 2` for constant width `2` and logarithmic width `logWidth`
-- (`2 ≤ 2 ^ 2` and `Nat.clog 2 3 = 2 ≤ 2 ^ 2`).
example : oneHotObvAdvantage toyWordHash (constWidth 2) (wordAdv (constWidth 2)) 2 =
    CCR.advantage (CCR.atLevel toyWordHash 2) CCR.offset CCR.offset
      ((CCR.codec 2).adapt
        (oneHotReduction toyWordHash (constWidth 2) (wordAdv (constWidth 2)) 2 [])) :=
  oneHotObvAdvantage_eq toyWordHash (constWidth 2) (wordAdv (constWidth 2)) (by decide)

example : oneHotObvAdvantage toyWordHash logWidth (wordAdv logWidth) 2 =
    CCR.advantage (CCR.atLevel toyWordHash 2) CCR.offset CCR.offset
      ((CCR.codec 2).adapt (oneHotReduction toyWordHash logWidth (wordAdv logWidth) 2 [])) :=
  oneHotObvAdvantage_eq toyWordHash logWidth (wordAdv logWidth) (by decide)

end AsymptoticTests

end CslibFrontierTests.GarblingOneHot

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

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

/- ### A legal adversary with advantage `1 / 2` against the zero hash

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

/- ### Word-level BMR16 garbling tests -/

section Word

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
      admissibleGate [2, 3] [0, 1] ⟨2, 1, [], 0, 0, [0]⟩ = false := by
  decide

private def testWordHash : List Bool → List Bool → List Bool := fun a _ => a

private theorem computableInPolyTime_testWordHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => testWordHash p.1 p.2)
      (encProd encBits encBits) encBits := by
  simpa [testWordHash] using ComputableInPolyTime.fst encBits encBits

/-- Concrete 1-gate mixed-modulus word circuit projecting `ℤ₃ → ℤ₂` via `[0, 1, 1]`. -/
def wordProj3To2C : WordBMRCircuit where
  inputSorts := [1]
  gates := [⟨2, 0, [], 0, 0, [0, 1, 1]⟩]
  outputs := [0]

/-- At source residue `0` (and across `[0, 1, 1]`), garbling `wordProj3To2C` produces `2` nonzero
ciphertext rows and `evalGarbledWord` recovers `[0, 1, 1]`. -/
theorem wordProj3To2C_rows_and_eval :
    let h := fun (a _ : List Bool) =>
      let n := a.zipIdx.foldl (fun acc p => acc + if p.1 then p.2 + 1 else 0) 0
      List.replicate 4 (n % 2 == 1) ++ List.replicate 4 ((n / 2) % 2 == 1)
    let ms := [2, 3]
    let ks := [1, 1]
    let δs := [[1], [2]]
    let E := [[2, 1]]
    let v0 := garbleViewFromCoins h 2 ms ks ⟨wordProj3To2C, [0]⟩ δs E
    admissibleBMR 2 ms ⟨wordProj3To2C, [0]⟩ = true ∧
      evalOutputsWord ms ⟨wordProj3To2C, [0]⟩ = [0] ∧
      v0.tables.length = 1 ∧
      (v0.tables.headD []).length = 2 ∧
      (v0.tables.headD []).all (fun row => row != [0, 0]) = true ∧
      evalGarbledWord h 2 ms ks wordProj3To2C.shape v0 = [0] ∧
      evalGarbledWord h 2 ms ks wordProj3To2C.shape
        (garbleViewFromCoins h 2 ms ks ⟨wordProj3To2C, [1]⟩ δs E) = [1] ∧
      evalGarbledWord h 2 ms ks wordProj3To2C.shape
        (garbleViewFromCoins h 2 ms ks ⟨wordProj3To2C, [2]⟩ δs E) = [1] := by
  decide

/-- Single-gate typed circuit projecting `ℤ₃ → ℤ₂` via `[0, 1, 1]`. -/
def proj3To2C : MixedModulusCircuit μ (Projection μ) [1] [0] :=
  .proj (i := 1) (j := 0) .here (fun x : ZMod 3 => if x = 0 then (0 : ZMod 2) else 1) <|
    .output (Env.cons .here PUnit.unit)

private theorem isRun_pure {Q : Type} {spec : OracleSpec Q} {α : Type} (x : α) :
    IsRun (pure x : OracleComp spec α) [] x :=
  ⟨rfl, rfl⟩

private theorem isRun_bind {Q : Type} {spec : OracleSpec Q} {α β : Type}
    {p : OracleComp spec α} {k : α → OracleComp spec β}
    {r₁ r₂ : List Q} {a : α} {b : β}
    (hp : IsRun p r₁ a) (hk : IsRun (k a) r₂ b) :
    IsRun (p >>= k) (r₁ ++ r₂) b := by
  induction p using PFunctor.FreeM.induction generalizing r₁ with
  | pure x =>
    obtain ⟨rfl, rfl⟩ := hp
    exact hk
  | lift_bind q cont ih =>
    obtain ⟨r, rest, rfl, h'⟩ := hp
    exact ⟨r, rest ++ r₂, rfl, ih r h'⟩

private theorem isRun_bind_pure {Q : Type} {spec : OracleSpec Q} {α β : Type}
    {p : OracleComp spec α} {f : α → β} {r : List Q} {a : α} (hp : IsRun p r a) :
    IsRun (p >>= fun x => pure (f x)) r (f a) := by
  simpa only [List.append_nil] using isRun_bind (k := fun x => pure (f x)) hp (isRun_pure (f a))

private theorem exists_isRun_sample {T : Type} {α : Type} (p : ProbComp α) :
    ∃ requests a, IsRun (ProbOracleComp.sample (spec := ccrSpec T μ ℓ) p) requests a := by
  induction p using PFunctor.FreeM.induction with
  | pure x => exact ⟨[], x, rfl, rfl⟩
  | lift_bind q cont ih =>
    obtain ⟨rest, a, h⟩ := ih 0
    exact ⟨Sum.inl q :: rest, a, 0, rest, rfl, h⟩

private theorem exists_isRun_queryRows {T : Type} (H : MixedModulusHash T μ ℓ) (t : T)
    {i j : Fin 2} (W : Label μ ℓ i) (v : ZMod (μ i)) (φ : Projection μ i j)
    (xs : List (ZMod (μ i))) :
    ∃ requests u, IsRun (queryRows H t W v φ xs) requests u ∧
      ∀ x ∈ xs, x ≠ v → Sum.inr (t, ⟨i, j, W, x - v, φ x - φ v⟩) ∈ requests := by
  induction xs with
  | nil => exact ⟨[], 0, ⟨rfl, rfl⟩, fun _ hx => absurd hx (by simp)⟩
  | cons x xs ih =>
    obtain ⟨r_tail, u, hu, hmem⟩ := ih
    by_cases hxv : x = v
    · subst hxv
      refine ⟨r_tail, Function.update u x (H t i W j), ?_, fun y hy hyne => ?_⟩
      · simp only [queryRows, ↓reduceIte, pure_bind]
        exact isRun_bind_pure hu
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd rfl hyne
        · exact hmem y hy hyne
    · let q : T × CCRInput μ ℓ := (t, ⟨i, j, W, x - v, φ x - φ v⟩)
      refine ⟨Sum.inr q :: r_tail, Function.update u x 0, ?_, fun y hy hyne => ?_⟩
      · simp only [queryRows, hxv, ↓reduceIte]
        refine ⟨(0 : Label μ ℓ j), r_tail, rfl, ?_⟩
        change IsRun (queryRows H t W v φ xs >>= fun u => pure (Function.update u x 0)) r_tail _
        exact isRun_bind_pure hu
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem y hy hyne)

/-- At source residue `0`, a typed `BMR16.reduction` run on `proj3To2C` issues both nonzero shifts
`a = 1` and `a = 2` under the same tweak `tw 0` and active label `W`. -/
theorem proj3To2C_reduction_isRun_same_tweak :
    ∃ (requests : List (ℕ ⊕ (Fin 2 × CCRInput μ ℓ))) (b : Bool) (W : Label μ ℓ 1),
      IsRun (reduction toyH tw proj3To2C (Env.cons (0 : ZMod (μ 1)) PUnit.unit) fun _ => pure false)
        requests b ∧
      (tw 0, ⟨1, 0, W, (1 : ZMod (μ 1)), (1 : ZMod (μ 0))⟩) ∈ requests.filterMap Sum.getRight? ∧
      (tw 0, ⟨1, 0, W, (2 : ZMod (μ 1)), (1 : ZMod (μ 0))⟩) ∈ requests.filterMap Sum.getRight? := by
  let x₀ : Env (Residue μ) [1] := Env.cons (0 : ZMod (μ 1)) PUnit.unit
  let φ : Projection μ 1 0 := fun x : ZMod 3 => if x = 0 then (0 : ZMod 2) else 1
  obtain ⟨r₁, A, h₁⟩ := exists_isRun_sample (T := Fin 2) (ProbComp.uniform (Env (Label μ ℓ) [1]))
  obtain ⟨r_q, u, h_q, hmem⟩ := exists_isRun_queryRows toyH (tw 0) (A.get .here) (x₀.get .here)
    φ (Finset.univ : Finset (ZMod (μ 1))).toList
  have hredM : ∃ N, IsRun (reduceM toyH tw 0 proj3To2C A x₀) r_q N := by
    simp only [proj3To2C, reduceM, pure_bind]
    exact ⟨_, isRun_bind_pure h_q⟩
  obtain ⟨N, hN⟩ := hredM
  have h_red : IsRun (reduction toyH tw proj3To2C x₀ fun _ => pure false) (r₁ ++ r_q) false := by
    refine isRun_bind h₁ (a := A) ?_
    simpa only [List.append_nil] using
      isRun_bind (k := fun _ => ProbOracleComp.sample (pure false : ProbComp Bool))
        hN (isRun_pure false)
  have hq1 : (1 - x₀.get .here, φ 1 - φ (x₀.get .here)) = ((1 : ZMod (μ 1)), (1 : ZMod (μ 0))) :=
    by decide
  have hq2 : (2 - x₀.get .here, φ 2 - φ (x₀.get .here)) = ((2 : ZMod (μ 1)), (1 : ZMod (μ 0))) :=
    by decide
  have h1 : (tw 0, ⟨1, 0, A.get .here, (1 : ZMod (μ 1)), (1 : ZMod (μ 0))⟩) ∈
      (r₁ ++ r_q).filterMap Sum.getRight? := by
    refine List.mem_filterMap.mpr ⟨Sum.inr _, List.mem_append_right r₁ ?_, rfl⟩
    have hm1 := hmem 1 (Finset.mem_toList.mpr (Finset.mem_univ 1)) (by decide)
    rw [hq1] at hm1
    exact hm1
  have h2 : (tw 0, ⟨1, 0, A.get .here, (2 : ZMod (μ 1)), (1 : ZMod (μ 0))⟩) ∈
      (r₁ ++ r_q).filterMap Sum.getRight? := by
    refine List.mem_filterMap.mpr ⟨Sum.inr _, List.mem_append_right r₁ ?_, rfl⟩
    have hm2 := hmem 2 (Finset.mem_toList.mpr (Finset.mem_univ 2)) (by decide)
    rw [hq2] at hm2
    exact hm2
  exact ⟨r₁ ++ r_q, false, A.get .here, h_red, h1, h2⟩

/-- Instantiation of `evalGarbledWord_garbleViewFromCoins` and
`computableInPolyTime_evalGarbledWord` on `wordCrossMulC`. -/
theorem wordCrossMulC_garble_correct_and_polyTime :
    (∀ (k : ℕ) (δs E : List (List ℕ)), admissibleBMR k [2, 3] ⟨wordCrossMulC, [1, 2]⟩ = true →
      evalGarbledWord testWordHash k [2, 3] [1, 1] wordCrossMulC.shape
        (garbleViewFromCoins testWordHash k [2, 3] [1, 1] ⟨wordCrossMulC, [1, 2]⟩ δs E) = [0]) ∧
      ComputableInPolyTime (fun p : (ℕ × List ℕ × List ℕ) × (WordBMRShape × BMRView) =>
        evalGarbledWord testWordHash p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
        (encProd (encProd encUnary (encProd (encList encUnary) (encList encUnary)))
          (encProd encWordBMRShape encBMRView)) (encList encUnary) := by
  refine ⟨fun k δs E hadm => (evalGarbledWord_garbleViewFromCoins hadm δs E).trans (by decide),
    ?_⟩
  · exact computableInPolyTime_evalGarbledWord computableInPolyTime_testWordHash
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)

end Word

end CslibFrontierTests.GarblingBMR16

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.GarblingWRK17

open Cslib.Circuits Cslib.Crypto.Garbling.WRK17 Cslib.Probability
open Cslib.Crypto.Garbling (HalfGates.Op HalfGates.signature HalfGates.interpretation
  HalfGates.left HalfGates.right)
open scoped ENNReal

/-- Concrete 1-AND + 1-XOR circuit computing `(x₀ ∧ x₁) ⊕ x₂` on `3` inputs. -/
def andXorC : Circuit HalfGates.signature 3 1 :=
  ⟨(Program.empty.gate ⟨HalfGates.Op.and, ![Wire.input 0, Wire.input 1]⟩).gate
    ⟨HalfGates.Op.xor, ![Wire.gate 0, Wire.input 2]⟩, fun _ => Wire.gate 1⟩

/-- Concrete non-degenerate hash oracle over any ring `F` for `andXorC`. -/
def witnessHash {F : Type*} [Ring F] : Hash andXorC.size F :=
  fun _ α β lu lv => ⟨α, lu + lv + (if β then 1 else 0), lu * lv + 1⟩

/-- Concrete honest preprocessing over any ring `F` for `andXorC`. -/
def witnessPreproc {F : Type*} [Ring F] (ΔB : F) : Preproc 3 andXorC.size F :=
  Preproc.mkHonest andXorC 1 ΔB
    (fun w => if w.toNat % 2 = 0 then 1 else 0)
    (fun w => ⟨decide (w.toNat % 2 = 1), decide (w.toNat < 2),
      if w.toNat = 0 then 1 else 0, 1⟩)
    (fun _ => ⟨true, 1, 0⟩)

/-- Explicit malicious garbled circuit flipping the encrypted bit `sA` in AND gate `0`. -/
def witnessForged {F : Type*} [Ring F] (P : Preproc 3 andXorC.size F) :
    Garbled 3 1 andXorC.size F :=
  let G := garble andXorC witnessHash P
  { G with
    table := fun g α β =>
      let row := G.table g α β
      if g.val = 0 then { row with bit := !row.bit } else row }

/- ### Computable checks on `andXorC` and `ZMod 2` -/

example : ∀ x : Fin 3 → Bool,
    andXorC.eval HalfGates.interpretation x = ![((x 0 && x 1) ^^ x 2)] := by
  decide

example : ∀ x : Fin 3 → Bool,
    eval andXorC witnessHash (witnessPreproc (F := ZMod 2) 1)
      (garble andXorC witnessHash (witnessPreproc (F := ZMod 2) 1))
      (inputLabels (witnessPreproc (F := ZMod 2) 1) x) x =
    some ![((x 0 && x 1) ^^ x 2)] := by
  decide

example : ∀ x : Fin 3 → Bool,
    eval andXorC witnessHash (witnessPreproc (F := ZMod 2) 1)
      (witnessForged (witnessPreproc (F := ZMod 2) 1))
      (inputLabels (witnessPreproc (F := ZMod 2) 1) x) x = none := by
  decide

example : ∀ x : Fin 3 → Bool,
    eval andXorC witnessHash ((witnessPreproc (F := ZMod 2) 1).rekeyB 0)
      (witnessForged (witnessPreproc (F := ZMod 2) 1))
      (inputLabels (witnessPreproc (F := ZMod 2) 1) x) x =
    some ![!((x 0 && x 1) ^^ x 2)] := by
  decide

/- ### Exact Tightness Analysis over Any Characteristic-2 Ring -/

private theorem andXorC_eval (x : Fin 3 → Bool) :
    andXorC.eval HalfGates.interpretation x 0 = ((x 0 && x 1) ^^ x 2) := by
  revert x
  decide

private theorem witnessTrace_input {F : Type*} [Ring F]
    (P : Preproc 3 andXorC.size F) (x : Fin 3 → Bool) (i : Fin 3) :
    trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x (.input i) =
      honestWireState andXorC P x (.input i) := by
  simp [trace_input, initWire, witnessForged, garble, AuthBit.openA, inputLabels,
    honestWireState, AuthBit.secret, Program.trace_input]

private theorem witnessTrace_gate0_dec {F : Type*} [Ring F] [CharP F 2]
    (P : Preproc 3 andXorC.size F) (x : Fin 3 → Bool) :
    let g0 : Fin andXorC.size := ⟨0, by decide⟩
    let z0 := x 0 ^^ (P.wireMask (.input 0)).secret
    let z1 := x 1 ^^ (P.wireMask (.input 1)).secret
    let rowBit0 := P.andRowAuthBit andXorC g0 z0 z1
    traceGateDec andXorC witnessHash P (witnessForged P) (inputLabels P x) x g0 =
      ⟨!rowBit0.rA, rowBit0.macA, label (P.L0 (.gate g0)) P.ΔA rowBit0.rA + rowBit0.keyA⟩ := by
  dsimp only
  set g0 : Fin andXorC.size := ⟨0, by decide⟩
  set z0 := x 0 ^^ (P.wireMask (.input 0)).secret
  set z1 := x 1 ^^ (P.wireMask (.input 1)).secret
  set rowBit0 := P.andRowAuthBit andXorC g0 z0 z1
  have hL : HalfGates.left andXorC g0 = .input 0 := rfl
  have hR : HalfGates.right andXorC g0 = .input 1 := rfl
  have h0 : trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x (.input 0) =
      ⟨z0, label (P.L0 (.input 0)) P.ΔA z0⟩ := by
    rw [witnessTrace_input]
    rfl
  have h1 : trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x (.input 1) =
      ⟨z1, label (P.L0 (.input 1)) P.ΔA z1⟩ := by
    rw [witnessTrace_input]
    rfl
  unfold traceGateDec
  dsimp only
  rw [hL, hR, h0, h1]
  ext
  · simp [witnessForged, garble, garbleTable, honestAndPlain, Row.xor, g0, rowBit0, hL, hR]
  · simp [witnessForged, garble, garbleTable, honestAndPlain, Row.xor, add_assoc,
      CharTwo.add_self_eq_zero, g0, rowBit0, hL, hR]
  · simp [witnessForged, garble, garbleTable, honestAndPlain, Row.xor, add_assoc,
      CharTwo.add_self_eq_zero, g0, rowBit0, hL, hR]

private theorem witnessTrace_output_flipped {F : Type*} [Ring F] [CharP F 2]
    (P : Preproc 3 andXorC.size F) (hP : P.Valid andXorC) (x : Fin 3 → Bool) :
    (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
        (andXorC.outputs 0)).maskedBit =
      !((andXorC.eval HalfGates.interpretation x 0) ^^
        (P.wireMask (andXorC.outputs 0)).secret) := by
  set g0 : Fin andXorC.size := ⟨0, by decide⟩
  set g1 : Fin andXorC.size := ⟨1, by decide⟩
  set z0 := x 0 ^^ (P.wireMask (.input 0)).secret
  set z1 := x 1 ^^ (P.wireMask (.input 1)).secret
  set rowBit0 := P.andRowAuthBit andXorC g0 z0 z1
  have h0 : (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (.input 0)).maskedBit = z0 := by
    rw [witnessTrace_input]
    rfl
  have h1 : (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (.input 1)).maskedBit = z1 := by
    rw [witnessTrace_input]
    rfl
  have h2 : (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (.input 2)).maskedBit = (x 2 ^^ (P.wireMask (.input 2)).secret) := by
    rw [witnessTrace_input]
    rfl
  have hsec0 : rowBit0.secret = ((x 0 && x 1) ^^ (P.wireMask (.gate g0)).secret) := by
    have hs := P.andRowAuthBit_secret hP (g := g0) rfl z0 z1
    have hL : HalfGates.left andXorC g0 = .input 0 := rfl
    have hR : HalfGates.right andXorC g0 = .input 1 := rfl
    rw [hL, hR] at hs
    simpa [z0, z1, Bool.xor_assoc] using hs
  have hg0 : (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (.gate g0)).maskedBit = !((x 0 && x 1) ^^ (P.wireMask (.gate g0)).secret) := by
    rw [trace_gate]
    change ((traceGateDec andXorC witnessHash P (witnessForged P) (inputLabels P x) x g0).bit ^^
        (P.andRowAuthBit andXorC g0
          (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x (.input 0)).maskedBit
          (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
            (.input 1)).maskedBit).rB) = _
    rw [h0, h1, witnessTrace_gate0_dec]
    simpa [Bool.not_xor, AuthBit.secret, rowBit0, g0, z0, z1] using congrArg (! ·) hsec0
  have hM1 : (P.wireMask (.gate g1)).secret =
      ((P.wireMask (.gate g0)).secret ^^ (P.wireMask (.input 2)).secret) := by
    have h := congrArg AuthBit.secret (hP.xor_wireMask g1 rfl)
    have hL1 : HalfGates.left andXorC g1 = .gate g0 := rfl
    have hR1 : HalfGates.right andXorC g1 = .input 2 := rfl
    rw [hL1, hR1] at h
    simpa [AuthBit.secret_xor] using h
  change (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (.gate g1)).maskedBit = _
  rw [trace_gate]
  change ((trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
        (.gate g0)).maskedBit ^^
      (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
        (.input 2)).maskedBit) = _
  rw [hg0, h2, andXorC_eval, show andXorC.outputs 0 = .gate g1 from rfl, hM1, Bool.not_xor]
  congr 1
  generalize (x 0 && x 1) = a
  generalize x 2 = b
  generalize (P.wireMask (.gate g0)).secret = c
  generalize (P.wireMask (.input 2)).secret = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Exact forging set for `witnessForged`: on every input `x`, it accepts a wrong output iff
`ΔB = 0`. -/
theorem witnessForged_event_eq {F : Type*} [Ring F] [DecidableEq F] [CharP F 2]
    (P : Preproc 3 andXorC.size F) (hP : P.Valid andXorC) (x : Fin 3 → Bool) :
    {ΔB : F | ∃ y,
        eval andXorC witnessHash (P.rekeyB ΔB) (witnessForged P) (inputLabels P x) x = some y ∧
        y ≠ andXorC.eval HalfGates.interpretation x} = {0} := by
  set g0 : Fin andXorC.size := ⟨0, by decide⟩
  set z0 := x 0 ^^ (P.wireMask (.input 0)).secret
  set z1 := x 1 ^^ (P.wireMask (.input 1)).secret
  set rowBit0 := P.andRowAuthBit andXorC g0 z0 z1
  have h0 : (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (HalfGates.left andXorC g0)).maskedBit = z0 := by
    rw [show HalfGates.left andXorC g0 = .input 0 from rfl, witnessTrace_input]
    rfl
  have h1 : (trace andXorC witnessHash P (witnessForged P) (inputLabels P x) x
      (HalfGates.right andXorC g0)).maskedBit = z1 := by
    rw [show HalfGates.right andXorC g0 = .input 1 from rfl, witnessTrace_input]
    rfl
  have hflip0 : (!rowBit0.rA) ≠ rowBit0.rA := by cases rowBit0.rA <;> decide
  ext ΔB
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, heval, _⟩
    obtain ⟨_, hgates, _, _⟩ :=
      (eval_rekeyB_eq_some_iff andXorC witnessHash P (witnessForged P) (inputLabels P x) x ΔB y).mp
        heval
    have hchk := hgates g0 rfl
    dsimp only at hchk
    rw [h0, h1, witnessTrace_gate0_dec] at hchk
    exact ((Opening.verifies_rekeyB_forge_iff hflip0).mp hchk).trans
      (CharTwo.add_self_eq_zero rowBit0.macA)
  · rintro rfl
    refine ⟨fun o => !(andXorC.eval HalfGates.interpretation x o), ?_, fun h => ?_⟩
    · rw [eval_rekeyB_eq_some_iff]
      refine ⟨fun i => (AuthBit.rekeyB_valid (hP.wireMask_valid (.input i)) 0).macA_eq,
        fun g hand => ?_,
        fun o => (AuthBit.rekeyB_valid (hP.wireMask_valid (andXorC.outputs o)) 0).macA_eq,
        fun o => ?_⟩
      · have hg : g = g0 := by
          fin_cases g
          · rfl
          · cases hand
        subst hg
        dsimp only
        rw [h0, h1, witnessTrace_gate0_dec]
        simp [Opening.verifies, AuthBit.rekeyB, g0, z0, z1]
      · obtain rfl : o = 0 := Subsingleton.elim o 0
        rw [witnessTrace_output_flipped P hP x]
        simp [witnessForged, garble, AuthBit.openA, AuthBit.secret]
    · have h0' := congrFun h 0
      cases hval : andXorC.eval HalfGates.interpretation x 0 <;> simp [hval] at h0'

/- ### Non-Vacuity and Tightness Witness over `GaloisField 2 4` (`|F| = 16`) -/

/-- **Non-vacuity and tightness witness over `GaloisField 2 4`** (`|F| = 16`, `CharP F 2`):
verifies `|F| = 16`, `CharP F 2`, `eval_correct` on all inputs of `(x₀ ∧ x₁) ⊕ x₂`, universal
malicious-garbler soundness `≤ 1 / 16`, exact single-bit IT-MAC forgery `= 1 / 16`, and exact
garbled-circuit forgery tightness `= 1 / 16`. -/
theorem witness_wrk17_gf16 :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
    let _ : DecidableEq (GaloisField 2 4) := Classical.decEq (GaloisField 2 4)
    Fintype.card (GaloisField 2 4) = 16 ∧
    CharP (GaloisField 2 4) 2 ∧
    (∀ x : Fin 3 → Bool,
      eval andXorC witnessHash (witnessPreproc (F := GaloisField 2 4) 1)
        (garble andXorC witnessHash (witnessPreproc (F := GaloisField 2 4) 1))
        (inputLabels (witnessPreproc (F := GaloisField 2 4) 1) x) x =
      some ![((x 0 && x 1) ^^ x 2)]) ∧
    (∀ (G : Garbled 3 1 andXorC.size (GaloisField 2 4)) (inL : Fin 3 → GaloisField 2 4)
        (x : Fin 3 → Bool),
      (PMF.uniformOfFintype (GaloisField 2 4)).toOuterMeasure
          {ΔB : GaloisField 2 4 |
            ∃ y, eval andXorC witnessHash
                ((witnessPreproc (F := GaloisField 2 4) 1).rekeyB ΔB) G inL x = some y ∧
              y ≠ andXorC.eval HalfGates.interpretation x} ≤
        1 / (16 : ℝ≥0∞)) ∧
    ((PMF.uniformOfFintype (GaloisField 2 4)).toOuterMeasure
        {ΔB : GaloisField 2 4 |
          (0 : GaloisField 2 4) =
            (1 + (if true then ΔB else 0)) + (if false then ΔB else 0)} =
      1 / (16 : ℝ≥0∞)) ∧
    (∀ x : Fin 3 → Bool,
      (PMF.uniformOfFintype (GaloisField 2 4)).toOuterMeasure
          {ΔB : GaloisField 2 4 |
            ∃ y, eval andXorC witnessHash
                ((witnessPreproc (F := GaloisField 2 4) 1).rekeyB ΔB)
                (witnessForged (witnessPreproc (F := GaloisField 2 4) 1))
                (inputLabels (witnessPreproc (F := GaloisField 2 4) 1) x) x = some y ∧
              y ≠ andXorC.eval HalfGates.interpretation x} =
        1 / (16 : ℝ≥0∞)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  let _ : DecidableEq (GaloisField 2 4) := Classical.decEq (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by norm_num)]
    norm_num
  set P := witnessPreproc (F := GaloisField 2 4) 1
  have hP : P.Valid andXorC := Preproc.mkHonest_valid andXorC 1 1 _ _ _
  refine ⟨hcard, inferInstance, fun x => ?_, fun G inL x => ?_, ?_, fun x => ?_⟩
  · rw [eval_correct andXorC witnessHash P hP x]
    congr 1
    funext o
    fin_cases o
    exact andXorC_eval x
  · simpa only [hcard, Nat.cast_ofNat] using
      eval_maliciousGarbler_sound_le andXorC witnessHash P hP G inL x
  · have hval : ∀ ΔB : GaloisField 2 4, (1 : GaloisField 2 4) =
        (1 + (if true then ΔB else 0)) + (if true then ΔB else 0) :=
      fun ΔB => by simp [add_assoc, CharTwo.add_self_eq_zero]
    simpa only [hcard, Nat.cast_ofNat] using
      open_forge_prob_eq (F := GaloisField 2 4) true 1
        (fun ΔB => 1 + (if true then ΔB else 0)) hval false 0 (by decide)
  · rw [witnessForged_event_eq P hP x, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, hcard, Nat.cast_ofNat, one_div]

end CslibFrontierTests.GarblingWRK17

end
