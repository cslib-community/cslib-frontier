/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.BitString.WordsOfLength
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Auxiliary-Input and Infinitely-Often Cryptographic Primitives

This module defines auxiliary-input cryptographic primitives (`AuxInputFamily`, `IsAIOWF`,
`IsDistAIOWF`, `IsAIPRG`, `ExistsAIPRG`, `AuxInputPRFFamily`, `IsAIPRF`) and infinitely-often
cryptographic primitives (`IsIoOWF`, `IsIoPRG`, `IsIoPRF`), built directly on `CslibFrontier`'s
`ComputableInPolyTime`, `IsPPTOn`, `IsOraclePPTOn`, `Game`, and `CloseTo` infrastructure.

## Quantifier convention and provenance

All eight hardness/security predicates in this module are novel to this library in their exact
quantifier order: inspired by the auxiliary-input and infinitely-often primitives of
Ostrovsky–Wigderson (1993) and Vadhan (2006), they use the adversary-dependent quantifier order
`∀ d A N, ∃ z` (for auxiliary-input primitives, and `∃ c, ∀ A N, ∃ z` for `IsDistAIOWF`) and
`∀ d A N, ∃ n` (for infinitely-often primitives), rather than fixing a single adversary-independent
infinite index set `I ⊆ {0, 1}^*` or `I ⊆ ℕ` before quantifying over adversaries. For
`IsDistAIOWF` in particular, equivalence with an adversary-independent infinite index set is
non-obvious because distributional inversion cannot be efficiently verified to combine arbitrary
adversaries.

## Main definitions

- `Cslib.Crypto.AuxInputFamily`: polynomial-time auxiliary-input function family with
  polynomial-time input/output length maps.
- `Cslib.Crypto.IsAIOWF`: auxiliary-input one-way function.
- `Cslib.Crypto.IsDistAIOWF`: distributional auxiliary-input one-way function.
- `Cslib.Crypto.aiPrgInverterDist`, `Cslib.Crypto.aiPrgBruteDist`: inverter-based and
  brute-force image-membership distinguishers for auxiliary-input PRGs.
- `Cslib.Crypto.IsAIPRG`, `Cslib.Crypto.ExistsAIPRG`: auxiliary-input PRG and
  polynomial-stretch existence predicate.
- `Cslib.Crypto.AuxInputPRFFamily`, `Cslib.Crypto.IsAIPRF`: auxiliary-input
  pseudorandom function family.
- `Cslib.Crypto.IsIoOWF`, `Cslib.Crypto.IsIoPRG`, `Cslib.Crypto.IsIoPRF`:
  infinitely-often one-way function, PRG, and PRF.

## Main results

- `Cslib.Crypto.IsAIOWF.isDistAIOWF`, `Cslib.Crypto.IsAIOWF.aiDistInverterJoint_not_closeTo_const`:
  AIOWF implies distributional AIOWF and rules out constant total-variation approximation.
- `Cslib.Crypto.isPPTOn_aiPrgInverterDist`,
  `Cslib.Crypto.succProbability_aiInversionGame_le_advantage_aiPrg`,
  `Cslib.Crypto.advantage_aiPrgBruteDist_ge`: PPT efficiency, quantitative single-`z`
  inversion-to-PRG reduction, and brute-force distinguishing lower bound.
- `Cslib.Crypto.IsAIPRG.isAIOWF_of_sq_lt` and
  `Cslib.Crypto.ExistsAIPRG.exists_aiOWF`: polynomial-stretch auxiliary-input PRGs
  yield auxiliary-input one-way functions (combining inversion with bounded brute-force seed
  enumeration).
- `Cslib.Crypto.OneWay.isIoOWF`, `Cslib.Crypto.PseudorandomGenerator.isIoPRG`:
  standard uniform primitives are infinitely-often secure.
- `Cslib.Crypto.IsIoOWF.exists_aiOWF`, `Cslib.Crypto.IsIoPRG.exists_aiPRG`,
  `Cslib.Crypto.IsIoPRF.exists_aiPRF`: infinitely-often uniform primitives yield
  auxiliary-input primitives.
-/

public section

namespace Cslib.Crypto

open scoped ENNReal NNReal
open Cslib Cslib.BitString Cslib.Complexity Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- A polynomial-time computable **auxiliary-input function family**
`f = {f_z : {0,1}^{inputLen |z|} → {0,1}^{outputLen |z|}}`. Both length maps are computable in
polynomial time from unary `|z|`, ruling out superpolynomial length loopholes. -/
@[ext]
structure AuxInputFamily where
  /-- Input bit-length as a function of auxiliary-input length `|z|`. -/
  inputLen : ℕ → ℕ
  /-- Output bit-length as a function of auxiliary-input length `|z|`. -/
  outputLen : ℕ → ℕ
  /-- Family evaluation `f_z(x)`. -/
  eval : List Bool → List Bool → List Bool
  /-- `inputLen` is computable in polynomial time in unary. -/
  polyTime_inputLen : ComputableInPolyTime inputLen encUnary encUnary
  /-- `outputLen` is computable in polynomial time in unary. -/
  polyTime_outputLen : ComputableInPolyTime outputLen encUnary encUnary
  /-- `eval` is jointly computable in polynomial time on `(z, x)`. -/
  polyTime_eval : ComputableInPolyTime (fun p : List Bool × List Bool => eval p.1 p.2)
    (encProd encBits encBits) encBits
  /-- Exact output length on inputs of length `inputLen |z|`. -/
  length_eq : ∀ z x, x.length = inputLen z.length → (eval z x).length = outputLen z.length

/-- Inversion game for an auxiliary-input family `f` against adversary `A` on auxiliary string `z`.
The adversary wins when it outputs a preimage `x'` of exact length `f.inputLen z.length`. -/
@[expose] noncomputable def aiInversionGame (f : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) (z : List Bool) : ProbComp Bool := do
  let x ← Cslib.BitString.sampleList (f.inputLen z.length)
  let y := f.eval z x
  let x' ← A z y
  return decide (x'.length = f.inputLen z.length ∧ f.eval z x' = y)

/-- Auxiliary-input one-way function (AIOWF): for every inverse polynomial `(|z| + 1)^{-d}` and
every uniform PPT inverter `A`, there exist arbitrarily long auxiliary strings `z` on which `A`
inverts `f_z` with probability strictly less than `(|z| + 1)^{-d}`.

This definition is novel to this library: inspired by the auxiliary-input one-way functions of
Ostrovsky–Wigderson (1993) and Vadhan (2006), it uses the adversary-dependent quantifier order
`∀ d A N, ∃ z` (where `z` may depend on `d`, `A`, and `N`) rather than a single
adversary-independent infinite index set `I ⊆ {0, 1}^*`. It is implied by `IsIoOWF` (with an
exact output-length schedule) via `IsIoOWF.exists_aiOWF`, hence by standard `OneWay` functions
(`OneWay.isIoOWF`), and implies `IsDistAIOWF` (`IsAIOWF.isDistAIOWF`). -/
@[expose] def IsAIOWF (f : AuxInputFamily) : Prop :=
  ∀ (d : ℕ) (A : List Bool → List Bool → ProbComp (List Bool)),
    IsPPTOn (encProd encBits encBits) encBits (fun p => A p.1 p.2) →
    ∀ N : ℕ, ∃ z : List Bool, N ≤ z.length ∧
      (Game.succProbability (ProbComp.eval (aiInversionGame f A z)) : ℝ) <
        ((z.length + 1 : ℝ) ^ d)⁻¹

/-- True joint distribution `(x, f_z(x))` for `x ~ U_{f.inputLen |z|}`. -/
@[expose] noncomputable def aiTrueJoint (f : AuxInputFamily) (z : List Bool) :
    PMF (List Bool × List Bool) :=
  (uniformList (f.inputLen z.length)).map fun x => (x, f.eval z x)

/-- Distributional-inverter joint distribution `(A(z, f_z(x)), f_z(x))` for
`x ~ U_{f.inputLen |z|}`. -/
@[expose] noncomputable def aiDistInverterJoint (f : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) (z : List Bool) :
    PMF (List Bool × List Bool) :=
  (uniformList (f.inputLen z.length)).bind fun x =>
    (ProbComp.eval (A z (f.eval z x))).map fun x' => (x', f.eval z x)

/-- Distributional auxiliary-input one-way function (distAIOWF): there exists an inverse polynomial
`(|z| + 1)^{-c}` such that for every uniform PPT `A`, there exist arbitrarily long auxiliary
strings `z` on which `(A(z, f_z(x)), f_z(x))` and `(x, f_z(x))` have total variation distance
strictly exceeding `(|z| + 1)^{-c}`.

This definition is novel to this library: inspired by Ostrovsky–Wigderson (1993) and Vadhan (2006),
it uses the adversary-dependent quantifier order `∃ c, ∀ A N, ∃ z` rather than an
adversary-independent infinite index set `I ⊆ {0, 1}^*`. Note that equivalence with an
adversary-independent infinite index set is non-obvious for distributional one-wayness because
distributional inversion cannot be efficiently verified to combine arbitrary adversaries. It is
implied by `IsAIOWF` (`IsAIOWF.isDistAIOWF`), hence by standard `OneWay` functions. -/
@[expose] def IsDistAIOWF (f : AuxInputFamily) : Prop :=
  ∃ c : ℕ, ∀ (A : List Bool → List Bool → ProbComp (List Bool)),
    IsPPTOn (encProd encBits encBits) encBits (fun p => A p.1 p.2) →
    ∀ N : ℕ, ∃ z : List Bool, N ≤ z.length ∧
      ¬ CloseTo (aiDistInverterJoint f A z) (aiTrueJoint f z)
          (ENNReal.ofReal (((z.length + 1 : ℝ) ^ c)⁻¹))

/-- Real distinguishing game for an auxiliary-input PRG `G` on auxiliary string `z`. -/
@[expose] noncomputable def aiPrgRealGame (G : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp Bool) (z : List Bool) : ProbComp Bool := do
  let v ← Cslib.BitString.sampleList (G.inputLen z.length)
  A z (G.eval z v)

/-- Ideal (uniform) distinguishing game for an auxiliary-input PRG `G` on auxiliary string `z`. -/
@[expose] noncomputable def aiPrgIdealGame (G : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp Bool) (z : List Bool) : ProbComp Bool := do
  let u ← Cslib.BitString.sampleList (G.outputLen z.length)
  A z u

/-- Auxiliary-input pseudorandom generator (AIPRG): strictly stretches its seed and fools every
uniform PPT distinguisher up to every inverse polynomial on arbitrarily long `z`.

This definition is novel to this library: inspired by auxiliary-input PRGs in Ostrovsky–Wigderson
(1993) and Vadhan (2006), it uses the adversary-dependent quantifier order `∀ d A N, ∃ z` rather
than a single adversary-independent infinite index set `I ⊆ {0, 1}^*`. It is implied by `IsIoPRG`
(`IsIoPRG.exists_aiPRG`), hence by standard `PseudorandomGenerator`
(`PseudorandomGenerator.isIoPRG`), and quadratic stretch implies `IsAIOWF`
(`IsAIPRG.isAIOWF_of_sq_lt`). -/
@[expose] def IsAIPRG (G : AuxInputFamily) : Prop :=
  (∀ k, G.inputLen k < G.outputLen k) ∧
  ∀ (d : ℕ) (A : List Bool → List Bool → ProbComp Bool),
    IsPPTOn (encProd encBits encBits) encBool (fun p => A p.1 p.2) →
    ∀ N : ℕ, ∃ z : List Bool, N ≤ z.length ∧
      (Game.advantage (ProbComp.eval (aiPrgRealGame G A z))
        (ProbComp.eval (aiPrgIdealGame G A z)) : ℝ) ≤
        ((z.length + 1 : ℝ) ^ d)⁻¹

/-- Existence of polynomial-stretch auxiliary-input PRGs: for every polynomial stretch degree `d`,
there exists an `IsAIPRG` `G` with `(G.inputLen k) ^ d < G.outputLen k` for all `k`.

This definition is novel to this library: it packages polynomial-stretch existence for the
adversary-dependent `IsAIPRG` notion above. It implies the existence of an `IsAIOWF`
(`ExistsAIPRG.exists_aiOWF`), and is plausible whenever standard polynomial-stretch PRGs exist. -/
@[expose] def ExistsAIPRG : Prop :=
  ∀ d : ℕ, ∃ G : AuxInputFamily, IsAIPRG G ∧ ∀ k, (G.inputLen k) ^ d < G.outputLen k

/-- A polynomial-time computable **auxiliary-input PRF family**
`F = {F_z : {0,1}^{n(|z|)} × {0,1}^{n(|z|)} → Bool}`. -/
@[ext]
structure AuxInputPRFFamily where
  /-- Key and query length as a function of `|z|`. -/
  inputLen : ℕ → ℕ
  /-- Keyed Boolean evaluation `F_z(u, x)`. -/
  eval : List Bool → List Bool → List Bool → Bool
  /-- `inputLen` is computable in polynomial time in unary. -/
  polyTime_inputLen : ComputableInPolyTime inputLen encUnary encUnary
  /-- `eval` is jointly computable in polynomial time on `(z, (u, x))`. -/
  polyTime_eval : ComputableInPolyTime
    (fun p : List Bool × (List Bool × List Bool) => eval p.1 p.2.1 p.2.2)
    (encProd encBits (encProd encBits encBits)) encBool

/-- Real oracle game for an auxiliary-input PRF family `F` against oracle adversary `A`. -/
@[expose] noncomputable def aiPrfRealGame (F : AuxInputPRFFamily)
    (A : List Bool → WordOracleComp Unit Bool) (z : List Bool) : ProbComp Bool := do
  let u ← Cslib.BitString.sampleList (F.inputLen z.length)
  (A z).run fun req =>
    pure (prfOracle (fun key q => [F.eval z key q]) (F.inputLen z.length) u req.2)

/-- Ideal random-function oracle game for an auxiliary-input PRF family `F`. -/
@[expose] noncomputable def aiPrfIdealGame (F : AuxInputPRFFamily)
    (A : List Bool → WordOracleComp Unit Bool) (z : List Bool) : ProbComp Bool := do
  let table ← ProbComp.uniform (BitString (F.inputLen z.length) → BitString 1)
  (A z).run fun req =>
    pure (randomFunctionOracle (F.inputLen z.length) table req.2)

/-- Auxiliary-input pseudorandom function (AIPRF): for every inverse polynomial and every uniform
oracle PPT distinguisher `A`, there exist arbitrarily long `z` where `A` distinguishes
`F_z(u, ·)` from a uniform random function with advantage strictly below `(|z| + 1)^{-d}`.

This definition is novel to this library: inspired by auxiliary-input primitives in
Ostrovsky–Wigderson (1993) and Vadhan (2006), it uses the adversary-dependent quantifier order
`∀ d A N, ∃ z` rather than a single adversary-independent infinite index set `I ⊆ {0, 1}^*`. It
is implied by `IsIoPRF` (`IsIoPRF.exists_aiPRF`), and is plausible whenever standard uniform
PRFs exist. -/
@[expose] def IsAIPRF (F : AuxInputPRFFamily) : Prop :=
  ∀ (d : ℕ) (A : List Bool → WordOracleComp Unit Bool),
    IsOraclePPTOn encBits encBool A →
    ∀ N : ℕ, ∃ z : List Bool, N ≤ z.length ∧
      (Game.advantage (ProbComp.eval (aiPrfRealGame F A z))
        (ProbComp.eval (aiPrfIdealGame F A z)) : ℝ) <
        ((z.length + 1 : ℝ) ^ d)⁻¹

/-- Infinitely-often one-way function (ioOWF): polynomial-time computable function `f` such that
every uniform PPT inverter fails (below `(n + 1)^{-d}`) on arbitrarily large input lengths `n`
when restricted to length-`n` preimages.

This definition is novel to this library: it uses the adversary-dependent quantifier order
`∀ d A N, ∃ n` (where `n` may depend on `d`, `A`, and `N`) rather than a single
adversary-independent infinite set of input lengths `I ⊆ ℕ`. It is strictly weaker than `OneWay`
(`OneWay.isIoOWF`) and yields an `IsAIOWF` when equipped with an exact output-length schedule
(`IsIoOWF.exists_aiOWF`). -/
@[expose] def IsIoOWF (f : List Bool → List Bool) : Prop :=
  ComputableInPolyTime f encBits encBits ∧
  ∀ (d : ℕ) (A : Inverter), IsPPT encBits A →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (Game.succProbability (ProbComp.eval
        (inversionGameOn f (fun m x' => decide (x'.length = m)) A n)) : ℝ) <
        ((n + 1 : ℝ) ^ d)⁻¹

/-- Infinitely-often pseudorandom generator (ioPRG): polynomial-time length-stretching generator
fooling every uniform PPT distinguisher on arbitrarily large seed lengths `n`.

This definition is novel to this library: it uses the adversary-dependent quantifier order
`∀ d A N, ∃ n` rather than a single adversary-independent infinite set of seed lengths `I ⊆ ℕ`.
It is strictly weaker than `PseudorandomGenerator` (`PseudorandomGenerator.isIoPRG`) and yields an
`IsAIPRG` (`IsIoPRG.exists_aiPRG`). -/
@[expose] def IsIoPRG (G : List Bool → List Bool) (len : ℕ → ℕ) : Prop :=
  ComputableInPolyTime G encBits encBits ∧
  (∀ x, (G x).length = len x.length) ∧
  (∀ n, n < len n) ∧
  ∀ (d : ℕ) (A : Distinguisher), IsPPT encBool A →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (Game.advantage (ProbComp.eval (prgRealGame G A n))
        (ProbComp.eval (prgIdealGame len A n)) : ℝ) ≤
        ((n + 1 : ℝ) ^ d)⁻¹

/-- Infinitely-often pseudorandom function (ioPRF): polynomial-time keyed Boolean family `f(u, x)`
fooling every uniform oracle PPT distinguisher on arbitrarily large key lengths `n`.

This definition is novel to this library: it uses the adversary-dependent quantifier order
`∀ d A N, ∃ n` rather than a single adversary-independent infinite set of key lengths `I ⊆ ℕ`.
It is weaker than standard uniform Boolean-output PRF security and yields an `IsAIPRF`
(`IsIoPRF.exists_aiPRF`). -/
@[expose] def IsIoPRF (f : List Bool → List Bool → Bool) : Prop :=
  ComputableInPolyTime (fun p : List Bool × List Bool => f p.1 p.2)
    (encProd encBits encBits) encBool ∧
  ∀ (d : ℕ) (A : OracleDistinguisher), IsOraclePPT encBool A →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (Game.advantage (ProbComp.eval (prfRealGame id (fun u x => [f u x]) A n))
        (ProbComp.eval (prfIdealGame id (fun _ => 1) A n)) : ℝ) <
        ((n + 1 : ℝ) ^ d)⁻¹

/-- The inversion probability in `aiInversionGame f A z` equals the probability of the valid
preimage event under `aiDistInverterJoint f A z`. -/
theorem eval_aiInversionGame_eq_toOuterMeasure (f : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) (z : List Bool) :
    ProbComp.eval (aiInversionGame f A z) true =
      (aiDistInverterJoint f A z).toOuterMeasure
        {p : List Bool × List Bool |
          p.1.length = f.inputLen z.length ∧ f.eval z p.1 = p.2} := by
  classical
  simp only [aiInversionGame, aiDistInverterJoint, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_apply,
    PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  refine tsum_congr fun x => ?_
  congr 1
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun x' => ?_
  by_cases h : x'.length = f.inputLen z.length ∧ f.eval z x' = f.eval z x <;> simp [h]

/-- The valid preimage event has probability `1` under `aiTrueJoint f z`. -/
theorem aiTrueJoint_preimage_event_eq_one (f : AuxInputFamily) (z : List Bool) :
    (aiTrueJoint f z).toOuterMeasure
        {p : List Bool × List Bool |
          p.1.length = f.inputLen z.length ∧ f.eval z p.1 = p.2} = 1 := by
  rw [aiTrueJoint, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  intro x hx
  exact ⟨length_of_mem_support_uniformList hx, rfl⟩

/-- If `(A(z, f_z(x)), f_z(x))` is within statistical distance `δ` of `(x, f_z(x))`, then `A`
inverts `f_z` with probability at least `1 - δ`. -/
theorem one_sub_le_succProbability_of_closeTo (f : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) (z : List Bool) {δ : ℝ≥0}
    (hclose : CloseTo (aiDistInverterJoint f A z) (aiTrueJoint f z) δ) :
    (1 : ℝ) - δ ≤ Game.succProbability (ProbComp.eval (aiInversionGame f A z)) := by
  have hbound := hclose.symm {p | p.1.length = f.inputLen z.length ∧ f.eval z p.1 = p.2}
  rw [aiTrueJoint_preimage_event_eq_one, ← eval_aiInversionGame_eq_toOuterMeasure] at hbound
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.coe_ne_top⟩) hbound
  rw [ENNReal.toReal_one, ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.coe_ne_top,
    ENNReal.coe_toReal, ← Game.coe_succProbability] at hle
  linarith

/-- Every auxiliary-input one-way function is distributionally one-way. -/
theorem IsAIOWF.isDistAIOWF {f : AuxInputFamily} (hf : IsAIOWF f) : IsDistAIOWF f := by
  refine ⟨1, fun A hA N => ?_⟩
  obtain ⟨z, hNz, hlt⟩ := hf 1 A hA (max N 2)
  refine ⟨z, (le_max_left N 2).trans hNz, fun hclose => ?_⟩
  let δ : ℝ≥0 := ⟨((z.length + 1 : ℝ) ^ 1)⁻¹, by positivity⟩
  have hcoe : (δ : ℝ≥0∞) = ENNReal.ofReal (((z.length + 1 : ℝ) ^ 1)⁻¹) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  have hsub := one_sub_le_succProbability_of_closeTo f A z (hcoe ▸ hclose)
  have hz : 2 ≤ z.length := (le_max_right N 2).trans hNz
  have hhalf : ((z.length + 1 : ℝ) ^ 1)⁻¹ < 1 / 2 := by
    rw [pow_one, one_div]
    exact inv_strictAnti₀ (by norm_num) (by exact_mod_cast (by omega : 2 < z.length + 1))
  have hδ_eq : (δ : ℝ) = ((z.length + 1 : ℝ) ^ 1)⁻¹ := rfl
  linarith

/-- On any `IsAIOWF` and any constant tolerance `δ < 1`, every uniform PPT inverter fails
to approximate the conditional preimage distribution within total variation distance `δ` on
arbitrarily long auxiliary inputs. -/
theorem IsAIOWF.aiDistInverterJoint_not_closeTo_const {f : AuxInputFamily} (hf : IsAIOWF f)
    (A : List Bool → List Bool → ProbComp (List Bool))
    (hA : IsPPTOn (encProd encBits encBits) encBits (fun p => A p.1 p.2))
    (δ : ℝ≥0) (hδ : δ < 1) (N : ℕ) :
    ∃ z : List Bool, N ≤ z.length ∧ ¬ CloseTo (aiDistInverterJoint f A z) (aiTrueJoint f z) δ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 - (δ : ℝ))⁻¹
  obtain ⟨z, hNz, hlt⟩ := hf 1 A hA (max N M)
  refine ⟨z, (le_max_left N M).trans hNz, fun hclose => ?_⟩
  have hsub := one_sub_le_succProbability_of_closeTo f A z hclose
  have hpos : 0 < 1 - (δ : ℝ) := sub_pos.mpr hδ
  have hMz : (M : ℝ) + 1 ≤ z.length + 1 :=
    by exact_mod_cast Nat.succ_le_succ ((le_max_right N M).trans hNz)
  have hlt_sub : ((z.length + 1 : ℝ) ^ 1)⁻¹ < 1 - (δ : ℝ) := by
    rw [pow_one]
    exact (inv_strictAnti₀ (inv_pos.mpr hpos) (by linarith)).trans_eq (inv_inv _)
  linarith

/-- Distinguisher converting a candidate inverter `A` into a PRG distinguisher by accepting when
`A z y` produces a valid length-`G.inputLen |z|` preimage of `y`. -/
@[expose] noncomputable def aiPrgInverterDist (G : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) :
    List Bool → List Bool → ProbComp Bool := fun z y => do
  let x' ← A z y
  return decide (x'.length = G.inputLen z.length ∧ G.eval z x' = y)

/-- If `A` is uniform PPT on `(z, y)`, then `aiPrgInverterDist G A` is uniform PPT on `(z, y)`. -/
theorem isPPTOn_aiPrgInverterDist (G : AuxInputFamily)
    {A : List Bool → List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encProd encBits encBits) encBits (fun p => A p.1 p.2)) :
    IsPPTOn (encProd encBits encBits) encBool (fun p => aiPrgInverterDist G A p.1 p.2) := by
  have hin := G.polyTime_inputLen
  have heval := G.polyTime_eval
  have hlen : ComputableInPolyTime (fun z : List Bool => z.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  simp only [aiPrgInverterDist, Bool.decide_and, ← Bool.beq_eq_decide_eq]
  ppt

/-- On real `G`-outputs, `aiPrgInverterDist G A` accepts with the inversion probability of `A`. -/
theorem eval_aiPrgRealGame_inverterDist (G : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) (z : List Bool) :
    ProbComp.eval (aiPrgRealGame G (aiPrgInverterDist G A) z) true =
      ProbComp.eval (aiInversionGame G A z) true := rfl

/-- Any distinguisher accepting only words in the image of length-`G.inputLen |z|` seeds accepts
uniform outputs of length `G.outputLen |z|` with probability at most
`2 ^ G.inputLen |z| / 2 ^ G.outputLen |z|`. -/
theorem eval_aiPrgIdealGame_le_of_support_image (G : AuxInputFamily)
    (D : List Bool → List Bool → ProbComp Bool) (z : List Bool)
    (hD : ∀ y, ProbComp.eval (D z y) true ≠ 0 →
      ∃ x, x.length = G.inputLen z.length ∧ G.eval z x = y) :
    (ProbComp.eval (aiPrgIdealGame G D z) true).toReal ≤
      2 ^ G.inputLen z.length / 2 ^ G.outputLen z.length := by
  classical
  set n := G.inputLen z.length
  set m := G.outputLen z.length
  set T := (wordsOfLength n).image (G.eval z)
  have hD_T : ∀ y ∉ T, ProbComp.eval (D z y) true = 0 := fun y hy =>
    by_contra fun hne => by
      obtain ⟨x, hx, hxy⟩ := hD y hne
      exact hy (Finset.mem_image.2 ⟨x, mem_wordsOfLength.2 hx, hxy⟩)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ProbComp.eval (aiPrgIdealGame G D z) true ≤ (uniformList m).toOuterMeasure T := by
        simp only [aiPrgIdealGame, ProbComp.eval_bind, BitString.eval_sampleList,
          PMF.bind_apply, PMF.toOuterMeasure_apply]
        refine tsum_le_tsum fun y => ?_
        by_cases hy : y ∈ T
        · simpa [Set.indicator_of_mem (Finset.mem_coe.2 hy)] using
            mul_le_of_le_one_right' (PMF.coe_le_one _ _)
        · simp [hy, hD_T y hy]
    _ ≤ T.card * (1 / 2 ^ m) := toOuterMeasure_uniformList_finset_le m T
    _ ≤ ENNReal.ofReal (2 ^ n / 2 ^ m) := by
        rw [← mul_div_assoc, mul_one, ENNReal.ofReal_div_of_pos (by positivity)]
        simp only [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
        gcongr
        exact_mod_cast Finset.card_image_le.trans_eq (card_wordsOfLength n)

/-- Quantitative inversion-to-PRG reduction: `A`'s inversion success on `(G, z)` is at most the
PRG distinguishing advantage of `aiPrgInverterDist G A` plus the image-density term
`2 ^ G.inputLen |z| / 2 ^ G.outputLen |z|`. -/
theorem succProbability_aiInversionGame_le_advantage_aiPrg (G : AuxInputFamily)
    (A : List Bool → List Bool → ProbComp (List Bool)) (z : List Bool) :
    (Game.succProbability (ProbComp.eval (aiInversionGame G A z)) : ℝ) ≤
      Game.advantage (ProbComp.eval (aiPrgRealGame G (aiPrgInverterDist G A) z))
        (ProbComp.eval (aiPrgIdealGame G (aiPrgInverterDist G A) z)) +
      2 ^ G.inputLen z.length / 2 ^ G.outputLen z.length := by
  have hideal := eval_aiPrgIdealGame_le_of_support_image G (aiPrgInverterDist G A) z fun y hne => by
    simp only [aiPrgInverterDist, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply,
      ne_eq, tsum_eq_zero_iff, mul_eq_zero, not_forall, not_or] at hne
    obtain ⟨x, _, hdec⟩ := hne
    by_cases h : x.length = G.inputLen z.length ∧ G.eval z x = y
    · exact ⟨x, h⟩
    · simp [h] at hdec
  have hsub := le_abs_self
    ((Game.succProbability (ProbComp.eval (aiPrgRealGame G (aiPrgInverterDist G A) z)) : ℝ) -
      Game.succProbability (ProbComp.eval (aiPrgIdealGame G (aiPrgInverterDist G A) z)))
  rw [Game.coe_advantage]
  rw [Game.coe_succProbability, Game.coe_succProbability,
    eval_aiPrgRealGame_inverterDist] at hsub ⊢
  rw [Game.coe_succProbability]
  linarith

/-- Unbounded brute-force image-membership distinguisher for `G`: accepts `y` iff `y` is the image
of some seed of length `G.inputLen |z|`. -/
@[expose] noncomputable def aiPrgBruteDist (G : AuxInputFamily) :
    List Bool → List Bool → ProbComp Bool := fun z y =>
  haveI := Classical.propDecidable
  pure (decide (∃ x, x.length = G.inputLen z.length ∧ G.eval z x = y))

/-- Unbounded brute-force image membership distinguishes `aiPrgRealGame G` from
`aiPrgIdealGame G` with advantage at least `1 - 2 ^ G.inputLen |z| / 2 ^ G.outputLen |z|`. -/
theorem advantage_aiPrgBruteDist_ge (G : AuxInputFamily) (z : List Bool) :
    1 - (2 : ℝ) ^ G.inputLen z.length / 2 ^ G.outputLen z.length ≤
      Game.advantage (ProbComp.eval (aiPrgRealGame G (aiPrgBruteDist G) z))
        (ProbComp.eval (aiPrgIdealGame G (aiPrgBruteDist G) z)) := by
  classical
  have hreal : ProbComp.eval (aiPrgRealGame G (aiPrgBruteDist G) z) true = 1 := by
    refine le_antisymm (PMF.coe_le_one _ _) ?_
    simp only [aiPrgRealGame, aiPrgBruteDist, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    refine PMF.le_bind_apply_on_support _ fun v hv => ?_
    have hvlen := length_of_mem_support_uniformList hv
    have hex : ∃ x, x.length = G.inputLen z.length ∧ G.eval z x = G.eval z v := ⟨v, hvlen, rfl⟩
    simp [hex]
  have hideal := eval_aiPrgIdealGame_le_of_support_image G (aiPrgBruteDist G) z fun y hne => by
    by_contra hnot
    simp [aiPrgBruteDist, hnot] at hne
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal,
    ENNReal.toReal_one]
  linarith [le_abs_self (1 -
    (ProbComp.eval (aiPrgIdealGame G (aiPrgBruteDist G) z) true).toReal)]

private theorem eval_aiPrgRealGame_range_eq_one (G : AuxInputFamily) (z : List Bool)
    {N : ℕ} (hcap : 2 ^ (G.inputLen z.length + 1) ≤ N) :
    ProbComp.eval (aiPrgRealGame G (fun z y => pure ((List.range N).any fun j =>
      (Ladner.word j).length == G.inputLen z.length && G.eval z (Ladner.word j) == y)) z)
      true = 1 := by
  refine le_antisymm (PMF.coe_le_one _ _) ?_
  simp only [aiPrgRealGame, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
  refine PMF.le_bind_apply_on_support _ fun v hv => ?_
  have hvlen := length_of_mem_support_uniformList hv
  have : Ladner.index v + 2 ≤ 2 ^ (G.inputLen z.length + 1) := by
    simpa [hvlen] using Ladner.index_add_two_le v
  have hany : ((List.range N).any fun j =>
      (Ladner.word j).length == G.inputLen z.length &&
      G.eval z (Ladner.word j) == G.eval z v) = true :=
    List.any_eq_true.2 ⟨Ladner.index v, List.mem_range.2 (by omega),
      by simp [Ladner.word_index, hvlen]⟩
  rw [hany]
  simp

/-- Every auxiliary-input PRG with quadratic stretch `(G.inputLen k) ^ 2 < G.outputLen k` is an
auxiliary-input one-way function. -/
theorem IsAIPRG.isAIOWF_of_sq_lt {G : AuxInputFamily} (hG : IsAIPRG G)
    (hsq : ∀ k, (G.inputLen k) ^ 2 < G.outputLen k) : IsAIOWF G := by
  intro c A hA N
  by_contra hnot
  push Not at hnot
  -- The distinguisher accepts `y` when it finds a preimage of `y`: by enumerating the first
  -- `Ncap z` words when they cover all seeds, and by running the inverter `A` otherwise.
  let isPre : List Bool → List Bool → List Bool → Bool := fun z x y =>
    x.length == G.inputLen z.length && G.eval z x == y
  let Ncap : List Bool → ℕ := fun z => 2 * (z.length + 1) ^ (c + 3)
  let useBrute : List Bool → Bool := fun z =>
    Ladner.capPow 2 (G.inputLen z.length + 1) (Ncap z + 1) <= Ncap z
  let D : List Bool → List Bool → ProbComp Bool := fun z y =>
    if useBrute z then pure ((List.range (Ncap z)).any fun j => isPre z (Ladner.word j) y)
    else aiPrgInverterDist G A z y
  have hD_ppt : IsPPTOn (encProd encBits encBits) encBool (fun p => D p.1 p.2) := by
    have hin := G.polyTime_inputLen
    have heval := G.polyTime_eval
    have hlen : ComputableInPolyTime (fun z : List Bool => z.length) encBits encUnary :=
      ComputableInPolyTime.length_bits
    have huse : ComputableInPolyTime (fun p : List Bool × List Bool => useBrute p.1)
        (encProd encBits encBits) encBool := by
      dsimp only [useBrute, Ncap]; fun_prop
    have hbrute : ComputableInPolyTime (fun p : List Bool × List Bool =>
        (List.range (Ncap p.1)).any fun j => isPre p.1 (Ladner.word j) p.2)
        (encProd encBits encBits) encBool := by dsimp only [isPre, Ncap]; fun_prop
    exact hbrute.isPPTOn.cond huse (isPPTOn_aiPrgInverterDist G hA)
  obtain ⟨z, hNz, hdist⟩ := hG.2 (c + 1) D hD_ppt (max N 2)
  have hinv := hnot z ((le_max_left N 2).trans hNz)
  set s : ℝ := (z.length + 1 : ℝ)⁻¹ with hs_def
  simp only [← inv_pow] at hinv hdist
  have hs0 : 0 < s := by positivity
  have hs : s ≤ 1 / 3 := by
    have : 2 ≤ z.length := (le_max_right N 2).trans hNz
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 3 ≤ z.length + 1))
  set n := G.inputLen z.length
  set m := G.outputLen z.length
  by_cases hbr : useBrute z = true
  · have hcap : 2 ^ (n + 1) ≤ Ncap z := by simpa [useBrute, Ladner.capPow] using hbr
    have hDeq : D z = fun y => pure ((List.range (Ncap z)).any fun j =>
        (Ladner.word j).length == G.inputLen z.length && G.eval z (Ladner.word j) == y) := by
      funext y; simp [D, hbr, isPre]
    have hreal : ProbComp.eval (aiPrgRealGame G D z) true = 1 := by
      simp only [aiPrgRealGame, hDeq]
      exact eval_aiPrgRealGame_range_eq_one G z hcap
    have hideal : (ProbComp.eval (aiPrgIdealGame G D z) true).toReal ≤ 2 ^ n / 2 ^ m :=
      eval_aiPrgIdealGame_le_of_support_image G D z fun y hne => by
        by_contra hnot
        have hfalse : ∀ j, isPre z (Ladner.word j) y = false := fun j => by
          simpa [isPre] using fun hx hxy => hnot ⟨Ladner.word j, hx, hxy⟩
        simp [D, hbr, hfalse] at hne
    have hhalf : (2 : ℝ) ^ n / 2 ^ m ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]
      exact pow_le_pow_right₀ one_le_two (hG.1 z.length)
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal,
      ENNReal.toReal_one] at hdist
    linarith [le_abs_self (1 - (ProbComp.eval (aiPrgIdealGame G D z) true).toReal),
      pow_le_of_le_one hs0.le (by linarith) (by omega : c + 1 ≠ 0)]
  · have hcap : (z.length + 1) ^ (c + 3) < 2 ^ n := by
      have : Ncap z < 2 ^ (n + 1) := by simpa [useBrute, Ladner.capPow] using hbr
      rw [pow_succ 2 n] at this; dsimp only [Ncap] at this; omega
    have hDeq : D z = aiPrgInverterDist G A z := by funext y; simp [D, hbr]
    have hDreal : aiPrgRealGame G D z = aiPrgRealGame G (aiPrgInverterDist G A) z := by
      simp only [aiPrgRealGame, hDeq]
    have hDideal : aiPrgIdealGame G D z = aiPrgIdealGame G (aiPrgInverterDist G A) z := by
      simp only [aiPrgIdealGame, hDeq]
    have hred := succProbability_aiInversionGame_le_advantage_aiPrg G A z
    rw [← hDreal, ← hDideal] at hred
    change (Game.succProbability (ProbComp.eval (aiInversionGame G A z)) : ℝ) ≤
      (Game.advantage (ProbComp.eval (aiPrgRealGame G D z))
        (ProbComp.eval (aiPrgIdealGame G D z)) : ℝ) + 2 ^ n / 2 ^ m at hred
    have htiny : (2 : ℝ) ^ n / 2 ^ m ≤ s ^ (c + 3) := by
      rw [hs_def, inv_pow, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
        le_div_iff₀ (by positivity)]
      have hm : n + n ≤ m := by have := hsq z.length; nlinarith
      calc 2 ^ n * ((z.length + 1 : ℝ) ^ (c + 3)) ≤ 2 ^ n * 2 ^ n := by
            gcongr; exact_mod_cast hcap.le
        _ ≤ 2 ^ m := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hm
    rw [pow_succ] at hdist
    rw [pow_add] at htiny
    have hc := pow_pos hs0 c
    linarith [mul_le_mul_of_nonneg_left hs hc.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hs 3) hc.le]

/-- Existence of polynomial-stretch auxiliary-input PRGs implies the existence of an
auxiliary-input one-way function. -/
theorem ExistsAIPRG.exists_aiOWF (h : ExistsAIPRG) : ∃ f : AuxInputFamily, IsAIOWF f := by
  obtain ⟨G, hG, hsq⟩ := h 2
  exact ⟨G, hG.isAIOWF_of_sq_lt hsq⟩

/-- A negligible function drops strictly below `(n + 1)⁻ᵈ` at arbitrarily large `n`. -/
private theorem Negligible.exists_ge_lt_inv_pow {ε : ℕ → ℝ≥0} (hε : Negligible ε) (d N : ℕ) :
    ∃ n, N ≤ n ∧ (ε n : ℝ) < ((n + 1 : ℝ) ^ d)⁻¹ := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hε.eventually_le_inv_polynomial
    (p := fun n => 2 * (n + 1) ^ d) (by fun_prop) fun n => by positivity)
  refine ⟨max N M, le_max_left N M, (hM _ (le_max_right N M)).trans_lt ?_⟩
  have : (0 : ℝ) < ((max N M : ℝ) + 1) ^ d := by positivity
  push_cast
  rw [one_div]
  exact inv_strictAnti₀ this (by linarith)

/-- Every standard uniform one-way function is infinitely-often one-way. -/
theorem OneWay.isIoOWF {f : List Bool → List Bool} (hf : OneWay f) : IsIoOWF f :=
  ⟨hf.polyTime, fun d A hA =>
    (hf.oneWayOn (valid := fun m x' => decide (x'.length = m)) |>.negligible A hA)
      |>.exists_ge_lt_inv_pow d⟩

/-- Every standard uniform pseudorandom generator is infinitely-often pseudorandom. -/
theorem PseudorandomGenerator.isIoPRG {G : List Bool → List Bool} {len : ℕ → ℕ}
    (hG : PseudorandomGenerator G len) : IsIoPRG G len := by
  refine ⟨hG.polyTime, hG.length_eq, hG.stretch, fun d A hA N => ?_⟩
  obtain ⟨n, hn, hlt⟩ := (hG.indistinguishable A hA).exists_ge_lt_inv_pow d N
  exact ⟨n, hn, by simpa only [eval_prgRealGame, eval_prgIdealGame] using hlt.le⟩

/-- Wrap a uniform polynomial-time bitstring function with an exact length schedule as an
`AuxInputFamily` that ignores the auxiliary string `z` except for its length. -/
@[expose] def ofUniformFamily (f : List Bool → List Bool) (len : ℕ → ℕ)
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ x, (f x).length = len x.length) : AuxInputFamily where
  inputLen := id
  outputLen := len
  eval := fun _ x => f x
  polyTime_inputLen := ComputableInPolyTime.id'
  polyTime_outputLen := PRG.polyTime_length hf hlen
  polyTime_eval := hf.comp (ComputableInPolyTime.snd encBits encBits)
  length_eq := fun _ x hx => by simpa [hx] using hlen x

/-- Fixing the auxiliary input of a uniform PPT program to `List.replicate n false` yields a
uniform PPT program parameterized by `n`. -/
private theorem isPPT_replicateFalse {β : Type} {encOut : β ↪ List Bool}
    {A : List Bool → List Bool → ProbComp β}
    (hA : IsPPTOn (encProd encBits encBits) encOut (fun p => A p.1 p.2)) :
    IsPPT encOut (fun n y => A (List.replicate n false) y) := by
  have hrep : ComputableInPolyTime (fun p : ℕ × List Bool => (List.replicate p.1 false, p.2))
      (encProd encUnary encBits) (encProd encBits encBits) :=
    ((ComputableInPolyTime.bitsReplicate false).comp
      (ComputableInPolyTime.fst encUnary encBits)).prod
      (ComputableInPolyTime.snd encUnary encBits)
  exact hA.preprocess hrep

/-- Every infinitely-often one-way function with an exact output-length schedule yields an
auxiliary-input one-way function (by ignoring the auxiliary string `z` except for its length). -/
theorem IsIoOWF.exists_aiOWF {f : List Bool → List Bool} {len : ℕ → ℕ}
    (hf : IsIoOWF f) (hlen : ∀ x, (f x).length = len x.length) :
    ∃ F : AuxInputFamily, IsAIOWF F := by
  rcases hf with ⟨hpoly, hsec⟩
  refine ⟨ofUniformFamily f len hpoly hlen, fun d A hA N => ?_⟩
  obtain ⟨n, hNn, hlt⟩ := hsec d (fun n y => A (List.replicate n false) y)
    (isPPT_replicateFalse hA) N
  refine ⟨List.replicate n false, by simpa using hNn, ?_⟩
  simpa [ofUniformFamily, aiInversionGame, inversionGameOn, inversionExperiment] using hlt

/-- Every infinitely-often pseudorandom generator yields an auxiliary-input pseudorandom generator
(by ignoring the auxiliary string `z` except for its length). -/
theorem IsIoPRG.exists_aiPRG {G : List Bool → List Bool} {len : ℕ → ℕ}
    (hG : IsIoPRG G len) : ∃ F : AuxInputFamily, IsAIPRG F := by
  rcases hG with ⟨hpoly, hlen, hstretch, hsec⟩
  refine ⟨ofUniformFamily G len hpoly hlen, hstretch, fun d A hA N => ?_⟩
  obtain ⟨n, hNn, hle⟩ := hsec d (fun n y => A (List.replicate n false) y)
    (isPPT_replicateFalse hA) N
  refine ⟨List.replicate n false, by simpa using hNn, ?_⟩
  simpa [ofUniformFamily, aiPrgRealGame, aiPrgIdealGame, prgRealGame, prgIdealGame] using hle

/-- Every infinitely-often pseudorandom function yields an auxiliary-input pseudorandom function
(by ignoring the auxiliary string `z` except for its length). -/
theorem IsIoPRF.exists_aiPRF {f : List Bool → List Bool → Bool} (hf : IsIoPRF f) :
    ∃ F : AuxInputPRFFamily, IsAIPRF F := by
  rcases hf with ⟨hpoly, hsec⟩
  let F : AuxInputPRFFamily :=
    { inputLen := id
      eval := fun _ u x => f u x
      polyTime_inputLen := ComputableInPolyTime.id'
      polyTime_eval := hpoly.comp (ComputableInPolyTime.snd encBits (encProd encBits encBits)) }
  refine ⟨F, fun d A hA N => ?_⟩
  let A_unif : OracleDistinguisher := fun n _ => A (List.replicate n false)
  have hA_unif : IsOraclePPT encBool A_unif := by
    have hrep : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
        (encProd encUnary encBits) encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.fst encUnary encBits)
    exact hA.preprocess hrep
  obtain ⟨n, hNn, hlt⟩ := hsec d A_unif hA_unif N
  refine ⟨List.replicate n false, by simpa using hNn, ?_⟩
  have hrep_len : (List.replicate n false).length = n := List.length_replicate
  have hreal : aiPrfRealGame F A (List.replicate n false) =
      prfRealGame id (fun u x => [f u x]) A_unif n := by
    simp only [aiPrfRealGame, prfRealGame, F, A_unif, id_eq, hrep_len]
  have hideal : aiPrfIdealGame F A (List.replicate n false) =
      prfIdealGame id (fun _ => 1) A_unif n := by
    have hgen : ∀ (k : ℕ), k = n →
        (do
          let table ← ProbComp.uniform (BitString k → BitString 1)
          (A (List.replicate n false)).run fun req =>
            pure (randomFunctionOracle k table req.2)) =
        prfIdealGame id (fun _ => 1) A_unif n := by
      rintro k rfl; rfl
    exact hgen _ List.length_replicate
  rw [hreal, hideal, hrep_len]
  exact hlt

end Cslib.Crypto
