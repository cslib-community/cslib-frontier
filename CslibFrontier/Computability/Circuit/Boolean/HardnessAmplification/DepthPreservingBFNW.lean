/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Foundations.Data.BitString.List
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.ThresholdNC1
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.GreedyDesignSize
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.List.GetD
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-preserving BFNW hardness-to-`CAPP` transfers and canonical `CAPP` predicates

This module defines canonical infinitely-often subexponential deterministic and single-valued
nondeterministic Circuit Acceptance Probability Problem (`CAPP`) predicates on native multi-tape
Turing machines (`Turing.MultiTapeTM.ComputableInO`), and proves **depth-preserving zero-advice
Babai–Fortnow–Nisan–Wigderson (BFNW) hardness-to-`CAPP` transfers** for `P/poly`, `TC⁰`, and `NCᵏ`
(`k ≥ 1`):

* `hasIOSubexpDetCAPP_PPoly_of_not_EXP_subset_PPoly`: `EXP ⊄ P/poly → HasIOSubexpDetCAPPForPPoly`.
* `hasIOSubexpDetCAPP_TC0_of_not_EXP_subset_TC0`: `EXP ⊄ TC⁰ → HasIOSubexpDetCAPPForTC0`.
* `hasIOSubexpDetCAPP_NC_of_not_EXP_subset_NC`: `EXP ⊄ NCᵏ → HasIOSubexpDetCAPPForNC k` (`k ≥ 1`).

## Depth-preserving worst-case-to-average-case reconstruction

Given a hard slice `f : BooleanFunction K` of a language `L ∈ EXP \ 𝒞` (`𝒞 ∈ {PPoly, TC0, NC k}`),
we form the low-degree extension `Q = truthTableExtension h f_pad` of total degree `D = O(K²)` over
`BinaryField w` (`w = ⌈log₂(D + 2)⌉`), the Hadamard inner product `g₀(x, s) = equivBits (Q x) ⬝ s`,
and the `t`-fold XOR `g = xorPower g₀ t` (`t = 12 w (D + 1) (⌊log₂(24 m)⌋ + 2)`). If a circuit `C`
on `m` inputs distinguishes `NisanWigderson.generator (Design.greedy ℓ n_g a m _) g` from uniform
by more than `1 / 12`, four depth-preserving stages reconstruct `f` exactly:

1. **Nisan–Wigderson hybrid (`C ↦ C₃`)**: each of the `< m` overlap functions on `≤ a = O(log m)`
   bits is synthesized as a depth-3 DNF in `TC⁰` or a balanced DNF of depth `O(log m)` in De Morgan.
2. **Abstract hard-core boosting & Yao XOR (`C₃ ↦ C₂`)**: an abstract predicate-parametric form of
   Impagliazzo's hard-core lemma (`exists_strictMajority_singleBlock_err_lt`) yields a majority
   of `< T = poly(m, K)` single-block-restricted, optionally negated copies of `C₃` agreeing with
   `g₀` on `> 1 - 1 / (12 w (D + 1))` of inputs (adding depth `+ 4` in `TC⁰`, `O(log(m K))` in
   De Morgan via `thresholdDeMorganCircuit`).
3. **Hadamard self-correction (`C₂ ↦ C₁`)**: averaging over masks `s₀ : BitString w` yields a single
   mask with `C₁(x)_j = C₂(x, s₀) ⊕ C₂(x, s₀ ⊕ e_j)` agreeing with `Q` on `≥ 1 - 1 / (6 (D + 1))`
   of `F^u` (adding depth `+ 3` in both bases).
4. **Characteristic-2 Lagrange interpolation & Adleman majority (`C₁ ↦ C_f`)**: over `BinaryField w`
   (`CharP = 2`), shifting by `ν_j • v_i` is constant bitwise XOR (`depth ≤ 1`), and bit `0` of
   `∑_j λ_j * C₁(x + ν_j • v_i)` is a fixed `𝔽₂`-parity of `≤ (D + 1) w` output bits (`TC⁰` depth
   `≤ 6` via `Threshold.parityCircuit`; De Morgan depth `O(log(D w))` via balanced XOR tree). A
   single `strictMajority` over `4 K + 3` directions fixes every input in `BitString K`.

Setting `m(K) = (K + 2) ^ (r * (max c_E 8 + 2))` evaluates the seed average deterministically with
zero advice in time `O(2 ^ Nat.nthRoot r m)` on native `MultiTapeTM`.

## Main definitions

* `Cslib.Complexity.NondetCAPPInput`, `Cslib.Complexity.encNondetCAPPInput`: structured input record
  and canonical binary-tape encoding for nondeterministic white-box `CAPP` verifiers.
* `Cslib.Complexity.HasIOSubexpNondetCAPPAt`, `Cslib.Complexity.HasIOSubexpDetCAPPAt`: general
  basis-parametric infinitely-often subexponential `±1/12`-`CAPP` predicates.
* `Cslib.Complexity.HasIOSubexpNondetCAPPForPPoly`, `HasIOSubexpNondetCAPPForNC`,
  `HasIOSubexpNondetCAPPForTC0`, `HasIOSubexpNondetCAPPForAC0` and deterministic counterparts
  `HasIOSubexpDetCAPPFor*`.

## Main results

* `Cslib.Complexity.HasIOSubexpDetCAPPAt.toNondet`: zero-advice deterministic `CAPP` implies
  nondeterministic `CAPP` whenever admitted circuits have polynomial encoding length.
* `Cslib.Complexity.computableInPolyTime_evalExtMajorityCircuit`,
  `Cslib.Complexity.computableInPolyTime_evalAC0Circuit`: polynomial-time circuit evaluation for
  `Unbounded.extSignature` (`majority`) and `Unbounded.signature` (`AC⁰`).
* `Cslib.Complexity.hasIOSubexpDetCAPP_PPoly_of_not_EXP_subset_PPoly`,
  `Cslib.Complexity.hasIOSubexpDetCAPP_TC0_of_not_EXP_subset_TC0`,
  `Cslib.Complexity.hasIOSubexpDetCAPP_NC_of_not_EXP_subset_NC`: depth-preserving BFNW transfers.

## References

* [L. Babai, L. Fortnow, N. Nisan, A. Wigderson, *BPP has subexponential time simulations unless
  EXPTIME has publishable proofs*][BabaiFortnowNisanWigderson1993]
* [R. Impagliazzo, *Hard-core distributions for somewhat hard problems*][Impagliazzo1995]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [R. R. Williams, *Natural proofs versus derandomization*][Williams2016]
* [A. C. Yao, *Theory and applications of trapdoor functions*][Yao1982]
-/

public section

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity

open Filter Finset
open Cslib Cslib.BitString Cslib.BinaryField Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Code Cslib.HardnessEncoding
open Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson

/-! ### 1. Canonical `CAPP` Input Record and Algorithmic Predicates -/

/-- Structured input `(arity, advice, circuit, witness)` for a nondeterministic white-box `CAPP`
verifier over circuit signature `σ`. -/
structure NondetCAPPInput (σ : Signature) where
  /-- Input arity `m` of the target circuit (encoded in unary). -/
  arity : ℕ
  /-- Sublinear advice bit string `α m` (encoded as raw bits). -/
  advice : List Bool
  /-- Target single-output circuit over `σ` (arity in unary, gates with binary wire indices). -/
  circuit : Σ n, Circuit σ n 1
  /-- Nondeterministic witness bit string `π` (encoded as raw bits). -/
  witness : List Bool

/-- Binary-tape encoding of `NondetCAPPInput σ`: unary `arity`, raw `advice`, canonical circuit
encoding `Circuit.encCircuit encOp 1`, and raw `witness`. -/
enc_structure encNondetCAPPInput (σ : Signature) (encOp : σ.Op ↪ List Bool) :
    NondetCAPPInput σ where
  arity : encUnary,
  advice : encBits,
  circuit : (Circuit.encCircuit encOp 1),
  witness : encBits

/-- **Infinitely-often subexponential single-valued nondeterministic `±1/12`-`CAPP` with sublinear
advice** ([ImpagliazzoKabanetsWigderson2002]; [Williams2016]): for a family of admitted
single-output circuits `P_adm` over `(σ, I, encOp)`, for every root `r ≥ 1` there exist a
deterministic verifier `V` computing `Option ℚ` in time `O(2 ^ Nat.nthRoot r m)` on valid inputs,
and advice `α : ℕ → List Bool` with `|α m| ≤ Nat.nthRoot r m`, such that at infinitely many input
arities `m`, every admitted `m`-input circuit `c` has some witness `π` of length
`≤ 2 ^ Nat.nthRoot r m` with `(V ⟨m, α m, ⟨m, c⟩, π⟩).isSome`, and every witness `π` of length
`≤ 2 ^ Nat.nthRoot r m` runs within `C₀ * 2 ^ Nat.nthRoot r m + C₀` steps and (whenever returning
`some μ`) satisfies `|μ - c.satCount I / 2 ^ m| ≤ 1 / 12`. -/
@[expose] def HasIOSubexpNondetCAPPAt {σ : Signature} (I : Interpretation σ Bool)
    (encOp : σ.Op ↪ List Bool) (P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ∃ (V : NondetCAPPInput σ → Option ℚ)
      (T S : NondetCAPPInput σ → ℕ)
      (α : ℕ → List Bool) (C₀ : ℕ),
      ComputableInO V (encNondetCAPPInput σ encOp) (encOption encRat) T S ∧
      (∀ m, (α m).length ≤ Nat.nthRoot r m) ∧
      ∃ᶠ m : ℕ in atTop, ∀ c : Circuit σ m 1, P_adm m c →
        (∃ π : List Bool, π.length ≤ 2 ^ Nat.nthRoot r m ∧
          (V ⟨m, α m, ⟨m, c⟩, π⟩).isSome) ∧
        (∀ π : List Bool, π.length ≤ 2 ^ Nat.nthRoot r m →
          T ⟨m, α m, ⟨m, c⟩, π⟩ ≤ C₀ * 2 ^ Nat.nthRoot r m + C₀ ∧
          ∀ μ : ℚ, V ⟨m, α m, ⟨m, c⟩, π⟩ = some μ →
            |μ - (c.satCount I : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12)

/-- **Zero-advice infinitely-often subexponential deterministic `±1/12`-`CAPP`**: for every root
`r ≥ 1`, there exists a deterministic estimator `est` on `Circuit.encCircuit encOp 1` succeeding
with error `≤ 1 / 12` in time `O(2 ^ Nat.nthRoot r m)` on all admitted circuits at infinitely many
input arities `m`. -/
@[expose] def HasIOSubexpDetCAPPAt {σ : Signature} (I : Interpretation σ Bool)
    (encOp : σ.Op ↪ List Bool) (P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ∃ (est : (Σ n, Circuit σ n 1) → ℚ)
      (T S : (Σ n, Circuit σ n 1) → ℕ) (C₀ : ℕ),
      ComputableInO est (Circuit.encCircuit encOp 1) encRat T S ∧
      ∃ᶠ m : ℕ in atTop, ∀ c : Circuit σ m 1, P_adm m c →
        T ⟨m, c⟩ ≤ C₀ * 2 ^ Nat.nthRoot r m + C₀ ∧
        |est ⟨m, c⟩ - (c.satCount I : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12

/-- Infinitely-often subexponential nondeterministic `CAPP` for polynomial-size De Morgan
circuits. -/
@[expose] def HasIOSubexpNondetCAPPForPPoly : Prop :=
  ∀ d : ℕ, HasIOSubexpNondetCAPPAt Boolean.interpretation Boolean.encOp
    fun m c => c.size ≤ (m + 1) ^ d

/-- Infinitely-often subexponential nondeterministic `CAPP` for `NCᵏ` circuits. -/
@[expose] def HasIOSubexpNondetCAPPForNC (k : ℕ) : Prop :=
  ∀ d c_d : ℕ, HasIOSubexpNondetCAPPAt Boolean.interpretation Boolean.encOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ c_d * (Nat.log 2 m + 1) ^ k

/-- Infinitely-often subexponential nondeterministic `CAPP` for polynomial-fan-in `TC⁰` circuits
(constant depth, polynomial gate count, and polynomial per-gate fan-in). -/
@[expose] def HasIOSubexpNondetCAPPForTC0 : Prop :=
  ∀ d Δ : ℕ, HasIOSubexpNondetCAPPAt (Unbounded.extInterpretation majority) Unbounded.encExtOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ Δ ∧ c.FanInAtMost ((m + 1) ^ d)

/-- Infinitely-often subexponential nondeterministic `CAPP` for polynomial-fan-in `AC⁰` circuits. -/
@[expose] def HasIOSubexpNondetCAPPForAC0 : Prop :=
  ∀ d Δ : ℕ, HasIOSubexpNondetCAPPAt Unbounded.interpretation Unbounded.encOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ Δ ∧ c.FanInAtMost ((m + 1) ^ d)

/-- Zero-advice deterministic infinitely-often subexponential `CAPP` for `P/poly`. -/
@[expose] def HasIOSubexpDetCAPPForPPoly : Prop :=
  ∀ d : ℕ, HasIOSubexpDetCAPPAt Boolean.interpretation Boolean.encOp
    fun m c => c.size ≤ (m + 1) ^ d

/-- Zero-advice deterministic infinitely-often subexponential `CAPP` for `NCᵏ`. -/
@[expose] def HasIOSubexpDetCAPPForNC (k : ℕ) : Prop :=
  ∀ d c_d : ℕ, HasIOSubexpDetCAPPAt Boolean.interpretation Boolean.encOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ c_d * (Nat.log 2 m + 1) ^ k

/-- Zero-advice deterministic infinitely-often subexponential `CAPP` for polynomial-fan-in `TC⁰`. -/
@[expose] def HasIOSubexpDetCAPPForTC0 : Prop :=
  ∀ d Δ : ℕ, HasIOSubexpDetCAPPAt (Unbounded.extInterpretation majority) Unbounded.encExtOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ Δ ∧ c.FanInAtMost ((m + 1) ^ d)

/-- Zero-advice deterministic infinitely-often subexponential `CAPP` for polynomial-fan-in `AC⁰`. -/
@[expose] def HasIOSubexpDetCAPPForAC0 : Prop :=
  ∀ d Δ : ℕ, HasIOSubexpDetCAPPAt Unbounded.interpretation Unbounded.encOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ Δ ∧ c.FanInAtMost ((m + 1) ^ d)

/-- Zero-advice deterministic `CAPP` implies nondeterministic `CAPP` whenever admitted circuits
have polynomially bounded canonical encoding length. -/
theorem HasIOSubexpDetCAPPAt.toNondet {σ : Signature} {I : Interpretation σ Bool}
    {encOp : σ.Op ↪ List Bool} {P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop}
    (hdet : HasIOSubexpDetCAPPAt I encOp P_adm)
    (hpoly : ∃ C d : ℕ, ∀ m (c : Circuit σ m 1), P_adm m c →
      (Circuit.encCircuit encOp 1 ⟨m, c⟩).length ≤ C * (m + 1) ^ d) :
    HasIOSubexpNondetCAPPAt I encOp P_adm := by
  intro r hr
  obtain ⟨est, T, S, C₀, hO, hfreq⟩ := hdet r hr
  obtain ⟨Cp, dp, hCp⟩ := hpoly
  let hproj := encNondetCAPPInput_circuit_inO σ encOp
  let hsome : ComputableInO (Option.some : ℚ → Option ℚ) encRat (encOption encRat)
      (fun q => (encRat q).length) (fun q => (encRat q).length) :=
    (ComputableInDegree.optionSome (enc₁ := encRat) (enc := encOption encRat)).inO_one
  have hV : ComputableInO (fun inp : NondetCAPPInput σ => some (est inp.circuit))
      (encNondetCAPPInput σ encOp) (encOption encRat)
      (fun inp => (encNondetCAPPInput σ encOp inp).length + T inp.circuit)
      (fun inp => (encNondetCAPPInput σ encOp inp).length + S inp.circuit) :=
    hsome.comp_linear (hO.comp hproj)
  have hpoly_q : QuasipolynomiallyBounded fun m => (4 * Cp + 8) * (m + 1) ^ (dp + 1) :=
    .of_polynomiallyBounded (by fun_prop)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hpoly_q.eventually_le_two_pow_nthRoot (by omega : 0 < r))
  refine ⟨fun inp => some (est inp.circuit), _, _, fun _ => [], C₀ + 4, hV,
    fun _ => Nat.zero_le _, ?_⟩
  refine (hfreq.and_eventually (eventually_ge_atTop M₀)).mono fun m ⟨hgood, hm⟩ c hc => ?_
  obtain ⟨hT, herr⟩ := hgood c hc
  refine ⟨⟨[], Nat.zero_le _, rfl⟩, fun π hπ => ⟨?_, fun μ hμ => ?_⟩⟩
  · have henc : (encNondetCAPPInput σ encOp ⟨m, [], ⟨m, c⟩, π⟩).length ≤
        2 * m + 2 * (Circuit.encCircuit encOp 1 ⟨m, c⟩).length + π.length + 5 := by
      rw [encNondetCAPPInput_apply]
      simp only [encNondetCAPPInputFields, length_encProd, encUnary_apply, encBits_apply,
        List.length_replicate, List.length_nil]
      omega
    have hclen := hCp m c hc
    have hm1 : m + 1 ≤ (m + 1) ^ (dp + 1) := Nat.le_self_pow (Nat.succ_ne_zero dp) _
    have hdp : (m + 1) ^ dp ≤ (m + 1) ^ (dp + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ dp)
    have hpoly_le : 2 * m + 2 * (Circuit.encCircuit encOp 1 ⟨m, c⟩).length + 5 ≤
        (4 * Cp + 8) * (m + 1) ^ (dp + 1) := by nlinarith only [hclen, hm1, hdp]
    have h2n := hM₀ m hm
    have hexp : (C₀ + 4) * 2 ^ Nat.nthRoot r m + (C₀ + 4) =
        C₀ * 2 ^ Nat.nthRoot r m + 4 * 2 ^ Nat.nthRoot r m + C₀ + 4 := by ring
    dsimp only
    omega
  · obtain rfl := Option.some.inj hμ
    exact herr

/-- Canonical encoding length of a De Morgan circuit is bounded by a polynomial in `(n, size)`. -/
private theorem length_encBooleanCircuit_le {n : ℕ} (c : Circuit Boolean.signature n 1) :
    (Boolean.encCircuit 1 ⟨n, c⟩).length ≤
      2 * n + 1 + 32 * (2 + 1) * (n + c.size + 1) * (c.size + 2) := by
  have h1 := Boolean.length_encCode_le c
  have hpair : (Boolean.encCircuit 1 ⟨n, c⟩).length =
      2 * n + 1 + (Boolean.encCode c.code).length := by
    rw [Boolean.encCircuit_apply, length_encProd, encUnary_apply, List.length_replicate]
  nlinarith

/-- Canonical encoding length of an `Unbounded.extSignature` circuit with bounded fan-in. -/
private theorem length_encExtCircuit_le_of_fanInAtMost {n K : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (hfan : c.FanInAtMost K) :
    (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤
      2 * n + 1 + 32 * (K + 1) * (n + c.size + 1) * (c.size + 2) := by
  have h1 := Unbounded.length_encCode_le_of_arity_le c (Program.fanInAtMost_iff.1 hfan)
  have hpair : (Unbounded.encExtCircuit 1 ⟨n, c⟩).length =
      2 * n + 1 + (Circuit.encCode Unbounded.encExtOp c.code).length := by
    rw [Circuit.encCircuit_apply, length_encProd, encUnary_apply, List.length_replicate]
  simpa only [show c.size + 1 + 1 = c.size + 2 by omega] using
    (show (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤
        2 * n + 1 + 32 * (K + 1) * (n + c.size + 1) * (c.size + 1 + 1) by omega)

/-- Canonical encoding length of an `Unbounded.signature` (`AC⁰`) circuit with bounded fan-in. -/
private theorem length_encAC0Circuit_le_of_fanInAtMost {n K : ℕ}
    (c : Circuit Unbounded.signature n 1) (hfan : c.FanInAtMost K) :
    (Unbounded.encCircuit 1 ⟨n, c⟩).length ≤
      2 * n + 1 + 32 * (K + 1) * (n + c.size + 1) * (c.size + 2) := by
  set L := n + c.size
  have hF : ∀ k, Unbounded.signature.Arity (c.program.lines k).op ≤ K :=
    Program.fanInAtMost_iff.1 hfan
  have hwire (w : Wire n c.size) : (encNat w.toNat).length ≤ L :=
    (length_encNat_le_self _).trans (Wire.toNat_lt w).le
  have hgate (k : Fin c.size) :
      (Circuit.encGate Unbounded.encOp (c.program.lines k).code).length ≤
        7 * ((K + 1) * (L + 1)) := by
    set line := c.program.lines k
    have hFk : Unbounded.signature.Arity line.op ≤ K := hF k
    have hop : (Unbounded.encOp line.op).length ≤ 2 * K + 2 := by
      simp only [Unbounded.encOp, Function.Embedding.coeFn_mk, encUnary_apply,
        List.length_replicate]
      cases hop' : line.op with
      | not => simp [Unbounded.Op.toNat]
      | and m =>
        rw [hop'] at hFk
        simp only [Unbounded.Op.toNat, Unbounded.Op.arity] at hFk ⊢
        omega
      | or m =>
        rw [hop'] at hFk
        simp only [Unbounded.Op.toNat, Unbounded.Op.arity] at hFk ⊢
        omega
    have hargs : (encList encNat line.code.2).length ≤ K * (2 * L + 1) := by
      have h := Boolean.length_encList_encNat_wires_le line.wires fun j => hwire (line.wires j)
      exact h.trans (Nat.mul_le_mul_right _ hFk)
    rw [Circuit.encGate, length_encProd, Line.code_fst]
    nlinarith
  have hgates := length_encList_le (Circuit.encGate Unbounded.encOp) c.code.1
    (b := 7 * ((K + 1) * (L + 1))) fun gate hg => by
      rw [Circuit.code, Program.code_eq_ofFn_lines] at hg
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
      exact hgate j
  rw [Circuit.length_code_fst] at hgates
  have houtputs : (encList encNat c.code.2).length ≤ 1 * (2 * L + 1) := by
    simpa [Circuit.code] using
      Boolean.length_encList_encNat_wires_le c.outputs fun j => hwire (c.outputs j)
  have hLP : 2 * L + 1 ≤ 2 * ((K + 1) * (L + 1)) := by nlinarith
  have hP : 1 ≤ (K + 1) * (L + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hcode : (Circuit.encCode Unbounded.encOp c.code).length ≤
      32 * (K + 1) * (L + 1) * (c.size + 2) := by
    rw [Circuit.encCode, length_encProd]
    nlinarith
  have hpair : (Unbounded.encCircuit 1 ⟨n, c⟩).length =
      2 * n + 1 + (Circuit.encCode Unbounded.encOp c.code).length := by
    rw [Circuit.encCircuit_apply, length_encProd, encUnary_apply, List.length_replicate]
  rw [hpair]
  exact Nat.add_le_add_left hcode _

/-- Shared polynomial encoding-length bound from the standard linear-in-size/fan-in envelope. -/
private theorem length_encCircuit_le_poly {m d k s K L : ℕ}
    (hsz : s ≤ (m + 1) ^ d) (hK : K ≤ 2 * (m + 1) ^ k)
    (h1 : L ≤ 2 * m + 1 + 32 * (K + 1) * (m + s + 1) * (s + 2)) :
    L ≤ 600 * (m + 1) ^ (2 * d + k + 2) := by
  set P := (m + 1) ^ (d + 1)
  set Q := (m + 1) ^ k
  have hm1 : m + 1 ≤ P := Nat.le_self_pow (Nat.succ_ne_zero d) _
  have hd : (m + 1) ^ d ≤ P := Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ d)
  have h1P : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have h1Q : 1 ≤ Q := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hpow : P * (Q * P) = (m + 1) ^ (2 * d + k + 2) := by
    dsimp only [P, Q]; rw [← pow_add, ← pow_add]; congr 1; omega
  have h2 : s + 2 ≤ 3 * P := by omega
  have h3 : m + s + 1 ≤ 2 * P := by omega
  have h4 : K + 1 ≤ 3 * Q := by omega
  have h5 : 32 * (K + 1) * (m + s + 1) ≤ 192 * (Q * P) := by
    calc 32 * (K + 1) * (m + s + 1) ≤ 32 * (3 * Q) * (2 * P) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 32 h4) h3
      _ = 192 * (Q * P) := by ring
  have hprod : 32 * (K + 1) * (m + s + 1) * (s + 2) ≤ 576 * (P * (Q * P)) := by
    calc _ ≤ 192 * (Q * P) * (3 * P) := Nat.mul_le_mul h5 h2
      _ = 576 * (P * (Q * P)) := by ring
  have h1QP : 1 ≤ Q * P := Nat.mul_pos h1Q h1P
  have h2m : 2 * m + 1 ≤ 2 * (P * (Q * P)) := by nlinarith only [hm1, h1QP]
  nlinarith only [h1, hprod, h2m, hpow]

private theorem length_encBooleanCircuit_le_poly {m d : ℕ} (c : Circuit Boolean.signature m 1)
    (hsz : c.size ≤ (m + 1) ^ d) :
    (Boolean.encCircuit 1 ⟨m, c⟩).length ≤ 600 * (m + 1) ^ (2 * d + 2) :=
  length_encCircuit_le_poly (k := 0) (K := 2) hsz (by simp) (length_encBooleanCircuit_le c)

private theorem length_encExtCircuit_le_poly {m d : ℕ} (c : Circuit Unbounded.extSignature m 1)
    (hsz : c.size ≤ (m + 1) ^ d) (hfan : c.FanInAtMost ((m + 1) ^ d)) :
    (Unbounded.encExtCircuit 1 ⟨m, c⟩).length ≤ 600 * (m + 1) ^ (3 * d + 2) := by
  simpa only [show 2 * d + d + 2 = 3 * d + 2 by omega] using
    length_encCircuit_le_poly (k := d) hsz (by omega)
      (length_encExtCircuit_le_of_fanInAtMost c hfan)

private theorem length_encAC0Circuit_le_poly {m d : ℕ} (c : Circuit Unbounded.signature m 1)
    (hsz : c.size ≤ (m + 1) ^ d) (hfan : c.FanInAtMost ((m + 1) ^ d)) :
    (Unbounded.encCircuit 1 ⟨m, c⟩).length ≤ 600 * (m + 1) ^ (3 * d + 2) := by
  simpa only [show 2 * d + d + 2 = 3 * d + 2 by omega] using
    length_encCircuit_le_poly (k := d) hsz (by omega)
      (length_encAC0Circuit_le_of_fanInAtMost c hfan)

theorem HasIOSubexpDetCAPPForPPoly.toNondet (h : HasIOSubexpDetCAPPForPPoly) :
    HasIOSubexpNondetCAPPForPPoly := fun d =>
  (h d).toNondet ⟨600, 2 * d + 2, fun _ c hc => length_encBooleanCircuit_le_poly c hc⟩

theorem HasIOSubexpDetCAPPForNC.toNondet {k : ℕ} (h : HasIOSubexpDetCAPPForNC k) :
    HasIOSubexpNondetCAPPForNC k := fun d c_d =>
  (h d c_d).toNondet ⟨600, 2 * d + 2, fun _ c hc => length_encBooleanCircuit_le_poly c hc.1⟩

theorem HasIOSubexpDetCAPPForTC0.toNondet (h : HasIOSubexpDetCAPPForTC0) :
    HasIOSubexpNondetCAPPForTC0 := fun d Δ =>
  (h d Δ).toNondet ⟨600, 3 * d + 2, fun _ c hc => length_encExtCircuit_le_poly c hc.1 hc.2.2⟩

theorem HasIOSubexpDetCAPPForAC0.toNondet (h : HasIOSubexpDetCAPPForAC0) :
    HasIOSubexpNondetCAPPForAC0 := fun d Δ =>
  (h d Δ).toNondet ⟨600, 3 * d + 2, fun _ c hc => length_encAC0Circuit_le_poly c hc.1 hc.2.2⟩

/-! ### 2. Polynomial-Time Evaluators for `Unbounded.extSignature` (`majority`) and `AC⁰` -/

section UnboundedEvalPolyTime

open ComputableInPolyTime


private theorem list_all_getD_eq_decide {vals : List Bool} {ws : List ℕ} {k : ℕ}
    (hlen : ws.length = k) :
    (ws.all fun w => vals.getD w false) =
      decide (∀ j : Fin k, ws[j.val]?.elim false (vals.getD · false) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h j
    have hj : j.val < ws.length := hlen.symm ▸ j.isLt
    simp only [List.getElem?_eq_getElem hj, Option.elim_some]
    exact h ws[j.val] (List.getElem_mem hj)
  · intro h w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    simpa only [List.getElem?_eq_getElem hi, Option.elim_some] using h ⟨i, hlen ▸ hi⟩

private theorem list_any_getD_eq_decide {vals : List Bool} {ws : List ℕ} {k : ℕ}
    (hlen : ws.length = k) :
    (ws.any fun w => vals.getD w false) =
      decide (∃ j : Fin k, ws[j.val]?.elim false (vals.getD · false) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, htrue⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact ⟨⟨i, hlen ▸ hi⟩, by simpa only [List.getElem?_eq_getElem hi, Option.elim_some]⟩
  · rintro ⟨j, hj⟩
    have hj' : j.val < ws.length := hlen.symm ▸ j.isLt
    simp only [List.getElem?_eq_getElem hj', Option.elim_some] at hj
    exact ⟨ws[j.val], List.getElem_mem hj', hj⟩

/-- Generic polynomial-time circuit evaluation from a polytime single-gate step appending one bit
to the wire trace and agreeing with `evalCodeStep` on well-formed gates. -/
private theorem computableInPolyTime_evalCircuit_of_step {σ : Signature}
    {I : Interpretation σ Bool} {encOp : σ.Op ↪ List Bool}
    (step : List Bool → σ.Op × List ℕ → List Bool)
    (hstep_eq : ∀ vals op ws, ws.length = σ.Arity op →
      step vals (op, ws) = evalCodeStep I false (vals, (op, ws)))
    (hstep_pt : ComputableInPolyTime (fun p : List Bool × (σ.Op × List ℕ) => step p.1 p.2)
      (encProd (encList encBool) (Circuit.encGate encOp)) (encList encBool))
    (hstep_grow : ∀ vals g, (encList encBool (step vals g)).length ≤
      (encList encBool vals).length + 3)
    {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → Σ n, Circuit σ n 1} {x : γ → List Bool}
    (hc : ComputableInPolyTime c encIn (Circuit.encCircuit encOp 1))
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime
      (fun a => (c a).2.eval I (BitString.ofList (c a).1 (x a)) 0)
      encIn encBool := by
  have hfold_aux : ∀ (gs : List (σ.Op × List ℕ)),
      (∀ g ∈ gs, g.2.length = σ.Arity g.1) → ∀ v : List Bool,
        gs.foldl step v = evalCode I false v gs := by
    intro gs
    induction gs with
    | nil => intro _ _; rfl
    | cons g gs ih =>
      intro hlen v
      change (g :: gs).foldl step v =
        (g :: gs).foldl (fun values gate => evalCodeStep I false (values, gate)) v
      simp only [List.foldl_cons]
      rw [hstep_eq v g.1 g.2 (hlen g (List.mem_cons_self ..))]
      exact ih (fun g' hg' => hlen g' (List.mem_cons_of_mem g hg')) _
  have hfold_eq {n : ℕ} (circ : Circuit σ n 1) (v : List Bool) :
      circ.code.1.foldl step v = evalCode I false v circ.code.1 := by
    have hwf : Program.IsCodeFrom σ n 0 circ.code.1 :=
      (Circuit.isSome_ofCode_iff.mp (by rw [Circuit.ofCode_code]; rfl)).1
    exact hfold_aux circ.code.1 (fun g hg => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg; exact (hwf.getElem j hj).1) v
  have hparts := (Circuit.computableInPolyTime_arity_code (σ := σ) encOp 1).comp hc
  have hn := hparts.fst'
  have hgates := hparts.snd'.fst'
  have houts := hparts.snd'.snd'
  have hpad : ComputableInPolyTime
      (fun a => ((x a ++ List.replicate (c a).1 false).take (c a).1)) encIn (encList encBool) :=
    bitsToList.comp (bitsTakeWithInput (bitsAppend hx ((bitsReplicate false).comp hn)) hn)
  have htrace : ComputableInPolyTime
      (fun a => (c a).2.code.1.foldl step ((x a ++ List.replicate (c a).1 false).take (c a).1))
      encIn (encList encBool) :=
    foldl_of_bounded_growth hgates hpad hstep_pt (growth := 3) hstep_grow
  have hout := listGetD_binary (encA := encBool) false htrace
    (listGetD_binary (encA := encNat) 0 houts (const 0))
  refine hout.of_enc_eq fun a => congrArg encBool ?_
  dsimp only [Function.comp_apply]
  rw [hfold_eq (c a).2, Circuit.eval_eq_getD (c a).2 I false (BitString.ofList (c a).1 (x a)) 0,
    BitString.ofFn_ofList_eq_take]
  congr 1

/-- Evaluate one well-formed `Unbounded.ExtOp` gate under `majority` from wire trace `vals`. -/
private def evalExtMajStep (vals : List Bool) (g : Unbounded.ExtOp × List ℕ) : List Bool :=
  let tag := g.1.toNat
  let bit :=
    if tag = 0 then
      !(vals.getD (g.2.headD 0) false)
    else if tag % 3 = 1 then
      g.2.all fun w => vals.getD w false
    else if tag % 3 = 2 then
      g.2.any fun w => vals.getD w false
    else
      decide ((g.2.length + 1) / 2 ≤ g.2.countP fun w => vals.getD w false)
  vals ++ [bit]

private theorem evalExtMajStep_eq_evalCodeStep (vals : List Bool) (op : Unbounded.ExtOp)
    (ws : List ℕ) (hlen : ws.length = op.arity) :
    evalExtMajStep vals (op, ws) =
      evalCodeStep (Unbounded.extInterpretation majority) false (vals, (op, ws)) := by
  unfold evalExtMajStep evalCodeStep
  refine congrArg (fun b => vals ++ [b]) ?_
  rcases op with (_ | k | k) | k
  · have h1 : ws.length = 1 := hlen
    rcases ws with _ | ⟨w0, ws'⟩
    · simp at h1
    · simp only [Unbounded.ExtOp.toNat, ↓reduceIte, List.headD_cons, Fin.val_zero,
        List.getElem?_cons_zero, Option.elim_some, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_not]
  · change ws.length = k at hlen
    have htag0 : Unbounded.ExtOp.toNat (.ac (.and k)) ≠ 0 := by simp [Unbounded.ExtOp.toNat]
    have hmod : Unbounded.ExtOp.toNat (.ac (.and k)) % 3 = 1 := by simp [Unbounded.ExtOp.toNat]
    dsimp only
    rw [ite_eq_right htag0, ite_eq_left hmod, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_and, list_all_getD_eq_decide hlen]
  · change ws.length = k at hlen
    have htag0 : Unbounded.ExtOp.toNat (.ac (.or k)) ≠ 0 := by simp [Unbounded.ExtOp.toNat]
    have hmod1 : Unbounded.ExtOp.toNat (.ac (.or k)) % 3 ≠ 1 := by simp [Unbounded.ExtOp.toNat]
    have hmod2 : Unbounded.ExtOp.toNat (.ac (.or k)) % 3 = 2 := by simp [Unbounded.ExtOp.toNat]
    dsimp only
    rw [ite_eq_right htag0, ite_eq_right hmod1, ite_eq_left hmod2, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_or, list_any_getD_eq_decide hlen]
  · change ws.length = k at hlen
    have htag0 : Unbounded.ExtOp.toNat (.gate k) ≠ 0 := by simp [Unbounded.ExtOp.toNat]
    have hmod1 : Unbounded.ExtOp.toNat (.gate k) % 3 ≠ 1 := by simp [Unbounded.ExtOp.toNat]
    have hmod2 : Unbounded.ExtOp.toNat (.gate k) % 3 ≠ 2 := by simp [Unbounded.ExtOp.toNat]
    dsimp only
    rw [ite_eq_right htag0, ite_eq_right hmod1, ite_eq_right hmod2,
      Unbounded.extInterpretation_gate, majority, threshold_apply, hlen]
    have hcnt : (ws.countP fun w => vals.getD w false) =
        BitString.weight (fun a : Fin k => ws[a.val]?.elim false (vals.getD · false)) := by
      rw [List.countP_eq_card_filter_getElem, BitString.weight]
      refine Finset.card_equiv (finCongr hlen) fun a => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, finCongr_apply, Fin.val_cast,
        List.getElem?_eq_getElem a.isLt, Option.elim_some]
      rfl
    rw [hcnt]

private theorem computableInPolyTime_unboundedGateBits {σ : Signature} {encOp : σ.Op ↪ List Bool} :
    let encP := encProd (encList encBool) (Circuit.encGate encOp)
    ComputableInPolyTime (fun p : List Bool × (σ.Op × List ℕ) => p.1) encP (encList encBool) ∧
    ComputableInPolyTime (fun p : List Bool × (σ.Op × List ℕ) => p.2.2) encP (encList encNat) ∧
    ComputableInPolyTime
      (fun p : List Bool × (σ.Op × List ℕ) => !(p.1.getD (p.2.2.headD 0) false)) encP encBool ∧
    ComputableInPolyTime
      (fun p : List Bool × (σ.Op × List ℕ) => p.2.2.all fun w => p.1.getD w false) encP encBool ∧
    ComputableInPolyTime
      (fun p : List Bool × (σ.Op × List ℕ) => p.2.2.any fun w => p.1.getD w false) encP encBool ∧
    ComputableInPolyTime
      (fun q : (List Bool × (σ.Op × List ℕ)) × ℕ => q.1.1.getD q.2 false)
      (encProd encP encNat) encBool := by
  let encP := encProd (encList encBool) (Circuit.encGate encOp)
  have hvals : ComputableInPolyTime (fun p : List Bool × (σ.Op × List ℕ) => p.1)
      encP (encList encBool) := fst _ _
  have hws : ComputableInPolyTime (fun p : List Bool × (σ.Op × List ℕ) => p.2.2)
      encP (encList encNat) := (snd _ _).snd'
  have hread : ComputableInPolyTime
      (fun q : (List Bool × (σ.Op × List ℕ)) × ℕ => q.1.1.getD q.2 false)
      (encProd encP encNat) encBool :=
    listGetD_binary false (hvals.comp (fst _ _)) (snd _ _)
  exact ⟨hvals, hws,
    bool_not.comp (listGetD_binary false hvals
      ((headD (encA := encNat) (encL := encList encNat) 0).comp hws)),
    allWithInput hws hread, anyWithInput hws hread, hread⟩

private theorem computableInPolyTime_evalExtMajStep :
    ComputableInPolyTime
      (fun p : List Bool × (Unbounded.ExtOp × List ℕ) => evalExtMajStep p.1 p.2)
      (encProd (encList encBool) (Circuit.encGate Unbounded.encExtOp)) (encList encBool) := by
  obtain ⟨hvals, hws, hnot, hall, hany, hread⟩ :=
    computableInPolyTime_unboundedGateBits
      (σ := Unbounded.extSignature) (encOp := Unbounded.encExtOp)
  have htag := Unbounded.computableInPolyTime_extOp_toNat.comp
    (snd (encList encBool) (Circuit.encGate Unbounded.encExtOp)).fst'
  have hmaj := unary_le'
    ((unary_div_const 2).comp (unary_add' ((length_list encNat).comp hws) (const 1)))
    (countPWithInput
      (test := fun (p : List Bool × (Unbounded.ExtOp × List ℕ)) w => p.1.getD w false) hws hread)
  have hmod := unary_mod' htag (const 3)
  have hbit := ite_decide (decide_eq' htag (const 0)) hnot
    (ite_decide (decide_eq' hmod (const 1)) hall
      (ite_decide (decide_eq' hmod (const 2)) hany hmaj))
  exact (listAppend' hvals (cons' hbit (const []))).of_enc_eq fun _ => rfl

/-- Polynomial-time evaluation of an `Unbounded.extSignature` circuit under `majority` on a
computed bit list (padding/truncating inputs to arity). -/
theorem computableInPolyTime_evalExtMajorityCircuit {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → Σ n, Circuit Unbounded.extSignature n 1} {x : γ → List Bool}
    (hc : ComputableInPolyTime c encIn (Unbounded.encExtCircuit 1))
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime
      (fun a => (c a).2.eval (Unbounded.extInterpretation majority)
        (BitString.ofList (c a).1 (x a)) 0)
      encIn encBool :=
  computableInPolyTime_evalCircuit_of_step evalExtMajStep evalExtMajStep_eq_evalCodeStep
    computableInPolyTime_evalExtMajStep (fun vals g => by
      simp only [evalExtMajStep, encList_append, encList_cons, encList_nil, List.append_nil,
        List.length_append, length_delimit, encBool_apply, List.length_singleton]
      omega) hc hx

/-- Evaluate one well-formed `Unbounded.Op` (`AC⁰`) gate from wire trace `vals`. -/
private def evalAC0Step (vals : List Bool) (g : Unbounded.Op × List ℕ) : List Bool :=
  let tag := g.1.toNat
  let bit :=
    if tag = 0 then
      !(vals.getD (g.2.headD 0) false)
    else if tag % 2 = 1 then
      g.2.all fun w => vals.getD w false
    else
      g.2.any fun w => vals.getD w false
  vals ++ [bit]

private theorem evalAC0Step_eq_evalCodeStep (vals : List Bool) (op : Unbounded.Op)
    (ws : List ℕ) (hlen : ws.length = op.arity) :
    evalAC0Step vals (op, ws) =
      evalCodeStep Unbounded.interpretation false (vals, (op, ws)) := by
  unfold evalAC0Step evalCodeStep
  refine congrArg (fun b => vals ++ [b]) ?_
  rcases op with _ | k | k
  · have h1 : ws.length = 1 := hlen
    rcases ws with _ | ⟨w0, ws'⟩
    · simp at h1
    · simp only [Unbounded.Op.toNat, ↓reduceIte, List.headD_cons, Fin.val_zero,
        List.getElem?_cons_zero, Option.elim_some, Unbounded.interpretation_not]
  · change ws.length = k at hlen
    have htag0 : Unbounded.Op.toNat (.and k) ≠ 0 := by simp [Unbounded.Op.toNat]
    have hmod : Unbounded.Op.toNat (.and k) % 2 = 1 := by simp [Unbounded.Op.toNat]
    dsimp only
    rw [ite_eq_right htag0, ite_eq_left hmod, Unbounded.interpretation_and,
      list_all_getD_eq_decide hlen]
  · change ws.length = k at hlen
    have htag0 : Unbounded.Op.toNat (.or k) ≠ 0 := by simp [Unbounded.Op.toNat]
    have hmod1 : Unbounded.Op.toNat (.or k) % 2 ≠ 1 := by simp [Unbounded.Op.toNat]
    dsimp only
    rw [ite_eq_right htag0, ite_eq_right hmod1, Unbounded.interpretation_or,
      list_any_getD_eq_decide hlen]

private theorem computableInPolyTime_evalAC0Step :
    ComputableInPolyTime
      (fun p : List Bool × (Unbounded.Op × List ℕ) => evalAC0Step p.1 p.2)
      (encProd (encList encBool) (Circuit.encGate Unbounded.encOp)) (encList encBool) := by
  obtain ⟨hvals, _, hnot, hall, hany, _⟩ :=
    computableInPolyTime_unboundedGateBits (σ := Unbounded.signature) (encOp := Unbounded.encOp)
  have htag_op : ComputableInPolyTime Unbounded.Op.toNat Unbounded.encOp encUnary :=
    of_enc_eq (f := id) (id' (encIn := Unbounded.encOp)) fun _ => rfl
  have htag := htag_op.comp (snd (encList encBool) (Circuit.encGate Unbounded.encOp)).fst'
  have hbit := ite_decide (decide_eq' htag (const 0)) hnot
    (ite_decide (decide_eq' (unary_mod' htag (const 2)) (const 1)) hall hany)
  exact (listAppend' hvals (cons' hbit (const []))).of_enc_eq fun _ => rfl

/-- Polynomial-time evaluation of an `Unbounded.signature` (`AC⁰`) circuit on a computed bit list
(padding/truncating inputs to arity). -/
theorem computableInPolyTime_evalAC0Circuit {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → Σ n, Circuit Unbounded.signature n 1} {x : γ → List Bool}
    (hc : ComputableInPolyTime c encIn (Unbounded.encCircuit 1))
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime
      (fun a => (c a).2.eval Unbounded.interpretation (BitString.ofList (c a).1 (x a)) 0)
      encIn encBool :=
  computableInPolyTime_evalCircuit_of_step evalAC0Step evalAC0Step_eq_evalCodeStep
    computableInPolyTime_evalAC0Step (fun vals g => by
      simp only [evalAC0Step, encList_append, encList_cons, encList_nil, List.append_nil,
        List.length_append, length_delimit, encBool_apply, List.length_singleton]
      omega) hc hx

end UnboundedEvalPolyTime

/-! ### 3. Basis-Independent Combinatorial Reconstruction Core -/

section CombinatorialCore

/-- **Elementary Adleman majority amplification**: if for every `x ∈ S` (`#S ≤ 2 ^ K`), at most
`1 / 6` of the outcomes `ω : Ω` err on `x`, then some tuple of `4 * K + 3` outcomes makes
`strictMajority` exact on every `x ∈ S`. -/
private theorem exists_forall_strictMajority_eq {X Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (S : Finset X) (val : X → Ω → Bool) (target : X → Bool) {K : ℕ} (hS : #S ≤ 2 ^ K)
    (hbad : ∀ x ∈ S, 6 * #{ω : Ω | val x ω ≠ target x} ≤ Fintype.card Ω) :
    ∃ V : Fin (4 * K + 3) → Ω, ∀ x ∈ S,
      strictMajority (4 * K + 3) (fun i => val x (V i)) = target x := by
  classical
  set M := 4 * K + 3 with hM
  set R := 2 * K + 2 with hR
  set N := Fintype.card Ω with hN
  have hNpos : 0 < N := Fintype.card_pos
  have hsingle (x : X) (hx : x ∈ S) :
      6 ^ R * #{V : Fin M → Ω | strictMajority M (fun i => val x (V i)) ≠ target x} ≤
        2 ^ M * N ^ M := by
    set B : Finset Ω := {ω | val x ω ≠ target x}
    have hB : 6 * #B ≤ N := hbad x hx
    have hsub : ({V : Fin M → Ω | strictMajority M (fun i => val x (V i)) ≠ target x} :
        Finset (Fin M → Ω)) ⊆
        (powersetCard R (univ : Finset (Fin M))).biUnion fun I =>
          Fintype.piFinset fun i : Fin M => if i ∈ I then B else univ := by
      intro V hV
      rw [mem_filter] at hV
      have hne := le_card_ne_of_strictMajority_ne hV.2
      have hge : R ≤ #{i : Fin M | val x (V i) ≠ target x} := by omega
      obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq hge
      refine mem_biUnion.2 ⟨I, mem_powersetCard.2 ⟨subset_univ I, hIcard⟩,
        Fintype.mem_piFinset.2 fun i => ?_⟩
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceIte, B, mem_filter, mem_univ, true_and]
        exact (mem_filter.1 (hIsub hi)).2
      · simp only [hi, ↓reduceIte, mem_univ]
    have hcard_pi (I : Finset (Fin M)) (hI : #I = R) :
        #(Fintype.piFinset fun i : Fin M => if i ∈ I then B else univ) =
          #B ^ R * N ^ (M - R) := by
      rw [Fintype.card_piFinset]
      have hsplit := Finset.prod_mul_prod_compl I
        (fun i : Fin M => #(if i ∈ I then B else univ))
      rw [← hsplit]
      have h1 : ∏ i ∈ I, #(if i ∈ I then B else univ) = #B ^ R := by
        rw [Finset.prod_congr rfl fun i hi => by rw [ite_eq_left hi],
          Finset.prod_const, hI]
      have h2 : ∏ i ∈ Iᶜ, #(if i ∈ I then B else univ) = N ^ (M - R) := by
        rw [Finset.prod_congr rfl fun i hi => by
            have hni : i ∉ I := mem_compl.1 hi
            rw [ite_eq_right hni, card_univ, ← hN],
          Finset.prod_const, card_compl, Fintype.card_fin, hI]
      rw [h1, h2]
    have htot : #{V : Fin M → Ω | strictMajority M (fun i => val x (V i)) ≠ target x} ≤
        M.choose R * (#B ^ R * N ^ (M - R)) := by
      calc _ ≤ ∑ I ∈ powersetCard R (univ : Finset (Fin M)),
            #(Fintype.piFinset fun i : Fin M => if i ∈ I then B else univ) :=
            (card_le_card hsub).trans card_biUnion_le
        _ = ∑ _I ∈ powersetCard R (univ : Finset (Fin M)), (#B ^ R * N ^ (M - R)) :=
            sum_congr rfl fun I hI => hcard_pi I (mem_powersetCard.1 hI).2
        _ = M.choose R * (#B ^ R * N ^ (M - R)) := by
            rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
    have h6R : 6 ^ R * #B ^ R ≤ N ^ R := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hB R
    calc 6 ^ R * #{V : Fin M → Ω | strictMajority M (fun i => val x (V i)) ≠ target x}
        ≤ 6 ^ R * (M.choose R * (#B ^ R * N ^ (M - R))) := Nat.mul_le_mul_left _ htot
      _ = M.choose R * ((6 ^ R * #B ^ R) * N ^ (M - R)) := by ring
      _ ≤ 2 ^ M * (N ^ R * N ^ (M - R)) :=
          Nat.mul_le_mul (Nat.choose_le_two_pow M R) (Nat.mul_le_mul_right _ h6R)
      _ = 2 ^ M * N ^ M := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  by_contra hnone
  push Not at hnone
  have hcover : (univ : Finset (Fin M → Ω)) ⊆
      S.biUnion fun x => {V : Fin M → Ω | strictMajority M (fun i => val x (V i)) ≠ target x} := by
    intro V _
    obtain ⟨x, hx, hne⟩ := hnone V
    exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ _, hne⟩⟩
  have hsum : 6 ^ R * N ^ M ≤ #S * (2 ^ M * N ^ M) := by
    have hcov := (card_le_card hcover).trans card_biUnion_le
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hcov
    calc 6 ^ R * N ^ M
        ≤ 6 ^ R * ∑ x ∈ S, #{V : Fin M → Ω | strictMajority M (fun i => val x (V i)) ≠ target x} :=
          Nat.mul_le_mul_left _ hcov
      _ = ∑ x ∈ S, 6 ^ R * #{V : Fin M → Ω | strictMajority M (fun i => val x (V i)) ≠ target x} :=
          mul_sum _ _ _
      _ ≤ ∑ _x ∈ S, (2 ^ M * N ^ M) := sum_le_sum hsingle
      _ = #S * (2 ^ M * N ^ M) := by rw [sum_const, smul_eq_mul]
  have hstrict : 2 ^ K * 2 ^ M < 6 ^ R := by
    have hpow : 2 ^ K * 2 ^ M = 8 * 32 ^ K := by
      rw [hM, ← pow_add, show K + (4 * K + 3) = 3 + 5 * K by ring, pow_add, pow_mul]; norm_num
    have h6 : 6 ^ R = 36 * 36 ^ K := by
      rw [hR, show 2 * K + 2 = 2 + 2 * K by ring, pow_add, pow_mul]; norm_num
    have h32 : 32 ^ K ≤ 36 ^ K := Nat.pow_le_pow_left (by decide) K
    have h32p : 1 ≤ 36 ^ K := Nat.one_le_pow _ _ (by decide)
    omega
  have hlt : #S * (2 ^ M * N ^ M) < 6 ^ R * N ^ M := by
    calc #S * (2 ^ M * N ^ M) ≤ 2 ^ K * (2 ^ M * N ^ M) :=
          Nat.mul_le_mul_right _ hS
      _ = (2 ^ K * 2 ^ M) * N ^ M := by ring
      _ < 6 ^ R * N ^ M := Nat.mul_lt_mul_of_pos_right hstrict (Nat.pow_pos hNpos)
  omega

/-- Standard basis bit vector with a single `true` at coordinate `j`. -/
private def singleBit {w : ℕ} (j : Fin w) : BitString w :=
  fun l => decide (l = j)

private theorem dotProduct_xor_singleBit {w : ℕ} (a s : BitString w) (j : Fin w) :
    ((a ⬝ᵥ s) ^^ (a ⬝ᵥ fun l => s l ^^ singleBit j l)) = a j := by
  change (a ⬝ᵥ s) + (a ⬝ᵥ fun l => s l + singleBit j l) = a j
  simp only [dotProduct, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single j]
  · simp only [singleBit, decide_true]
    cases a j <;> cases s j <;> decide
  · intro l _ hl
    simp only [singleBit, hl, decide_false]
    cases a l <;> cases s l <;> decide
  · intro h; exact absurd (mem_univ j) h

/-- **Hadamard self-correction by mask averaging**: if `C₂` errs on at most a `δ` fraction of
`BitString (u * w + w)` against `hardnessEncode`-style inner product `equivBits (Q x) ⬝ s`, then
some single fixed mask `s₀ : BitString w` yields `C₁(x)_j = C₂(x, s₀) ^^ C₂(x, s₀ ⊕ e_j)` erring on
at most a `2 * w * δ` fraction of `Fin u → BinaryField w`. -/
private theorem exists_mask_card_hadamardDecode_ne_le {u w : ℕ} (hw : w ≠ 0)
    (Q : (Fin u → BinaryField w) → BinaryField w) (C₂ : BooleanFunction (u * w + w))
    {δ : ℝ} (herr : (#{y : BitString (u * w + w) |
      C₂ y ≠ BinaryField.equivBits hw
        (Q ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm
          fun i => y (Fin.castAdd w i))) ⬝ᵥ fun j => y (Fin.natAdd (u * w) j)} : ℝ) ≤
      δ * 2 ^ (u * w + w)) :
    ∃ s₀ : BitString w,
      (#{x : Fin u → BinaryField w |
        (BinaryField.equivBits hw).symm (fun j =>
          C₂ (Fin.append (BitString.pointBits (BinaryField.equivBits hw).toEquiv x) s₀) ^^
          C₂ (Fin.append (BitString.pointBits (BinaryField.equivBits hw).toEquiv x)
            fun l => s₀ l ^^ singleBit j l)) ≠ Q x} : ℝ) ≤
      2 * w * δ * (Fintype.card (Fin u → BinaryField w) : ℝ) := by
  classical
  let enc := (BinaryField.equivBits hw).toEquiv
  let E : (Fin u → BinaryField w) → BitString w → Prop := fun x s =>
    C₂ (Fin.append (BitString.pointBits enc x) s) ≠ enc (Q x) ⬝ᵥ s
  let dec : BitString w → (Fin u → BinaryField w) → BinaryField w := fun s x =>
    enc.symm fun j =>
      C₂ (Fin.append (BitString.pointBits enc x) s) ^^
      C₂ (Fin.append (BitString.pointBits enc x) fun l => s l ^^ singleBit j l)
  have hE_card : #{p : (Fin u → BinaryField w) × BitString w | E p.1 p.2} =
      #{y : BitString (u * w + w) |
        C₂ y ≠ enc (Q ((BitString.pointEquiv enc).symm fun i => y (Fin.castAdd w i))) ⬝ᵥ
          fun j => y (Fin.natAdd (u * w) j)} := by
    let e : (Fin u → BinaryField w) × BitString w ≃ BitString (u * w + w) :=
      (Equiv.prodCongr (BitString.pointEquiv enc) (Equiv.refl _)).trans (Fin.appendEquiv (u * w) w)
    refine Finset.card_equiv e fun ⟨x, s⟩ => ?_
    simp only [mem_filter, mem_univ, true_and, e, E, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right,
      Equiv.symm_apply_apply]
    rfl
  have hsum_le :
      ∑ s : BitString w, #{x : Fin u → BinaryField w | dec s x ≠ Q x} ≤
        2 * w * #{p : (Fin u → BinaryField w) × BitString w | E p.1 p.2} := by
    have hpt (s : BitString w) :
        #{x : Fin u → BinaryField w | dec s x ≠ Q x} ≤
          ∑ j : Fin w, (#{x | E x s} + #{x | E x fun l => s l ^^ singleBit j l}) := by
      have hsub : ({x : Fin u → BinaryField w | dec s x ≠ Q x} :
          Finset (Fin u → BinaryField w)) ⊆
          univ.biUnion fun j : Fin w =>
            ({x | E x s} : Finset (Fin u → BinaryField w)) ∪
              ({x | E x fun l => s l ^^ singleBit j l} : Finset (Fin u → BinaryField w)) := by
        intro x hx
        rw [mem_filter] at hx
        by_contra hnot
        simp only [mem_biUnion, mem_univ, true_and, mem_union, mem_filter, not_exists, not_or,
          E, not_not] at hnot
        refine hx.2 ?_
        apply enc.injective
        simp only [dec, Equiv.apply_symm_apply]
        funext j
        rw [(hnot j).1, (hnot j).2, dotProduct_xor_singleBit]
      exact (card_le_card hsub).trans
        (card_biUnion_le.trans (sum_le_sum fun j _ => card_union_le _ _))
    calc ∑ s : BitString w, #{x | dec s x ≠ Q x}
        ≤ ∑ s : BitString w, ∑ j : Fin w,
            (#{x | E x s} + #{x | E x fun l => s l ^^ singleBit j l}) := sum_le_sum fun s _ => hpt s
      _ = ∑ j : Fin w, (∑ s : BitString w, #{x | E x s} +
            ∑ s : BitString w, #{x | E x fun l => s l ^^ singleBit j l}) := by
          rw [sum_comm]; exact sum_congr rfl fun j _ => sum_add_distrib
      _ = ∑ _j : Fin w, (2 * #{p : (Fin u → BinaryField w) × BitString w | E p.1 p.2}) := by
          refine sum_congr rfl fun j _ => ?_
          have h1 : ∑ s : BitString w, #{x | E x s} =
              #{p : (Fin u → BinaryField w) × BitString w | E p.1 p.2} := by
            rw [card_filter, Fintype.sum_prod_type_right]
            exact sum_congr rfl fun s _ => (card_filter (fun x => E x s) univ)
          let flip : BitString w ≃ BitString w :=
            { toFun := fun s l => s l ^^ singleBit j l
              invFun := fun s l => s l ^^ singleBit j l
              left_inv := fun s => funext fun l => by
                dsimp only; cases s l <;> cases singleBit j l <;> decide
              right_inv := fun s => funext fun l => by
                dsimp only; cases s l <;> cases singleBit j l <;> decide }
          have h2 : ∑ s : BitString w, #{x | E x fun l => s l ^^ singleBit j l} =
              ∑ s : BitString w, #{x | E x s} :=
            Fintype.sum_equiv flip (fun s => #{x | E x (flip s)}) (fun s => #{x | E x s})
              fun _ => rfl
          rw [h2, h1, two_mul]
      _ = 2 * w * #{p : (Fin u → BinaryField w) × BitString w | E p.1 p.2} := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hcard_dom : (Fintype.card (Fin u → BinaryField w) : ℝ) = (2 : ℝ) ^ (u * w) := by
    rw [Fintype.card_fun, Fintype.card_fin, BinaryField.card hw]
    push_cast; rw [← pow_mul, mul_comm]
  have hsum_R : ∑ s : BitString w, (#{x | dec s x ≠ Q x} : ℝ) ≤
      (2 * w * δ * (Fintype.card (Fin u → BinaryField w) : ℝ)) *
        (Fintype.card (BitString w) : ℝ) := by
    have hcast : (∑ s : BitString w, (#{x | dec s x ≠ Q x} : ℝ)) ≤
        (2 * w : ℝ) * (#{p : (Fin u → BinaryField w) × BitString w | E p.1 p.2} : ℝ) := by
      exact_mod_cast hsum_le
    rw [hE_card] at hcast
    rw [hcard_dom, BitString.card]
    calc _ ≤ (2 * w : ℝ) * (δ * 2 ^ (u * w + w)) :=
          hcast.trans (mul_le_mul_of_nonneg_left herr (by positivity))
      _ = (2 * w * δ * 2 ^ (u * w)) * ((2 ^ w : ℕ) : ℝ) := by
          push_cast; rw [pow_add]; ring
  have hpos : (0 : ℝ) < Fintype.card (BitString w) := by positivity
  by_contra hno
  push Not at hno
  have hlt : (2 * w * δ * (Fintype.card (Fin u → BinaryField w) : ℝ)) *
      (Fintype.card (BitString w) : ℝ) < ∑ s : BitString w, (#{x | dec s x ≠ Q x} : ℝ) := by
    calc _ = ∑ _s : BitString w, (2 * w * δ * (Fintype.card (Fin u → BinaryField w) : ℝ)) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
      _ < ∑ s : BitString w, (#{x | dec s x ≠ Q x} : ℝ) :=
          sum_lt_sum_of_nonempty univ_nonempty fun s _ => hno s
  linarith

/-- Characteristic-2 `𝔽₂`-linear mask extracting bit `0` of `λ * y` in `BinaryField w`. -/
private noncomputable def lagrangeMask {w : ℕ} (hw : w ≠ 0) (lam : BinaryField w) : BitString w :=
  fun l => BinaryField.equivBits hw (lam * BinaryField.basis hw l) ⟨0, Nat.pos_of_ne_zero hw⟩

private theorem equivBits_zero_bit_ite_one {w : ℕ} (hw : w ≠ 0) (b : Bool) :
    BinaryField.equivBits hw (if b then (1 : BinaryField w) else 0) ⟨0, Nat.pos_of_ne_zero hw⟩ =
      b := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, map_zero]; rfl
  · simp only [↓reduceIte]
    have h1 : (1 : BinaryField w) = AdjoinRoot.mk (leastIrreducible w) 1 := (map_one _).symm
    rw [h1, BinaryField.equivBits_mk hw (by simp [Nat.pos_of_ne_zero hw])]
    simp only [Polynomial.coeff_one, ↓reduceIte, map_one]
    rfl

private theorem equivBits_mul_zero_eq_sum {w : ℕ} (hw : w ≠ 0) (lam y : BinaryField w) :
    BinaryField.equivBits hw (lam * y) ⟨0, Nat.pos_of_ne_zero hw⟩ =
      ∑ l : Fin w, (BinaryField.equivBits hw y l && lagrangeMask hw lam l) := by
  have hy : y =
      ∑ l : Fin w, bitEquiv.symm (BinaryField.equivBits hw y l) • BinaryField.basis hw l := by
    simpa only [AddEquiv.symm_apply_apply] using
      BinaryField.equivBits_symm_apply hw (BinaryField.equivBits hw y)
  conv_lhs => rw [hy, mul_sum]
  rw [map_sum]
  change (∑ l : Fin w, BinaryField.equivBits hw
      (lam * (bitEquiv.symm (BinaryField.equivBits hw y l) • BinaryField.basis hw l)))
      ⟨0, Nat.pos_of_ne_zero hw⟩ = _
  rw [Finset.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  cases hyl : BinaryField.equivBits hw y l
  · simp only [BitString.bitEquiv_symm_false, zero_smul, mul_zero, map_zero, Bool.false_and]
    rfl
  · simp only [BitString.bitEquiv_symm_true, one_smul, Bool.true_and, lagrangeMask]

/-- Bit `0` of `lagrangeDecode ν C₁ x v` over `BinaryField w` is the parity of the mask-selected
bits of `C₁ (x + ν j • v)`. -/
private theorem equivBits_lagrangeDecode_zero_eq_parity {u w D : ℕ} (hw : w ≠ 0)
    (ν : Fin (D + 1) ↪ BinaryField w) (C₁ : (Fin u → BinaryField w) → BinaryField w)
    (x v : Fin u → BinaryField w) :
    BinaryField.equivBits hw (lagrangeDecode ν C₁ x v) ⟨0, Nat.pos_of_ne_zero hw⟩ =
      parityOn {jl : Fin (D + 1) × Fin w | lagrangeMask hw (lagrangeWeight ν jl.1) jl.2 = true}
        fun jl => BinaryField.equivBits hw (C₁ (x + ν jl.1 • v)) jl.2 := by
  rw [lagrangeDecode, map_sum]
  change (∑ i : Fin (D + 1), BinaryField.equivBits hw
      (lagrangeWeight ν i * C₁ (x + ν i • v))) ⟨0, Nat.pos_of_ne_zero hw⟩ = _
  rw [Finset.sum_apply, parityOn_eq_sum]
  simp_rw [equivBits_mul_zero_eq_sum hw]
  rw [← Fintype.sum_prod_type', sum_filter]
  refine sum_congr rfl fun jl _ => ?_
  cases lagrangeMask hw (lagrangeWeight ν jl.1) jl.2
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [Bool.and_true, ↓reduceIte]

/-- **Predicate-parametric Impagliazzo hard-core boosting** ([Impagliazzo1995]): if no dense
measure is hard for `f` against an arbitrary family `Adm` of Boolean functions, then some
`strictMajority` of fewer than `T` functions in `Adm` agrees with `f` on more than `(1 - δ) 2 ^ n`
inputs. -/
private theorem exists_abstract_hardCore_or_strictMajority {n T : ℕ}
    (f : BooleanFunction n) (Adm : BooleanFunction n → Prop) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hT : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * T) :
    (∃ M : BitString n → ℝ,
      (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) ∧
      δ * 2 ^ n ≤ ∑ x, M x ∧
      ∀ g, Adm g → ∑ x with g x = f x, M x ≤ (1 / 2 + ε) * ∑ x, M x) ∨
    (∃ (j : ℕ) (gs : Fin j → BooleanFunction n),
      j < T ∧ (∀ l, Adm (gs l)) ∧
      (#{x | strictMajority j (fun l => gs l x) ≠ f x} : ℝ) < δ * 2 ^ n) := by
  by_cases hG : ∃ (j : ℕ) (gs : Fin j → BooleanFunction n),
      j < T ∧ (∀ l, Adm (gs l)) ∧
      (#{x | strictMajority j (fun l => gs l x) ≠ f x} : ℝ) < δ * 2 ^ n
  · exact Or.inr hG
  · left
    push Not at hG
    refine exists_hardCoreMeasure_of_strictMajority_closed (Small := Adm)
      (Large := fun h => ∃ (j : ℕ) (gs : Fin j → BooleanFunction n),
        j < T ∧ (∀ l, Adm (gs l)) ∧ h = fun x => strictMajority j fun l => gs l x)
      hδ hε hT (fun j _ hj gs hgs => ⟨j, gs, hj, hgs, rfl⟩) ?_
    rintro _ ⟨j, gs, hj, hgs, rfl⟩
    have hne := hG j gs hj hgs
    have hsplit := card_filter_add_card_filter_not (s := univ)
      fun x : BitString n => strictMajority j (fun l => gs l x) = f x
    simp only [card_univ, BitString.card] at hsplit
    have hsplit' : (#{x | strictMajority j (fun l => gs l x) = f x} : ℝ) +
        #{x | strictMajority j (fun l => gs l x) ≠ f x} = 2 ^ n := by
      exact_mod_cast hsplit
    have h2pos : (0 : ℝ) < 2 ^ n := by positivity
    rw [div_le_iff₀ h2pos]
    linarith

/-- **Basis-independent depth-preserving Yao XOR reconstruction**: if `C₃` agrees with
`xorPower g₀ t` on more than a `1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ t` fraction of inputs, and
`1 ≤ 3 * ε ^ 2 * δ ^ 2 * T`, then some `strictMajority` of `j < T` single-block restrictions
(optionally negated) of `C₃` errs on fewer than a `δ` fraction of inputs of `g₀`. -/
private theorem exists_strictMajority_singleBlock_err_lt {n₀ t T : ℕ}
    (g₀ : BooleanFunction n₀) (C₃ : BooleanFunction (t * n₀)) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hT : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * T)
    (hagree : (1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ t) * 2 ^ (t * n₀) <
      (#{x | C₃ x = xorPower g₀ t x} : ℝ)) :
    ∃ (j : ℕ) (idx : Fin j → Fin t) (fill : Fin j → Fin t → BitString n₀) (flip : Fin j → Bool),
      j < T ∧
      (#{y : BitString n₀ |
        strictMajority j (fun l =>
          C₃ (BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y)) ^^ flip l) ≠
          g₀ y} : ℝ) < δ * 2 ^ n₀ := by
  let Adm : BooleanFunction n₀ → Prop := fun h =>
    ∃ (i : Fin t) (fill : Fin t → BitString n₀) (b : Bool),
      h = fun y => C₃ (BitString.blocksEquiv.symm (Function.update fill i y)) ^^ b
  rcases exists_abstract_hardCore_or_strictMajority g₀ Adm hδ hε hT with
    ⟨M, hM_Icc, hM_dense, hM_hard⟩ | ⟨j, gs, hjT, hgsAdm, hfew⟩
  · exfalso
    let G : (Fin t → BitString n₀) → Bool := fun v => C₃ (BitString.blocksEquiv.symm v)
    have hcard : #{x | C₃ x = xorPower g₀ t x} = #{v | G v = ∑ i, g₀ (v i)} :=
      card_equiv BitString.blocksEquiv fun x => by
        simp only [mem_filter, mem_univ, true_and, G, Equiv.symm_apply_apply, xorPower_apply]; rfl
    have hbound := card_eq_sum_le g₀ hM_Icc t G fun i v b =>
      hM_hard _ ⟨i, v, b, rfl⟩
    rw [← hcard, BitString.card] at hbound
    push_cast at hbound
    have hM_le : ∑ y : BitString n₀, M y ≤ 2 ^ n₀ := by
      calc ∑ y, M y ≤ ∑ _y : BitString n₀, (1 : ℝ) := sum_le_sum fun y _ => (hM_Icc y).2
        _ = 2 ^ n₀ := by simp
    have hpow : ((2 : ℝ) ^ n₀ - ∑ y, M y) ^ t ≤ ((1 - δ) * 2 ^ n₀) ^ t :=
      pow_le_pow_left₀ (sub_nonneg.2 hM_le) (by linarith) t
    have h2eq : (2 : ℝ) ^ (t * n₀) = ((2 : ℝ) ^ n₀) ^ t := by rw [mul_comm, pow_mul]
    have hle : (#{x | C₃ x = xorPower g₀ t x} : ℝ) ≤
        (1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ t) * 2 ^ (t * n₀) := by
      rw [h2eq]
      calc (#{x | C₃ x = xorPower g₀ t x} : ℝ)
          ≤ (1 / 2 + ε) * ((2 : ℝ) ^ n₀) ^ t +
              (1 / 2 - ε) * ((2 : ℝ) ^ n₀ - ∑ y, M y) ^ t := hbound
        _ ≤ (1 / 2 + ε) * ((2 : ℝ) ^ n₀) ^ t +
              (1 / 2 - ε) * ((1 - δ) * 2 ^ n₀) ^ t := by
            linarith [mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ 1 / 2 - ε)]
        _ = (1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ t) * ((2 : ℝ) ^ n₀) ^ t := by
            rw [mul_pow]; ring
    linarith
  · choose idx fill flip hgs_eq using hgsAdm
    refine ⟨j, idx, fill, flip, hjT, ?_⟩
    have heq : ∀ y : BitString n₀,
        (strictMajority j fun l =>
          C₃ (BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y)) ^^ flip l) =
        (strictMajority j fun l => gs l y) := fun y =>
      congrArg (strictMajority j) (funext fun l => (congrFun (hgs_eq l) y).symm)
    have hcard : #{y : BitString n₀ |
        strictMajority j (fun l =>
          C₃ (BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y)) ^^ flip l) ≠
          g₀ y} = #{y : BitString n₀ | strictMajority j (fun l => gs l y) ≠ g₀ y} :=
      congrArg Finset.card (filter_congr fun y _ => by rw [heq y])
    rw [hcard]; exact hfew

/-- Elementary exponential decay: `(1 - 1 / N) ^ (N * L) ≤ (1 / 2) ^ L` for `N ≥ 1`. -/
private theorem one_sub_inv_pow_mul_le {N L : ℕ} (hN : 1 ≤ N) :
    (1 - (1 : ℝ) / N) ^ (N * L) ≤ (1 / 2 : ℝ) ^ L := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hbase_nn : 0 ≤ (1 : ℝ) - 1 / N := by
    rw [sub_nonneg, div_le_one hNpos]; exact_mod_cast hN
  have hexp : (1 - (1 : ℝ) / N) ^ N ≤ 1 / 2 := by
    have h1 : 1 - (1 : ℝ) / N ≤ Real.exp (-(1 / (N : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (N : ℝ)))]
    have h2 : (1 - (1 : ℝ) / N) ^ N ≤ (Real.exp (-(1 / (N : ℝ)))) ^ N :=
      pow_le_pow_left₀ hbase_nn h1 N
    rw [← Real.exp_natCast_mul] at h2
    have hmul : (N : ℝ) * -(1 / (N : ℝ)) = -1 := by field_simp
    rw [hmul, Real.exp_neg] at h2
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) he2
    exact h2.trans hinv
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hbase_nn N) hexp L

/-- Arithmetic check that the BFNW repetition count `t` beats `1 / (24 * m)` error. -/
private theorem bfnw_xor_gap_lt {Nδ m : ℕ} (hNδ : 1 ≤ Nδ) (hm : 1 ≤ m) :
    (1 : ℝ) / 2 + 1 / (24 * m) +
      (1 / 2 - 1 / (24 * m)) * (1 - 1 / (Nδ : ℝ)) ^ (Nδ * (Nat.log 2 (24 * m) + 2)) <
    1 / 2 + 1 / (12 * m) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hdecay := one_sub_inv_pow_mul_le (N := Nδ) (L := Nat.log 2 (24 * m) + 2) hNδ
  have hpow : 24 * m < 2 ^ (Nat.log 2 (24 * m) + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have hpow2 : 48 * m < 2 ^ (Nat.log 2 (24 * m) + 2) := by
    rw [pow_succ]; omega
  have hinv : (1 / 2 : ℝ) ^ (Nat.log 2 (24 * m) + 2) < 1 / (48 * m) := by
    rw [one_div_pow, one_div_lt_one_div (by positivity) (by positivity)]
    exact_mod_cast hpow2
  have hprod : (1 / 2 - 1 / (24 * (m : ℝ))) *
      (1 - 1 / (Nδ : ℝ)) ^ (Nδ * (Nat.log 2 (24 * m) + 2)) < 1 / (24 * m) := by
    have hpos_coeff : (0 : ℝ) < 1 / 2 - 1 / (24 * m) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : 1 / (24 * (m : ℝ)) ≤ 1 / 24 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
      linarith
    have hlt : (1 - 1 / (Nδ : ℝ)) ^ (Nδ * (Nat.log 2 (24 * m) + 2)) < 1 / (48 * m) :=
      hdecay.trans_lt hinv
    have h1 : (1 / 2 - 1 / (24 * (m : ℝ))) *
        (1 - 1 / (Nδ : ℝ)) ^ (Nδ * (Nat.log 2 (24 * m) + 2)) <
        (1 / 2) * (1 / (48 * m)) := by
      calc _ < (1 / 2 - 1 / (24 * (m : ℝ))) * (1 / (48 * m)) :=
            mul_lt_mul_of_pos_left hlt hpos_coeff
        _ ≤ (1 / 2) * (1 / (48 * m)) :=
            mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) < 1 / (24 * m) by positivity])
              (by positivity)
    have h2 : (1 / 2 : ℝ) * (1 / (48 * m)) < 1 / (24 * m) := by
      field_simp; linarith
    exact h1.trans h2
  have h12 : (1 : ℝ) / (24 * m) + 1 / (24 * m) = 1 / (12 * m) := by ring
  linarith

end CombinatorialCore

/-! ### 4. BFNW Schedule Parameters and Depth-Preserving Circuit Realizations -/

section BFNWParams

/-- Canonical BFNW parameters for a target slice length `K ≥ 1` and generator output length
`m ≥ 1`. -/
private def bfnwB (K : ℕ) : ℕ := Nat.clog 2 (K + 3)
/-- BFNW low-degree extension variable count `⌈K / b⌉`. -/
private def bfnwU (K : ℕ) : ℕ := K / bfnwB K + 1
/-- BFNW total polynomial degree `u * (2 ^ b - 1)`. -/
private def bfnwD (K : ℕ) : ℕ := bfnwU K * (2 ^ bfnwB K - 1)
/-- BFNW binary field bit-width `⌈log₂(D + 2)⌉`. -/
private def bfnwW (K : ℕ) : ℕ := Nat.clog 2 (bfnwD K + 2)
/-- BFNW single-block Hadamard-LDE input length `u * w + w`. -/
private def bfnwN0 (K : ℕ) : ℕ := bfnwU K * bfnwW K + bfnwW K
/-- BFNW XOR-power repetition count. -/
private def bfnwT (K m : ℕ) : ℕ := 12 * bfnwW K * (bfnwD K + 1) * (Nat.log 2 (24 * m) + 2)
/-- BFNW amplified hard function input length `t * n₀`. -/
private def bfnwNg (K m : ℕ) : ℕ := bfnwT K m * bfnwN0 K
/-- BFNW Nisan–Wigderson design overlap parameter `⌊log₂ m⌋ + 1`. -/
private def bfnwA (m : ℕ) : ℕ := Nat.log 2 m + 1
/-- BFNW Nisan–Wigderson seed length `10 * ng ^ 2 + 1`. -/
private def bfnwSeed (K m : ℕ) : ℕ := 10 * bfnwNg K m ^ 2 + 1

private theorem bfnwB_ge_two (K : ℕ) : 2 ≤ bfnwB K := by
  have h1 : 1 < bfnwB K := by
    dsimp only [bfnwB]
    have h2 : 2 ^ 1 < K + 3 := by rw [pow_one]; omega
    exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 h2
  omega

private theorem bfnwB_le_two_mul (K : ℕ) : 2 ^ bfnwB K ≤ 2 * (K + 3) := by
  have h : bfnwB K ≤ Nat.log 2 (K + 3) + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two (K + 3)).le
  calc 2 ^ bfnwB K ≤ 2 ^ (Nat.log 2 (K + 3) + 1) := Nat.pow_le_pow_right Nat.two_pos h
    _ = 2 * 2 ^ Nat.log 2 (K + 3) := by rw [pow_succ']
    _ ≤ 2 * (K + 3) := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

private theorem bfnw_K_le_ub (K : ℕ) : K ≤ bfnwU K * bfnwB K := by
  dsimp only [bfnwU]
  rw [Nat.add_mul, one_mul]
  have hb := bfnwB_ge_two K
  have := Nat.lt_div_mul_add (a := K) (b := bfnwB K) (by omega)
  omega

private theorem bfnwU_pos (K : ℕ) : 1 ≤ bfnwU K := Nat.succ_pos _

private theorem bfnwD_pos (K : ℕ) : 1 ≤ bfnwD K := by
  dsimp only [bfnwD]
  have hb := bfnwB_ge_two K
  have h2b : 4 ≤ 2 ^ bfnwB K :=
    (show 4 = 2 ^ 2 from rfl) ▸ Nat.pow_le_pow_right Nat.two_pos hb
  exact Nat.mul_pos (bfnwU_pos K) (by omega)

private theorem bfnwB_le_bfnwW (K : ℕ) : bfnwB K ≤ bfnwW K := by
  have hu : 1 ≤ bfnwU K := bfnwU_pos K
  have h2b : 4 ≤ 2 ^ bfnwB K :=
    (show 4 = 2 ^ 2 from rfl) ▸ Nat.pow_le_pow_right Nat.two_pos (bfnwB_ge_two K)
  have hle : 2 ^ bfnwB K ≤ bfnwD K + 2 := by
    have : 2 ^ bfnwB K - 1 ≤ bfnwD K := Nat.le_mul_of_pos_left _ hu
    omega
  calc bfnwB K = Nat.clog 2 (2 ^ bfnwB K) := (Nat.clog_pow 2 (bfnwB K) Nat.one_lt_two).symm
    _ ≤ Nat.clog 2 (bfnwD K + 2) := Nat.clog_mono_right 2 hle

private theorem bfnwW_ge_two (K : ℕ) : 2 ≤ bfnwW K :=
  (bfnwB_ge_two K).trans (bfnwB_le_bfnwW K)

private theorem bfnwD_add_two_le_two_pow_w (K : ℕ) : bfnwD K + 2 ≤ 2 ^ bfnwW K :=
  Nat.le_pow_clog Nat.one_lt_two _

private theorem bfnwA_lt_bfnwNg (K m : ℕ) : bfnwA m < bfnwNg K m := by
  have hw := bfnwW_ge_two K
  have hd := bfnwD_pos K
  have hu := bfnwU_pos K
  have hn0 : 4 ≤ bfnwN0 K := by dsimp only [bfnwN0]; nlinarith
  have hlog : Nat.log 2 m ≤ Nat.log 2 (24 * m) := Nat.log_mono_right (by omega)
  have ht : 48 * (Nat.log 2 (24 * m) + 2) ≤ bfnwT K m := by
    dsimp only [bfnwT]
    have : 48 ≤ 12 * bfnwW K * (bfnwD K + 1) := by nlinarith
    exact Nat.mul_le_mul_right _ this
  dsimp only [bfnwA, bfnwNg]
  nlinarith

private theorem bfnw_greedy_length_ge (K m : ℕ) :
    m ≤ (greedyMasks (bfnwSeed K m) (bfnwNg K m) (bfnwA m)).length := by
  have ha1 : 1 ≤ bfnwA m := Nat.succ_pos _
  have han : bfnwA m < bfnwNg K m := bfnwA_lt_bfnwNg K m
  have hℓ : 10 * bfnwNg K m ^ 2 < bfnwSeed K m * bfnwA m := by
    have h1 : 10 * bfnwNg K m ^ 2 < bfnwSeed K m := Nat.lt_succ_self _
    exact h1.trans_le (Nat.le_mul_of_pos_right _ ha1)
  have hm_le : m ≤ 2 ^ (bfnwA m + 1) :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two m).le.trans
      (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _))
  exact hm_le.trans (two_pow_succ_le_length_greedyMasks han hℓ)

/-- The padded slice of `f : BooleanFunction K` onto `bfnwU K * bfnwB K` bits. -/
private def padSlice (K : ℕ) (f : BooleanFunction K) : BooleanFunction (bfnwU K * bfnwB K) :=
  fun z => f fun i => z (Fin.castLE (bfnw_K_le_ub K) i)

/-- The BFNW hard function `g = xorPower (hardnessEncode (padSlice K f)) t` on `bfnwNg K m` bits. -/
private noncomputable def bfnwHardFn (K m : ℕ) (f : BooleanFunction K) :
    BooleanFunction (bfnwNg K m) :=
  let hw : bfnwW K ≠ 0 := by have := bfnwW_ge_two K; omega
  let g₀ : BooleanFunction (bfnwN0 K) :=
    hardnessEncode (BinaryField.equivBits hw).toEquiv
      (BinaryField.embed hw (bfnwB_le_bfnwW K)) (padSlice K f)
  xorPower g₀ (bfnwT K m)

/-- Polynomial upper bounds on the BFNW parameters in terms of `(K, m)`. -/
private theorem bfnw_param_poly_bounds (K m : ℕ) :
    bfnwB K ≤ K + 2 ∧
    bfnwU K ≤ K + 1 ∧
    bfnwD K ≤ 2 * (K + 2) ^ 2 ∧
    bfnwW K ≤ 4 * (Nat.log 2 (K + 2) + 1) ∧
    bfnwN0 K ≤ 4 * (K + 2) ^ 2 ∧
    bfnwT K m ≤ 144 * (K + 2) ^ 3 * (Nat.log 2 (24 * m) + 2) ∧
    bfnwNg K m ≤ 576 * (K + 2) ^ 5 * (Nat.log 2 (24 * m) + 2) := by
  have hb_le : bfnwB K ≤ K + 2 := by
    refine Nat.clog_le_of_le_pow ?_
    induction K with
    | zero => decide
    | succ k ih => rw [pow_succ']; omega
  have hu_le : bfnwU K ≤ K + 1 := by
    dsimp only [bfnwU]; have := Nat.div_le_self K (bfnwB K); omega
  have h2b := bfnwB_le_two_mul K
  have hD_le : bfnwD K ≤ 2 * (K + 2) ^ 2 := by
    dsimp only [bfnwD]
    calc bfnwU K * (2 ^ bfnwB K - 1) ≤ (K + 1) * (2 * K + 5) :=
          Nat.mul_le_mul hu_le (by omega)
      _ ≤ 2 * (K + 2) ^ 2 := by nlinarith
  have hW_le : bfnwW K ≤ 4 * (Nat.log 2 (K + 2) + 1) := by
    refine Nat.clog_le_of_le_pow ?_
    have h1 : K + 2 ≤ 2 ^ (Nat.log 2 (K + 2) + 1) :=
      (Nat.lt_pow_succ_log_self Nat.one_lt_two (K + 2)).le
    have hsq : (K + 2) ^ 2 ≤ 2 ^ (2 * (Nat.log 2 (K + 2) + 1)) := by
      calc (K + 2) ^ 2 ≤ (2 ^ (Nat.log 2 (K + 2) + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 2 ^ (2 * (Nat.log 2 (K + 2) + 1)) := by rw [← pow_mul, mul_comm]
    have h4 : 4 ≤ 2 ^ (2 * (Nat.log 2 (K + 2) + 1)) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (2 * (Nat.log 2 (K + 2) + 1)) := Nat.pow_le_pow_right Nat.two_pos (by omega)
    have h4sq : 2 ^ (2 * (Nat.log 2 (K + 2) + 1)) * 2 ^ (2 * (Nat.log 2 (K + 2) + 1)) =
        2 ^ (4 * (Nat.log 2 (K + 2) + 1)) := by rw [← pow_add]; congr 1; ring
    have hD2 : bfnwD K + 2 ≤ 4 * (K + 2) ^ 2 := by nlinarith
    calc bfnwD K + 2 ≤ 4 * (K + 2) ^ 2 := hD2
      _ ≤ 2 ^ (2 * (Nat.log 2 (K + 2) + 1)) * 2 ^ (2 * (Nat.log 2 (K + 2) + 1)) :=
          Nat.mul_le_mul h4 hsq
      _ = 2 ^ (4 * (Nat.log 2 (K + 2) + 1)) := h4sq
  have hlogK : Nat.log 2 (K + 2) + 1 ≤ K + 2 := by
    have : Nat.log 2 (K + 2) < K + 2 := Nat.log_lt_self 2 (by omega)
    omega
  have hW_K : bfnwW K ≤ 4 * (K + 2) := hW_le.trans (Nat.mul_le_mul_left 4 hlogK)
  have hN0_le : bfnwN0 K ≤ 4 * (K + 2) ^ 2 := by
    dsimp only [bfnwN0]
    have h1 : bfnwU K + 1 ≤ K + 2 := by omega
    calc bfnwU K * bfnwW K + bfnwW K = (bfnwU K + 1) * bfnwW K := by ring
      _ ≤ (K + 2) * (4 * (K + 2)) := Nat.mul_le_mul h1 hW_K
      _ = 4 * (K + 2) ^ 2 := by ring
  have hD1 : bfnwD K + 1 ≤ 3 * (K + 2) ^ 2 := by nlinarith
  have hT_le : bfnwT K m ≤ 144 * (K + 2) ^ 3 * (Nat.log 2 (24 * m) + 2) := by
    dsimp only [bfnwT]
    have h1 : 12 * bfnwW K * (bfnwD K + 1) ≤ 144 * (K + 2) ^ 3 := by
      calc 12 * bfnwW K * (bfnwD K + 1) ≤ 12 * (4 * (K + 2)) * (3 * (K + 2) ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 12 hW_K) hD1
        _ = 144 * (K + 2) ^ 3 := by ring
    exact Nat.mul_le_mul_right _ h1
  have hNg_le : bfnwNg K m ≤ 576 * (K + 2) ^ 5 * (Nat.log 2 (24 * m) + 2) := by
    dsimp only [bfnwNg]
    calc bfnwT K m * bfnwN0 K
        ≤ (144 * (K + 2) ^ 3 * (Nat.log 2 (24 * m) + 2)) * (4 * (K + 2) ^ 2) :=
          Nat.mul_le_mul hT_le hN0_le
      _ = 576 * (K + 2) ^ 5 * (Nat.log 2 (24 * m) + 2) := by ring
  exact ⟨hb_le, hu_le, hD_le, hW_le, hN0_le, hT_le, hNg_le⟩

end BFNWParams

/-! ### 5. Depth-Preserving Reconstruction Circuits in `TC⁰` and De Morgan (`NCᵏ` / `P/poly`) -/

section BFNWBasisReconstruction

/-- Cardinality transport between filtered bit-string predicates across an index equality, avoiding
kernel `whnf` unfolding of `BitString` length expressions. -/
private theorem card_filter_bitString_eq {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (p₁ : BitString n₁ → Prop) [DecidablePred p₁]
    (p₂ : BitString n₂ → Prop) [DecidablePred p₂]
    (hp : ∀ x : BitString n₁, p₁ x ↔ p₂ (h ▸ x)) :
    #{x : BitString n₁ | p₁ x} = #{x : BitString n₂ | p₂ x} := by
  subst h
  exact congrArg Finset.card (filter_congr fun x _ => hp x)

/-- Abstract sign-selection lemma for Nisan–Wigderson distinguishing advantage (parameterized by an
abstract `Design` so tactic elaboration never unfolds `greedyMasks`). -/
private theorem exists_sign_nw_break {ℓ n a m : ℕ} (D : Design ℓ n a m)
    (g : BooleanFunction n) (test : BooleanFunction m) {ε : ℝ}
    (hbreak : ε <
      |(#{z : BitString ℓ | test (generator D g z) = true} : ℝ) / 2 ^ ℓ -
        (#{r : BitString m | test r = true} : ℝ) / 2 ^ m|) :
    ∃ negC : Bool,
      ε ≤ ((generator D g).realExperiment
            (fun y => PMF.pure (if negC then !test y else test y)) true).toReal -
          (Generator.idealExperiment
            (fun y => PMF.pure (if negC then !test y else test y)) true).toReal := by
  have hreal_test : ((generator D g).realExperiment (fun y => PMF.pure (test y)) true).toReal =
      (#{z : BitString ℓ | test (generator D g z) = true} : ℝ) / 2 ^ ℓ := by
    rw [Generator.toReal_realExperiment_pure, nnratCast_dens, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat]
  have hideal_test : (Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal =
      (#{r : BitString m | test r = true} : ℝ) / 2 ^ m := by
    rw [Generator.toReal_idealExperiment_pure, nnratCast_dens, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat]
  have hcomp_not : ∀ {k : ℕ} (p : BooleanFunction k),
      (#{z : BitString k | (!p z) = true} : ℝ) / 2 ^ k =
        1 - (#{z : BitString k | p z = true} : ℝ) / 2 ^ k := by
    intro k p
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (BitString k)))
      (fun z => p z = true)
    have hpos : (0 : ℝ) < 2 ^ k := by positivity
    have hne : #{z | (!p z) = true} = #{z | ¬ p z = true} :=
      congrArg Finset.card (filter_congr fun _ _ => by simp)
    rw [card_univ, BitString.card] at hsp
    have hspR : (#{z | p z = true} : ℝ) + #{z | ¬ p z = true} = 2 ^ k := by exact_mod_cast hsp
    rw [hne, eq_sub_iff_add_eq, add_comm, ← add_div, hspR, div_self hpos.ne']
  have hnot_real :
      ((generator D g).realExperiment (fun y => PMF.pure (!test y)) true).toReal =
        1 - (#{z : BitString ℓ | test (generator D g z) = true} : ℝ) / 2 ^ ℓ := by
    rw [Generator.toReal_realExperiment_pure, nnratCast_dens, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat]
    exact hcomp_not (fun z => test (generator D g z))
  have hnot_ideal :
      (Generator.idealExperiment (fun y => PMF.pure (!test y)) true).toReal =
        1 - (#{r : BitString m | test r = true} : ℝ) / 2 ^ m := by
    rw [Generator.toReal_idealExperiment_pure, nnratCast_dens, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat]
    exact hcomp_not test
  rcases lt_abs.1 hbreak with hpos | hneg
  · exact ⟨false, by simpa only [Bool.false_eq_true, ↓reduceIte, hreal_test, hideal_test] using
      hpos.le⟩
  · exact ⟨true, by simp only [↓reduceIte, hnot_real, hnot_ideal]; linarith⟩

/-- Parametric gate-basis interface bundling the basis-specific circuit primitives and monotone
depth/size envelopes needed by all four stages of depth-preserving BFNW reconstruction. -/
private structure BFNWBasis (σ : Signature) (I : Interpretation σ Bool) where
  constCircuit : ∀ {n : ℕ}, Bool → Circuit σ n 1
  eval_constCircuit : ∀ {n : ℕ} (b : Bool) (x : BitString n), (constCircuit b).eval I x 0 = b
  depth_constCircuit_le : ∀ {n : ℕ} (b : Bool), (constCircuit (n := n) b).depth ≤ 1
  size_constCircuit_le : ∀ {n : ℕ} (b : Bool), (constCircuit (n := n) b).size ≤ 1
  notCircuit : ∀ {n : ℕ}, Circuit σ n 1 → Circuit σ n 1
  eval_notCircuit : ∀ {n : ℕ} (C : Circuit σ n 1) (x : BitString n),
    (notCircuit C).eval I x 0 = !(C.eval I x 0)
  depth_notCircuit_le : ∀ {n : ℕ} (C : Circuit σ n 1), (notCircuit C).depth ≤ C.depth + 1
  size_notCircuit_le : ∀ {n : ℕ} (C : Circuit σ n 1), (notCircuit C).size ≤ C.size + 1
  subCircuit : ∀ {n m : ℕ}, (Fin m → Fin n ⊕ Bool) → Circuit σ n m
  eval_subCircuit : ∀ {n m : ℕ} (ρ : Fin m → Fin n ⊕ Bool) (x : BitString n),
    (subCircuit ρ).eval I x = substitute ρ x
  depth_subCircuit_le : ∀ {n m : ℕ} (ρ : Fin m → Fin n ⊕ Bool), (subCircuit ρ).depth ≤ 1
  size_subCircuit_le : ∀ {n m : ℕ} (ρ : Fin m → Fin n ⊕ Bool), (subCircuit ρ).size ≤ 2
  ofDependsOn : ∀ {n : ℕ}, BooleanFunction n → Finset (Fin n) → Circuit σ n 1
  depOfDependsOn : ℕ → ℕ
  szOfDependsOn : ℕ → ℕ
  depOfDependsOn_mono : Monotone depOfDependsOn
  depOfDependsOn_ge_one : ∀ a, 1 ≤ depOfDependsOn a
  szOfDependsOn_mono : Monotone szOfDependsOn
  szOfDependsOn_ge_one : ∀ a, 1 ≤ szOfDependsOn a
  eval_ofDependsOn : ∀ {n : ℕ} {f : BooleanFunction n} {s : Finset (Fin n)},
    DependsOn f (s : Set (Fin n)) → ∀ x, (ofDependsOn f s).eval I x 0 = f x
  depth_ofDependsOn_le : ∀ {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)),
    (ofDependsOn f s).depth ≤ depOfDependsOn #s
  size_ofDependsOn_le : ∀ {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)),
    (ofDependsOn f s).size ≤ szOfDependsOn #s
  strictMaj : ∀ j : ℕ, Circuit σ j 1
  depStrictMaj : ℕ → ℕ
  szStrictMaj : ℕ → ℕ
  depStrictMaj_mono : Monotone depStrictMaj
  szStrictMaj_mono : Monotone szStrictMaj
  eval_strictMaj : ∀ (j : ℕ) (v : BitString j), (strictMaj j).eval I v 0 = strictMajority j v
  depth_strictMaj_le : ∀ j, (strictMaj j).depth ≤ depStrictMaj j
  size_strictMaj_le : ∀ j, (strictMaj j).size ≤ szStrictMaj j
  xor2 : Circuit σ (1 + 1) 1
  eval_xor2 : ∀ u v : BitString 1, xor2.eval I (Fin.append u v) 0 = (u 0 ^^ v 0)
  depth_xor2_le : xor2.depth ≤ 3
  size_xor2_le : xor2.size ≤ 5
  parityCirc : ∀ N : ℕ, Circuit σ N 1
  depParity : ℕ → ℕ
  szParity : ℕ → ℕ
  depParity_mono : Monotone depParity
  szParity_mono : Monotone szParity
  eval_parityCirc : ∀ (N : ℕ) (v : BitString N), (parityCirc N).eval I v 0 = parity N v
  depth_parityCirc_le : ∀ N, (parityCirc N).depth ≤ depParity N
  size_parityCirc_le : ∀ N, (parityCirc N).size ≤ szParity N

/-- Basis-parametric stages 1–2 of depth-preserving BFNW reconstruction: from a `B`-basis circuit
`C` breaking the NW generator on `bfnwHardFn K m f` by `> 1 / 12`, build `C₂` approximating `g₀`
within `δ = 1 / (12 w (D + 1))`. -/
private theorem exists_bfnw_stage12_of_breaks_bfnw {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K m : ℕ} (hm : 1 ≤ m)
    (f : BooleanFunction K) (C : Circuit σ m 1)
    (hbreak : (1 : ℝ) / 12 <
      |(#{z : BitString (bfnwSeed K m) |
          C.eval I
            (generator (Design.greedy (bfnwSeed K m) (bfnwNg K m) (bfnwA m) m
              (bfnw_greedy_length_ge K m)) (bfnwHardFn K m f) z) 0 = true} : ℝ) /
          2 ^ bfnwSeed K m -
        (C.satCount I : ℝ) / 2 ^ m|) :
    let hw : bfnwW K ≠ 0 := by have := bfnwW_ge_two K; omega
    let Nδ := 12 * bfnwW K * (bfnwD K + 1)
    let T_hc := 3 * (24 * m) ^ 2 * Nδ ^ 2 + 1
    let S₃ := C.size + m * B.szOfDependsOn (bfnwA m) + 1
    let Q := truthTableExtension (BinaryField.embed hw (bfnwB_le_bfnwW K)) (padSlice K f)
    ∃ C₂ : Circuit σ (bfnwN0 K) 1,
      C₂.depth ≤ C.depth + (B.depOfDependsOn (bfnwA m) + 1) + (B.depStrictMaj T_hc + 2) ∧
      C₂.size ≤ T_hc * (S₃ + 3) + B.szStrictMaj T_hc ∧
      (#{y : BitString (bfnwU K * bfnwW K + bfnwW K) |
        C₂.eval I y 0 ≠
          BinaryField.equivBits hw
            (Q ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm
              fun i => y (Fin.castAdd (bfnwW K) i))) ⬝ᵥ
            fun j => y (Fin.natAdd (bfnwU K * bfnwW K) j)} : ℝ) ≤
        (1 / (Nδ : ℝ)) * 2 ^ (bfnwU K * bfnwW K + bfnwW K) := by
  classical
  intro hw Nδ T_hc S₃ Q
  set Des := Design.greedy (bfnwSeed K m) (bfnwNg K m) (bfnwA m) m (bfnw_greedy_length_ge K m)
  set enc := (BinaryField.equivBits hw).toEquiv
  set g₀ : BooleanFunction (bfnwN0 K) :=
    hardnessEncode enc (BinaryField.embed hw (bfnwB_le_bfnwW K)) (padSlice K f)
  set g := bfnwHardFn K m f
  -- Step 1: NW hybrid gives `C₃` with agreement `≥ 1/2 + 1/(12 m)`
  have hnw_trial : ∃ (C₃ : Circuit σ (bfnwNg K m) 1),
      C₃.depth ≤ C.depth + (B.depOfDependsOn (bfnwA m) + 1) ∧
      C₃.size ≤ S₃ ∧
      1 / 2 + (1 / 12 : ℝ) / m ≤ (#{x | C₃.eval I x 0 = g x} : ℝ) / 2 ^ bfnwNg K m := by
    let test : BooleanFunction m := fun r => C.eval I r 0
    obtain ⟨negC, hnegC⟩ := exists_sign_nw_break Des g test hbreak
    obtain ⟨i, s, bit, rbit, u, hs, hbit, hagree⟩ :=
      exists_dependsOn_half_add_div_le_card_nextBitGuess_eq Des g
        (fun r => if negC then !test r else test r) hm hnegC
    let argCirc : Fin m → Circuit σ (bfnwNg K m) 1 := fun j =>
      if hj : (j : ℕ) < i then B.ofDependsOn (bit ⟨j, hj⟩) (s ⟨j, hj⟩)
      else B.constCircuit (if j = i then rbit else u j)
    let rawC₃ : Circuit σ (bfnwNg K m) 1 := C.comp (Circuit.pi argCirc)
    let C₃ : Circuit σ (bfnwNg K m) 1 :=
      if (negC ^^ !rbit) then B.notCircuit rawC₃ else rawC₃
    have hC₃_eval (x : BitString (bfnwNg K m)) :
        C₃.eval I x 0 =
          nextBitGuess (fun r => if negC then !test r else test r) i rbit u (fun j => bit j x) := by
      have harg (j : Fin m) :
          (argCirc j).eval I x 0 =
            if hj : (j : ℕ) < i then bit ⟨j, hj⟩ x else if j = i then rbit else u j := by
        dsimp only [argCirc]
        by_cases hj : (j : ℕ) < i
        · simp only [hj, ↓reduceDIte]
          exact B.eval_ofDependsOn (hbit ⟨j, hj⟩) x
        · simp only [hj, ↓reduceDIte]
          exact B.eval_constCircuit _ x
      have hraw : rawC₃.eval I x 0 =
          C.eval I (fun j => if hj : (j : ℕ) < i then bit ⟨j, hj⟩ x else
            if j = i then rbit else u j) 0 := by
        simp only [rawC₃, Circuit.eval_comp, Circuit.eval_pi]
        congr 1; funext j; exact harg j
      rw [nextBitGuess]
      cases negC <;> cases rbit <;>
        simp only [C₃, Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
          Bool.false_eq_true, ↓reduceIte, B.eval_notCircuit, hraw, test] <;>
        cases C.eval I _ 0 <;> rfl
    have hC₃_dep : C₃.depth ≤ C.depth + (B.depOfDependsOn (bfnwA m) + 1) := by
      have hpi : (Circuit.pi argCirc).depth ≤ B.depOfDependsOn (bfnwA m) :=
        Circuit.depth_pi_le _ fun j => by
          dsimp only [argCirc]
          by_cases hj : (j : ℕ) < i
          · simp only [hj, ↓reduceDIte]
            exact (B.depth_ofDependsOn_le _ _).trans (B.depOfDependsOn_mono (hs ⟨j, hj⟩))
          · simp only [hj, ↓reduceDIte]
            exact (B.depth_constCircuit_le _).trans (B.depOfDependsOn_ge_one _)
      have hraw_d : rawC₃.depth ≤ C.depth + B.depOfDependsOn (bfnwA m) :=
        (Circuit.depth_comp_le _ _).trans (Nat.add_le_add_left hpi _)
      cases hfl : (negC ^^ !rbit)
      · simp only [C₃, hfl, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [C₃, hfl, ↓reduceIte]
        exact (B.depth_notCircuit_le rawC₃).trans (by omega)
    have hC₃_sz : C₃.size ≤ S₃ := by
      have hpi_sz : (Circuit.pi argCirc).size ≤ m * B.szOfDependsOn (bfnwA m) := by
        rw [Circuit.size_pi]
        calc ∑ j : Fin m, (argCirc j).size
            ≤ ∑ _j : Fin m, B.szOfDependsOn (bfnwA m) := sum_le_sum fun j _ => by
              dsimp only [argCirc]
              by_cases hj : (j : ℕ) < i
              · simp only [hj, ↓reduceDIte]
                exact (B.size_ofDependsOn_le _ _).trans (B.szOfDependsOn_mono (hs ⟨j, hj⟩))
              · simp only [hj, ↓reduceDIte]
                exact (B.size_constCircuit_le _).trans (B.szOfDependsOn_ge_one _)
          _ = m * B.szOfDependsOn (bfnwA m) := by simp
      have hraw_sz : rawC₃.size ≤ C.size + m * B.szOfDependsOn (bfnwA m) := by
        dsimp only [rawC₃]; rw [Circuit.size_comp]; omega
      cases hfl : (negC ^^ !rbit)
      · simp only [C₃, hfl, Bool.false_eq_true, ↓reduceIte]; dsimp only [S₃]; omega
      · simp only [C₃, hfl, ↓reduceIte]
        exact (B.size_notCircuit_le rawC₃).trans (by dsimp only [S₃]; omega)
    refine ⟨C₃, hC₃_dep, hC₃_sz, ?_⟩
    simpa only [hC₃_eval] using hagree
  obtain ⟨C₃, hC₃_dep, hC₃_sz, hC₃_ag⟩ := hnw_trial
  -- Step 2: Yao XOR + abstract HardCore gives `C₂` erring on `< δ` of `g₀`
  have hNδ1 : 1 ≤ Nδ := by
    have := bfnwW_ge_two K; have := bfnwD_pos K; dsimp only [Nδ]; nlinarith
  set δ : ℝ := 1 / (Nδ : ℝ)
  set ε : ℝ := 1 / (24 * (m : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_half : ε ≤ 1 / 2 := by
    dsimp only [ε]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_iff₀ (by positivity)]; linarith
  have hT_cond : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * T_hc := by
    have hNδR : (0 : ℝ) < Nδ := by positivity
    have hmR : (0 : ℝ) < m := by positivity
    have hTge : ((24 * m) ^ 2 * Nδ ^ 2 : ℝ) ≤ T_hc := by
      exact_mod_cast (by dsimp only [T_hc]; nlinarith : (24 * m) ^ 2 * Nδ ^ 2 ≤ T_hc)
    have hid : 3 * ε ^ 2 * δ ^ 2 * ((24 * m) ^ 2 * Nδ ^ 2 : ℝ) = 3 := by
      dsimp only [ε, δ]; field_simp
    have hmul := mul_le_mul_of_nonneg_left hTge (by positivity : (0 : ℝ) ≤ 3 * ε ^ 2 * δ ^ 2)
    linarith
  have hC₃_strict : (1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ bfnwT K m) * 2 ^ (bfnwT K m * bfnwN0 K) <
      (#{x : BitString (bfnwT K m * bfnwN0 K) |
        C₃.eval I x 0 = xorPower g₀ (bfnwT K m) x} : ℝ) := by
    have hg_pt (x : BitString (bfnwNg K m)) : g x = xorPower g₀ (bfnwT K m) x := rfl
    have hgap := bfnw_xor_gap_lt hNδ1 hm
    have h12 : (1 / 12 : ℝ) / m = 1 / (12 * m) := by ring
    have hlt : 1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ bfnwT K m <
        (#{x : BitString (bfnwNg K m) | C₃.eval I x 0 = g x} : ℝ) / 2 ^ bfnwNg K m := by
      have hle : 1 / 2 + 1 / (12 * (m : ℝ)) ≤
          (#{x : BitString (bfnwNg K m) | C₃.eval I x 0 = g x} : ℝ) / 2 ^ bfnwNg K m := by
        rwa [← h12]
      exact hgap.trans_le hle
    have hlt' : (1 / 2 + ε + (1 / 2 - ε) * (1 - δ) ^ bfnwT K m) * 2 ^ bfnwNg K m <
        (#{x : BitString (bfnwNg K m) | C₃.eval I x 0 = g x} : ℝ) :=
      (lt_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) (bfnwNg K m))).1 hlt
    have hng_eq : bfnwNg K m = bfnwT K m * bfnwN0 K := rfl
    have hcard : #{x : BitString (bfnwNg K m) | C₃.eval I x 0 = g x} =
        #{x : BitString (bfnwT K m * bfnwN0 K) | C₃.eval I x 0 = xorPower g₀ (bfnwT K m) x} :=
      card_filter_bitString_eq hng_eq _ _ fun x => by rw [hg_pt x]
    conv at hlt' => lhs; rw [hng_eq]
    rw [hcard] at hlt'
    exact hlt'
  obtain ⟨j_hc, idx, fill, flip, hj_lt, hC₂_err⟩ :=
    exists_strictMajority_singleBlock_err_lt g₀ (fun x => C₃.eval I x 0)
      hδ_pos hε_pos hε_half hT_cond hC₃_strict
  let singleBlockSub (l : Fin j_hc) : Fin (bfnwNg K m) → Fin (bfnwN0 K) ⊕ Bool := fun pos =>
    let p := finProdFinEquiv.symm pos
    if p.1 = idx l then .inl p.2 else .inr (fill l p.1 p.2)
  let copyC₃ (l : Fin j_hc) : Circuit σ (bfnwN0 K) 1 :=
    let base := C₃.comp (B.subCircuit (singleBlockSub l))
    if flip l then B.notCircuit base else base
  let C₂ : Circuit σ (bfnwN0 K) 1 :=
    (B.strictMaj j_hc).comp (Circuit.pi copyC₃)
  have hC₂_eval (y : BitString (bfnwN0 K)) :
      C₂.eval I y 0 = strictMajority j_hc fun l =>
        C₃.eval I (BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y)) 0 ^^
          flip l := by
    dsimp only [C₂]
    rw [Circuit.eval_comp, B.eval_strictMaj]
    congr 1; funext l
    rw [Circuit.eval_pi]
    dsimp only
    have hsub : substitute (singleBlockSub l) y =
        BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y) := by
      change (fun pos : Fin (bfnwT K m * bfnwN0 K) => substitute (singleBlockSub l) y pos) = _
      funext pos
      simp only [substitute, singleBlockSub, BitString.blocksEquiv_symm_apply]
      split_ifs with hpi
      · simp only [Sum.elim_inl, hpi, Function.update_self]
      · simp only [Sum.elim_inr, id_eq, Function.update_of_ne hpi]
    dsimp only [copyC₃]
    cases hf : flip l
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Circuit.eval_comp,
        B.eval_subCircuit, hsub]
    · simp only [↓reduceIte, Bool.xor_true, B.eval_notCircuit, Circuit.eval_comp,
        B.eval_subCircuit, hsub]
  have hC₂_dep : C₂.depth ≤ C₃.depth + (B.depStrictMaj T_hc + 2) := by
    have hpi : (Circuit.pi copyC₃).depth ≤ C₃.depth + 2 := Circuit.depth_pi_le _ fun l => by
      have hbase : (C₃.comp (B.subCircuit (singleBlockSub l))).depth ≤ C₃.depth + 1 :=
        (Circuit.depth_comp_le _ _).trans
          (by have := B.depth_subCircuit_le (singleBlockSub l); omega)
      dsimp only [copyC₃]; split_ifs
      · exact (B.depth_notCircuit_le _).trans (by omega)
      · omega
    have hmaj : (B.strictMaj j_hc).depth ≤ B.depStrictMaj T_hc :=
      (B.depth_strictMaj_le j_hc).trans (B.depStrictMaj_mono hj_lt.le)
    exact (Circuit.depth_comp_le _ _).trans (by omega)
  have hC₂_sz : C₂.size ≤ T_hc * (C₃.size + 3) + B.szStrictMaj T_hc := by
    dsimp only [C₂]
    rw [Circuit.size_comp, Circuit.size_pi]
    have hsum : ∑ l : Fin j_hc, (copyC₃ l).size ≤ j_hc * (C₃.size + 3) := by
      calc _ ≤ ∑ _l : Fin j_hc, (C₃.size + 3) := sum_le_sum fun l _ => by
            dsimp only [copyC₃]; split_ifs
            · have h1 := B.size_notCircuit_le (C₃.comp (B.subCircuit (singleBlockSub l)))
              have h2 := B.size_subCircuit_le (singleBlockSub l)
              rw [Circuit.size_comp] at h1; omega
            · have h2 := B.size_subCircuit_le (singleBlockSub l)
              rw [Circuit.size_comp]; omega
        _ = j_hc * (C₃.size + 3) := by simp
    have hmaj : (B.strictMaj j_hc).size ≤ B.szStrictMaj T_hc :=
      (B.size_strictMaj_le j_hc).trans (B.szStrictMaj_mono hj_lt.le)
    have := Nat.mul_le_mul_right (C₃.size + 3) hj_lt.le
    omega
  have hC₂_err' : (#{y : BitString (bfnwU K * bfnwW K + bfnwW K) |
      C₂.eval I y 0 ≠
        BinaryField.equivBits hw (Q ((BitString.pointEquiv enc).symm
          fun i => y (Fin.castAdd (bfnwW K) i))) ⬝ᵥ
          fun j => y (Fin.natAdd (bfnwU K * bfnwW K) j)} : ℝ) ≤
      δ * 2 ^ (bfnwU K * bfnwW K + bfnwW K) := by
    have heq : #{y : BitString (bfnwU K * bfnwW K + bfnwW K) |
          C₂.eval I y 0 ≠
            BinaryField.equivBits hw (Q ((BitString.pointEquiv enc).symm
              fun i => y (Fin.castAdd (bfnwW K) i))) ⬝ᵥ
              fun j => y (Fin.natAdd (bfnwU K * bfnwW K) j)} =
        #{y : BitString (bfnwN0 K) |
          strictMajority j_hc (fun l =>
            C₃.eval I (BitString.blocksEquiv.symm (Function.update (fill l) (idx l) y)) 0 ^^
              flip l) ≠ g₀ y} :=
      congrArg Finset.card (filter_congr fun y _ => by rw [hC₂_eval y]; rfl)
    have hn0_eq : bfnwN0 K = bfnwU K * bfnwW K + bfnwW K := rfl
    rw [heq, ← hn0_eq]
    exact le_of_lt hC₂_err
  exact ⟨C₂, by omega,
    hC₂_sz.trans (Nat.add_le_add_right (Nat.mul_le_mul_left T_hc (by omega)) _), hC₂_err'⟩

/-- Explicit polynomial size envelope for depth-preserving `B`-basis BFNW reconstruction. -/
private def bfnwReconSize {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) (K m S : ℕ) : ℕ :=
  let Nδ := 12 * bfnwW K * (bfnwD K + 1)
  let T_hc := 3 * (24 * m) ^ 2 * Nδ ^ 2 + 1
  let S₃ := S + m * B.szOfDependsOn (bfnwA m) + 1
  let S₂ := T_hc * (S₃ + 3) + B.szStrictMaj T_hc
  (4 * K + 3) *
    ((bfnwD K + 1) * bfnwW K * (bfnwW K * (2 * S₂ + 9) + bfnwU K * bfnwW K) +
      B.szParity ((bfnwD K + 1) * bfnwW K)) + B.szStrictMaj (4 * K + 3)

/-- Additive depth overhead for depth-preserving `B`-basis BFNW reconstruction. -/
private def bfnwReconDepthAdd {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) (K m : ℕ) : ℕ :=
  let Nδ := 12 * bfnwW K * (bfnwD K + 1)
  let T_hc := 3 * (24 * m) ^ 2 * Nδ ^ 2 + 1
  (B.depOfDependsOn (bfnwA m) + 1) + (B.depStrictMaj T_hc + 2) + 5 +
    B.depParity ((bfnwD K + 1) * bfnwW K) + B.depStrictMaj (4 * K + 3)

/-- Basis-parametric stages 3–4 of depth-preserving BFNW reconstruction: Hadamard self-correction,
char-2 Lagrange line interpolation, and Adleman strict majority turning `C₂` into exact `Cf`. -/
private theorem exists_bfnw_stage34_of_approx {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K : ℕ} (f : BooleanFunction K) (C₂ : Circuit σ (bfnwN0 K) 1)
    (hC₂_err' :
      let hw : bfnwW K ≠ 0 := by have := bfnwW_ge_two K; omega
      let Nδ := 12 * bfnwW K * (bfnwD K + 1)
      let Q := truthTableExtension (BinaryField.embed hw (bfnwB_le_bfnwW K)) (padSlice K f)
      (#{y : BitString (bfnwU K * bfnwW K + bfnwW K) |
        C₂.eval I y 0 ≠
          BinaryField.equivBits hw
            (Q ((BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm
              fun i => y (Fin.castAdd (bfnwW K) i))) ⬝ᵥ
            fun j => y (Fin.natAdd (bfnwU K * bfnwW K) j)} : ℝ) ≤
        (1 / (Nδ : ℝ)) * 2 ^ (bfnwU K * bfnwW K + bfnwW K)) :
    ∃ Cf : Circuit σ K 1,
      Cf.Computes I (single f) ∧
      Cf.depth ≤ C₂.depth + 5 + B.depParity ((bfnwD K + 1) * bfnwW K) +
        B.depStrictMaj (4 * K + 3) ∧
      Cf.size ≤ (4 * K + 3) *
        ((bfnwD K + 1) * bfnwW K * (bfnwW K * (2 * C₂.size + 9) + bfnwU K * bfnwW K) +
          B.szParity ((bfnwD K + 1) * bfnwW K)) + B.szStrictMaj (4 * K + 3) := by
  classical
  set hw : bfnwW K ≠ 0 := by have := bfnwW_ge_two K; omega
  set enc := (BinaryField.equivBits hw).toEquiv
  set Q := truthTableExtension (BinaryField.embed hw (bfnwB_le_bfnwW K)) (padSlice K f)
  set Nδ := 12 * bfnwW K * (bfnwD K + 1)
  obtain ⟨s₀, hs₀⟩ := exists_mask_card_hadamardDecode_ne_le hw Q (fun y => C₂.eval I y 0) hC₂_err'
  let maskSub (s : BitString (bfnwW K)) : Fin (bfnwN0 K) → Fin (bfnwU K * bfnwW K) ⊕ Bool :=
    fun pos =>
      if h : pos.val < bfnwU K * bfnwW K then .inl ⟨pos.val, h⟩
      else .inr (s ⟨pos.val - bfnwU K * bfnwW K, by
        have hp : pos.val < bfnwU K * bfnwW K + bfnwW K := pos.isLt; omega⟩)
  let baseMaskC : Circuit σ (bfnwU K * bfnwW K) 1 := C₂.comp (B.subCircuit (maskSub s₀))
  let flipMaskC (j : Fin (bfnwW K)) : Circuit σ (bfnwU K * bfnwW K) 1 :=
    C₂.comp (B.subCircuit (maskSub fun l => s₀ l ^^ singleBit j l))
  let C₁_circ : Circuit σ (bfnwU K * bfnwW K) (bfnwW K) :=
    Circuit.pi fun j : Fin (bfnwW K) => B.xor2.comp (baseMaskC.append (flipMaskC j))
  let C₁_fn : (Fin (bfnwU K) → BinaryField (bfnwW K)) → BinaryField (bfnwW K) := fun x =>
    enc.symm fun j =>
      C₂.eval I (Fin.append (BitString.pointBits enc x) s₀) 0 ^^
      C₂.eval I (Fin.append (BitString.pointBits enc x) fun l => s₀ l ^^ singleBit j l) 0
  have hmaskSub_eval (s : BitString (bfnwW K)) (x : BitString (bfnwU K * bfnwW K)) :
      substitute (maskSub s) x = Fin.append x s := by
    funext pos
    simp only [substitute, maskSub]
    split_ifs with h
    · simp only [Sum.elim_inl]
      exact (Fin.append_left x s ⟨pos.val, h⟩).symm
    · simp only [Sum.elim_inr, id_eq]
      have hlt : pos.val - bfnwU K * bfnwW K < bfnwW K := by
        have hp : pos.val < bfnwU K * bfnwW K + bfnwW K := pos.isLt; omega
      have heq : Fin.natAdd (bfnwU K * bfnwW K) ⟨pos.val - bfnwU K * bfnwW K, hlt⟩ = pos := by
        ext; simp only [Fin.val_natAdd]; omega
      conv_rhs => rw [← heq]
      rw [Fin.append_right]
  have hC₁_eval (x : Fin (bfnwU K) → BinaryField (bfnwW K)) (j : Fin (bfnwW K)) :
      C₁_circ.eval I (BitString.pointBits enc x) j = enc (C₁_fn x) j := by
    have hA : baseMaskC.eval I (BitString.pointBits enc x) 0 =
        C₂.eval I (Fin.append (BitString.pointBits enc x) s₀) 0 := by
      dsimp only [baseMaskC]
      rw [Circuit.eval_comp, B.eval_subCircuit, hmaskSub_eval]
    have hB : (flipMaskC j).eval I (BitString.pointBits enc x) 0 =
        C₂.eval I (Fin.append (BitString.pointBits enc x) fun l => s₀ l ^^ singleBit j l) 0 := by
      dsimp only [flipMaskC]
      rw [Circuit.eval_comp, B.eval_subCircuit, hmaskSub_eval (fun l => s₀ l ^^ singleBit j l)]
    dsimp only [C₁_circ, C₁_fn]
    rw [Circuit.eval_pi]
    dsimp only
    rw [Circuit.eval_comp, Circuit.eval_append, B.eval_xor2, hA, hB]
    simp only [Equiv.apply_symm_apply]
  have hC₁_dep : C₁_circ.depth ≤ C₂.depth + 4 := by
    refine Circuit.depth_pi_le _ fun j => (Circuit.depth_comp_le _ _).trans ?_
    have hbase : baseMaskC.depth ≤ C₂.depth + 1 :=
      (Circuit.depth_comp_le _ _).trans (by have := B.depth_subCircuit_le (maskSub s₀); omega)
    have hflip : (flipMaskC j).depth ≤ C₂.depth + 1 :=
      (Circuit.depth_comp_le _ _).trans
        (by have := B.depth_subCircuit_le (maskSub fun l => s₀ l ^^ singleBit j l); omega)
    have happ := Circuit.depth_append_le baseMaskC (flipMaskC j)
    have hxor := B.depth_xor2_le
    omega
  have hC₁_sz : C₁_circ.size ≤ bfnwW K * (2 * C₂.size + 9) := by
    rw [Circuit.size_pi]
    calc ∑ j : Fin (bfnwW K), (B.xor2.comp (baseMaskC.append (flipMaskC j))).size
        ≤ ∑ _j : Fin (bfnwW K), (2 * C₂.size + 9) := sum_le_sum fun j _ => by
          dsimp only [baseMaskC, flipMaskC]
          simp only [Circuit.size_comp, Circuit.size_append]
          have h1 := B.size_xor2_le
          have h2 := B.size_subCircuit_le (maskSub s₀)
          have h3 := B.size_subCircuit_le (maskSub fun l => s₀ l ^^ singleBit j l)
          omega
      _ = bfnwW K * (2 * C₂.size + 9) := by simp
  -- Step 4: Char-2 Lagrange line interpolation + Adleman strict majority over `4 * K + 3` dirs
  have hcard_F : bfnwD K + 2 ≤ Fintype.card (BinaryField (bfnwW K)) := by
    rw [BinaryField.card hw]; exact bfnwD_add_two_le_two_pow_w K
  let ν : Fin (bfnwD K + 1) ↪ BinaryField (bfnwW K) := nonzeroNodes hcard_F
  have hν : ∀ j, ν j ≠ 0 := nonzeroNodes_ne_zero hcard_F
  have hQ_rm : Q ∈ reedMuller (BinaryField (bfnwW K)) (bfnwU K) (bfnwD K) :=
    truthTableExtension_mem_reedMuller _ _
  have hC₁_err_nat : 6 * (bfnwD K + 1) * #{x | C₁_fn x ≠ Q x} ≤
      Fintype.card (Fin (bfnwU K) → BinaryField (bfnwW K)) := by
    have hcoef : 2 * (bfnwW K : ℝ) * (1 / (Nδ : ℝ)) = 1 / (6 * ((bfnwD K : ℝ) + 1)) := by
      dsimp only [Nδ]
      have hwR : (bfnwW K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hw
      have hdR : ((bfnwD K : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp; ring
    have hleR : (#{x | C₁_fn x ≠ Q x} : ℝ) ≤
        (1 / (6 * ((bfnwD K : ℝ) + 1))) *
          (Fintype.card (Fin (bfnwU K) → BinaryField (bfnwW K)) : ℝ) := by
      have hcard_eq : #{x | C₁_fn x ≠ Q x} =
          #{x | (BinaryField.equivBits hw).symm (fun j =>
            C₂.eval I
              (Fin.append (BitString.pointBits (BinaryField.equivBits hw).toEquiv x) s₀) 0 ^^
            C₂.eval I (Fin.append (BitString.pointBits (BinaryField.equivBits hw).toEquiv x)
              fun l => s₀ l ^^ singleBit j l) 0) ≠ Q x} :=
        congrArg Finset.card (filter_congr fun _ _ => Iff.rfl)
      rw [hcard_eq]
      simpa only [hcoef] using hs₀
    have hmul : 6 * ((bfnwD K : ℝ) + 1) * (#{x | C₁_fn x ≠ Q x} : ℝ) ≤
        (Fintype.card (Fin (bfnwU K) → BinaryField (bfnwW K)) : ℝ) := by
      rwa [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at hleR
    exact_mod_cast hmul
  let gridPt : BitString K → (Fin (bfnwU K) → BinaryField (bfnwW K)) := fun z i =>
    BinaryField.embed hw (bfnwB_le_bfnwW K) (BitString.block (fun p : Fin (bfnwU K * bfnwB K) =>
      if hp : p.val < K then z ⟨p.val, hp⟩ else false) i)
  have hgrid_val (z : BitString K) :
      BinaryField.equivBits hw (Q (gridPt z)) ⟨0, Nat.pos_of_ne_zero hw⟩ = f z := by
    have htb := truthTableExtension_block (BinaryField.embed hw (bfnwB_le_bfnwW K)) (padSlice K f)
      (fun p : Fin (bfnwU K * bfnwB K) => if hp : p.val < K then z ⟨p.val, hp⟩ else false)
    have hpad : padSlice K f (fun p : Fin (bfnwU K * bfnwB K) =>
        if hp : p.val < K then z ⟨p.val, hp⟩ else false) = f z := by
      dsimp only [padSlice]
      congr 1; funext i; simp only [Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]
    rw [hpad] at htb
    change BinaryField.equivBits hw (truthTableExtension _ _ _) _ = _
    rw [htb, equivBits_zero_bit_ite_one hw]
  have hbad_dir (z : BitString K) (_ : z ∈ (univ : Finset (BitString K))) :
      6 * #{v : Fin (bfnwU K) → BinaryField (bfnwW K) |
        BinaryField.equivBits hw (lagrangeDecode ν C₁_fn (gridPt z) v)
          ⟨0, Nat.pos_of_ne_zero hw⟩ ≠ f z} ≤
      Fintype.card (Fin (bfnwU K) → BinaryField (bfnwW K)) := by
    have hsub : #{v | BinaryField.equivBits hw (lagrangeDecode ν C₁_fn (gridPt z) v)
        ⟨0, Nat.pos_of_ne_zero hw⟩ ≠ f z} ≤
        #{v | lagrangeDecode ν C₁_fn (gridPt z) v ≠ Q (gridPt z)} := by
      refine card_le_card fun v hv => ?_
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      intro heq; rw [heq, hgrid_val z] at hv; exact hv rfl
    have hlag := card_lagrangeDecode_ne_le ν hν hQ_rm C₁_fn (gridPt z)
    calc 6 * _ ≤ 6 * ((bfnwD K + 1) * #{x | C₁_fn x ≠ Q x}) :=
          Nat.mul_le_mul_left 6 (hsub.trans hlag)
      _ = 6 * (bfnwD K + 1) * #{x | C₁_fn x ≠ Q x} := by ring
      _ ≤ _ := hC₁_err_nat
  obtain ⟨V_dir, hV_dir⟩ := exists_forall_strictMajority_eq (univ : Finset (BitString K))
    (fun z v => BinaryField.equivBits hw (lagrangeDecode ν C₁_fn (gridPt z) v)
      ⟨0, Nat.pos_of_ne_zero hw⟩)
    f (by rw [card_univ, BitString.card]) hbad_dir
  let shiftWire (v : Fin (bfnwU K) → BinaryField (bfnwW K)) (j : Fin (bfnwD K + 1))
      (pos : Fin (bfnwU K * bfnwW K)) : Circuit σ K 1 :=
    let ib := finProdFinEquiv.symm pos
    let cbit : Bool := enc (ν j * v ib.1) ib.2
    if hb : ib.2.val < bfnwB K then
      let idx_ub : ℕ := ib.1.val * bfnwB K + ib.2.val
      if hk : idx_ub < K then
        if cbit then B.notCircuit (Circuit.wiring σ fun _ => ⟨idx_ub, hk⟩)
        else Circuit.wiring σ fun _ => ⟨idx_ub, hk⟩
      else B.constCircuit cbit
    else B.constCircuit cbit
  let shiftCirc (v : Fin (bfnwU K) → BinaryField (bfnwW K)) (j : Fin (bfnwD K + 1)) :
      Circuit σ K (bfnwU K * bfnwW K) :=
    Circuit.pi (shiftWire v j)
  have hshift_eval (v : Fin (bfnwU K) → BinaryField (bfnwW K)) (j : Fin (bfnwD K + 1))
      (z : BitString K) :
      (shiftCirc v j).eval I z = BitString.pointBits enc (gridPt z + ν j • v) := by
    funext pos
    rw [Circuit.eval_pi]
    dsimp only
    set ib := finProdFinEquiv.symm pos with hib
    have hpt : BitString.pointBits enc (gridPt z + ν j • v) pos =
        (enc (gridPt z ib.1) ib.2 ^^ enc (ν j * v ib.1) ib.2) := by
      simp only [BitString.pointBits, BitString.blocksEquiv_symm_apply, Function.comp_apply]
      change (BinaryField.equivBits hw ((gridPt z + ν j • v) ib.1)) ib.2 = _
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
      rfl
    rw [hpt]
    dsimp only [shiftWire]
    simp only [← hib]
    have hgrid_bit : enc (gridPt z ib.1) ib.2 =
        if hb : ib.2.val < bfnwB K then
          if hk : ib.1.val * bfnwB K + ib.2.val < K then z ⟨ib.1.val * bfnwB K + ib.2.val, hk⟩
          else false
        else false := by
      change BinaryField.equivBits hw (BinaryField.embed hw (bfnwB_le_bfnwW K) _) ib.2 = _
      rw [BinaryField.embed_apply, AddEquiv.apply_symm_apply]
      by_cases hb : ib.2.val < bfnwB K
      · simp only [hb, ↓reduceDIte, BitString.block_apply, finProdFinEquiv_apply_val]
        have hcomm : ib.2.val + bfnwB K * ib.1.val = ib.1.val * bfnwB K + ib.2.val := by ring
        simp only [hcomm]
      · simp only [hb, ↓reduceDIte]
    rw [hgrid_bit]
    by_cases hb : ib.2.val < bfnwB K
    · simp only [hb, ↓reduceDIte]
      by_cases hk : ib.1.val * bfnwB K + ib.2.val < K
      · simp only [hk, ↓reduceDIte]
        cases hc : enc (ν j * v ib.1) ib.2
        · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_wiring, Function.comp_apply,
            Bool.xor_false]
        · simp only [↓reduceIte, B.eval_notCircuit, Circuit.eval_wiring, Function.comp_apply,
            Bool.xor_true]
      · simp only [hk, ↓reduceDIte, B.eval_constCircuit, Bool.false_xor]
    · simp only [hb, ↓reduceDIte, B.eval_constCircuit, Bool.false_xor]
  have hshift_dep (v : Fin (bfnwU K) → BinaryField (bfnwW K)) (j : Fin (bfnwD K + 1)) :
      (shiftCirc v j).depth ≤ 1 := Circuit.depth_pi_le _ fun pos => by
    dsimp only [shiftWire]; split_ifs
    · exact (B.depth_notCircuit_le _).trans (by rw [Circuit.depth_wiring])
    · simp only [Circuit.depth_wiring, zero_le_one]
    · exact B.depth_constCircuit_le _
    · exact B.depth_constCircuit_le _
  have hshift_sz (v : Fin (bfnwU K) → BinaryField (bfnwW K)) (j : Fin (bfnwD K + 1)) :
      (shiftCirc v j).size ≤ bfnwU K * bfnwW K := by
    rw [Circuit.size_pi]
    calc _ ≤ ∑ _pos : Fin (bfnwU K * bfnwW K), 1 := sum_le_sum fun pos _ => by
          dsimp only [shiftWire]; split_ifs
          · exact (B.size_notCircuit_le _).trans (by rw [Circuit.size_wiring])
          · simp only [Circuit.size_wiring, zero_le_one]
          · exact B.size_constCircuit_le _
          · exact B.size_constCircuit_le _
      _ = bfnwU K * bfnwW K := by simp
  obtain ⟨activePairs, hact_nodup, hact_mem⟩ :
      ∃ l : List (Fin (bfnwD K + 1) × Fin (bfnwW K)), l.Nodup ∧
        ∀ jl, jl ∈ l ↔ lagrangeMask hw (lagrangeWeight ν jl.1) jl.2 = true := by
    refine ⟨(List.finRange (bfnwD K + 1)).flatMap fun j =>
        ((List.finRange (bfnwW K)).filter fun l => lagrangeMask hw (lagrangeWeight ν j) l).map
          fun l => (j, l), ?_, fun jl => ?_⟩
    · refine List.nodup_flatMap.2 ⟨fun j _ => (List.nodup_finRange _).filter _ |>.map
        (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
      exact (List.nodup_finRange _).pairwise_of_forall_ne fun j₁ _ j₂ _ hne =>
        List.disjoint_left.2 fun p hp₁ hp₂ => by
          obtain ⟨l₁, _, rfl⟩ := List.mem_map.1 hp₁
          obtain ⟨l₂, _, h2⟩ := List.mem_map.1 hp₂
          exact hne (Prod.mk.inj h2).1.symm
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨j, l, hl, rfl⟩; exact hl
      · intro h; exact ⟨jl.1, jl.2, h, rfl⟩
  have hact_len : activePairs.length ≤ (bfnwD K + 1) * bfnwW K := by
    have hto : activePairs.toFinset.card ≤ Fintype.card (Fin (bfnwD K + 1) × Fin (bfnwW K)) :=
      card_le_univ _
    rw [List.toFinset_card_of_nodup hact_nodup, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at hto
    exact hto
  let dirTrial (i : Fin (4 * K + 3)) : Circuit σ K 1 :=
    let evalAll : Circuit σ K ((bfnwD K + 1) * bfnwW K) :=
      Circuit.pi fun pos : Fin ((bfnwD K + 1) * bfnwW K) =>
        let jl := finProdFinEquiv.symm pos
        (Circuit.wiring σ fun _ : Fin 1 => jl.2).comp
          (C₁_circ.comp (shiftCirc (V_dir i) jl.1))
    (B.parityCirc activePairs.length).comp
      ((Circuit.wiring σ fun idx : Fin activePairs.length =>
        finProdFinEquiv activePairs[idx.val]).comp evalAll)
  let Cf : Circuit σ K 1 := (B.strictMaj (4 * K + 3)).comp (Circuit.pi dirTrial)
  have hdir_eval (i : Fin (4 * K + 3)) (z : BitString K) :
      (dirTrial i).eval I z 0 =
        BinaryField.equivBits hw (lagrangeDecode ν C₁_fn (gridPt z) (V_dir i))
          ⟨0, Nat.pos_of_ne_zero hw⟩ := by
    rw [equivBits_lagrangeDecode_zero_eq_parity hw ν C₁_fn (gridPt z) (V_dir i)]
    dsimp only [dirTrial]
    rw [Circuit.eval_comp, B.eval_parityCirc, parity, parityOn_eq_sum, parityOn_eq_sum]
    have hto : activePairs.toFinset =
        (univ.filter fun jl : Fin (bfnwD K + 1) × Fin (bfnwW K) =>
          lagrangeMask hw (lagrangeWeight ν jl.1) jl.2 = true) := by
      ext jl; simp [hact_mem]
    symm
    refine (Finset.sum_congr hto.symm fun _ _ => rfl).trans ?_
    rw [List.sum_toFinset _ hact_nodup, ← Fin.sum_univ_fun_getElem activePairs]
    refine sum_congr rfl fun idx _ => ?_
    simp only [Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_pi, Function.comp_apply,
      Equiv.symm_apply_apply, hshift_eval, hC₁_eval]
    rfl
  refine ⟨Cf, fun z => ?_, ?_, ?_⟩
  · funext o; rw [Subsingleton.elim o 0, single_apply]
    dsimp only [Cf]
    rw [Circuit.eval_comp, B.eval_strictMaj]
    have hfun : (Circuit.pi dirTrial).eval I z =
        fun i => BinaryField.equivBits hw (lagrangeDecode ν C₁_fn (gridPt z) (V_dir i))
          ⟨0, Nat.pos_of_ne_zero hw⟩ :=
      funext fun i => by rw [Circuit.eval_pi]; exact hdir_eval i z
    rw [hfun]
    exact hV_dir z (mem_univ z)
  · have hpi_d : (Circuit.pi dirTrial).depth ≤
        C₁_circ.depth + 1 + B.depParity ((bfnwD K + 1) * bfnwW K) :=
      Circuit.depth_pi_le _ fun i => by
        dsimp only [dirTrial]
        have hev : (Circuit.pi fun pos : Fin ((bfnwD K + 1) * bfnwW K) =>
            (Circuit.wiring σ fun _ : Fin 1 => (finProdFinEquiv.symm pos).2).comp
              (C₁_circ.comp (shiftCirc (V_dir i) (finProdFinEquiv.symm pos).1))).depth ≤
            C₁_circ.depth + 1 := Circuit.depth_pi_le _ fun pos => by
          refine (Circuit.depth_comp_le _ _).trans ?_
          rw [Circuit.depth_wiring, zero_add]
          exact (Circuit.depth_comp_le _ _).trans
            (by have := hshift_dep (V_dir i) (finProdFinEquiv.symm pos).1; omega)
        have h3 := (B.depth_parityCirc_le activePairs.length).trans (B.depParity_mono hact_len)
        have hmid : ((Circuit.wiring σ fun idx : Fin activePairs.length =>
            finProdFinEquiv activePairs[idx.val]).comp
            (Circuit.pi fun pos : Fin ((bfnwD K + 1) * bfnwW K) =>
              (Circuit.wiring σ fun _ : Fin 1 => (finProdFinEquiv.symm pos).2).comp
                (C₁_circ.comp (shiftCirc (V_dir i) (finProdFinEquiv.symm pos).1)))).depth ≤
            C₁_circ.depth + 1 :=
          (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_wiring, zero_add]; exact hev)
        exact (Circuit.depth_comp_le _ _).trans (by omega)
    have hmaj := B.depth_strictMaj_le (4 * K + 3)
    have hcomp := Circuit.depth_comp_le (B.strictMaj (4 * K + 3)) (Circuit.pi dirTrial)
    dsimp only [Cf]
    omega
  · have hdir_sz (i : Fin (4 * K + 3)) :
        (dirTrial i).size ≤
          (bfnwD K + 1) * bfnwW K * (bfnwW K * (2 * C₂.size + 9) + bfnwU K * bfnwW K) +
            B.szParity ((bfnwD K + 1) * bfnwW K) := by
      dsimp only [dirTrial]
      rw [Circuit.size_comp, Circuit.size_comp, Circuit.size_wiring, add_zero, Circuit.size_pi]
      have hsum : ∑ pos : Fin ((bfnwD K + 1) * bfnwW K),
            ((Circuit.wiring σ fun _ : Fin 1 => (finProdFinEquiv.symm pos).2).comp
              (C₁_circ.comp (shiftCirc (V_dir i) (finProdFinEquiv.symm pos).1))).size ≤
          (bfnwD K + 1) * bfnwW K * (bfnwW K * (2 * C₂.size + 9) + bfnwU K * bfnwW K) := by
        calc _ ≤ ∑ _pos : Fin ((bfnwD K + 1) * bfnwW K),
              (bfnwW K * (2 * C₂.size + 9) + bfnwU K * bfnwW K) := sum_le_sum fun pos _ => by
                rw [Circuit.size_comp, Circuit.size_wiring, add_zero, Circuit.size_comp]
                have := hshift_sz (V_dir i) (finProdFinEquiv.symm pos).1
                omega
          _ = _ := by simp
      have hpar := (B.size_parityCirc_le activePairs.length).trans (B.szParity_mono hact_len)
      omega
    dsimp only [Cf]
    rw [Circuit.size_comp, Circuit.size_pi]
    have hmaj := B.size_strictMaj_le (4 * K + 3)
    have hsum_dir : ∑ i : Fin (4 * K + 3), (dirTrial i).size ≤
        (4 * K + 3) *
          ((bfnwD K + 1) * bfnwW K * (bfnwW K * (2 * C₂.size + 9) + bfnwU K * bfnwW K) +
            B.szParity ((bfnwD K + 1) * bfnwW K)) := by
      calc _ ≤ ∑ _i : Fin (4 * K + 3), _ := sum_le_sum fun i _ => hdir_sz i
        _ = _ := by simp
    omega

/-- **Basis-parametric depth-preserving BFNW reconstruction**: if a `B`-basis circuit `C` on
`m ≥ 1` inputs breaks the Nisan–Wigderson generator built from `bfnwHardFn K m f` by `> 1 / 12`,
then `f : BooleanFunction K` is computed by a `B`-basis circuit of depth
`≤ C.depth + bfnwReconDepthAdd B K m` and size `≤ bfnwReconSize B K m C.size`. -/
private theorem exists_bfnw_circuit_of_breaks_bfnw {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K m : ℕ} (hm : 1 ≤ m) (f : BooleanFunction K) (C : Circuit σ m 1)
    (hbreak : (1 : ℝ) / 12 <
      |(#{z : BitString (bfnwSeed K m) |
          C.eval I
            (generator (Design.greedy (bfnwSeed K m) (bfnwNg K m) (bfnwA m) m
              (bfnw_greedy_length_ge K m)) (bfnwHardFn K m f) z) 0 = true} : ℝ) /
          2 ^ bfnwSeed K m -
        (C.satCount I : ℝ) / 2 ^ m|) :
    ∃ Cf : Circuit σ K 1,
      Cf.Computes I (single f) ∧
      Cf.depth ≤ C.depth + bfnwReconDepthAdd B K m ∧
      Cf.size ≤ bfnwReconSize B K m C.size := by
  obtain ⟨C₂, hC₂_d, hC₂_s, hC₂_err⟩ := exists_bfnw_stage12_of_breaks_bfnw B hm f C hbreak
  obtain ⟨Cf, hCf_c, hCf_d, hCf_s⟩ := exists_bfnw_stage34_of_approx B f C₂ hC₂_err
  refine ⟨Cf, hCf_c, ?_, hCf_s.trans ?_⟩
  · dsimp only [bfnwReconDepthAdd]; omega
  · dsimp only [bfnwReconSize]; gcongr

/-- Active truth-table rows of `f` restricted to coordinates `s : Finset (Fin n)`. -/
private noncomputable def dependsOnActive {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)) :
    List (Fin #s → Bool) :=
  open Classical in
  (BitString.enum #s).filter fun v =>
    f fun k => if hk : k ∈ s then v (s.equivFin ⟨k, hk⟩) else false

private theorem length_dependsOnActive_le {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)) :
    (dependsOnActive f s).length ≤ 2 ^ #s := by
  classical
  exact (List.length_filter_le _ _).trans (by rw [BitString.length_enum])

/-- Truth-table DNF soundness shared by `tc0OfDependsOn` and `dmOfDependsOn`. -/
private theorem exists_mem_dependsOnActive_iff {n : ℕ} {f : BooleanFunction n} {s : Finset (Fin n)}
    (hf : DependsOn f (s : Set (Fin n))) (x : BitString n) :
    (∃ v ∈ dependsOnActive f s, ∀ j : Fin #s, x (s.equivFin.symm j).val = v j) ↔ f x = true := by
  classical
  dsimp only [dependsOnActive]
  set e := s.equivFin
  constructor
  · rintro ⟨v, hv_mem, hveq⟩
    have hv := (List.mem_filter.1 hv_mem).2
    have hfx : f (fun k => if hk : k ∈ s then v (e ⟨k, hk⟩) else false) = f x := by
      refine hf fun k hk => ?_
      have hkm : k ∈ s := Finset.mem_coe.1 hk
      simp only [hkm, ↓reduceDIte]
      simpa only [Equiv.symm_apply_apply] using (hveq (e ⟨k, hkm⟩)).symm
    rw [← hfx]; exact hv
  · intro hfx
    let vx : Fin #s → Bool := fun j => x (e.symm j).val
    have hvx_eq : f (fun k => if hk : k ∈ s then vx (e ⟨k, hk⟩) else false) = f x := by
      refine hf fun k hk => ?_
      have hkm : k ∈ s := Finset.mem_coe.1 hk
      simp only [hkm, ↓reduceDIte, vx, Equiv.symm_apply_apply]
    exact ⟨vx, List.mem_filter.2 ⟨BitString.mem_enum #s vx, hvx_eq.trans hfx⟩, fun _ => rfl⟩

end BFNWBasisReconstruction

section TC0Reconstruction

/-- Depth-3 DNF in `Unbounded.extSignature` for a function depending on `s : Finset (Fin n)`. -/
private noncomputable def tc0OfDependsOn {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)) :
    Circuit Unbounded.extSignature n 1 :=
  let e := s.equivFin
  let active := dependsOnActive f s
  let minterm (v : Fin #s → Bool) : Circuit Unbounded.extSignature n 1 :=
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and #s)) id).comp
      (Circuit.pi fun j : Fin #s =>
        if v j then Circuit.wiring Unbounded.extSignature fun _ => (e.symm j).val
        else Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) fun _ => (e.symm j).val)
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or active.length)) id).comp
    (Circuit.pi fun idx : Fin active.length => minterm active[idx.val])

private theorem eval_tc0OfDependsOn {n : ℕ} {f : BooleanFunction n} {s : Finset (Fin n)}
    (hf : DependsOn f (s : Set (Fin n))) (x : BitString n) :
    (tc0OfDependsOn f s).eval (Unbounded.extInterpretation majority) x 0 = f x := by
  dsimp only [tc0OfDependsOn]
  set e := s.equivFin
  set active := dependsOnActive f s
  have hmin (v : Fin #s → Bool) :
      ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and #s)) id).comp
        (Circuit.pi fun j : Fin #s =>
          if v j then Circuit.wiring Unbounded.extSignature fun _ => (e.symm j).val
          else Circuit.oneGate (σ :=
              Unbounded.extSignature) (.ac .not) fun _ => (e.symm j).val)).eval
        (Unbounded.extInterpretation majority) x 0 =
        decide (∀ j : Fin #s, x (e.symm j).val = v j) := by
    rw [Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_and, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    refine forall_congr' fun j => ?_
    simp only [id_eq, Circuit.eval_pi]
    cases hv : v j
    · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_oneGate,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_not, Bool.not_eq_true']
    · simp only [↓reduceIte, Circuit.eval_wiring, Function.comp_apply]
  rw [Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or, Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [id_eq, Circuit.eval_pi]
  simp_rw [hmin, decide_eq_true_eq]
  rw [← exists_mem_dependsOnActive_iff hf x]
  exact ⟨fun ⟨idx, hidx⟩ => ⟨active[idx.val], List.getElem_mem idx.isLt, hidx⟩,
    fun ⟨v, hv, hveq⟩ => let ⟨idx, hlt, heq⟩ := List.getElem_of_mem hv; ⟨⟨idx, hlt⟩, heq ▸ hveq⟩⟩

private theorem depth_tc0OfDependsOn_le {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)) :
    (tc0OfDependsOn f s).depth ≤ 3 := by
  dsimp only [tc0OfDependsOn]
  set e := s.equivFin
  set active := dependsOnActive f s
  let minterm (v : Fin #s → Bool) : Circuit Unbounded.extSignature n 1 :=
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and #s)) id).comp
      (Circuit.pi fun j : Fin #s =>
        if v j then Circuit.wiring Unbounded.extSignature fun _ => (e.symm j).val
        else Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) fun _ => (e.symm j).val)
  have hpi : (Circuit.pi fun idx : Fin active.length => minterm active[idx.val]).depth ≤ 2 := by
    refine Circuit.depth_pi_le _ fun idx => ?_
    have hlit : (Circuit.pi fun j : Fin #s =>
        if active[idx.val] j then Circuit.wiring Unbounded.extSignature fun _ => (e.symm j).val
        else Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) fun _ =>
          (e.symm j).val).depth ≤ 1 := Circuit.depth_pi_le _ fun j => by
      split_ifs
      · simp only [Circuit.depth_wiring, zero_le_one]
      · exact (Circuit.depth_oneGate _ _).le
    exact (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_oneGate]; omega)
  have htop := Circuit.depth_comp_le
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or active.length)) id)
    (Circuit.pi fun idx : Fin active.length => minterm active[idx.val])
  rw [Circuit.depth_oneGate] at htop
  exact htop.trans (by omega)

private theorem size_tc0OfDependsOn_le {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)) :
    (tc0OfDependsOn f s).size ≤ 2 ^ #s * (#s + 1) + 1 := by
  dsimp only [tc0OfDependsOn]
  set e := s.equivFin
  set active := dependsOnActive f s
  rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
  have hact : active.length ≤ 2 ^ #s := length_dependsOnActive_le f s
  have hterm : ∀ v : Fin #s → Bool,
      ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and #s)) id).comp
        (Circuit.pi fun j : Fin #s =>
          if v j then Circuit.wiring Unbounded.extSignature fun _ => (e.symm j).val
          else Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) fun _ =>
            (e.symm j).val)).size ≤ #s + 1 := fun v => by
    rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
    have hs : (∑ j : Fin #s, (if v j then
        Circuit.wiring Unbounded.extSignature fun _ : Fin 1 => (e.symm j).val
      else Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) fun _ =>
        (e.symm j).val).size) ≤ #s := by
      calc _ ≤ ∑ _j : Fin #s, 1 := sum_le_sum fun j _ => by split_ifs <;> simp
        _ = #s := by simp
    exact Nat.add_le_add_right hs 1
  have hsum : ∑ idx : Fin active.length,
      ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and #s)) id).comp
        (Circuit.pi fun j : Fin #s =>
          if active[idx.val] j then Circuit.wiring Unbounded.extSignature fun _ => (e.symm j).val
          else Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) fun _ =>
            (e.symm j).val)).size ≤ active.length * (#s + 1) := by
    calc _ ≤ ∑ _idx : Fin active.length, (#s + 1) := sum_le_sum fun idx _ => hterm _
      _ = _ := by simp
  exact Nat.add_le_add_right (hsum.trans (Nat.mul_le_mul_right (#s + 1) hact)) 1

/-- Depth-`≤ 3` 2-input XOR gadget in `Unbounded.extSignature` (`AC⁰`). -/
private def tc0Xor2 : Circuit Unbounded.extSignature 2 1 :=
  let x0 : Circuit Unbounded.extSignature 2 1 := Circuit.wiring _ fun _ => (0 : Fin 2)
  let x1 : Circuit Unbounded.extSignature 2 1 := Circuit.wiring _ fun _ => (1 : Fin 2)
  let nx0 : Circuit Unbounded.extSignature 2 1 := Unbounded.notCircuit Unbounded.toExt x0
  let nx1 : Circuit Unbounded.extSignature 2 1 := Unbounded.notCircuit Unbounded.toExt x1
  Unbounded.binCircuit Unbounded.toExt (.or 2) rfl
    (Unbounded.binCircuit Unbounded.toExt (.and 2) rfl x0 nx1)
    (Unbounded.binCircuit Unbounded.toExt (.and 2) rfl nx0 x1)

private theorem eval_tc0Xor2 (v : BitString 2) :
    tc0Xor2.eval (Unbounded.extInterpretation majority) v 0 = (v 0 ^^ v 1) := by
  simp only [tc0Xor2, Unbounded.eval_binCircuit_or, Unbounded.eval_binCircuit_and,
    Unbounded.eval_notCircuit, Circuit.eval_wiring, Function.comp_apply]
  cases v 0 <;> cases v 1 <;> rfl

private theorem depth_tc0Xor2_le : tc0Xor2.depth ≤ 3 := by
  dsimp only [tc0Xor2]
  circuit_bound

private theorem size_tc0Xor2 : tc0Xor2.size = 5 := by
  simp [tc0Xor2]

/-- `TC⁰` circuit computing `strictMajority j` via `thresholdCircuitOfMajority`. -/
private def tc0StrictMajority (j : ℕ) : Circuit Unbounded.extSignature j 1 :=
  thresholdCircuitOfMajority Unbounded.toExt
    (Circuit.oneGate (σ := Unbounded.extSignature) (.gate (j + (j + 2))) id) (j / 2 + 1)

private theorem eval_tc0StrictMajority (j : ℕ) (v : BitString j) :
    (tc0StrictMajority j).eval (Unbounded.extInterpretation majority) v 0 = strictMajority j v := by
  dsimp only [tc0StrictMajority]
  have hM : (Circuit.oneGate (σ := Unbounded.extSignature) (.gate (j + (j + 2))) id).Computes
      (Unbounded.extInterpretation majority) (single (majority (j + (j + 2)))) := fun z => by
    funext o; rw [Subsingleton.elim o 0]; rfl
  exact eval_thresholdCircuitOfMajority hM (by omega) v

private theorem depth_tc0StrictMajority_le (j : ℕ) : (tc0StrictMajority j).depth ≤ 2 := by
  dsimp only [tc0StrictMajority]
  exact (depth_thresholdCircuitOfMajority_le _).trans (by simp)

private theorem size_tc0StrictMajority (j : ℕ) : (tc0StrictMajority j).size = 3 := by
  simp [tc0StrictMajority, size_thresholdCircuitOfMajority]

/-- `TC⁰` parity circuit on `N` inputs (depth `≤ 6`, size `≤ 6 * N + 3`). -/
private def tc0Parity (N : ℕ) : Circuit Unbounded.extSignature N 1 :=
  (Threshold.parityCircuit N).simulate Threshold.majorityCircuit

private theorem eval_tc0Parity (N : ℕ) (v : BitString N) :
    (tc0Parity N).eval (Unbounded.extInterpretation majority) v 0 = parity N v := by
  dsimp only [tc0Parity]
  rw [congrFun (Circuit.eval_simulate _ _ Threshold.computes_majorityCircuit) v]
  exact congrFun (Threshold.computes_parityCircuit v) 0

private theorem depth_tc0Parity_le (N : ℕ) : (tc0Parity N).depth ≤ 6 := by
  dsimp only [tc0Parity]
  exact (Circuit.depth_simulate_le _ _).trans
    (((Threshold.parityCircuit N).depthWith_le_mul_depth fun _ =>
      Threshold.depth_majorityCircuit_le _).trans
      (Nat.mul_le_mul_left 2 Threshold.depth_parityCircuit_le))

private theorem size_tc0Parity_le (N : ℕ) : (tc0Parity N).size ≤ 6 * N + 3 := by
  dsimp only [tc0Parity]
  have h1 := (Circuit.size_simulate _ _).trans_le
    ((Threshold.parityCircuit N).program.cost_le_mul Threshold.size_majorityCircuit_le)
  rw [Threshold.size_parityCircuit] at h1
  omega

/-- Constant-depth `TC⁰` input hardwiring of `BitString n` via a `Fin m → Fin n ⊕ Bool` map. -/
private def tc0SubCircuit {n m : ℕ} (ρ : Fin m → Fin n ⊕ Bool) :
    Circuit Unbounded.extSignature n m :=
  let φ : Boolean.signature.Hom Unbounded.extSignature :=
    Unbounded.toExt.comp Unbounded.deMorganToUnbounded
  (substituteCircuit ρ).mapOp φ

private theorem eval_tc0SubCircuit {n m : ℕ} (ρ : Fin m → Fin n ⊕ Bool) (x : BitString n) :
    (tc0SubCircuit ρ).eval (Unbounded.extInterpretation majority) x = substitute ρ x := by
  let φ : Boolean.signature.Hom Unbounded.extSignature :=
    Unbounded.toExt.comp Unbounded.deMorganToUnbounded
  have : φ.Preserves Boolean.interpretation (Unbounded.extInterpretation majority) :=
    Signature.Hom.Preserves.comp (Unbounded.preserves_toExt majority)
      Unbounded.preserves_deMorganToUnbounded
  simpa only [tc0SubCircuit, eval_substituteCircuit] using
    Circuit.eval_mapOp (I := Boolean.interpretation) (J := Unbounded.extInterpretation majority)
      (φ := φ) (substituteCircuit ρ) x

private theorem depth_tc0SubCircuit_le {n m : ℕ} (ρ : Fin m → Fin n ⊕ Bool) :
    (tc0SubCircuit ρ).depth ≤ 1 := by
  simpa only [tc0SubCircuit, Circuit.depth_mapOp] using depth_substituteCircuit_le ρ

private theorem size_tc0SubCircuit {n m : ℕ} (ρ : Fin m → Fin n ⊕ Bool) :
    (tc0SubCircuit ρ).size = 2 := by
  simp only [tc0SubCircuit, Circuit.size_mapOp, size_substituteCircuit]

/-- `TC⁰` (`Unbounded.extSignature` under `majority`) instantiation of `BFNWBasis`. -/
private noncomputable def tc0Basis :
    BFNWBasis Unbounded.extSignature (Unbounded.extInterpretation majority) where
  constCircuit := fun b => Unbounded.constCircuit Unbounded.toExt b
  eval_constCircuit := fun b x => Unbounded.eval_constCircuit b x 0
  depth_constCircuit_le := fun b => Unbounded.depth_constCircuit_le b
  size_constCircuit_le := fun b => (Unbounded.size_constCircuit b).le
  notCircuit := Unbounded.notCircuit Unbounded.toExt
  eval_notCircuit := fun C x => Unbounded.eval_notCircuit C x 0
  depth_notCircuit_le := Unbounded.depth_notCircuit_le
  size_notCircuit_le := fun C => (Unbounded.size_notCircuit C).le
  subCircuit := tc0SubCircuit
  eval_subCircuit := eval_tc0SubCircuit
  depth_subCircuit_le := depth_tc0SubCircuit_le
  size_subCircuit_le := fun ρ => (size_tc0SubCircuit ρ).le
  ofDependsOn := tc0OfDependsOn
  depOfDependsOn := fun _ => 3
  szOfDependsOn := fun a => 2 ^ a * (a + 1) + 1
  depOfDependsOn_mono := fun _ _ _ => le_rfl
  depOfDependsOn_ge_one := fun _ => by decide
  szOfDependsOn_mono := fun _ _ h => by dsimp only; gcongr
  szOfDependsOn_ge_one := fun _ => by omega
  eval_ofDependsOn := eval_tc0OfDependsOn
  depth_ofDependsOn_le := depth_tc0OfDependsOn_le
  size_ofDependsOn_le := size_tc0OfDependsOn_le
  strictMaj := tc0StrictMajority
  depStrictMaj := fun _ => 2
  szStrictMaj := fun _ => 3
  depStrictMaj_mono := fun _ _ _ => le_rfl
  szStrictMaj_mono := fun _ _ _ => le_rfl
  eval_strictMaj := eval_tc0StrictMajority
  depth_strictMaj_le := depth_tc0StrictMajority_le
  size_strictMaj_le := fun j => (size_tc0StrictMajority j).le
  xor2 := tc0Xor2
  eval_xor2 := fun u v => by
    simpa only [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
      show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_left, Fin.append_right] using
      eval_tc0Xor2 (Fin.append u v)
  depth_xor2_le := depth_tc0Xor2_le
  size_xor2_le := size_tc0Xor2.le
  parityCirc := tc0Parity
  depParity := fun _ => 6
  szParity := fun N => 6 * N + 3
  depParity_mono := fun _ _ _ => le_rfl
  szParity_mono := fun _ _ h => by dsimp only; omega
  eval_parityCirc := eval_tc0Parity
  depth_parityCirc_le := depth_tc0Parity_le
  size_parityCirc_le := size_tc0Parity_le

end TC0Reconstruction

section DeMorganReconstruction

private def dmAndGate : Circuit Boolean.signature (1 + 1) 1 :=
  Circuit.oneGate (σ := Boolean.signature) .and id

private def dmOrGate : Circuit Boolean.signature (1 + 1) 1 :=
  Circuit.oneGate (σ := Boolean.signature) .or id

private def dmConstFalse (n : ℕ) : Circuit Boolean.signature n 1 :=
  Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0

private def dmConstTrue (n : ℕ) : Circuit Boolean.signature n 1 :=
  Circuit.oneGate (σ := Boolean.signature) (.const true) Fin.elim0

private def dmNot {n : ℕ} (C : Circuit Boolean.signature n 1) : Circuit Boolean.signature n 1 :=
  (Circuit.oneGate (σ := Boolean.signature) .not id).comp C

private theorem eval_dmAndGate (u v : BitString 1) :
    dmAndGate.eval Boolean.interpretation (Fin.append u v) 0 = (u 0 && v 0) := by
  simp only [dmAndGate, Circuit.eval_oneGate, Boolean.interpretation, id_eq]
  have h0 : Fin.append u v (0 : Fin 2) = u 0 := Fin.append_left u v 0
  have h1 : Fin.append u v (1 : Fin 2) = v 0 := Fin.append_right u v 0
  rw [h0, h1]

private theorem eval_dmOrGate (u v : BitString 1) :
    dmOrGate.eval Boolean.interpretation (Fin.append u v) 0 = (u 0 || v 0) := by
  simp only [dmOrGate, Circuit.eval_oneGate, Boolean.interpretation, id_eq]
  have h0 : Fin.append u v (0 : Fin 2) = u 0 := Fin.append_left u v 0
  have h1 : Fin.append u v (1 : Fin 2) = v 0 := Fin.append_right u v 0
  rw [h0, h1]

private theorem eval_dmNot {n : ℕ} (C : Circuit Boolean.signature n 1) (x : BitString n) :
    (dmNot C).eval Boolean.interpretation x 0 = !C.eval Boolean.interpretation x 0 := by
  simp [dmNot, Boolean.interpretation]

private theorem eval_balanced_dmGate {n : ℕ} (gate : Circuit Boolean.signature (1 + 1) 1)
    (init : Circuit Boolean.signature n 1) (op : Bool → Bool → Bool) (e₀ : Bool)
    [Std.Associative op] [Std.LawfulIdentity op e₀]
    (hgate : ∀ u v : BitString 1,
      gate.eval Boolean.interpretation (Fin.append u v) 0 = op (u 0) (v 0))
    (l : List (Circuit Boolean.signature n 1)) (x : BitString n)
    (hinit : init.eval Boolean.interpretation x 0 = e₀) :
    (Circuit.balanced gate init l).eval Boolean.interpretation x 0 =
      (l.map fun C => C.eval Boolean.interpretation x 0).foldr op e₀ := by
  rw [Circuit.eval_balanced]
  have hhom := List.balancedFold_hom (f := fun C : Circuit Boolean.signature n 1 =>
      C.eval Boolean.interpretation x)
    (op := fun u v : BitString 1 => gate.eval Boolean.interpretation (Fin.append u v))
    (e := init.eval Boolean.interpretation x)
    (g := fun u : BitString 1 => u 0) (op' := op) hgate l
  rw [hhom, hinit, List.balancedFold_eq_foldr]
  rfl

private theorem eval_balanced_dmAnd {n : ℕ} (l : List (Circuit Boolean.signature n 1))
    (x : BitString n) :
    (Circuit.balanced dmAndGate (dmConstTrue n) l).eval Boolean.interpretation x 0 =
      decide (∀ C ∈ l, C.eval Boolean.interpretation x 0 = true) := by
  rw [eval_balanced_dmGate dmAndGate (dmConstTrue n) (· && ·) true eval_dmAndGate l x rfl]
  induction l with
  | nil => simp
  | cons C rest ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, or_imp, forall_and, forall_eq]

private theorem eval_balanced_dmOr {n : ℕ} (l : List (Circuit Boolean.signature n 1))
    (x : BitString n) :
    (Circuit.balanced dmOrGate (dmConstFalse n) l).eval Boolean.interpretation x 0 =
      decide (∃ C ∈ l, C.eval Boolean.interpretation x 0 = true) := by
  rw [eval_balanced_dmGate dmOrGate (dmConstFalse n) (· || ·) false eval_dmOrGate l x rfl]
  induction l with
  | nil => simp
  | cons C rest ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, or_and_right, exists_or,
      exists_eq_left]

/-- Balanced De Morgan conjunction matching assignment `v` on coordinates `s`. -/
private noncomputable def dmMinterm {n : ℕ} (s : Finset (Fin n)) (v : Fin #s → Bool) :
    Circuit Boolean.signature n 1 :=
  Circuit.balanced dmAndGate (dmConstTrue n)
    (List.ofFn fun j : Fin #s =>
      if v j then Circuit.wiring Boolean.signature fun _ => (s.equivFin.symm j).val
      else Circuit.oneGate (σ := Boolean.signature) .not fun _ => (s.equivFin.symm j).val)

/-- Balanced De Morgan DNF for any function depending only on `s : Finset (Fin n)`. -/
private noncomputable def dmOfDependsOn {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)) :
    Circuit Boolean.signature n 1 :=
  Circuit.balanced dmOrGate (dmConstFalse n) ((dependsOnActive f s).map (dmMinterm s))

private theorem eval_dmOfDependsOn {n : ℕ} {f : BooleanFunction n} {s : Finset (Fin n)}
    (hf : DependsOn f (s : Set (Fin n))) (x : BitString n) :
    (dmOfDependsOn f s).eval Boolean.interpretation x 0 = f x := by
  have hmin (v : Fin #s → Bool) :
      (dmMinterm s v).eval Boolean.interpretation x 0 =
        decide (∀ j : Fin #s, x (s.equivFin.symm j).val = v j) := by
    rw [dmMinterm, eval_balanced_dmAnd, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    refine forall_congr' fun j => ?_
    cases hv : v j
    · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_oneGate, Boolean.interpretation,
        Bool.not_eq_true']
    · simp only [↓reduceIte, Circuit.eval_wiring, Function.comp_apply]
  rw [dmOfDependsOn, eval_balanced_dmOr, Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [List.mem_map, exists_exists_and_eq_and, hmin, decide_eq_true_eq]
  exact exists_mem_dependsOnActive_iff hf x

private theorem depth_dmOfDependsOn_le {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)) :
    (dmOfDependsOn f s).depth ≤ #s + Nat.clog 2 #s + 2 := by
  have hmin_d (v : Fin #s → Bool) : (dmMinterm s v).depth ≤ Nat.clog 2 #s + 1 := by
    have h := Circuit.depth_balanced_le_max dmAndGate (dmConstTrue n) (D := 1)
      (l := List.ofFn fun j : Fin #s =>
        if v j then Circuit.wiring Boolean.signature fun _ => (s.equivFin.symm j).val
        else Circuit.oneGate (σ := Boolean.signature) .not fun _ => (s.equivFin.symm j).val)
      fun C hC => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC
        split_ifs
        · simp only [Circuit.depth_wiring, zero_le_one]
        · exact (Circuit.depth_oneGate _ _).le
    have hdm1 : dmAndGate.depth = 1 := Circuit.depth_oneGate _ _
    have hc1 : (dmConstTrue n).depth = 1 := Circuit.depth_oneGate _ _
    simp only [hdm1, hc1, one_mul, List.length_ofFn] at h
    exact h.trans (by omega)
  have htot := Circuit.depth_balanced_le_max dmOrGate (dmConstFalse n) (D := Nat.clog 2 #s + 1)
    (l := (dependsOnActive f s).map (dmMinterm s)) fun C hC => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 hC
      exact hmin_d v
  have hor1 : dmOrGate.depth = 1 := Circuit.depth_oneGate _ _
  have hc1 : (dmConstFalse n).depth = 1 := Circuit.depth_oneGate _ _
  have hclog : Nat.clog 2 (dependsOnActive f s).length ≤ #s :=
    Nat.clog_le_of_le_pow (length_dependsOnActive_le f s)
  simp only [hor1, hc1, one_mul, List.length_map] at htot
  exact htot.trans (by omega)

private theorem size_dmOfDependsOn_le {n : ℕ} (f : BooleanFunction n) (s : Finset (Fin n)) :
    (dmOfDependsOn f s).size ≤ 2 ^ #s * (2 * #s + 2) + 1 := by
  set active := dependsOnActive f s
  have hmin_sz (v : Fin #s → Bool) : (dmMinterm s v).size ≤ 2 * #s + 1 := by
    let ls : List (Circuit Boolean.signature n 1) :=
      List.ofFn fun j : Fin #s =>
        if v j then Circuit.wiring Boolean.signature fun _ => (s.equivFin.symm j).val
        else Circuit.oneGate (σ := Boolean.signature) .not fun _ => (s.equivFin.symm j).val
    have h := Circuit.size_balanced_le dmAndGate (dmConstTrue n) ls
    have hsum : (ls.map Circuit.size).sum ≤ #s := by
      dsimp only [ls]
      rw [List.map_ofFn, List.sum_ofFn]
      calc ∑ j : Fin #s,
            (if v j then Circuit.wiring Boolean.signature fun _ : Fin 1 => (s.equivFin.symm j).val
              else Circuit.oneGate (σ := Boolean.signature) .not fun _ =>
                (s.equivFin.symm j).val).size
          ≤ ∑ _j : Fin #s, 1 := sum_le_sum fun j _ => by split_ifs <;> simp
        _ = #s := by simp
    have hlen : ls.length = #s := List.length_ofFn
    have ha1 : dmAndGate.size = 1 := rfl
    have hc1 : (dmConstTrue n).size = 1 := rfl
    rw [hlen, ha1, hc1, mul_one] at h
    exact h.trans (by omega)
  have hbal := Circuit.size_balanced_le dmOrGate (dmConstFalse n) (active.map (dmMinterm s))
  have hsum : ((active.map (dmMinterm s)).map Circuit.size).sum ≤ active.length * (2 * #s + 1) := by
    calc _ ≤ ((active.map (dmMinterm s)).map fun _ => 2 * #s + 1).sum := by
          refine List.sum_le_sum fun C hC => ?_
          obtain ⟨v, _, rfl⟩ := List.mem_map.1 hC
          exact hmin_sz v
      _ = active.length * (2 * #s + 1) := by
          rw [List.map_const', List.length_map, List.sum_replicate, smul_eq_mul]
  have ho1 : dmOrGate.size = 1 := rfl
  have hc1 : (dmConstFalse n).size = 1 := rfl
  simp only [ho1, hc1, mul_one, List.length_map] at hbal
  have hmul : active.length * (2 * #s + 2) ≤ 2 ^ #s * (2 * #s + 2) :=
    Nat.mul_le_mul_right (2 * #s + 2) (length_dependsOnActive_le f s)
  have hlin : active.length * (2 * #s + 1) + active.length = active.length * (2 * #s + 2) := by ring
  have hsub : active.length - 1 ≤ active.length := Nat.sub_le _ _
  exact hbal.trans (by omega)

/-- Depth-`≤ 3`, size-`5` De Morgan 2-input XOR gate. -/
private def dmXor2 : Circuit Boolean.signature (1 + 1) 1 :=
  let x0 : Circuit Boolean.signature 2 1 := Circuit.wiring _ fun _ => (0 : Fin 2)
  let x1 : Circuit Boolean.signature 2 1 := Circuit.wiring _ fun _ => (1 : Fin 2)
  dmOrGate.comp
    ((dmAndGate.comp (x0.append (dmNot x1))).append (dmAndGate.comp ((dmNot x0).append x1)))

private theorem eval_dmXor2 (u v : BitString 1) :
    dmXor2.eval Boolean.interpretation (Fin.append u v) 0 = (u 0 ^^ v 0) := by
  have h0 : Fin.append u v (0 : Fin 2) = u 0 := Fin.append_left u v 0
  have h1 : Fin.append u v (1 : Fin 2) = v 0 := Fin.append_right u v 0
  dsimp only [dmXor2]
  rw [Circuit.eval_comp, Circuit.eval_append, eval_dmOrGate,
    Circuit.eval_comp, Circuit.eval_append, eval_dmAndGate,
    Circuit.eval_comp, Circuit.eval_append, eval_dmAndGate,
    eval_dmNot, eval_dmNot]
  simp only [Circuit.eval_wiring, Function.comp_apply, h0, h1]
  cases u 0 <;> cases v 0 <;> rfl

private theorem depth_dmXor2_le : dmXor2.depth ≤ 3 := by
  dsimp only [dmXor2, dmNot, dmAndGate, dmOrGate]
  circuit_bound

private theorem size_dmXor2 : dmXor2.size = 5 := by
  simp [dmXor2, dmNot, dmAndGate, dmOrGate]

/-- Balanced De Morgan parity circuit on `N` inputs (depth `≤ 3 * ⌈log₂ N⌉ + 1`,
size `≤ 5 * N + 1`). -/
private def dmParity (N : ℕ) : Circuit Boolean.signature N 1 :=
  Circuit.balanced dmXor2 (dmConstFalse N)
    (List.ofFn fun i : Fin N => Circuit.wiring Boolean.signature fun _ => i)

private theorem eval_dmParity (N : ℕ) (v : BitString N) :
    (dmParity N).eval Boolean.interpretation v 0 = parity N v := by
  rw [dmParity, eval_balanced_dmGate dmXor2 (dmConstFalse N) (· ^^ ·) false eval_dmXor2 _ v rfl,
    parity, parityOn_eq_sum, List.map_ofFn]
  have hmap : List.ofFn ((fun C : Circuit Boolean.signature N 1 =>
      C.eval Boolean.interpretation v 0) ∘ fun i : Fin N =>
        Circuit.wiring Boolean.signature fun _ : Fin 1 => i) = List.ofFn v := rfl
  rw [hmap]
  have hfold : ∀ (l : List Bool), l.foldr (· ^^ ·) false = l.sum := by
    intro l; induction l with
    | nil => rfl
    | cons b bs ih => simp [ih]; rfl
  rw [hfold, List.sum_ofFn]

private theorem depth_dmParity_le (N : ℕ) : (dmParity N).depth ≤ 3 * Nat.clog 2 N + 1 := by
  dsimp only [dmParity]
  have h := Circuit.depth_balanced_le_max dmXor2 (dmConstFalse N) (D := 0)
    (l := List.ofFn fun i : Fin N => Circuit.wiring Boolean.signature fun _ => i)
    fun C hC => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hC
      rw [Circuit.depth_wiring]
  have hc1 : (dmConstFalse N).depth = 1 := Circuit.depth_oneGate _ _
  have hx := depth_dmXor2_le
  have hmul := Nat.mul_le_mul_right (Nat.clog 2 N) hx
  simp only [hc1, List.length_ofFn] at h
  omega

private theorem size_dmParity_le (N : ℕ) : (dmParity N).size ≤ 5 * N + 1 := by
  dsimp only [dmParity]
  have h := Circuit.size_balanced_le dmXor2 (dmConstFalse N)
    (List.ofFn fun i : Fin N => Circuit.wiring Boolean.signature fun _ => i)
  have hsum : ((List.ofFn fun i : Fin N =>
      Circuit.wiring Boolean.signature fun _ : Fin 1 => i).map Circuit.size).sum = 0 := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, Circuit.size_wiring, sum_const_zero]
  have hx := size_dmXor2
  have hc1 : (dmConstFalse N).size = 1 := rfl
  simp only [hsum, hx, hc1, List.length_ofFn] at h
  omega

/-- Logarithmic-depth De Morgan `strictMajority j` circuit via `thresholdDeMorganCircuit`. -/
private def dmStrictMajority (j : ℕ) : Circuit Boolean.signature j 1 :=
  thresholdDeMorganCircuit j (j / 2 + 1)

private theorem eval_dmStrictMajority (j : ℕ) (v : BitString j) :
    (dmStrictMajority j).eval Boolean.interpretation v 0 = strictMajority j v :=
  congrFun (computes_thresholdDeMorganCircuit j (j / 2 + 1) v) 0

private theorem depth_dmStrictMajority_le (j : ℕ) :
    (dmStrictMajority j).depth ≤ 2 + 23 * Nat.clog 2 (j + 2) :=
  (depth_thresholdDeMorganCircuit_le j (j / 2 + 1)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 23 (Nat.clog_mono_right 2 (by omega))) 2)

private theorem size_dmStrictMajority_le (j : ℕ) :
    (dmStrictMajority j).size ≤ 100 * (j + 2) ^ 3 := by
  have h := size_thresholdDeMorganCircuit_le j (j / 2 + 1)
  have hcl : Nat.clog 2 (j + 1) ≤ j := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have h23 : (j + 2) ^ 2 ≤ (j + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h13 : j + 2 ≤ (j + 2) ^ 3 := Nat.le_self_pow (by decide) _
  dsimp only [dmStrictMajority]
  nlinarith

/-- De Morgan (`Boolean.signature`) instantiation of `BFNWBasis`. -/
private noncomputable def dmBasis : BFNWBasis Boolean.signature Boolean.interpretation where
  constCircuit := fun b => Circuit.oneGate (σ := Boolean.signature) (.const b) Fin.elim0
  eval_constCircuit := fun _ _ => rfl
  depth_constCircuit_le := fun _ => (Circuit.depth_oneGate _ _).le
  size_constCircuit_le := fun _ => (Circuit.size_oneGate _ _).le
  notCircuit := dmNot
  eval_notCircuit := eval_dmNot
  depth_notCircuit_le := fun C =>
    (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_oneGate]; omega)
  size_notCircuit_le := fun C => by
    simp only [dmNot, Circuit.size_comp, Circuit.size_oneGate]; omega
  subCircuit := substituteCircuit
  eval_subCircuit := eval_substituteCircuit
  depth_subCircuit_le := depth_substituteCircuit_le
  size_subCircuit_le := fun ρ => (size_substituteCircuit ρ).le
  ofDependsOn := dmOfDependsOn
  depOfDependsOn := fun a => a + Nat.clog 2 a + 2
  szOfDependsOn := fun a => 2 ^ a * (2 * a + 2) + 1
  depOfDependsOn_mono := fun _ _ h =>
    Nat.add_le_add_right (Nat.add_le_add h (Nat.clog_mono_right 2 h)) 2
  depOfDependsOn_ge_one := fun _ => by omega
  szOfDependsOn_mono := fun _ _ h => by dsimp only; gcongr
  szOfDependsOn_ge_one := fun _ => by omega
  eval_ofDependsOn := eval_dmOfDependsOn
  depth_ofDependsOn_le := depth_dmOfDependsOn_le
  size_ofDependsOn_le := size_dmOfDependsOn_le
  strictMaj := dmStrictMajority
  depStrictMaj := fun j => 2 + 23 * Nat.clog 2 (j + 2)
  szStrictMaj := fun j => 100 * (j + 2) ^ 3
  depStrictMaj_mono := fun _ _ h =>
    Nat.add_le_add_left (Nat.mul_le_mul_left 23 (Nat.clog_mono_right 2 (by omega))) 2
  szStrictMaj_mono := fun _ _ h => by dsimp only; gcongr
  eval_strictMaj := eval_dmStrictMajority
  depth_strictMaj_le := depth_dmStrictMajority_le
  size_strictMaj_le := size_dmStrictMajority_le
  xor2 := dmXor2
  eval_xor2 := eval_dmXor2
  depth_xor2_le := depth_dmXor2_le
  size_xor2_le := size_dmXor2.le
  parityCirc := dmParity
  depParity := fun N => 3 * Nat.clog 2 N + 1
  szParity := fun N => 5 * N + 1
  depParity_mono := fun _ _ h =>
    Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.clog_mono_right 2 h)) 1
  szParity_mono := fun _ _ h => by dsimp only; omega
  eval_parityCirc := eval_dmParity
  depth_parityCirc_le := depth_dmParity_le
  size_parityCirc_le := size_dmParity_le

end DeMorganReconstruction

/-! ### 6. Native `MultiTapeTM` Deterministic Zero-Advice BFNW `CAPP` Estimator -/

section BFNWEstimator

open ComputableInPolyTime


/-- List-level evaluation of the Hadamard inner product of the low-degree extension `g₀`. -/
private def evalBFNWG0 (tab : List (List (List Bool))) (w b u : ℕ) (E pts : List (List Bool))
    (blk : List Bool) : Bool :=
  BitString.listDot ((blk.drop (u * w)).take w)
    (ldeVal tab w b u E pts ((List.range u).map fun i => (blk.drop (i * w)).take w))

/-- List-level evaluation of the `t`-fold XOR `bfnwHardFn K m f`. -/
private def evalBFNWCore (tab : List (List (List Bool))) (w b u t : ℕ) (E pts : List (List Bool))
    (arg : List Bool) : Bool :=
  let n₀ := u * w + w
  (List.range t).foldl
    (fun acc a => acc ^^ evalBFNWG0 tab w b u E pts ((arg.drop (a * n₀)).take n₀))
    false

private theorem evalBFNWG0_ofFn_eq_aux {K b u w : ℕ} (hw2 : 2 ≤ w) (hbw : b ≤ w)
    (hKu : K ≤ u * b) {L : Language Bool} {gL : List Bool → Bool}
    (hgL : ∀ z, z ∈ L ↔ gL z = true) (Y : BitString (u * w + w)) :
    let hw : w ≠ 0 := by omega
    evalBFNWG0 (fieldTable w) w b u (BitString.enumList b)
      ((BitString.enumList (u * b)).filter fun z => gL (z.take K)) (List.ofFn Y) =
      hardnessEncode (BinaryField.equivBits hw).toEquiv (BinaryField.embed hw hbw)
        (fun z : BitString (u * b) => L.slice K fun i => z (Fin.castLE hKu i)) Y := by
  intro hw
  let L_pad : Language Bool := {z | z.take K ∈ L}
  have hgL_pad : ∀ z, z ∈ L_pad ↔ gL (z.take K) = true := fun z => hgL (z.take K)
  have hslice : L_pad.slice (u * b) =
      fun z : BitString (u * b) => L.slice K fun i => z (Fin.castLE hKu i) := by
    funext z
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    change (List.ofFn z).take K ∈ L ↔ _
    have htake : (List.ofFn z).take K = List.ofFn fun i : Fin K => z (Fin.castLE hKu i) :=
      List.ext_getElem (by simp [hKu]) fun j h₁ h₂ => by
        simp only [List.length_ofFn] at h₂; simp
    rw [htake, ← Language.slice_eq_true_iff]
  have hpts_eq : ((BitString.enumList (u * b)).filter fun z => gL (z.take K)) =
      ((BitString.enumList (u * b)).filter fun z => gL ((z.take (u * b)).take K)) := by
    refine List.filter_congr fun z _ => ?_
    simp only [List.take_take, Nat.min_eq_left hKu]
  set xs : List (List Bool) :=
    (List.range u).map fun i => ((List.ofFn Y).drop (i * w)).take w
  set lde : List Bool := ldeVal (fieldTable w) w b u (BitString.enumList b)
    ((BitString.enumList (u * b)).filter fun z => gL ((z.take (u * b)).take K)) xs
  have hlde_len : lde.length = w := BitString.length_listXor _ _
  have hlast : ((List.ofFn Y).drop (u * w)).take w =
      List.ofFn fun j : Fin w => Y (Fin.natAdd (u * w) j) :=
    List.ext_getElem (by
        simp only [List.length_take, List.length_drop, List.length_ofFn]; omega)
      fun j h₁ h₂ => by
        simp only [List.length_ofFn] at h₂
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
        congr 1
  have htrace : BitString.listDot (List.ofFn fun j : Fin w => Y (Fin.natAdd (u * w) j)) lde =
      BinaryField.equivBits hw (fieldOfBits (BinaryField.basis hw) lde) ⬝ᵥ
        fun j : Fin w => Y (Fin.natAdd (u * w) j) := by
    have hlde_eq : lde =
        List.ofFn (BinaryField.equivBits hw (fieldOfBits (BinaryField.basis hw) lde)) := by
      refine List.ext_getElem (by simp [hlde_len]) fun j h₁ h₂ => ?_
      rw [List.getElem_ofFn, equivBits_fieldOfBits, List.getD_eq_getElem lde false h₁]
    conv_lhs => rw [hlde_eq]
    rw [BitString.listDot_ofFn, dotProduct_comm]
  have hcoord (i : Fin u) :
      fieldOfBits (BinaryField.basis hw) (xs.getD i []) =
        (BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm
          (fun k => Y (Fin.castAdd w k)) i := by
    rw [List.getD_map_range _ [] i.isLt, fieldOfBits_basis, BitString.pointEquiv_symm_apply]
    apply congrArg (BinaryField.equivBits hw).symm
    funext j
    rw [BitString.block_apply, List.getD_take_drop _ (i * w) j.isLt false,
      List.getD_ofFn_of_lt Y (by
        have hi := i.isLt; have hj := j.isLt
        have : i.val * w + w ≤ u * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
        omega) false]
    congr 1; ext; simp only [Fin.val_castAdd, finProdFinEquiv_apply_val]; ring
  rw [evalBFNWG0, hpts_eq, hlast]
  change BitString.listDot (List.ofFn fun j : Fin w => Y (Fin.natAdd (u * w) j)) lde = _
  rw [htrace, fieldOfBits_ldeVal hw2 hbw hgL_pad xs, hslice]
  unfold hardnessEncode
  apply congrArg (· ⬝ᵥ _)
  apply congrArg (BinaryField.equivBits hw)
  apply congrArg (truthTableExtension _ _)
  exact funext hcoord

private theorem evalBFNWCore_ofFn_eq_aux {K b u w t : ℕ} (hw2 : 2 ≤ w) (hbw : b ≤ w)
    (hKu : K ≤ u * b) {L : Language Bool} {gL : List Bool → Bool}
    (hgL : ∀ z, z ∈ L ↔ gL z = true) (X : BitString (t * (u * w + w))) :
    let hw : w ≠ 0 := by omega
    evalBFNWCore (fieldTable w) w b u t (BitString.enumList b)
      ((BitString.enumList (u * b)).filter fun z => gL (z.take K)) (List.ofFn X) =
      xorPower (hardnessEncode (BinaryField.equivBits hw).toEquiv (BinaryField.embed hw hbw)
        (fun z : BitString (u * b) => L.slice K fun i => z (Fin.castLE hKu i))) t X := by
  intro hw
  have hfold : ∀ (l : List ℕ) (f : ℕ → Bool) (init : Bool),
      l.foldl (fun acc a => acc ^^ f a) init = (init ^^ (l.map f).sum) := by
    intro l f; induction l with
    | nil => intro init; change init = (init ^^ false); rw [Bool.xor_false]
    | cons a as ih =>
      intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      have hsum : (f a + (as.map f).sum) = (f a ^^ (as.map f).sum) := rfl
      rw [hsum]
      cases init <;> cases f a <;> cases (as.map f).sum <;> rfl
  rw [evalBFNWCore, hfold, Bool.false_xor, xorPower_apply]
  have hrange : ((List.range t).map fun a =>
      evalBFNWG0 (fieldTable w) w b u (BitString.enumList b)
        ((BitString.enumList (u * b)).filter fun z => gL (z.take K))
        (((List.ofFn X).drop (a * (u * w + w))).take (u * w + w))).sum =
      ∑ a : Fin t, evalBFNWG0 (fieldTable w) w b u (BitString.enumList b)
        ((BitString.enumList (u * b)).filter fun z => gL (z.take K))
        (List.ofFn (BitString.block X a)) := by
    rw [← List.sum_ofFn]
    apply congrArg List.sum
    refine List.ext_getElem (by simp) fun a ha₁ ha₂ => ?_
    simp only [List.length_map, List.length_range] at ha₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply congrArg (evalBFNWG0 (fieldTable w) w b u (BitString.enumList b)
      ((BitString.enumList (u * b)).filter fun z => gL (z.take K)))
    refine List.ext_getElem (by
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        have h1 : (a + 1) * (u * w + w) ≤ t * (u * w + w) := Nat.mul_le_mul_right _ ha₁
        rw [Nat.add_one_mul] at h1; omega)
      fun j hj₁ hj₂ => ?_
    simp only [List.length_ofFn] at hj₂
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, BitString.block_apply]
    congr 1; ext; simp only [finProdFinEquiv_apply_val]; ring
  rw [hrange]
  refine sum_congr rfl fun a _ => ?_
  exact evalBFNWG0_ofFn_eq_aux hw2 hbw hKu hgL (BitString.block X a)

private theorem evalBFNWCore_ofFn_eq {K m : ℕ} {L : Language Bool} {gL : List Bool → Bool}
    (hgL : ∀ z, z ∈ L ↔ gL z = true) (X : BitString (bfnwNg K m)) :
    evalBFNWCore (fieldTable (bfnwW K)) (bfnwW K) (bfnwB K) (bfnwU K) (bfnwT K m)
      (BitString.enumList (bfnwB K))
      ((BitString.enumList (bfnwU K * bfnwB K)).filter fun z => gL (z.take K)) (List.ofFn X) =
      bfnwHardFn K m (L.slice K) X :=
  evalBFNWCore_ofFn_eq_aux (bfnwW_ge_two K) (bfnwB_le_bfnwW K) (bfnw_K_le_ub K) hgL X

/-- Raw BFNW parameter bundle computed from `(E, m)` with `K = Nat.nthRoot E m - 2`. -/
private def bfnwKOf (E m : ℕ) : ℕ := Nat.nthRoot E m - 2

/-- Padding exponent `ν(c_E, E, m)` sufficient for every enumeration in the BFNW estimator. -/
private def bfnwPadExp (c_E E m : ℕ) : ℕ :=
  let K := bfnwKOf E m
  (K + 1) ^ max c_E 1 + bfnwSeed K m + bfnwU K * bfnwB K + bfnwW K + 4

/-- Unclamped BFNW seed-averaging rational estimator taking explicit scalar parameters so rewriting
does not exponentially duplicate `let`-bindings. -/
private def bfnwRawEst {σ : Signature} (evalC : (Σ n, Circuit σ n 1) → List Bool → Bool)
    (gL : List Bool → Bool) (c : Σ n, Circuit σ n 1) (K b u w t a ℓ ub : ℕ) : ℚ :=
  let ng := t * (u * w + w)
  let tab := fieldTable w
  let E_nodes := BitString.enumList b
  let pts := (BitString.enumList ub).filter fun z => gL (z.take K)
  let masks := (greedyMasks ℓ ng a).take c.1
  let gen : List Bool → List Bool :=
    listGenerator (evalBFNWCore tab w b u t E_nodes pts) ng masks
  let accCount : ℕ := (BitString.enumList ℓ).countP fun z => evalC c (gen z)
  (accCount : ℚ) / ((2 ^ ℓ : ℕ) : ℚ)

/-- Padded BFNW seed-averaging rational estimator parameterized by a circuit evaluator `evalC`. -/
private def bfnwPaddedEst {σ : Signature} (evalC : (Σ n, Circuit σ n 1) → List Bool → Bool)
    (gL : List Bool → Bool) (c_E E : ℕ) (inp : (Σ n, Circuit σ n 1) × ℕ) : ℚ :=
  let c := inp.1
  let m := c.1
  let logP := Nat.log 2 inp.2
  let K := min (bfnwKOf E m) (Nat.nthRoot (max c_E 1) logP)
  let b := min (bfnwB K) logP
  let u := bfnwU K
  let w := min (bfnwW K) logP
  let t := bfnwT K m
  let a := bfnwA m
  let ℓ := min (bfnwSeed K m) logP
  let ub := min (u * b) logP
  bfnwRawEst evalC gL c K b u w t a ℓ ub

private theorem bfnwRawEst_eq_seedAvg {σ : Signature} {I : Interpretation σ Bool}
    {evalC : (Σ n, Circuit σ n 1) → List Bool → Bool}
    (hevalC : ∀ (c : Σ n, Circuit σ n 1) (y : BitString c.1),
      evalC c (List.ofFn y) = c.2.eval I y 0)
    {L : Language Bool} {gL : List Bool → Bool} (hgL : ∀ z, z ∈ L ↔ gL z = true)
    (c : Σ n, Circuit σ n 1) (K : ℕ) :
    bfnwRawEst evalC gL c K (bfnwB K) (bfnwU K) (bfnwW K) (bfnwT K c.1) (bfnwA c.1)
        (bfnwSeed K c.1) (bfnwU K * bfnwB K) =
      (#{z : BitString (bfnwSeed K c.1) |
          c.2.eval I
            (generator (Design.greedy (bfnwSeed K c.1) (bfnwNg K c.1) (bfnwA c.1) c.1
              (bfnw_greedy_length_ge K c.1)) (bfnwHardFn K c.1 (L.slice K)) z) 0 = true} : ℚ) /
        ((2 ^ bfnwSeed K c.1 : ℕ) : ℚ) := by
  unfold bfnwRawEst
  dsimp only
  refine congrArg (fun n : ℕ => (n : ℚ) / ((2 ^ bfnwSeed K c.1 : ℕ) : ℚ)) ?_
  have hng_eq : bfnwT K c.1 * (bfnwU K * bfnwW K + bfnwW K) = bfnwNg K c.1 := rfl
  rw [hng_eq, BitString.enumList_eq_map_ofFn (bfnwSeed K c.1),
    List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((BitString.nodup_enum (bfnwSeed K c.1)).filter _)]
  apply congrArg Finset.card
  ext z
  simp only [List.mem_toFinset, List.mem_filter, BitString.mem_enum, true_and, mem_filter,
    mem_univ, Function.comp_apply]
  rw [listGenerator_take_greedyMasks (bfnw_greedy_length_ge K c.1), hevalC]
  have hgen_eq :
      generator (Design.greedy (bfnwSeed K c.1) (bfnwNg K c.1) (bfnwA c.1) c.1
        (bfnw_greedy_length_ge K c.1))
        (fun x => evalBFNWCore (fieldTable (bfnwW K)) (bfnwW K) (bfnwB K) (bfnwU K) (bfnwT K c.1)
          (BitString.enumList (bfnwB K))
          ((BitString.enumList (bfnwU K * bfnwB K)).filter fun y => gL (y.take K))
          (List.ofFn x)) z =
      generator (Design.greedy (bfnwSeed K c.1) (bfnwNg K c.1) (bfnwA c.1) c.1
        (bfnw_greedy_length_ge K c.1)) (bfnwHardFn K c.1 (L.slice K)) z :=
    congrArg (fun fn => generator _ fn z) (funext fun X => evalBFNWCore_ofFn_eq hgL X)
  rw [hgen_eq]

private theorem bfnwPaddedEst_eq_seedAvg {σ : Signature} {I : Interpretation σ Bool}
    {evalC : (Σ n, Circuit σ n 1) → List Bool → Bool}
    (hevalC : ∀ (c : Σ n, Circuit σ n 1) (y : BitString c.1),
      evalC c (List.ofFn y) = c.2.eval I y 0)
    {L : Language Bool} {gL : List Bool → Bool} (hgL : ∀ z, z ∈ L ↔ gL z = true)
    (c_E E : ℕ) (c : Σ n, Circuit σ n 1) (K : ℕ) (hK : bfnwKOf E c.1 = K) :
    bfnwPaddedEst evalC gL c_E E (c, 2 ^ bfnwPadExp c_E E c.1) =
      (#{z : BitString (bfnwSeed K c.1) |
          c.2.eval I
            (generator (Design.greedy (bfnwSeed K c.1) (bfnwNg K c.1) (bfnwA c.1) c.1
              (bfnw_greedy_length_ge K c.1)) (bfnwHardFn K c.1 (L.slice K)) z) 0 = true} : ℚ) /
        ((2 ^ bfnwSeed K c.1 : ℕ) : ℚ) := by
  subst hK
  set K := bfnwKOf E c.1
  set logP := bfnwPadExp c_E E c.1
  have hlog_eq : Nat.log 2 (2 ^ logP) = logP := Nat.log_pow Nat.one_lt_two logP
  have hK_le : K ≤ Nat.nthRoot (max c_E 1) logP := by
    rw [Nat.le_nthRoot_iff (by omega)]
    calc K ^ max c_E 1 ≤ (K + 1) ^ max c_E 1 := Nat.pow_le_pow_left (Nat.le_succ K) _
      _ ≤ logP := by
          dsimp only [logP, bfnwPadExp]
          exact Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _) |>.trans
            (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
  have hK_min : min K (Nat.nthRoot (max c_E 1) logP) = K := Nat.min_eq_left hK_le
  have hlogP_eq : logP = (K + 1) ^ max c_E 1 + bfnwSeed K c.1 + bfnwU K * bfnwB K + bfnwW K + 4 :=
    rfl
  have hb_min : min (bfnwB K) logP = bfnwB K := Nat.min_eq_left (by
    have h2 : bfnwB K ≤ bfnwU K * bfnwB K := Nat.le_mul_of_pos_left _ (bfnwU_pos K)
    rw [hlogP_eq]; omega)
  have hw_min : min (bfnwW K) logP = bfnwW K := Nat.min_eq_left (by rw [hlogP_eq]; omega)
  have hℓ_min : min (bfnwSeed K c.1) logP = bfnwSeed K c.1 :=
    Nat.min_eq_left (by rw [hlogP_eq]; omega)
  have hub_min : min (bfnwU K * bfnwB K) logP = bfnwU K * bfnwB K :=
    Nat.min_eq_left (by rw [hlogP_eq]; omega)
  unfold bfnwPaddedEst
  dsimp only
  rw [hlog_eq]
  have hK' : min (bfnwKOf E c.1) (Nat.nthRoot (max c_E 1) logP) = K := hK_min
  rw [hK', hb_min, hw_min, hℓ_min, hub_min]
  exact bfnwRawEst_eq_seedAvg hevalC hgL c K

/-- Polynomial-time certificate for `bfnwKOf E m`, `bfnwB`, `bfnwU`, `bfnwD`, `bfnwW`, `bfnwT`,
`bfnwNg`, `bfnwA`, `bfnwSeed`, and `bfnwPadExp`. -/
private theorem computableInPolyTime_bfnwParams (c_E E : ℕ) (hE : 1 ≤ E) :
    ComputableInPolyTime (bfnwKOf E) encUnary encUnary ∧
    ComputableInPolyTime bfnwB encUnary encUnary ∧
    ComputableInPolyTime bfnwU encUnary encUnary ∧
    ComputableInPolyTime bfnwD encUnary encUnary ∧
    ComputableInPolyTime bfnwW encUnary encUnary ∧
    ComputableInPolyTime (fun p : ℕ × ℕ => bfnwT p.1 p.2) (encProd encUnary encUnary) encUnary ∧
    ComputableInPolyTime bfnwA encUnary encUnary ∧
    ComputableInPolyTime (fun p : ℕ × ℕ => bfnwSeed p.1 p.2) (encProd encUnary encUnary) encUnary ∧
    ComputableInPolyTime (bfnwPadExp c_E E) encUnary encUnary := by
  have hclog_pt : ComputableInPolyTime (fun n => Nat.clog 2 n) encUnary encUnary := by
    have hEq (n : ℕ) : Nat.clog 2 n = if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1 := by
      rcases le_or_gt n 1 with hn | hn
      · rw [ite_eq_left hn]
        interval_cases n <;> simp
      · rw [ite_eq_right (by omega)]
        apply le_antisymm
        · exact Nat.clog_le_of_le_pow (by
            have := Nat.lt_pow_succ_log_self Nat.one_lt_two (n - 1); omega)
        · have hlt : 2 ^ Nat.log 2 (n - 1) < n := by
            have := Nat.pow_log_le_self 2 (by omega : n - 1 ≠ 0); omega
          have := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 hlt
          omega
    have hlog := binary_log_two.comp (unary_to_binary.comp (unary_sub.comp (id'.prod (const 1))))
    exact (ite_decide (unary_le' id' (const 1)) (const 0) (unary_add' hlog (const 1))).of_enc_eq
      fun n => congrArg encUnary (by
        simp only [Function.comp_apply]
        exact hEq n)
  have hK : ComputableInPolyTime (bfnwKOf E) encUnary encUnary := by
    have hnr : ComputableInPolyTime (fun m : ℕ => Nat.nthRoot E m) encUnary encUnary :=
      binary_to_unary_bounded (binary_nthRoot' (const E) unary_to_binary) id' fun m =>
        (Nat.le_self_pow (by omega) _).trans (Nat.pow_nthRoot_le (Or.inl (by omega)))
    exact (unary_sub.comp (hnr.prod (const 2))).of_enc_eq fun _ => rfl
  have hB : ComputableInPolyTime bfnwB encUnary encUnary :=
    (hclog_pt.comp (unary_add' id' (const 3))).of_enc_eq fun _ => rfl
  have hU : ComputableInPolyTime bfnwU encUnary encUnary :=
    (unary_add' (unary_div' id' hB) (const 1)).of_enc_eq fun _ => rfl
  have h2B : ComputableInPolyTime (fun K => 2 ^ bfnwB K) encUnary encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp hB)
      (unary_mul' (const 2) (unary_add' id' (const 3))) bfnwB_le_two_mul
  have hD : ComputableInPolyTime bfnwD encUnary encUnary :=
    (unary_mul' hU (unary_sub.comp (h2B.prod (const 1)))).of_enc_eq fun _ => rfl
  have hW : ComputableInPolyTime bfnwW encUnary encUnary :=
    (hclog_pt.comp (unary_add' hD (const 2))).of_enc_eq fun _ => rfl
  have hT : ComputableInPolyTime (fun p : ℕ × ℕ => bfnwT p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
    have hK1 := fst encUnary encUnary
    have hm1 := snd encUnary encUnary
    have hlogm := unary_add'
      (binary_log_two.comp (unary_to_binary.comp (unary_mul' (const 24) hm1))) (const 2)
    exact (unary_mul' (unary_mul' (unary_mul' (const 12) (hW.comp hK1))
      (unary_add' (hD.comp hK1) (const 1))) hlogm).of_enc_eq fun _ => rfl
  have hA : ComputableInPolyTime bfnwA encUnary encUnary :=
    (unary_add' (binary_log_two.comp unary_to_binary) (const 1)).of_enc_eq fun _ => rfl
  have hN0 : ComputableInPolyTime bfnwN0 encUnary encUnary :=
    (unary_add' (unary_mul' hU hW) hW).of_enc_eq fun _ => rfl
  have hNg : ComputableInPolyTime (fun p : ℕ × ℕ => bfnwNg p.1 p.2)
      (encProd encUnary encUnary) encUnary :=
    (unary_mul' hT (hN0.comp (fst encUnary encUnary))).of_enc_eq fun _ => rfl
  have hSeed : ComputableInPolyTime (fun p : ℕ × ℕ => bfnwSeed p.1 p.2)
      (encProd encUnary encUnary) encUnary :=
    (unary_add' (unary_mul' (const 10) ((unary_pow 2).comp hNg)) (const 1)).of_enc_eq fun _ => rfl
  have hPad : ComputableInPolyTime (bfnwPadExp c_E E) encUnary encUnary := by
    have hpow := (unary_pow (max c_E 1)).comp (unary_add' hK (const 1))
    have hS := hSeed.comp (hK.prod id')
    have hub := unary_mul' (hU.comp hK) (hB.comp hK)
    have hWk := hW.comp hK
    exact (unary_add' (unary_add' (unary_add' (unary_add' hpow hS) hub) hWk) (const 4)).of_enc_eq
      fun _ => rfl
  exact ⟨hK, hB, hU, hD, hW, hT, hA, hSeed, hPad⟩

/-- Structured input for `evalBFNWCore` avoiding positional tuple chains. -/
private structure BFNWCoreInput where
  tab : List (List (List Bool))
  w : ℕ
  b : ℕ
  u : ℕ
  t : ℕ
  nodes : List (List Bool)
  pts : List (List Bool)
  arg : List Bool

private enc_structure encBFNWCoreInput : BFNWCoreInput where
  tab : encTable,
  w : encUnary,
  b : encUnary,
  u : encUnary,
  t : encUnary,
  nodes : (encList encBits),
  pts : (encList encBits),
  arg : encBits

/-- Structured input for counting accepted seeds of `evalBFNWCore`. -/
private structure BFNWAccInput (σ : Signature) where
  circuit : Σ n, Circuit σ n 1
  tab : List (List (List Bool))
  w : ℕ
  b : ℕ
  u : ℕ
  t : ℕ
  nodes : List (List Bool)
  pts : List (List Bool)
  masks : List (List Bool)
  seeds : List (List Bool)

private enc_structure encBFNWAccInput (σ : Signature) (encOp : σ.Op ↪ List Bool) :
    BFNWAccInput σ where
  circuit : (Circuit.encCircuit encOp 1),
  tab : encTable,
  w : encUnary,
  b : encUnary,
  u : encUnary,
  t : encUnary,
  nodes : (encList encBits),
  pts : (encList encBits),
  masks : (encList encBits),
  seeds : (encList encBits)

/-- Standalone polynomial-time certificate for `evalBFNWCore` on `BFNWCoreInput`. -/
private theorem computableInPolyTime_evalBFNWCore :
    ComputableInPolyTime
      (fun p : BFNWCoreInput => evalBFNWCore p.tab p.w p.b p.u p.t p.nodes p.pts p.arg)
      encBFNWCoreInput encBool := by
  have htab : ComputableInPolyTime (fun p : BFNWCoreInput => p.tab) encBFNWCoreInput encTable :=
    encBFNWCoreInput_tab_polyTime id'
  have hw : ComputableInPolyTime (fun p : BFNWCoreInput => p.w) encBFNWCoreInput encUnary :=
    encBFNWCoreInput_w_polyTime id'
  have hb : ComputableInPolyTime (fun p : BFNWCoreInput => p.b) encBFNWCoreInput encUnary :=
    encBFNWCoreInput_b_polyTime id'
  have hu : ComputableInPolyTime (fun p : BFNWCoreInput => p.u) encBFNWCoreInput encUnary :=
    encBFNWCoreInput_u_polyTime id'
  have ht : ComputableInPolyTime (fun p : BFNWCoreInput => p.t) encBFNWCoreInput encUnary :=
    encBFNWCoreInput_t_polyTime id'
  have hE : ComputableInPolyTime (fun p : BFNWCoreInput => p.nodes)
      encBFNWCoreInput (encList encBits) := encBFNWCoreInput_nodes_polyTime id'
  have hpts : ComputableInPolyTime (fun p : BFNWCoreInput => p.pts)
      encBFNWCoreInput (encList encBits) := encBFNWCoreInput_pts_polyTime id'
  have harg : ComputableInPolyTime (fun p : BFNWCoreInput => p.arg) encBFNWCoreInput encBits :=
    encBFNWCoreInput_arg_polyTime id'
  have hn0 : ComputableInPolyTime (fun p : BFNWCoreInput => p.u * p.w + p.w)
      encBFNWCoreInput encUnary := unary_add' (unary_mul' hu hw) hw
  let encS := encProd encBFNWCoreInput encUnary
  have hpS : ComputableInPolyTime (fun s : BFNWCoreInput × ℕ => s.1) encS encBFNWCoreInput :=
    fst _ _
  have haS : ComputableInPolyTime (fun s : BFNWCoreInput × ℕ => s.2) encS encUnary := snd _ _
  have hwS := hw.comp hpS
  have hbS := hb.comp hpS
  have huS := hu.comp hpS
  have hblk := bitsTakeWithInput
    (bitsDropWithInput (harg.comp hpS) (unary_mul' haS (hn0.comp hpS))) (hn0.comp hpS)
  have hxs_step : ComputableInPolyTime
      (fun q : (BFNWCoreInput × ℕ) × ℕ =>
        (((q.1.1.arg.drop (q.1.2 * (q.1.1.u * q.1.1.w + q.1.1.w))).take
          (q.1.1.u * q.1.1.w + q.1.1.w)).drop (q.2 * q.1.1.w)).take q.1.1.w)
      (encProd encS encUnary) encBits :=
    (bitsTakeWithInput
      (bitsDropWithInput (hblk.comp (fst encS encUnary))
        (unary_mul' (snd encS encUnary) (hwS.comp (fst encS encUnary))))
      (hwS.comp (fst encS encUnary))).of_enc_eq fun _ => rfl
  have hxsS := mapWithInput
    (f := fun (s : BFNWCoreInput × ℕ) (i : ℕ) =>
      (((s.1.arg.drop (s.2 * (s.1.u * s.1.w + s.1.w))).take
        (s.1.u * s.1.w + s.1.w)).drop (i * s.1.w)).take s.1.w)
    (unary_range' huS) hxs_step
  have hblk_g0 : ComputableInPolyTime
      (fun s : BFNWCoreInput × ℕ =>
        evalBFNWG0 s.1.tab s.1.w s.1.b s.1.u s.1.nodes s.1.pts
          ((s.1.arg.drop (s.2 * (s.1.u * s.1.w + s.1.w))).take (s.1.u * s.1.w + s.1.w)))
      encS encBool := by
    unfold evalBFNWG0
    exact bitsListDot
      (bitsTakeWithInput (bitsDropWithInput hblk (unary_mul' huS hwS)) hwS)
      (computableInPolyTime_ldeVal' (htab.comp hpS) hwS hbS huS (hE.comp hpS) (hpts.comp hpS) hxsS)
  have hstep : ComputableInPolyTime
      (fun s : (BFNWCoreInput × Bool) × ℕ =>
        s.1.2 ^^ evalBFNWG0 s.1.1.tab s.1.1.w s.1.1.b s.1.1.u s.1.1.nodes s.1.1.pts
          ((s.1.1.arg.drop (s.2 * (s.1.1.u * s.1.1.w + s.1.1.w))).take
            (s.1.1.u * s.1.1.w + s.1.1.w)))
      (encProd (encProd encBFNWCoreInput encBool) encUnary) encBool :=
    bool_xor.comp (((snd encBFNWCoreInput encBool).comp (fst _ _)).prod
      (hblk_g0.comp (((fst encBFNWCoreInput encBool).comp (fst _ _)).prod (snd _ _))))
  exact (foldlWithInput_of_bounded_growth (encIn := encBFNWCoreInput) (encA := encUnary)
    (encB := encBool) (list := fun p : BFNWCoreInput => List.range p.t) (init := fun _ => false)
    (step := fun p acc a =>
      acc ^^ evalBFNWG0 p.tab p.w p.b p.u p.nodes p.pts
        ((p.arg.drop (a * (p.u * p.w + p.w))).take (p.u * p.w + p.w)))
    (const false) ⟨unary_range' ht, hstep, inferInstance, inferInstance⟩
    (growth := fun _ => 1) ⟨PolyBounded.const 1, fun _ _ _ _ => by simp⟩).of_enc_eq fun _ => rfl

/-- Standalone polynomial-time certificate for counting seeds accepted by `evalC` through
`listGenerator (evalBFNWCore ...)` on `BFNWAccInput σ`. -/
private theorem computableInPolyTime_bfnwAccCount {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {evalC : (Σ n, Circuit σ n 1) → List Bool → Bool}
    (hevalC : ComputableInPolyTime (fun p : (Σ n, Circuit σ n 1) × List Bool => evalC p.1 p.2)
      (encProd (Circuit.encCircuit encOp 1) encBits) encBool) :
    ComputableInPolyTime
      (fun p : BFNWAccInput σ =>
        let ng := p.t * (p.u * p.w + p.w)
        p.seeds.countP fun z =>
          evalC p.circuit
            (listGenerator (evalBFNWCore p.tab p.w p.b p.u p.t p.nodes p.pts) ng p.masks z))
      (encBFNWAccInput σ encOp) encUnary := by
  let encP := encBFNWAccInput σ encOp
  have hc : ComputableInPolyTime (fun p : BFNWAccInput σ => p.circuit) encP
      (Circuit.encCircuit encOp 1) := encBFNWAccInput_circuit_polyTime σ encOp id'
  have htab : ComputableInPolyTime (fun p : BFNWAccInput σ => p.tab) encP encTable :=
    encBFNWAccInput_tab_polyTime σ encOp id'
  have hw : ComputableInPolyTime (fun p : BFNWAccInput σ => p.w) encP encUnary :=
    encBFNWAccInput_w_polyTime σ encOp id'
  have hb : ComputableInPolyTime (fun p : BFNWAccInput σ => p.b) encP encUnary :=
    encBFNWAccInput_b_polyTime σ encOp id'
  have hu : ComputableInPolyTime (fun p : BFNWAccInput σ => p.u) encP encUnary :=
    encBFNWAccInput_u_polyTime σ encOp id'
  have ht : ComputableInPolyTime (fun p : BFNWAccInput σ => p.t) encP encUnary :=
    encBFNWAccInput_t_polyTime σ encOp id'
  have hng : ComputableInPolyTime (fun p : BFNWAccInput σ => p.t * (p.u * p.w + p.w))
      encP encUnary := unary_mul' ht (unary_add' (unary_mul' hu hw) hw)
  have hE : ComputableInPolyTime (fun p : BFNWAccInput σ => p.nodes) encP (encList encBits) :=
    encBFNWAccInput_nodes_polyTime σ encOp id'
  have hpts : ComputableInPolyTime (fun p : BFNWAccInput σ => p.pts) encP (encList encBits) :=
    encBFNWAccInput_pts_polyTime σ encOp id'
  have hmasks : ComputableInPolyTime (fun p : BFNWAccInput σ => p.masks) encP (encList encBits) :=
    encBFNWAccInput_masks_polyTime σ encOp id'
  have hseeds : ComputableInPolyTime (fun p : BFNWAccInput σ => p.seeds) encP (encList encBits) :=
    encBFNWAccInput_seeds_polyTime σ encOp id'
  have hrestrict : ComputableInPolyTime (fun p : List Bool × List Bool => restrictMask p.1 p.2)
      (encProd encBits encBits) encBits := by
    unfold restrictMask; fun_prop
  let encQ := encProd (encProd encP encBits) encBits
  have hpQ : ComputableInPolyTime (fun q : (BFNWAccInput σ × List Bool) × List Bool => q.1.1)
      encQ encP := (fst _ _).fst'
  have hargQ := bitsTakeWithInput (hrestrict.comp ((snd _ _).prod (fst _ _).snd')) (hng.comp hpQ)
  have hmkCore : ComputableInPolyTime
      (fun q : (BFNWAccInput σ × List Bool) × List Bool =>
        BFNWCoreInput.mk q.1.1.tab q.1.1.w q.1.1.b q.1.1.u q.1.1.t q.1.1.nodes q.1.1.pts
          ((restrictMask q.2 q.1.2).take (q.1.1.t * (q.1.1.u * q.1.1.w + q.1.1.w))))
      encQ encBFNWCoreInput :=
    encBFNWCoreInput_mk_polyTime (htab.comp hpQ) (hw.comp hpQ) (hb.comp hpQ) (hu.comp hpQ)
      (ht.comp hpQ) (hE.comp hpQ) (hpts.comp hpQ) hargQ
  have hcore : ComputableInPolyTime
      (fun q : (BFNWAccInput σ × List Bool) × List Bool =>
        evalBFNWCore q.1.1.tab q.1.1.w q.1.1.b q.1.1.u q.1.1.t q.1.1.nodes q.1.1.pts
          ((restrictMask q.2 q.1.2).take (q.1.1.t * (q.1.1.u * q.1.1.w + q.1.1.w))))
      encQ encBool :=
    (computableInPolyTime_evalBFNWCore.comp hmkCore).of_enc_eq fun _ => rfl
  have hgen : ComputableInPolyTime
      (fun q : BFNWAccInput σ × List Bool =>
        listGenerator (evalBFNWCore q.1.tab q.1.w q.1.b q.1.u q.1.t q.1.nodes q.1.pts)
          (q.1.t * (q.1.u * q.1.w + q.1.w)) q.1.masks q.2)
      (encProd encP encBits) encBits :=
    (mapToBitsWithInput
      (f := fun (q : BFNWAccInput σ × List Bool) (mask : List Bool) =>
        evalBFNWCore q.1.tab q.1.w q.1.b q.1.u q.1.t q.1.nodes q.1.pts
          ((restrictMask mask q.2).take (q.1.t * (q.1.u * q.1.w + q.1.w))))
      (hmasks.comp (fst encP encBits)) hcore).of_enc_eq fun _ => rfl
  have htest : ComputableInPolyTime
      (fun q : BFNWAccInput σ × List Bool =>
        evalC q.1.circuit
          (listGenerator (evalBFNWCore q.1.tab q.1.w q.1.b q.1.u q.1.t q.1.nodes q.1.pts)
            (q.1.t * (q.1.u * q.1.w + q.1.w)) q.1.masks q.2))
      (encProd encP encBits) encBool :=
    (hevalC.comp ((hc.comp (fst encP encBits)).prod hgen)).of_enc_eq fun _ => rfl
  exact (countPWithInput
    (test := fun (p : BFNWAccInput σ) (z : List Bool) =>
      evalC p.circuit
        (listGenerator (evalBFNWCore p.tab p.w p.b p.u p.t p.nodes p.pts)
          (p.t * (p.u * p.w + p.w)) p.masks z))
    hseeds htest).of_enc_eq fun _ => rfl

/-- Polynomial-time certificate for `bfnwPaddedEst` on any signature `σ` with a polytime
evaluator. -/
private theorem computableInPolyTime_bfnwPaddedEst {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {evalC : (Σ n, Circuit σ n 1) → List Bool → Bool}
    (hevalC : ComputableInPolyTime (fun p : (Σ n, Circuit σ n 1) × List Bool => evalC p.1 p.2)
      (encProd (Circuit.encCircuit encOp 1) encBits) encBool)
    {gL : List Bool → Bool} {c_E : ℕ}
    (hgL : ComputableInO gL encBits encBool (fun y => 2 ^ y.length ^ c_E)
      fun y => 2 ^ y.length ^ c_E)
    (E : ℕ) (hE : 1 ≤ E) :
    ComputableInPolyTime (bfnwPaddedEst evalC gL c_E E)
      (encProd (Circuit.encCircuit encOp 1) encUnary) encRat := by
  let encC := Circuit.encCircuit encOp 1
  let encIn := encProd encC encUnary
  obtain ⟨hK_pt, hB_pt, hU_pt, _, hW_pt, hT_pt, hA_pt, hSeed_pt, _⟩ :=
    computableInPolyTime_bfnwParams c_E E hE
  have hc : ComputableInPolyTime (fun p : (Σ n, Circuit σ n 1) × ℕ => p.1) encIn encC := fst _ _
  have hP : ComputableInPolyTime (fun p : (Σ n, Circuit σ n 1) × ℕ => p.2) encIn encUnary :=
    snd _ _
  have hm : ComputableInPolyTime (fun p : (Σ n, Circuit σ n 1) × ℕ => p.1.1) encIn encUnary :=
    (Circuit.computableInPolyTime_arity_code encOp 1).fst'.comp hc
  have hlogP : ComputableInPolyTime (fun p : (Σ n, Circuit σ n 1) × ℕ => Nat.log 2 p.2)
      encIn encUnary := binary_log_two.comp (unary_to_binary.comp hP)
  have hnr_logP : ComputableInPolyTime
      (fun p : (Σ n, Circuit σ n 1) × ℕ => Nat.nthRoot (max c_E 1) (Nat.log 2 p.2))
      encIn encUnary :=
    binary_to_unary_bounded
      (binary_nthRoot' (const (max c_E 1)) (unary_to_binary.comp hlogP)) hlogP fun p =>
      (Nat.le_self_pow (by omega) _).trans (Nat.pow_nthRoot_le (Or.inl (by omega)))
  have hK : ComputableInPolyTime
      (fun p : (Σ n, Circuit σ n 1) × ℕ =>
        min (bfnwKOf E p.1.1) (Nat.nthRoot (max c_E 1) (Nat.log 2 p.2)))
      encIn encUnary := unary_min' (hK_pt.comp hm) hnr_logP
  have hb : ComputableInPolyTime
      (fun p : (Σ n, Circuit σ n 1) × ℕ =>
        min (bfnwB (min (bfnwKOf E p.1.1) (Nat.nthRoot (max c_E 1) (Nat.log 2 p.2))))
          (Nat.log 2 p.2))
      encIn encUnary := unary_min' (hB_pt.comp hK) hlogP
  have hu := hU_pt.comp hK
  have hw := unary_min' (hW_pt.comp hK) hlogP
  have ht := hT_pt.comp (hK.prod hm)
  have hn0 := unary_add' (unary_mul' hu hw) hw
  have hng := unary_mul' ht hn0
  have ha := hA_pt.comp hm
  have hℓ := unary_min' (hSeed_pt.comp (hK.prod hm)) hlogP
  have hub := unary_min' (unary_mul' hu hb) hlogP
  have h2logP : ∀ f : ((Σ n, Circuit σ n 1) × ℕ) → ℕ,
      PolyBounded (fun p => (encIn p).length) (fun p => 2 ^ min (f p) (Nat.log 2 p.2)) := fun f =>
    PolyBounded.of_forall_le 1 1 fun p => by
      have h1 : 2 ^ min (f p) (Nat.log 2 p.2) ≤ 2 ^ Nat.log 2 p.2 :=
        Nat.pow_le_pow_right Nat.two_pos (min_le_right _ _)
      have h2 : 2 ^ Nat.log 2 p.2 ≤ p.2 + 1 := by
        rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
        · simp [h0]
        · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _)
      have h3 : p.2 ≤ (encIn p).length := by
        simp only [encIn, length_encProd, encUnary_apply, List.length_replicate]; omega
      simp only [one_mul, pow_one]; omega
  have hpowW : ComputableInPolyTime
      (fun p : (Σ n, Circuit σ n 1) × ℕ =>
        2 ^ (min (bfnwW (min (bfnwKOf E p.1.1) (Nat.nthRoot (max c_E 1) (Nat.log 2 p.2))))
          (Nat.log 2 p.2) + 1))
      encIn encUnary := by
    refine binary_to_unary_bounded (binary_two_pow.comp (unary_add' hw (const 1)))
      (unary_add' (unary_mul' (const 2) hP) (const 2)) fun p => ?_
    have h1 : 2 ^ min (bfnwW (min (bfnwKOf E p.1.1) (Nat.nthRoot (max c_E 1) (Nat.log 2 p.2))))
        (Nat.log 2 p.2) ≤ 2 ^ Nat.log 2 p.2 :=
      Nat.pow_le_pow_right Nat.two_pos (min_le_right _ _)
    have h2 : 2 ^ Nat.log 2 p.2 ≤ p.2 + 1 := by
      rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
      · simp [h0]
      · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _)
    rw [pow_succ]; omega
  have htab : ComputableInPolyTime
      (fun p : (Σ n, Circuit σ n 1) × ℕ =>
        fieldTable (min (bfnwW (min (bfnwKOf E p.1.1) (Nat.nthRoot (max c_E 1) (Nat.log 2 p.2))))
          (Nat.log 2 p.2)))
      encIn encTable := by
    have hmod := computableInPolyTime_bits_unary.comp
      (computableInPolyTime_leastIrreducibleCode.comp (hpowW.prod hw))
    exact computableInPolyTime_powerMulTable.comp hmod
  have hE_nodes := bitsEnumList_of_polyBounded hb (h2logP _)
  have hE_ub := bitsEnumList_of_polyBounded hub (h2logP _)
  have hgL_take : ComputableInPolyTime
      (fun q : ((Σ n, Circuit σ n 1) × ℕ) × List Bool =>
        gL (q.2.take (min (bfnwKOf E q.1.1.1) (Nat.nthRoot (max c_E 1) (Nat.log 2 q.1.2)))))
      (encProd encIn encBits) encBool := by
    have hmono : Monotone (fun n => 2 ^ n ^ c_E) := fun a b h =>
      Nat.pow_le_pow_right Nat.two_pos (Nat.pow_le_pow_left h c_E)
    refine ComputableInO.computableInPolyTime_take hmono hgL hK ?_
    refine PolyBounded.of_forall_le 2 1 fun p => ?_
    have hK_le : min (bfnwKOf E p.1.1) (Nat.nthRoot (max c_E 1) (Nat.log 2 p.2)) ≤
        Nat.nthRoot (max c_E 1) (Nat.log 2 p.2) := min_le_right _ _
    have hpow_le : (min (bfnwKOf E p.1.1) (Nat.nthRoot (max c_E 1) (Nat.log 2 p.2))) ^ c_E ≤
        Nat.log 2 p.2 + 1 := by
      set k := min (bfnwKOf E p.1.1) (Nat.nthRoot (max c_E 1) (Nat.log 2 p.2))
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rcases Nat.eq_zero_or_pos c_E with hc0 | hcpos
        · simp [hk0, hc0]
        · rw [hk0, Nat.zero_pow hcpos]; exact Nat.zero_le _
      · exact (((Nat.pow_le_pow_right hkpos (le_max_left c_E 1)).trans
          (Nat.pow_le_pow_left hK_le _)).trans (Nat.pow_nthRoot_le (Or.inl (by omega)))).trans
          (Nat.le_succ _)
    have h2log : 2 ^ Nat.log 2 p.2 ≤ p.2 + 1 := by
      rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
      · simp [h0]
      · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _)
    have hp_len : p.2 ≤ (encIn p).length := by
      simp only [encIn, length_encProd, encUnary_apply, List.length_replicate]; omega
    have h2 : 2 ^ (Nat.log 2 p.2 + 1) = 2 * 2 ^ Nat.log 2 p.2 := by rw [pow_succ']
    have hle := Nat.pow_le_pow_right Nat.two_pos hpow_le
    simp only [pow_one]
    omega
  have hpts := filterWithInput
    (test := fun (a : (Σ n, Circuit σ n 1) × ℕ) (z : List Bool) =>
      gL (z.take (min (bfnwKOf E a.1.1) (Nat.nthRoot (max c_E 1) (Nat.log 2 a.2)))))
    hE_ub hgL_take
  have hmasks := listTakeWithInput (computableInPolyTime_greedyMasks hℓ hng ha (h2logP _)) hm
  have hE_seeds := bitsEnumList_of_polyBounded hℓ (h2logP _)
  have hmkAcc := encBFNWAccInput_mk_polyTime σ encOp hc htab hw hb hu ht hE_nodes hpts hmasks
    hE_seeds
  have hcount := (computableInPolyTime_bfnwAccCount (encOp := encOp) hevalC).comp hmkAcc
  have hnum := rat_natCast.comp (unary_to_binary.comp hcount)
  have hden := rat_natCast.comp (binary_two_pow.comp hℓ)
  exact (rat_div' hnum hden).of_enc_eq fun p => congrArg encRat (by
    unfold bfnwPaddedEst bfnwRawEst
    simp only [Function.comp_apply])

/-- Unpadded deterministic BFNW estimator running in time `O(2 ^ Nat.nthRoot r m)` on circuits of
polynomial encoding length at all sufficiently large `m = (K + 2) ^ E`. -/
private theorem exists_bfnw_det_estimator {σ : Signature} {I : Interpretation σ Bool}
    {encOp : σ.Op ↪ List Bool}
    {evalC : (Σ n, Circuit σ n 1) → List Bool → Bool}
    (hevalC_pt : ComputableInPolyTime (fun p : (Σ n, Circuit σ n 1) × List Bool => evalC p.1 p.2)
      (encProd (Circuit.encCircuit encOp 1) encBits) encBool)
    (hevalC_eq : ∀ (c : Σ n, Circuit σ n 1) (y : BitString c.1),
      evalC c (List.ofFn y) = c.2.eval I y 0)
    {L : Language Bool} {c_E : ℕ}
    (hL : (L : Set (List Bool)) ∈ DTIME encBits fun n => 2 ^ n ^ c_E)
    {r d_enc C_enc : ℕ} (hr : 1 ≤ r) :
    let E := r * (max c_E 13 + 1)
    ∃ (est : (Σ n, Circuit σ n 1) → ℚ) (T S : (Σ n, Circuit σ n 1) → ℕ) (K_time : ℕ),
      ComputableInO est (Circuit.encCircuit encOp 1) encRat T S ∧
      ∀ (K m : ℕ), K ≥ K_time → m = (K + 2) ^ E → ∀ c : Circuit σ m 1,
        (Circuit.encCircuit encOp 1 ⟨m, c⟩).length ≤ C_enc * (m + 1) ^ d_enc →
        T ⟨m, c⟩ ≤ 2 ^ Nat.nthRoot r m ∧
        (est ⟨m, c⟩ : ℝ) =
          (#{z : BitString (bfnwSeed K m) |
              c.eval I
                (generator (Design.greedy (bfnwSeed K m) (bfnwNg K m) (bfnwA m) m
                  (bfnw_greedy_length_ge K m)) (bfnwHardFn K m (L.slice K)) z) 0 = true} : ℝ) /
            2 ^ bfnwSeed K m := by
  intro E
  have hE1 : 1 ≤ E := Nat.mul_pos hr (Nat.succ_pos _)
  obtain ⟨gL, hgL, hgLO⟩ := exists_computableInO_of_mem_DTIME hL
  have hpad_pt := computableInPolyTime_bfnwPaddedEst (encOp := encOp) hevalC_pt hgLO E hE1
  obtain ⟨_, _, _, _, _, _, _, _, hPadExp⟩ := computableInPolyTime_bfnwParams c_E E hE1
  have hν_pt : ComputableInPolyTime
      (fun c : Σ n, Circuit σ n 1 => bfnwPadExp c_E E c.1)
      (Circuit.encCircuit encOp 1) encUnary :=
    hPadExp.comp (Circuit.computableInPolyTime_arity_code encOp 1).fst'
  obtain ⟨C_pad, D_pad, hpadO⟩ := hpad_pt.exists_computableInO_pad hν_pt
  let est : (Σ n, Circuit σ n 1) → ℚ := fun c =>
    bfnwPaddedEst evalC gL c_E E (c, 2 ^ bfnwPadExp c_E E c.1)
  -- Bound `D_pad * bfnwPadExp + polylog` by `Nat.nthRoot r ((K + 2) ^ E)`
  set M_exp := max c_E 13 + 1 with hMexp
  have hM14 : 14 ≤ M_exp := by omega
  have hMcE : max c_E 1 + 1 ≤ M_exp := by omega
  have hE_eq : E = r * M_exp := rfl
  let A_coef : ℕ :=
    (C_pad + 1).size + D_pad * ((C_enc + 1).size + 2 * d_enc * E + 2) +
      D_pad * (10 * (576 * (E + 7)) ^ 2 + 12) + 8
  refine ⟨est, _, _, A_coef + 2, hpadO, fun K m hK hm_eq c hclen => ?_⟩
  subst hm_eq
  let m := (K + 2) ^ E
  have hK_rec : bfnwKOf E m = K := by
    dsimp only [bfnwKOf, m]
    rw [Nat.nthRoot_pow (by omega : E ≠ 0)]
    omega
  have hnr_m : Nat.nthRoot r m = (K + 2) ^ M_exp := by
    dsimp only [m]
    rw [hE_eq, mul_comm, pow_mul, Nat.nthRoot_pow (by omega : r ≠ 0)]
  constructor
  · -- Show `C_pad * 2 ^ (D_pad * bfnwPadExp c_E E m) * ((enc c).length + 1) ^ D_pad ≤ 2 ^ ...`
    change C_pad * 2 ^ (D_pad * bfnwPadExp c_E E m) *
        ((Circuit.encCircuit encOp 1 ⟨m, c⟩).length + 1) ^ D_pad ≤ 2 ^ Nat.nthRoot r m
    rw [hnr_m]
    obtain ⟨hb_le, hu_le, _, hW_le, _, _, hNg_le⟩ := bfnw_param_poly_bounds K m
    have hlogK : Nat.log 2 (K + 2) + 1 ≤ K + 2 := by
      have := Nat.log_lt_self 2 (by omega : K + 2 ≠ 0); omega
    have hlog24m : Nat.log 2 (24 * m) + 2 ≤ (E + 7) * (K + 2) := by
      have h1 : 24 * m < 2 ^ (E * (K + 2) + 5) := by
        have hm2 : m ≤ 2 ^ (E * (K + 2)) := by
          dsimp only [m]
          conv_rhs => rw [mul_comm E, pow_mul]
          exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := K + 2)).le E
        calc 24 * m < 32 * 2 ^ (E * (K + 2)) := by
              have : 1 ≤ 2 ^ (E * (K + 2)) := Nat.one_le_two_pow; nlinarith only [hm2, this]
          _ = 2 ^ (E * (K + 2) + 5) := by rw [pow_add]; ring
      have hlog : Nat.log 2 (24 * m) < E * (K + 2) + 5 :=
        (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by
          have : 1 ≤ m := Nat.one_le_pow _ _ (by omega); omega)).2 h1
      have : E * (K + 2) + 7 ≤ (E + 7) * (K + 2) := by nlinarith only []
      omega
    have hNg_K6 : bfnwNg K m ≤ 576 * (E + 7) * (K + 2) ^ 6 := by
      calc bfnwNg K m ≤ 576 * (K + 2) ^ 5 * ((E + 7) * (K + 2)) :=
            hNg_le.trans (Nat.mul_le_mul_left _ hlog24m)
        _ = 576 * (E + 7) * (K + 2) ^ 6 := by ring
    have hSeed_K12 : bfnwSeed K m ≤ 10 * (576 * (E + 7)) ^ 2 * (K + 2) ^ 12 + 1 := by
      dsimp only [bfnwSeed]
      have hsq : bfnwNg K m ^ 2 ≤ (576 * (E + 7)) ^ 2 * (K + 2) ^ 12 := by
        calc bfnwNg K m ^ 2 ≤ (576 * (E + 7) * (K + 2) ^ 6) ^ 2 := Nat.pow_le_pow_left hNg_K6 2
          _ = (576 * (E + 7)) ^ 2 * (K + 2) ^ 12 := by ring
      have hmul := Nat.mul_le_mul_left 10 hsq
      rw [← Nat.mul_assoc] at hmul
      omega
    have hPad_bd : bfnwPadExp c_E E m ≤
        (10 * (576 * (E + 7)) ^ 2 + 12) * (K + 2) ^ (M_exp - 1) := by
      dsimp only [bfnwPadExp]
      rw [hK_rec]
      have h1 : (K + 1) ^ max c_E 1 ≤ (K + 2) ^ (M_exp - 1) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h12 : (K + 2) ^ 12 ≤ (K + 2) ^ (M_exp - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hub : bfnwU K * bfnwB K ≤ (K + 2) ^ 2 := by
        calc bfnwU K * bfnwB K ≤ (K + 1) * (K + 2) := Nat.mul_le_mul hu_le hb_le
          _ ≤ (K + 2) ^ 2 := by nlinarith only []
      have h2 : (K + 2) ^ 2 ≤ (K + 2) ^ (M_exp - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hW_K : bfnwW K ≤ 4 * (K + 2) ^ (M_exp - 1) := by
        have hW4 : bfnwW K ≤ 4 * (K + 2) := hW_le.trans (Nat.mul_le_mul_left 4 hlogK)
        have h1K : K + 2 ≤ (K + 2) ^ (M_exp - 1) := Nat.le_self_pow (by omega) _
        nlinarith only [hW4, h1K]
      have h1p : 1 ≤ (K + 2) ^ (M_exp - 1) := Nat.one_le_pow _ _ (by omega)
      have hSeed_M : bfnwSeed K m ≤
          10 * (576 * (E + 7)) ^ 2 * (K + 2) ^ (M_exp - 1) + 1 :=
        hSeed_K12.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h12) 1)
      have hring : (10 * (576 * (E + 7)) ^ 2 + 12) * (K + 2) ^ (M_exp - 1) =
          10 * (576 * (E + 7)) ^ 2 * (K + 2) ^ (M_exp - 1) + 12 * (K + 2) ^ (M_exp - 1) := by ring
      omega
    have hclen_pow : ((Circuit.encCircuit encOp 1 ⟨m, c⟩).length + 1) ≤
        2 ^ ((C_enc + 1).size + 2 * d_enc * E * (K + 2)) := by
      have hm1 : m + 1 ≤ 2 ^ (2 * E * (K + 2)) := by
        have h1 : m ≤ 2 ^ (E * (K + 2)) := by
          dsimp only [m]
          conv_rhs => rw [mul_comm E, pow_mul]
          exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := K + 2)).le E
        have h2 : 1 ≤ 2 ^ (E * (K + 2)) := Nat.one_le_two_pow
        have h3 : 2 * 2 ^ (E * (K + 2)) ≤ 2 ^ (2 * E * (K + 2)) := by
          rw [show 2 * E * (K + 2) = E * (K + 2) + E * (K + 2) by ring, pow_add]
          have : 2 ≤ 2 ^ (E * (K + 2)) :=
            (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_le_pow_right Nat.two_pos (by nlinarith only [hE1])
          exact Nat.mul_le_mul_right _ this
        omega
      have hpow : (m + 1) ^ d_enc ≤ 2 ^ (2 * d_enc * E * (K + 2)) := by
        calc (m + 1) ^ d_enc ≤ (2 ^ (2 * E * (K + 2))) ^ d_enc := Nat.pow_le_pow_left hm1 _
          _ = 2 ^ (2 * d_enc * E * (K + 2)) := by rw [← pow_mul]; congr 1; ring
      have hC1 : C_enc + 1 ≤ 2 ^ (C_enc + 1).size := (Nat.lt_size_self _).le
      have h1p : 1 ≤ (m + 1) ^ d_enc := Nat.one_le_pow _ _ (Nat.succ_pos m)
      calc (Circuit.encCircuit encOp 1 ⟨m, c⟩).length + 1
          ≤ C_enc * (m + 1) ^ d_enc + (m + 1) ^ d_enc := Nat.add_le_add hclen h1p
        _ = (C_enc + 1) * (m + 1) ^ d_enc := by ring
        _ ≤ 2 ^ (C_enc + 1).size * 2 ^ (2 * d_enc * E * (K + 2)) := Nat.mul_le_mul hC1 hpow
        _ = 2 ^ ((C_enc + 1).size + 2 * d_enc * E * (K + 2)) := (pow_add 2 _ _).symm
    have hCpad : C_pad ≤ 2 ^ (C_pad + 1).size :=
      (Nat.le_succ C_pad).trans (Nat.lt_size_self _).le
    have htot_pow :
        C_pad * 2 ^ (D_pad * bfnwPadExp c_E E m) *
          ((Circuit.encCircuit encOp 1 ⟨m, c⟩).length + 1) ^ D_pad ≤
        2 ^ ((C_pad + 1).size + D_pad * bfnwPadExp c_E E m +
          D_pad * ((C_enc + 1).size + 2 * d_enc * E * (K + 2))) := by
      have henc_D : ((Circuit.encCircuit encOp 1 ⟨m, c⟩).length + 1) ^ D_pad ≤
          2 ^ (D_pad * ((C_enc + 1).size + 2 * d_enc * E * (K + 2))) := by
        calc _ ≤ (2 ^ ((C_enc + 1).size + 2 * d_enc * E * (K + 2))) ^ D_pad :=
              Nat.pow_le_pow_left hclen_pow _
          _ = _ := by rw [← pow_mul, mul_comm]
      calc _ ≤ 2 ^ (C_pad + 1).size * 2 ^ (D_pad * bfnwPadExp c_E E m) *
              2 ^ (D_pad * ((C_enc + 1).size + 2 * d_enc * E * (K + 2))) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hCpad) henc_D
        _ = _ := by rw [← pow_add, ← pow_add]
    refine htot_pow.trans (Nat.pow_le_pow_right Nat.two_pos ?_)
    have hK2_pow : K + 2 ≤ (K + 2) ^ (M_exp - 1) := Nat.le_self_pow (by omega) _
    have h1p : 1 ≤ (K + 2) ^ (M_exp - 1) := Nat.one_le_pow _ _ (by omega)
    have hExp_le : (C_pad + 1).size + D_pad * bfnwPadExp c_E E m +
        D_pad * ((C_enc + 1).size + 2 * d_enc * E * (K + 2)) ≤
        A_coef * (K + 2) ^ (M_exp - 1) := by
      have hD_pad : D_pad * bfnwPadExp c_E E m ≤
          D_pad * (10 * (576 * (E + 7)) ^ 2 + 12) * (K + 2) ^ (M_exp - 1) := by
        conv_rhs => rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left D_pad hPad_bd
      have hD_enc : D_pad * ((C_enc + 1).size + 2 * d_enc * E * (K + 2)) ≤
          D_pad * ((C_enc + 1).size + 2 * d_enc * E) * (K + 2) ^ (M_exp - 1) := by
        conv_rhs => rw [Nat.mul_assoc]
        refine Nat.mul_le_mul_left D_pad ?_
        have h1 : (C_enc + 1).size ≤ (C_enc + 1).size * (K + 2) ^ (M_exp - 1) :=
          Nat.le_mul_of_pos_right _ h1p
        have h2 : 2 * d_enc * E * (K + 2) ≤ (2 * d_enc * E) * (K + 2) ^ (M_exp - 1) :=
          Nat.mul_le_mul_left _ hK2_pow
        conv_rhs => rw [Nat.add_mul]
        omega
      have hCp1 : (C_pad + 1).size ≤ (C_pad + 1).size * (K + 2) ^ (M_exp - 1) :=
        Nat.le_mul_of_pos_right _ h1p
      have hA_ge : (C_pad + 1).size + D_pad * (10 * (576 * (E + 7)) ^ 2 + 12) +
          D_pad * ((C_enc + 1).size + 2 * d_enc * E) ≤ A_coef := by
        dsimp only [A_coef]
        have hde : D_pad * ((C_enc + 1).size + 2 * d_enc * E) ≤
            D_pad * ((C_enc + 1).size + 2 * d_enc * E + 2) :=
          Nat.mul_le_mul_left D_pad (by omega)
        omega
      calc _ ≤ ((C_pad + 1).size + D_pad * (10 * (576 * (E + 7)) ^ 2 + 12) +
              D_pad * ((C_enc + 1).size + 2 * d_enc * E)) * (K + 2) ^ (M_exp - 1) := by
            conv_rhs => rw [Nat.add_mul, Nat.add_mul]
            omega
        _ ≤ A_coef * (K + 2) ^ (M_exp - 1) := Nat.mul_le_mul_right _ hA_ge
    calc _ ≤ A_coef * (K + 2) ^ (M_exp - 1) := hExp_le
      _ ≤ (K + 2) * (K + 2) ^ (M_exp - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (K + 2) ^ M_exp := by
          conv_rhs => rw [show M_exp = (M_exp - 1) + 1 by omega, pow_succ']
  · have hEq := bfnwPaddedEst_eq_seedAvg hevalC_eq hgL c_E E ⟨m, c⟩ K hK_rec
    dsimp only [est, m] at hEq ⊢
    rw [hEq]
    push_cast
    rfl

end BFNWEstimator

/-! ### 7. Headline Group A: Depth-Preserving Zero-Advice BFNW Transfers -/

section HeadlineGroupA

private theorem bfnwReconSize_mono {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K m S₁ S₂ : ℕ} (h : S₁ ≤ S₂) :
    bfnwReconSize B K m S₁ ≤ bfnwReconSize B K m S₂ := by
  dsimp only [bfnwReconSize]
  gcongr

private theorem polynomiallyBounded_bfnwReconSize {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) (E d : ℕ)
    (hDep : ∀ a, B.szOfDependsOn a ≤ 2 * 2 ^ a * (a + 1) + 1)
    (hMaj : PolynomiallyBounded B.szStrictMaj)
    (hPar : PolynomiallyBounded B.szParity) :
    PolynomiallyBounded fun K =>
      bfnwReconSize B K ((K + 2) ^ E) (((K + 2) ^ E + 1) ^ d) := by
  have h2A : PolynomiallyBounded fun K => 2 ^ bfnwA ((K + 2) ^ E) :=
    (show PolynomiallyBounded (fun K => 2 * (K + 2) ^ E) by fun_prop).mono_of_le fun K => by
      dsimp only [bfnwA]; rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by positivity))
  have hA : PolynomiallyBounded fun K => bfnwA ((K + 2) ^ E) := by dsimp only [bfnwA]; fun_prop
  have hDepK : PolynomiallyBounded fun K => B.szOfDependsOn (bfnwA ((K + 2) ^ E)) :=
    (show PolynomiallyBounded (fun K => 2 * 2 ^ bfnwA ((K + 2) ^ E) * (bfnwA ((K + 2) ^ E) + 1) + 1)
      by fun_prop).mono_of_le fun K => hDep _
  have hU : PolynomiallyBounded bfnwU :=
    (show PolynomiallyBounded (fun K => K + 1) by fun_prop).mono_of_le fun K =>
      (bfnw_param_poly_bounds K 0).2.1
  have hD : PolynomiallyBounded bfnwD :=
    (show PolynomiallyBounded (fun K => 2 * (K + 2) ^ 2) by fun_prop).mono_of_le fun K =>
      (bfnw_param_poly_bounds K 0).2.2.1
  have hW : PolynomiallyBounded bfnwW :=
    (show PolynomiallyBounded (fun K => 4 * (K + 2)) by fun_prop).mono_of_le fun K =>
      (bfnw_param_poly_bounds K 0).2.2.2.1.trans
        (Nat.mul_le_mul_left 4 (by have := Nat.log_lt_self 2 (by omega : K + 2 ≠ 0); omega))
  dsimp only [bfnwReconSize]
  fun_prop

/-- Truth-table DNF circuit in `B` covering any slice of length `K ≤ K₀`. -/
private theorem exists_bfnw_circuit_lt {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {K K₀ : ℕ} (hK : K ≤ K₀) (f : BooleanFunction K) :
    ∃ C : Circuit σ K 1,
      C.Computes I (single f) ∧
      C.depth ≤ B.depOfDependsOn K ∧
      C.size ≤ B.szOfDependsOn K₀ := by
  refine ⟨B.ofDependsOn f univ, fun x => ?_, ?_, ?_⟩
  · funext o; rw [Subsingleton.elim o 0, single_apply]
    exact B.eval_ofDependsOn (fun _ _ h => congrArg _ (funext fun i => h i (mem_univ i))) x
  · simpa only [card_univ, Fintype.card_fin] using B.depth_ofDependsOn_le f univ
  · exact (B.size_ofDependsOn_le f univ).trans
      (by simpa only [card_univ, Fintype.card_fin] using B.szOfDependsOn_mono hK)

/-- Shared BFNW contradiction driver: given `L ∈ EXP` and a `B`-basis circuit class `P_adm` with
polytime evaluation and polynomial encoding length, if no polynomial-overhead `B`-basis
reconstruction can compute all sufficiently large slices `L.slice K`, then `P_adm` admits
zero-advice deterministic infinitely-often subexponential `±1/12`-`CAPP`. -/
private theorem exists_bfnw_det_capp_at_of_not_recon {σ : Signature} {I : Interpretation σ Bool}
    (B : BFNWBasis σ I) {encOp : σ.Op ↪ List Bool}
    {P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop}
    {C_enc d_enc : ℕ}
    (hclen : ∀ m (c : Circuit σ m 1), P_adm m c →
      (Circuit.encCircuit encOp 1 ⟨m, c⟩).length ≤ C_enc * (m + 1) ^ d_enc)
    (hevalC : ComputableInPolyTime
      (fun p : (Σ n, Circuit σ n 1) × List Bool =>
        p.1.2.eval I (BitString.ofList p.1.1 p.2) 0)
      (encProd (Circuit.encCircuit encOp 1) encBits) encBool)
    {L : Language Bool} (hL_EXP : (L : Set (List Bool)) ∈ EXP encBits)
    (hno_recon : ∀ (E K₀ : ℕ), 1 ≤ E →
      ¬ ∀ K ≥ K₀, ∃ (c : Circuit σ ((K + 2) ^ E) 1) (Cf : Circuit σ K 1),
        P_adm ((K + 2) ^ E) c ∧
        Cf.Computes I (single (L.slice K)) ∧
        Cf.depth ≤ c.depth + bfnwReconDepthAdd B K ((K + 2) ^ E) ∧
        Cf.size ≤ bfnwReconSize B K ((K + 2) ^ E) c.size) :
    HasIOSubexpDetCAPPAt I encOp P_adm := by
  obtain ⟨c_E, hL_DTIME⟩ := mem_EXP_iff.1 hL_EXP
  intro r hr
  let E := r * (max c_E 13 + 1)
  have hE1 : 1 ≤ E := Nat.mul_pos hr (Nat.succ_pos _)
  have hE_ne : E ≠ 0 := by omega
  let evalC : (Σ n, Circuit σ n 1) → List Bool → Bool :=
    fun c x => c.2.eval I (BitString.ofList c.1 x) 0
  have hevalC_eq (c : Σ n, Circuit σ n 1) (y : BitString c.1) :
      evalC c (List.ofFn y) = c.2.eval I y 0 := by
    simp only [evalC, BitString.ofList_ofFn]
  obtain ⟨est, T, S, K_time, hO, hspec⟩ :=
    exists_bfnw_det_estimator (I := I) (encOp := encOp) hevalC hevalC_eq hL_DTIME
      (r := r) (d_enc := d_enc) (C_enc := C_enc) hr
  refine ⟨est, T, S, 1, hO, ?_⟩
  rw [frequently_atTop]
  intro M₀
  by_contra hnone
  push Not at hnone
  refine hno_recon E (max K_time M₀) hE1 fun K hK => ?_
  let m := (K + 2) ^ E
  have hm_ge : M₀ ≤ m := by
    have hK_M : M₀ ≤ K := (le_max_right K_time M₀).trans hK
    have hK_m : K + 2 ≤ m := Nat.le_self_pow hE_ne (K + 2)
    omega
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
  obtain ⟨c, hc_adm, hfail⟩ := hnone m hm_ge
  obtain ⟨hT_ok, hest_eq⟩ :=
    hspec K m ((le_max_left K_time M₀).trans hK) rfl c (hclen m c hc_adm)
  have hT_ok' : T ⟨m, c⟩ ≤ 1 * 2 ^ Nat.nthRoot r m + 1 := by
    dsimp only [m, E] at hT_ok ⊢; omega
  have hltQ : (1 : ℚ) / 12 < |est ⟨m, c⟩ - (c.satCount I : ℚ) / (2 : ℚ) ^ m| := hfail hT_ok'
  have hltR : ((1 : ℚ) / 12 : ℝ) <
      ((|est ⟨m, c⟩ - (c.satCount I : ℚ) / (2 : ℚ) ^ m| : ℚ) : ℝ) := by exact_mod_cast hltQ
  simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_one] at hltR
  rw [hest_eq] at hltR
  obtain ⟨Cf, hCf_c, hCf_d, hCf_s⟩ :=
    exists_bfnw_circuit_of_breaks_bfnw B hm1 (L.slice K) c hltR
  exact ⟨c, Cf, hc_adm, hCf_c, hCf_d, hCf_s⟩

/-- **Depth-preserving BFNW for `TC⁰`**: if `EXP ⊄ TC⁰`, then polynomial-fan-in `TC⁰` circuits
admit zero-advice deterministic infinitely-often subexponential `±1/12`-`CAPP`. -/
theorem hasIOSubexpDetCAPP_TC0_of_not_EXP_subset_TC0
    (h : ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ TC0)) :
    HasIOSubexpDetCAPPForTC0 := by
  push Not at h
  obtain ⟨L, hL_EXP, hL_notTC0⟩ := h
  intro d Δ
  refine exists_bfnw_det_capp_at_of_not_recon tc0Basis
    (C_enc := 600) (d_enc := 3 * d + 2)
    (fun _ c hc => length_encExtCircuit_le_poly c hc.1 hc.2.2)
    (computableInPolyTime_evalExtMajorityCircuit (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _))
    hL_EXP fun E K₀ _ hrecon => ?_
  let S_tc0 (K : ℕ) : ℕ := bfnwReconSize tc0Basis K ((K + 2) ^ E) (((K + 2) ^ E + 1) ^ d)
  have hS_poly : PolynomiallyBounded S_tc0 :=
    polynomiallyBounded_bfnwReconSize tc0Basis E d
      (fun a => by
        dsimp only [tc0Basis]
        exact Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))) 1)
      (by dsimp only [tc0Basis]; fun_prop)
      (by dsimp only [tc0Basis]; fun_prop)
  -- Handle finitely many `K < K₀` via depth-3 `tc0OfDependsOn` DNF
  refine hL_notTC0 (ConstDepth.mem_iff.2
    ⟨max (Δ + 21) 3, fun K => S_tc0 K + tc0Basis.szOfDependsOn K₀,
      hS_poly.add (PolynomiallyBounded.const _), fun K => ?_⟩)
  by_cases hK : K₀ ≤ K
  · obtain ⟨c, Cf, ⟨hc_sz, hc_dep, _⟩, hCf_c, hCf_d, hCf_s⟩ := hrecon K hK
    have hdep : Cf.depth ≤ Δ + 21 := by
      dsimp only [bfnwReconDepthAdd, tc0Basis] at hCf_d; omega
    have hsz : Cf.size ≤ S_tc0 K := hCf_s.trans (bfnwReconSize_mono tc0Basis hc_sz)
    exact ⟨Cf, hCf_c, hdep.trans (le_max_left _ _), by dsimp only; omega⟩
  · obtain ⟨Cf, hCf_c, hCf_d, hCf_s⟩ :=
      exists_bfnw_circuit_lt tc0Basis (by omega : K ≤ K₀) (L.slice K)
    exact ⟨Cf, hCf_c, hCf_d.trans (le_max_right _ _), by dsimp only; omega⟩

/-- De Morgan specialization of `exists_bfnw_det_capp_at_of_not_recon`, bundling the polynomial
encoding bound, evaluator, and reconstruction-size polynomiality shared by `NCᵏ` and `P/poly`. -/
private theorem exists_dm_det_capp_at_of_not_recon {d : ℕ}
    {P_adm : ∀ m : ℕ, Circuit Boolean.signature m 1 → Prop}
    (hsz : ∀ m (c : Circuit Boolean.signature m 1), P_adm m c → c.size ≤ (m + 1) ^ d)
    {L : Language Bool} (hL_EXP : (L : Set (List Bool)) ∈ EXP encBits)
    (hno_recon : ∀ (E K₀ : ℕ), 1 ≤ E →
      PolynomiallyBounded
        (fun K => bfnwReconSize dmBasis K ((K + 2) ^ E) (((K + 2) ^ E + 1) ^ d)) →
      ¬ ∀ K ≥ K₀, ∃ (c : Circuit Boolean.signature ((K + 2) ^ E) 1)
          (Cf : Circuit Boolean.signature K 1),
        P_adm ((K + 2) ^ E) c ∧
        Cf.Computes Boolean.interpretation (single (L.slice K)) ∧
        Cf.depth ≤ c.depth + bfnwReconDepthAdd dmBasis K ((K + 2) ^ E) ∧
        Cf.size ≤ bfnwReconSize dmBasis K ((K + 2) ^ E) c.size) :
    HasIOSubexpDetCAPPAt Boolean.interpretation Boolean.encOp P_adm :=
  exists_bfnw_det_capp_at_of_not_recon dmBasis (C_enc := 600) (d_enc := 2 * d + 2)
    (fun m c hc => length_encBooleanCircuit_le_poly c (hsz m c hc))
    (Boolean.computableInPolyTime_evalCircuit (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _))
    hL_EXP fun E K₀ hE =>
      hno_recon E K₀ hE
        (polynomiallyBounded_bfnwReconSize dmBasis E d
          (fun a => by dsimp only [dmBasis]; nlinarith)
          (by dsimp only [dmBasis]; fun_prop)
          (by dsimp only [dmBasis]; fun_prop))

/-- **Depth-preserving BFNW for `NCᵏ` (`k ≥ 1`)**: if `EXP ⊄ NCᵏ`, then `NCᵏ` circuits admit
zero-advice deterministic infinitely-often subexponential `±1/12`-`CAPP`. -/
theorem hasIOSubexpDetCAPP_NC_of_not_EXP_subset_NC {k : ℕ} (hk : 1 ≤ k)
    (h : ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ NC k)) :
    HasIOSubexpDetCAPPForNC k := by
  push Not at h
  obtain ⟨L, hL_EXP, hL_notNC⟩ := h
  intro d c_d
  refine exists_dm_det_capp_at_of_not_recon (fun _ _ hc => hc.1) hL_EXP
    fun E K₀ _ hS_poly hrecon => ?_
  let S_dm (K : ℕ) : ℕ := bfnwReconSize dmBasis K ((K + 2) ^ E) (((K + 2) ^ E + 1) ^ d)
  -- Show depth `c_d * (log m + 1)^k + bfnwReconDepthAdd dmBasis K m ≤ c_tot * (log K + 1)^k`
  have hlog_m_pb : PolynomiallyBounded (fun K => (K + 2) ^ E + 1) := by fun_prop
  obtain ⟨e_m, he_m⟩ := PolynomiallyBounded.exists_clog_le_mul_log hlog_m_pb
  have hlog_T_pb : PolynomiallyBounded (fun K =>
      3 * (24 * (K + 2) ^ E) ^ 2 * (144 * (K + 2) ^ 3) ^ 2 + 3) := by fun_prop
  obtain ⟨e_T, he_T⟩ := PolynomiallyBounded.exists_clog_le_mul_log hlog_T_pb
  have hlog_DW_pb : PolynomiallyBounded (fun K => 12 * (K + 2) ^ 3 + 4 * K + 5) := by fun_prop
  obtain ⟨e_DW, he_DW⟩ := PolynomiallyBounded.exists_clog_le_mul_log hlog_DW_pb
  let c_tot : ℕ := c_d * (e_m + 1) ^ k + 2 * (e_m + 1) + 23 * e_T + 26 * e_DW + 50 + (2 * K₀ + 2)
  refine hL_notNC ⟨c_tot, fun K => S_dm K + dmBasis.szOfDependsOn K₀,
    hS_poly.add (PolynomiallyBounded.const _), fun K => ?_⟩
  by_cases hK : K₀ ≤ K
  · obtain ⟨c, Cf, ⟨hc_sz, hc_dep⟩, hCf_c, hCf_d, hCf_s⟩ := hrecon K hK
    let m := (K + 2) ^ E
    refine ⟨Cf, hCf_c, ?_, (hCf_s.trans (bfnwReconSize_mono dmBasis hc_sz)).trans
      (by dsimp only [S_dm]; omega)⟩
    have hlm : Nat.log 2 m + 1 ≤ (e_m + 1) * (Nat.log 2 K + 1) := by
      have h1 : Nat.log 2 m ≤ Nat.clog 2 (m + 1) :=
        (Nat.log_mono_right (Nat.le_succ m)).trans (Nat.log_le_clog 2 _)
      have h2 : Nat.clog 2 (m + 1) ≤ e_m * (Nat.log 2 K + 1) := he_m K
      rw [Nat.add_mul, one_mul]; omega
    have hlm_pow : (Nat.log 2 m + 1) ^ k ≤ (e_m + 1) ^ k * (Nat.log 2 K + 1) ^ k := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlm k
    have hc_d_le : c.depth ≤ c_d * (e_m + 1) ^ k * (Nat.log 2 K + 1) ^ k := by
      rw [Nat.mul_assoc]; exact hc_dep.trans (Nat.mul_le_mul_left c_d hlm_pow)
    have hlogK_pow : Nat.log 2 K + 1 ≤ (Nat.log 2 K + 1) ^ k :=
      Nat.le_self_pow (by omega : k ≠ 0) _
    have h1_pow : 1 ≤ (Nat.log 2 K + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
    obtain ⟨_, _, hD_le, hW_le, _, _, _⟩ := bfnw_param_poly_bounds K m
    have hlogK2 : Nat.log 2 (K + 2) + 1 ≤ K + 2 := by
      have := Nat.log_lt_self 2 (by omega : K + 2 ≠ 0); omega
    have hW_K : bfnwW K ≤ 4 * (K + 2) := hW_le.trans (Nat.mul_le_mul_left 4 hlogK2)
    have hD1 : bfnwD K + 1 ≤ 3 * (K + 2) ^ 2 := by
      have h1sq : 1 ≤ (K + 2) ^ 2 := Nat.one_le_pow _ _ (by omega); omega
    have hNδ : 12 * bfnwW K * (bfnwD K + 1) ≤ 144 * (K + 2) ^ 3 := by
      calc _ ≤ 12 * (4 * (K + 2)) * (3 * (K + 2) ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 12 hW_K) hD1
        _ = 144 * (K + 2) ^ 3 := by ring
    have hcl_A : Nat.clog 2 (bfnwA m) ≤ (e_m + 1) * (Nat.log 2 K + 1) :=
      (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := bfnwA m)).le).trans hlm
    have hcl_T : Nat.clog 2 (3 * (24 * m) ^ 2 * (12 * bfnwW K * (bfnwD K + 1)) ^ 2 + 1 + 2) ≤
        e_T * (Nat.log 2 K + 1) := by
      have harg : 3 * (24 * m) ^ 2 * (12 * bfnwW K * (bfnwD K + 1)) ^ 2 + 1 + 2 ≤
          3 * (24 * m) ^ 2 * (144 * (K + 2) ^ 3) ^ 2 + 3 := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNδ 2)) 3
      exact (Nat.clog_mono_right 2 harg).trans (he_T K)
    have hDW : (bfnwD K + 1) * bfnwW K ≤ 12 * (K + 2) ^ 3 := by
      calc _ ≤ (3 * (K + 2) ^ 2) * (4 * (K + 2)) := Nat.mul_le_mul hD1 hW_K
        _ = 12 * (K + 2) ^ 3 := by ring
    have hcl_DW : Nat.clog 2 ((bfnwD K + 1) * bfnwW K) ≤ e_DW * (Nat.log 2 K + 1) :=
      (Nat.clog_mono_right 2 (by omega)).trans (he_DW K)
    have hcl_4K : Nat.clog 2 (4 * K + 3 + 2) ≤ e_DW * (Nat.log 2 K + 1) :=
      (Nat.clog_mono_right 2 (by omega)).trans (he_DW K)
    have hadd_le : bfnwReconDepthAdd dmBasis K m ≤
        (2 * (e_m + 1) + 23 * e_T + 26 * e_DW + 50) * (Nat.log 2 K + 1) ^ k := by
      dsimp only [bfnwReconDepthAdd, dmBasis]
      dsimp only [bfnwA] at hcl_A ⊢
      have hlin : (Nat.log 2 m + 1) + Nat.clog 2 (Nat.log 2 m + 1) +
          23 * Nat.clog 2 (3 * (24 * m) ^ 2 * (12 * bfnwW K * (bfnwD K + 1)) ^ 2 + 1 + 2) +
          3 * Nat.clog 2 ((bfnwD K + 1) * bfnwW K) + 23 * Nat.clog 2 (4 * K + 3 + 2) ≤
          (2 * (e_m + 1) + 23 * e_T + 26 * e_DW) * (Nat.log 2 K + 1) := by
        have hring : (2 * (e_m + 1) + 23 * e_T + 26 * e_DW) * (Nat.log 2 K + 1) =
            (e_m + 1) * (Nat.log 2 K + 1) + (e_m + 1) * (Nat.log 2 K + 1) +
              23 * (e_T * (Nat.log 2 K + 1)) + 3 * (e_DW * (Nat.log 2 K + 1)) +
              23 * (e_DW * (Nat.log 2 K + 1)) := by ring
        omega
      have hmul1 := Nat.mul_le_mul_left (2 * (e_m + 1) + 23 * e_T + 26 * e_DW) hlogK_pow
      have hmul2 := Nat.mul_le_mul_left 50 h1_pow
      conv_rhs => rw [Nat.add_mul]
      omega
    have hct : (c_d * (e_m + 1) ^ k + (2 * (e_m + 1) + 23 * e_T + 26 * e_DW + 50)) *
        (Nat.log 2 K + 1) ^ k ≤ c_tot * (Nat.log 2 K + 1) ^ k :=
      Nat.mul_le_mul_right _ (by dsimp only [c_tot]; omega)
    rw [Nat.add_mul] at hct
    dsimp only [m] at hadd_le ⊢
    omega
  · obtain ⟨Cf, hCf_c, hCf_d, hCf_s⟩ :=
      exists_bfnw_circuit_lt dmBasis (by omega : K ≤ K₀) (L.slice K)
    refine ⟨Cf, hCf_c, ?_, by dsimp only; omega⟩
    dsimp only [dmBasis] at hCf_d
    have hcl : Nat.clog 2 K ≤ K := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have h1p : 1 ≤ (Nat.log 2 K + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hmul := Nat.mul_le_mul (show 2 * K₀ + 2 ≤ c_tot by dsimp only [c_tot]; omega) h1p
    dsimp only; omega

/-- **Zero-advice BFNW for `P/poly`**: if `EXP ⊄ P/poly`, then polynomial-size De Morgan circuits
admit zero-advice deterministic infinitely-often subexponential `±1/12`-`CAPP`. -/
theorem hasIOSubexpDetCAPP_PPoly_of_not_EXP_subset_PPoly
    (h : ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ PPoly)) :
    HasIOSubexpDetCAPPForPPoly := by
  push Not at h
  obtain ⟨L, hL_EXP, hL_notP⟩ := h
  intro d
  refine exists_dm_det_capp_at_of_not_recon (fun _ _ hc => hc) hL_EXP
    fun E K₀ _ hS_poly hrecon => ?_
  let S_dm (K : ℕ) : ℕ := bfnwReconSize dmBasis K ((K + 2) ^ E) (((K + 2) ^ E + 1) ^ d)
  refine hL_notP (mem_PPoly.2 ((hS_poly.add (PolynomiallyBounded.const
      (dmBasis.szOfDependsOn K₀))).mono_of_le fun K => ?_))
  by_cases hK : K₀ ≤ K
  · obtain ⟨c, Cf, hc_sz, hCf_c, _, hCf_s⟩ := hrecon K hK
    refine (complexity_le_of_computes Cf hCf_c).trans (hCf_s.trans ?_)
    have h1 : bfnwReconSize dmBasis K ((K + 2) ^ E) c.size ≤ S_dm K :=
      bfnwReconSize_mono dmBasis hc_sz
    dsimp only [S_dm] at h1 ⊢; omega
  · obtain ⟨Cf, hCf_c, _, hCf_s⟩ := exists_bfnw_circuit_lt dmBasis (by omega : K ≤ K₀) (L.slice K)
    exact (complexity_le_of_computes Cf hCf_c).trans (by dsimp only; omega)

end HeadlineGroupA

end Cslib.Complexity
