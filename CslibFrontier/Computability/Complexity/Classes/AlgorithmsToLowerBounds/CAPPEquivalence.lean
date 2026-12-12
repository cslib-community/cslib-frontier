/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.PolyLength
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option

import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
import CslibFrontier.Computability.Circuit.Boolean.Braverman.PolyHash
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compile
import CslibFrontier.Computability.Circuit.Boolean.TC0.DeMorganCompiler
import CslibFrontier.Computability.Circuit.Boolean.TC0Wires
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Decoding
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Formula.Composition
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.DeMorganVerify
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Complexity.Problems.NEXPBoundedAcceptance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.TableGeneratorListPolyTime
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Two-Way `NEXP ⊄ 𝒞 ↔ i.o.-NSUBEXP-sv CAPP_𝒞` Equivalences & Unconditional `AC⁰`-`CAPP`

This module proves the exact two-way derandomization-versus-circuit-lower-bound equivalences
characterizing `NEXP` lower bounds across the canonical nonuniform circuit classes
`P/poly`, `TC⁰`, `NC¹` (`BWBP(5)`), `NCᵏ` (`k ≥ 1`), and `NC/poly = ⋃ k, NC k`
([ImpagliazzoKabanetsWigderson2002]; [Williams2016]), together with an unconditional
zero-advice deterministic subexponential `CAPP` algorithm for `AC⁰` via Braverman's theorem
([Braverman2010]).

## Architecture

1. **Almost-everywhere `EXP` advice diagonalization & `NEXPBoundedAcceptance` engine:**
   For any exponent `a₀ : ℕ`, `adviceDiagonal a₀` lies in `EXP encBits` and cannot be decided
   infinitely often by any `DTIME(2 ^ (n + 1) ^ (a₀ + 1))` machine taking `≤ n / 4` bits of advice.
   Under `NEXP encBits ⊆ PPolyOn encBits`, `NEXPBoundedAcceptance ∈ EXP` fixes `a₀`, and
   `NEXP = MA` yields a polytime-uniform `(7/8, 1/8)`-amplified De Morgan circuit family `C_ma`
   for `adviceDiagonal a₀`.
2. **Uniform `TC⁰ → De Morgan` polynomial-time compiler:**
   Every Muroga-normalized `Unbounded.extSignature` (`majority`) circuit with bounded fan-in
   compiles in polynomial time (`ComputableInPolyTime`) via an `O(k²)` DP threshold grid into an
   equivalent De Morgan circuit with identical `satCount`, giving
   `HasIOSubexpNondetCAPPForPPoly → HasIOSubexpNondetCAPPForTC0` and
   `HasIOSubexpNondetCAPPForPPoly → HasIOSubexpNondetCAPPForNC k`.
3. **Sufficiency `(⟸)` (`HasIOSubexpNondetCAPP_𝒞 → NEXP ⊄ 𝒞`):**
   Assuming `NEXP ⊆ 𝒞`, instantiating `HasIOSubexpNondetCAPP_𝒞` at `r = 4 * d_p + 4` pads `C_ma`
   (for `PPoly`) or the `verifyCircuitBM` / `outputCircuitBM` (for `NC k`) or
   `verifyExtCert` / `outputExtCert` (for `TC0`) circuits from `p_ma(n) + n + 1` to `m`
   with `C_p * (n + 1) ^ d_p ≤ m < C_p * (n + 2) ^ d_p`. Advice `β n = frame (encNat δ) ++ α m`
   has length `O(log n) + Nat.nthRoot r m ≤ n / 4`, placing `adviceDiagonal a₀` on slice `n`
   inside `NEXPBoundedAcceptance` at length `O(n)` and contradicting advice diagonalization.
4. **Necessity `(⟹)` (`NEXP ⊄ 𝒞 → HasIOSubexpNondetCAPP_𝒞`):**
   Case-splits on `EXP ⊆ PPoly` and `NEXP ⊆ PPoly`:
   - `EXP ⊄ PPoly`: depth-preserving BFNW (`hasIOSubexpDetCAPP_PPoly_of_not_EXP_subset_PPoly`)
     gives zero-advice deterministic `CAPP` for `PPoly`, hence `TC0` and `NC k`.
   - `EXP ⊆ PPoly ∧ NEXP ⊄ PPoly`: any `A ∈ NEXP \ P/poly` lies outside `EXP`, so its
     uniform succinct 3-CNF decoder `(q, r, D)` from `MIP.exists_succinctCNF_of_mem_NEXP` has
     infinitely many hard instances `x ∈ A` beating any polynomial circuit-size threshold
     `s_star.eval |x|` (otherwise brute-forcing polynomial-size witness circuits puts `A ∈ EXP`).
     Setting `α m := x` at `m = (|x| + 2) ^ E`, the verifier checks a candidate truth table `w`
     (`|w| = 2 ^ r x`) against all `2 ^ q x` clauses and runs `NisanWigderson.tableGeneratorList`
     (combining `HardnessEncoding.exists_isAverageCaseHard_polyEncode` with the bit-indexed
     polynomial design) to estimate `c.satCount / 2 ^ m` within `1 / 12` on every valid witness.
   - `NEXP ⊆ PPoly ∧ NEXP ⊄ 𝒞`: `NEXP = EXP` gives `EXP ⊄ 𝒞`, so Headline Group A
     (`hasIOSubexpDetCAPP_TC0_of_not_EXP_subset_TC0` / `_NC_`) yields zero-advice deterministic
     `CAPP` directly.
   - `BWBP(5)` follows immediately from `NC 1` via
     `Cslib.Circuits.Boolean.NC_one_eq_polyLength_perm_five`, and `⋃ k, NC k` follows via
     universal `circuitEvalLanguage` collapse.
5. **Unconditional non-vacuity witness (`HasIOSubexpDetCAPPForAC0`):**
   Evaluating the `k`-wise independent polynomial hash (`isKWiseIndependentHash_polynomialHash`)
   over `BinaryField w` with `k = Braverman.independence Δ q = polylog(m)` and
   `w = max (Nat.clog 2 (m + 1)) 2` fools every polynomial-size, polynomial-fan-in, depth-`≤ Δ`
   `AC⁰` circuit to error `≤ 2 ^ (-q) ≤ 1 / 12` (`Braverman.fools_of_independence_le`) in
   quasipolynomial time `2 ^ polylog(m) ≪ 2 ^ Nat.nthRoot r m`. (Deterministic `2 ^ m ^ (1 / r)`
   `CAPP` for composite-modulus `ACC⁰` remains open and is intentionally not claimed.)

## Main definitions

* `Cslib.Complexity.NondetCAPPInput`, `Cslib.Complexity.encNondetCAPPInput`: structured input
  `(arity, advice, circuit, witness)` and canonical binary-tape encoding for nondeterministic
  white-box `CAPP` verifiers.
* `Cslib.Complexity.HasIOSubexpNondetCAPPAt`, `Cslib.Complexity.HasIOSubexpNondetCAPPForPPoly`,
  `Cslib.Complexity.HasIOSubexpNondetCAPPForTC0`, `Cslib.Complexity.HasIOSubexpNondetCAPPForNC`:
  infinitely-often subexponential single-valued nondeterministic `±1/12`-`CAPP` predicates with
  `≤ Nat.nthRoot r m` bits of advice.
* `Cslib.Complexity.HasIOSubexpDetCAPPForAC0`: zero-advice infinitely-often subexponential
  deterministic `±1/12`-`CAPP` predicate for polynomial-fan-in `AC⁰` circuits.

## Main results

* `Cslib.Complexity.not_NEXP_subset_PPoly_iff_ioSubexpNondetCAPP`:
  `NEXP ⊄ P/poly ↔ HasIOSubexpNondetCAPPForPPoly`.
* `Cslib.Complexity.not_NEXP_subset_TC0_iff_ioSubexpNondetCAPP`:
  `NEXP ⊄ TC⁰ ↔ HasIOSubexpNondetCAPPForTC0`.
* `Cslib.Complexity.not_NEXP_subset_NC_iff_ioSubexpNondetCAPP`:
  `NEXP ⊄ NCᵏ ↔ HasIOSubexpNondetCAPPForNC k` for all `k ≥ 1`.
* `Cslib.Complexity.not_NEXP_subset_polyLength_perm_five_iff_ioSubexpNondetCAPP`:
  `NEXP ⊄ BWBP(5) ↔ HasIOSubexpNondetCAPPForNC 1`.
* `Cslib.Complexity.not_NEXP_subset_iUnion_NC_iff_forall_ioSubexpNondetCAPP`:
  `NEXP ⊄ ⋃ k, NC k ↔ ∀ k ≥ 1, HasIOSubexpNondetCAPPForNC k`.
* `Cslib.Complexity.hasIOSubexpDetCAPP_AC0_unconditional`: unconditional zero-advice
  deterministic subexponential `CAPP` for `AC⁰` via Braverman's theorem.

## References

* [M. Braverman, *Polylogarithmic independence fools `AC⁰` circuits*][Braverman2010]
* [D. A. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in `NC¹`*][Barrington1989]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
* [S. P. Vadhan, *Pseudorandomness*, Section 3.5.5][Vadhan2012]
* [R. R. Williams, *Natural proofs versus derandomization*][Williams2016]
-/

public section

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity

open Filter Finset
open Cslib Cslib.BitString Cslib.BinaryField Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.BranchingPrograms Cslib.Complexity.AlgorithmsToLowerBounds

/-! ### 0. Nondeterministic `CAPP` Predicates and Deterministic-to-Nondeterministic Transfer -/

section NondetCAPPPredicates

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

/-- Zero-advice deterministic infinitely-often subexponential `CAPP` for polynomial-fan-in `AC⁰`. -/
@[expose] def HasIOSubexpDetCAPPForAC0 : Prop :=
  ∀ d Δ : ℕ, HasIOSubexpDetCAPPAt Unbounded.interpretation Unbounded.encOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ Δ ∧ c.FanInAtMost ((m + 1) ^ d)

/-- Zero-advice deterministic `CAPP` implies nondeterministic `CAPP` whenever admitted circuits
have polynomially bounded canonical encoding length. -/
private theorem HasIOSubexpDetCAPPAt.toNondet {σ : Signature} {I : Interpretation σ Bool}
    {encOp : σ.Op ↪ List Bool} {P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop}
    (hdet : HasIOSubexpDetCAPPAt I encOp P_adm)
    (hpoly : ∃ E : ℕ → ℕ, PolynomiallyBounded E ∧ ∀ m (c : Circuit σ m 1), P_adm m c →
      (Circuit.encCircuit encOp 1 ⟨m, c⟩).length ≤ E m) :
    HasIOSubexpNondetCAPPAt I encOp P_adm := by
  intro r hr
  obtain ⟨est, T, S, C₀, hO, hfreq⟩ := hdet r hr
  obtain ⟨E, hE_pb, hE⟩ := hpoly
  let hproj := encNondetCAPPInput_circuit_inO σ encOp
  let hsome : ComputableInO (Option.some : ℚ → Option ℚ) encRat (encOption encRat)
      (fun q => (encRat q).length) (fun q => (encRat q).length) :=
    (ComputableInDegree.optionSome (enc₁ := encRat) (enc := encOption encRat)).inO_one
  have hV : ComputableInO (fun inp : NondetCAPPInput σ => some (est inp.circuit))
      (encNondetCAPPInput σ encOp) (encOption encRat)
      (fun inp => (encNondetCAPPInput σ encOp inp).length + T inp.circuit)
      (fun inp => (encNondetCAPPInput σ encOp inp).length + S inp.circuit) :=
    hsome.comp_linear (hO.comp hproj)
  have hpoly_q : QuasipolynomiallyBounded fun m => 2 * m + 2 * E m + 5 :=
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
    have hclen := hE m c hc
    have h2n := hM₀ m hm
    have hexp : (C₀ + 4) * 2 ^ Nat.nthRoot r m + (C₀ + 4) =
        C₀ * 2 ^ Nat.nthRoot r m + 4 * 2 ^ Nat.nthRoot r m + C₀ + 4 := by ring
    dsimp only
    omega
  · obtain rfl := Option.some.inj hμ
    exact herr

private theorem length_encExtCircuit_le_of_size_fanIn {m s F : ℕ}
    (c : Circuit Unbounded.extSignature m 1) (hsz : c.size ≤ s) (hfan : c.FanInAtMost F) :
    (Unbounded.encExtCircuit 1 ⟨m, c⟩).length ≤
      2 * m + 1 + 32 * (F + 1) * (m + s + 1) * (s + 2) := by
  have h1 := Unbounded.length_encCode_le_of_arity_le c (Program.fanInAtMost_iff.1 hfan)
  rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply, length_encProd, encUnary_apply,
    List.length_replicate]
  exact Nat.add_le_add_left
    (h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))) _

private theorem HasIOSubexpDetCAPPForPPoly.toNondet (h : HasIOSubexpDetCAPPForPPoly) :
    HasIOSubexpNondetCAPPForPPoly := fun d =>
  let ⟨E, hE_pb, hE⟩ := Boolean.exists_polynomiallyBounded_length_encCircuit 1
    (q := id) (g := fun m => (m + 1) ^ d) (by fun_prop) (by fun_prop)
  (h d).toNondet ⟨E, hE_pb, fun m c hc => hE m ⟨m, c⟩ le_rfl hc⟩

private theorem HasIOSubexpDetCAPPForNC.toNondet {k : ℕ} (h : HasIOSubexpDetCAPPForNC k) :
    HasIOSubexpNondetCAPPForNC k := fun d c_d =>
  let ⟨E, hE_pb, hE⟩ := Boolean.exists_polynomiallyBounded_length_encCircuit 1
    (q := id) (g := fun m => (m + 1) ^ d) (by fun_prop) (by fun_prop)
  (h d c_d).toNondet ⟨E, hE_pb, fun m c hc => hE m ⟨m, c⟩ le_rfl hc.1⟩

private theorem HasIOSubexpDetCAPPForTC0.toNondet (h : HasIOSubexpDetCAPPForTC0) :
    HasIOSubexpNondetCAPPForTC0 := fun d Δ =>
  (h d Δ).toNondet
    ⟨fun m => 2 * m + 1 + 32 * ((m + 1) ^ d + 1) * (m + (m + 1) ^ d + 1) * ((m + 1) ^ d + 2),
      by fun_prop, fun _ c hc => length_encExtCircuit_le_of_size_fanIn c hc.1 hc.2.2⟩

end NondetCAPPPredicates

/-! ### 1. Almost-Everywhere `EXP` Advice Diagonalization & `NEXPBoundedAcceptance` Engine -/

section AdviceDiagonalization

/-- Advice-diagonalizing Boolean function in `EXP`: parses a machine code `undelimit x` and advice
word `undelimit (dropDelimited x)` from `x`, simulates the machine on
`encProd encBits encBits (adv, x)` for `2 ^ (x.length + 1) ^ (a₀ + 2)` steps, and negates the
verdict. -/
private def adviceDiagonal (a₀ : ℕ) (x : List Bool) : Bool :=
  let code := undelimit x
  let adv := undelimit (dropDelimited x)
  Diagonal.verdict (Universal.universal
    (Universal.decodeDesc code, (encProd encBits encBits (adv, x)).map Universal.eBit,
      2 ^ (x.length + 1) ^ (a₀ + 2)))

/-- `{x | adviceDiagonal a₀ x = true}` belongs to `EXP encBits`. -/
private theorem setOf_adviceDiagonal_mem_EXP (a₀ : ℕ) :
    {x : List Bool | adviceDiagonal a₀ x = true} ∈ EXP encBits := by
  have hcode_pt : ComputableInPolyTime (fun x : List Bool => undelimit x) encBits encBits :=
    Internal.DecoderWords.undelimit_degree.computableInPolyTime
  have hadv_pt : ComputableInPolyTime (fun x : List Bool => undelimit (dropDelimited x))
      encBits encBits :=
    Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp
      Internal.DecoderWords.dropDelimited_degree.computableInPolyTime
  obtain ⟨_, _, hdec_deg⟩ := Universal.exists_computableInDegree_decodeDesc
  have hdesc_pt := hdec_deg.computableInPolyTime.comp hcode_pt
  have hpair_pt : ComputableInPolyTime
      (fun x : List Bool => encProd encBits encBits (undelimit (dropDelimited x), x))
      encBits encBits :=
    (ComputableInPolyTime.of_eq (encIn := encProd encBits encBits) (encOut := encBits)
      (f := encProd encBits encBits) fun _ => rfl).comp (hadv_pt.prod ComputableInPolyTime.id')
  have hclock_pt : ComputableInPolyTime (fun x : List Bool => 2 ^ (x.length + 1) ^ (a₀ + 2))
      encBits encNat :=
    ComputableInPolyTime.binary_two_pow.comp ((ComputableInPolyTime.unary_pow (a₀ + 2)).comp
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.length_bits
        (ComputableInPolyTime.const 1)))
  have hinp_pt : ComputableInPolyTime
      (fun x : List Bool => (Universal.decodeDesc (undelimit x),
        (encProd encBits encBits (undelimit (dropDelimited x), x)).map Universal.eBit,
        2 ^ (x.length + 1) ^ (a₀ + 2))) encBits Universal.eIn :=
    hdesc_pt.prod ((Universal.computableInPolyTime_map_eBit.comp hpair_pt).prod hclock_pt)
  obtain ⟨Ti, Si, hTi_pb, hSi_pb, hinpO⟩ := hinp_pt.exists_computableInO
  obtain ⟨Ci, di, hCi_len⟩ := hinp_pt.polyBounded_length.exists_le
  obtain ⟨CTi, dTi, hCTi⟩ := hTi_pb.exists_le
  obtain ⟨CSi, dSi, hCSi⟩ := hSi_pb.exists_le
  have hU := Universal.computableInO_universal_polynomialBound.comp hinpO
  have hV := Diagonal.computableInO_verdict.comp hU
  obtain ⟨C_out, hC_out⟩ := hU.length_le
  let inpU (x : List Bool) := (Universal.decodeDesc (undelimit x),
    (encProd encBits encBits (undelimit (dropDelimited x), x)).map Universal.eBit,
    2 ^ (x.length + 1) ^ (a₀ + 2))
  let J (x : List Bool) : ℕ := 2 ^ (x.length + 1) ^ (a₀ + 2)
  let T_all (x : List Bool) : ℕ :=
    (Ti x + ((Universal.eIn (inpU x)).length + 1) ^ 4 * (J x + 1) ^ 2) +
      ((Universal.eOut (Universal.universal (inpU x))).length + 1) ^ 2
  let S_all (x : List Bool) : ℕ :=
    (Si x + ((Universal.eIn (inpU x)).length + 1) ^ 2 * (J x + 1)) +
      (Universal.eOut (Universal.universal (inpU x))).length
  let P_poly (n : ℕ) : ℕ :=
    CTi * (n + 1) ^ dTi + CSi * (n + 1) ^ dSi + (Ci * (n + 1) ^ di + 1) ^ 4 + 4
  have hP_pb : PolynomiallyBounded P_poly := by dsimp only [P_poly]; fun_prop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (PolynomiallyBounded.eventually_lt_two_pow
    (f := fun n => (4 * (C_out + 1) ^ 2 + 2) * 16 * (P_poly n) ^ 2 + 4) (by fun_prop))
  let N₁ := max N₀ 2
  let E_fin : ℕ := ((Finset.range N₁).biUnion fun n => (BitString.enumList n).toFinset).sup
    fun x => max (T_all x) (S_all x)
  have hbd_both (x : List Bool) :
      T_all x ≤ (C_out + E_fin + 16) * 2 ^ (x.length + 1) ^ (a₀ + 4) + (C_out + E_fin + 16) ∧
      S_all x ≤ (C_out + E_fin + 16) * 2 ^ (x.length + 1) ^ (a₀ + 4) + (C_out + E_fin + 16) := by
    by_cases hbig : N₁ ≤ x.length
    · have hTi_le : Ti x ≤ P_poly x.length := by
        have := hCTi x; simp only [encBits_apply] at this; dsimp only [P_poly]; omega
      have hSi_le : Si x ≤ P_poly x.length := by
        have := hCSi x; simp only [encBits_apply] at this; dsimp only [P_poly]; omega
      have hI4_le : ((Universal.eIn (inpU x)).length + 1) ^ 4 ≤ P_poly x.length := by
        have hI : (Universal.eIn (inpU x)).length ≤ Ci * (x.length + 1) ^ di := by
          simpa only [encBits_apply, inpU] using hCi_len x
        have := Nat.pow_le_pow_left (Nat.add_le_add_right hI 1) 4
        dsimp only [P_poly]; omega
      have hI2_le : ((Universal.eIn (inpU x)).length + 1) ^ 2 ≤ P_poly x.length :=
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 4)).trans hI4_le
      have hJ1 : 1 ≤ J x := Nat.one_le_two_pow
      have hP1 : 1 ≤ P_poly x.length := by dsimp only [P_poly]; omega
      have hJ2 : 1 ≤ (J x) ^ 2 := Nat.one_le_pow _ _ hJ1
      set Q := P_poly x.length * (4 * (J x) ^ 2)
      have hQ1 : 1 ≤ Q := Nat.mul_pos hP1 (by positivity)
      have hSU : Si x + ((Universal.eIn (inpU x)).length + 1) ^ 2 * (J x + 1) ≤ Q := by
        have h1 : J x + 1 ≤ 2 * (J x) ^ 2 := by nlinarith only [hJ1]
        have h2 := Nat.mul_le_mul hI2_le h1
        have h3 : P_poly x.length ≤ P_poly x.length * (2 * (J x) ^ 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hsplit : Q = P_poly x.length * (2 * (J x) ^ 2) +
            P_poly x.length * (2 * (J x) ^ 2) := by
          dsimp only [Q]
          ring
        omega
      have hTU : Ti x + ((Universal.eIn (inpU x)).length + 1) ^ 4 * (J x + 1) ^ 2 ≤ 2 * Q := by
        have h1 : (J x + 1) ^ 2 ≤ 4 * (J x) ^ 2 := by nlinarith only [hJ1]
        have h2 := Nat.mul_le_mul hI4_le h1
        have h3 : P_poly x.length ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
        dsimp only [Q] at h3 ⊢
        omega
      have hOut1 : (Universal.eOut (Universal.universal (inpU x))).length + 1 ≤
          (C_out + 1) * (2 * Q) := by
        have h1 := (hC_out x).trans (Nat.mul_le_mul_left C_out (Nat.add_le_add_right hSU 1))
        dsimp only [Function.comp_apply] at h1
        dsimp only [inpU]
        have hCQ : C_out ≤ C_out * Q := Nat.le_mul_of_pos_right C_out hQ1
        have hexp : C_out * (Q + 1) = C_out * Q + C_out := by ring
        have hexp2 : (C_out + 1) * (2 * Q) = 2 * (C_out * Q) + 2 * Q := by ring
        omega
      have hOut_sq : ((Universal.eOut (Universal.universal (inpU x))).length + 1) ^ 2 ≤
          4 * (C_out + 1) ^ 2 * Q ^ 2 :=
        (Nat.pow_le_pow_left hOut1 2).trans_eq (by ring)
      have hQsq : Q ^ 2 = 16 * (P_poly x.length) ^ 2 * (J x) ^ 4 := by
        dsimp only [Q]
        ring
      have hBoth_Q : T_all x ≤ (4 * (C_out + 1) ^ 2 + 2) * Q ^ 2 ∧
          S_all x ≤ (4 * (C_out + 1) ^ 2 + 2) * Q ^ 2 := by
        have hQ12 : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) Q
        have hO_sq : (Universal.eOut (Universal.universal (inpU x))).length ≤
            ((Universal.eOut (Universal.universal (inpU x))).length + 1) ^ 2 :=
          (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
        dsimp only [T_all, S_all]
        exact ⟨by nlinarith, by nlinarith⟩
      have hexp : x.length + 4 * (x.length + 1) ^ (a₀ + 2) ≤ (x.length + 1) ^ (a₀ + 4) := by
        have hx2 : 2 ≤ x.length := (le_max_right _ _).trans hbig
        have h5 : 5 ≤ (x.length + 1) ^ 2 := by nlinarith only [hx2]
        have hmul : 5 * (x.length + 1) ^ (a₀ + 2) ≤ (x.length + 1) ^ (a₀ + 4) :=
          (Nat.mul_le_mul_right ((x.length + 1) ^ (a₀ + 2)) h5).trans_eq
            (by rw [← pow_add, show 2 + (a₀ + 2) = a₀ + 4 by omega])
        have hxle : x.length ≤ (x.length + 1) ^ (a₀ + 2) :=
          (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
        omega
      have hpow_le : (4 * (C_out + 1) ^ 2 + 2) * Q ^ 2 ≤ 2 ^ (x.length + 1) ^ (a₀ + 4) := by
        have hlt := hN₀ x.length ((le_max_left _ _).trans hbig)
        calc (4 * (C_out + 1) ^ 2 + 2) * Q ^ 2
            = ((4 * (C_out + 1) ^ 2 + 2) * 16 * (P_poly x.length) ^ 2) * (J x) ^ 4 := by
              rw [hQsq]
              ring
          _ ≤ 2 ^ x.length * (J x) ^ 4 := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (x.length + 4 * (x.length + 1) ^ (a₀ + 2)) := by
              dsimp only [J]
              rw [← pow_mul, mul_comm _ 4, ← pow_add]
          _ ≤ 2 ^ (x.length + 1) ^ (a₀ + 4) := Nat.pow_le_pow_right Nat.two_pos hexp
      have h16 : 2 ^ (x.length + 1) ^ (a₀ + 4) ≤
          (C_out + E_fin + 16) * 2 ^ (x.length + 1) ^ (a₀ + 4) :=
        Nat.le_mul_of_pos_left _ (by omega)
      exact ⟨by omega, by omega⟩
    · have hmem : x ∈ (Finset.range N₁).biUnion fun n => (BitString.enumList n).toFinset :=
        Finset.mem_biUnion.2 ⟨x.length, Finset.mem_range.2 (by omega),
          List.mem_toFinset.2 (BitString.mem_enumList.2 rfl)⟩
      have hle := Finset.le_sup (f := fun z => max (T_all z) (S_all z)) hmem
      exact ⟨(le_max_left _ _).trans (hle.trans (by omega)),
        (le_max_right _ _).trans (hle.trans (by omega))⟩
  have hmem_DTIME : {x : List Bool | adviceDiagonal a₀ x = true} ∈
      DTIME encBits (fun n => 2 ^ (n + 1) ^ (a₀ + 4)) :=
    setOf_mem_DTIME_of_computableInO
      (hV.mono (C_out + E_fin + 16) (fun x => (hbd_both x).1) (fun x => (hbd_both x).2))
      (t := fun n => 2 ^ (n + 1) ^ (a₀ + 4)) (fun _ => le_rfl)
  refine mem_EXP_iff.2 ⟨a₀ + 5, DTIME_mono_of_eventually_le ?_ hmem_DTIME⟩
  filter_upwards [eventually_ge_atTop (max 2 (2 ^ (a₀ + 4)))] with n hn
  refine Nat.pow_le_pow_right Nat.two_pos ?_
  calc (n + 1) ^ (a₀ + 4) ≤ (2 * n) ^ (a₀ + 4) :=
        Nat.pow_le_pow_left (by have := (le_max_left _ _).trans hn; omega) _
    _ = 2 ^ (a₀ + 4) * n ^ (a₀ + 4) := mul_pow 2 n (a₀ + 4)
    _ ≤ n * n ^ (a₀ + 4) := Nat.mul_le_mul_right _ ((le_max_right _ _).trans hn)
    _ = n ^ (a₀ + 5) := by rw [← pow_succ']

/-- **Shared `NEXPBoundedAcceptance` contradiction engine**: given `NEXP ⊆ P/poly` (so
`NEXPBoundedAcceptance ∈ DTIME(2 ^ L ^ a₀)`), if there exists a deterministic verifier `check`
(`ComputableInO`) and an advice family `β` (`|β n| ≤ n / 4` eventually) such that at infinitely many
lengths `n`, every `x` of length `n` with `adviceDiagonal a₀ x = true` has a witness `cert` of
length and verification time `≤ 2 ^ (n + C_step)` accepted by `check`, while **no** `cert` makes
`check` accept when `adviceDiagonal a₀ x = false`, then we derive `False`. -/
private theorem false_of_io_nondet_advice_decider_adviceDiagonal
    {a₀ : ℕ}
    (hNBA : NEXPBoundedAcceptance ∈ DTIME encNEXPBoundedAcceptanceInstance fun L => 2 ^ L ^ a₀)
    {check : (List Bool × List Bool) × List Bool → Bool}
    {T_chk S_chk : (List Bool × List Bool) × List Bool → ℕ}
    (hchkO : ComputableInO check (encProd (encProd encBits encBits) encBits) encBool T_chk S_chk)
    (β : ℕ → List Bool) (hβ : ∀ᶠ n in atTop, (β n).length ≤ n / 4)
    (C_step : ℕ)
    (hfreq : ∃ᶠ n in atTop, ∀ x : List Bool, x.length = n →
      (adviceDiagonal a₀ x = true →
        ∃ cert : List Bool, cert.length ≤ 2 ^ (n + C_step) ∧
          T_chk ((β n, x), cert) ≤ 2 ^ (n + C_step) ∧ check ((β n, x), cert) = true) ∧
      (∀ cert : List Bool, check ((β n, x), cert) = true → adviceDiagonal a₀ x = true)) :
    False := by
  obtain ⟨c_chk, ⟨k_c, State_c, hfin_c, tm_c, htm_c⟩, _⟩ := hchkO
  have := Fintype.ofFinite State_c
  let eSc : State_c ↪ ℕ := (Fintype.equivFin State_c).toEmbedding.trans Fin.valEmbedding
  let d_c : Universal.Desc := Universal.desc eSc Universal.eBit tm_c
  let C_tm : ℕ := C_step + (c_chk + 2).size + 2
  obtain ⟨c₁_nb, c₂_nb, s_nb, hdec_nb⟩ := hNBA
  obtain ⟨g_nb, ⟨k_nb, State_nb, hfin_nb, tm_nb, htm_nb⟩, hg_nb⟩ :=
    decidableInTimeAndSpace_iff.mp hdec_nb
  have hnb_O : ComputableInO g_nb encNEXPBoundedAcceptanceInstance encBool
      (fun a => 2 ^ (encNEXPBoundedAcceptanceInstance a).length ^ a₀)
      (fun a => s_nb (encNEXPBoundedAcceptanceInstance a).length) :=
    ⟨max c₁_nb c₂_nb + 1, ⟨k_nb, State_nb, hfin_nb, tm_nb, fun a =>
      ⟨(htm_nb a).1,
        (htm_nb a).2.1.mono (by
          have h1 : 1 ≤ 2 ^ (encNEXPBoundedAcceptanceInstance a).length ^ a₀ := Nat.one_le_two_pow
          nlinarith only [le_max_left c₁_nb c₂_nb, le_max_right c₁_nb c₂_nb, h1]),
        (htm_nb a).2.2.mono ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega)))⟩⟩,
      fun a => by
        simp only [encBool_apply, List.length_singleton]
        exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩
  let mkInstG (p : List Bool × List Bool) : NEXPBoundedAcceptanceInstance :=
    ⟨d_c, encProd encBits encBits (p.1.take p.2.length, p.2), 2 ^ (p.2.length + C_tm)⟩
  have hmkG_pt : ComputableInPolyTime mkInstG (encProd encBits encBits)
      encNEXPBoundedAcceptanceInstance := by
    open ComputableInPolyTime in
    have hinp : ComputableInPolyTime
        (fun p : List Bool × List Bool => encProd encBits encBits (p.1.take p.2.length, p.2))
        (encProd encBits encBits) encBits :=
      (of_eq (encIn := encProd encBits encBits) (encOut := encBits)
        (f := encProd encBits encBits) fun _ => rfl).comp
        ((bitsTakeWithInput (fst encBits encBits) (length_bits.comp (snd encBits encBits))).prod
          (snd _ _))
    exact encNEXPBoundedAcceptanceInstance_mk_polyTime (const d_c) hinp
      (binary_two_pow.comp (unary_add' (length_bits.comp (snd _ _)) (const C_tm)))
  obtain ⟨T_g, S_g, hTg_pb, _, hmkGO⟩ := hmkG_pt.exists_computableInO
  obtain ⟨c_g, ⟨k_g, State_g, hfin_g, tm_g, htm_g⟩, _⟩ := hnb_O.comp hmkGO
  obtain ⟨C_g, d_g, hCg⟩ := hTg_pb.exists_le
  let L_lin : ℕ := 2 * (Universal.eDesc d_c).length + 2 * C_tm + 16
  have hlen_instG (p : List Bool × List Bool) :
      (encNEXPBoundedAcceptanceInstance (mkInstG p)).length ≤ L_lin * (p.2.length + 1) := by
    rw [encNEXPBoundedAcceptanceInstance_apply]
    simp only [encNEXPBoundedAcceptanceInstanceFields, length_encProd, encBits_apply, mkInstG]
    have hsz : (encNat (2 ^ (p.2.length + C_tm))).length ≤ p.2.length + C_tm + 1 := by
      rw [length_encNat_eq_size]
      exact Nat.size_le.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
    have htake := List.length_take_le p.2.length p.1
    dsimp only [L_lin]; nlinarith only [htake, hsz]
  have := Fintype.ofFinite State_g
  let eSg : State_g ↪ ℕ := (Fintype.equivFin State_g).toEmbedding.trans Fin.valEmbedding
  let code : List Bool := Universal.eDesc (Universal.desc eSg Universal.eBit tm_g)
  have htime_ev : ∀ᶠ n in atTop,
      (β n).length ≤ n / 4 ∧ 4 * code.length + 8 ≤ n ∧
      c_g * (C_g * (3 * n + 2) ^ d_g + 2 ^ (L_lin * (n + 1)) ^ a₀) + c_g ≤
        2 ^ (n + 1) ^ (a₀ + 2) := by
    have hpoly_ev := PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => c_g * (C_g * (3 * n + 2) ^ d_g) + 2 * c_g + 1) (by fun_prop)
    filter_upwards [hβ, eventually_ge_atTop (max (4 * code.length + 8) (L_lin ^ a₀ + c_g + 4)),
        hpoly_ev] with n hβn hbig hp
    refine ⟨hβn, (le_max_left _ _).trans hbig, ?_⟩
    have hn_ge : L_lin ^ a₀ + c_g + 4 ≤ n := (le_max_right _ _).trans hbig
    have hLpow : (L_lin * (n + 1)) ^ a₀ + (n + 1) + 2 ≤ (n + 1) ^ (a₀ + 2) := by
      rw [mul_pow, show (n + 1) ^ (a₀ + 2) = ((n + 1) * (n + 1)) * (n + 1) ^ a₀ by
        rw [pow_succ', pow_succ', mul_assoc]]
      have h1 : 1 ≤ (n + 1) ^ a₀ := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have h2 := Nat.mul_le_mul_right ((n + 1) ^ a₀) (show L_lin ^ a₀ ≤ n by omega)
      have h3 : n + (n + 3) ≤ (n + 1) * (n + 1) := by
        have hn4 : 4 ≤ n := by omega
        nlinarith only [hn4]
      have h4 := Nat.mul_le_mul_right ((n + 1) ^ a₀) h3
      have h5 : n + 3 ≤ (n + 3) * (n + 1) ^ a₀ := Nat.le_mul_of_pos_right _ h1
      rw [Nat.add_mul] at h4
      omega
    have hpow := Nat.pow_le_pow_right Nat.two_pos hLpow
    rw [pow_add, pow_add, show 2 ^ 2 = 4 by decide] at hpow
    have hcg2 : c_g + 2 ≤ 2 ^ (n + 1) := (by omega : c_g + 2 ≤ n + 1).trans Nat.lt_two_pow_self.le
    have hmul : (c_g + 2) * 2 ^ (L_lin * (n + 1)) ^ a₀ ≤
        2 ^ (L_lin * (n + 1)) ^ a₀ * 2 ^ (n + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hcg2
    have h2n : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ n)
    have h1 : 1 ≤ 2 ^ (L_lin * (n + 1)) ^ a₀ := Nat.one_le_two_pow
    nlinarith only [hp, hpow, hmul, h2n, h1, hcg2]
  obtain ⟨n, hn_spec, hβn, hn_len, ht_le⟩ := (hfreq.and_eventually htime_ev).exists
  let pref : List Bool := delimit code ++ delimit (β n)
  have hpref_len : pref.length ≤ n := by
    simp only [pref, List.length_append, length_delimit]; omega
  let x : List Bool := pref ++ List.replicate (n - pref.length) false
  have hx_len : x.length = n := by
    simp only [x, List.length_append, List.length_replicate]; omega
  have hmkG_eq : mkInstG (β n, x) = ⟨d_c, encProd encBits encBits (β n, x), 2 ^ (n + C_tm)⟩ := by
    simp only [mkInstG, hx_len, List.take_of_length_le (by omega : (β n).length ≤ n)]
  have henc_c (cert : List Bool) : encProd (encProd encBits encBits) encBits ((β n, x), cert) =
      encProd encBits encBits (encProd encBits encBits (β n, x), cert) := by
    simp only [encProd_apply, encBits_apply]
  have hiff : mkInstG (β n, x) ∈ NEXPBoundedAcceptance ↔ adviceDiagonal a₀ x = true := by
    rw [hmkG_eq, NEXPBoundedAcceptance.mem_iff]
    constructor
    · rintro ⟨cert, _, hacc⟩
      obtain ⟨hhalt_c, hout_c⟩ := (NEXPBoundedAcceptanceInstance.accepts_desc_iff eSc tm_c
        (encProd encBits encBits (β n, x)) (2 ^ (n + C_tm)) cert).1 hacc
      have hcomp_c := htm_c ((β n, x), cert)
      rw [henc_c cert] at hcomp_c
      let T_run := c_chk * T_chk ((β n, x), cert) + c_chk
      have hrun_eq := tm_c.runFrom_eq_of_halt _ (Nat.le_max_left (2 ^ (n + C_tm)) T_run) hhalt_c
      obtain ⟨-, hout_c'⟩ := hcomp_c.runFrom_of_le (Nat.le_max_right (2 ^ (n + C_tm)) T_run)
      have hchk_eq : [true] = [check ((β n, x), cert)] :=
        hout_c.symm.trans ((congrArg Cfg.output hrun_eq).symm.trans
          (hout_c'.trans (by rw [encBool_apply])))
      exact (hn_spec x hx_len).2 cert (List.cons.inj hchk_eq).1.symm
    · intro hdiag_true
      obtain ⟨cert, hcert_len, hTchk, hchk_true⟩ := (hn_spec x hx_len).1 hdiag_true
      have hstep_ge : c_chk * T_chk ((β n, x), cert) + c_chk ≤ 2 ^ (n + C_tm) := by
        have hcc : c_chk + 2 ≤ 2 ^ (c_chk + 2).size := (Nat.lt_size_self _).le
        have h1 : 1 ≤ 2 ^ (n + C_step) := Nat.one_le_two_pow
        rw [show n + C_tm = n + C_step + (c_chk + 2).size + 2 by dsimp only [C_tm]; omega,
          pow_add, pow_add, show 2 ^ 2 = 4 by decide]
        nlinarith only [hTchk, hcc, h1]
      refine ⟨cert, hcert_len.trans (Nat.pow_le_pow_right Nat.two_pos
          (by dsimp only [C_tm]; omega)),
        (NEXPBoundedAcceptanceInstance.accepts_desc_iff eSc tm_c
          (encProd encBits encBits (β n, x)) (2 ^ (n + C_tm)) cert).2 ?_⟩
      have hcomp_c := htm_c ((β n, x), cert)
      rw [henc_c cert, encBool_apply, hchk_true] at hcomp_c
      exact hcomp_c.runFrom_of_le hstep_ge
  have hg_iff : g_nb (mkInstG (β n, x)) = true ↔ adviceDiagonal a₀ x = true :=
    (hg_nb (mkInstG (β n, x))).symm.trans hiff
  have ht_g_le : c_g * (T_g (β n, x) +
      2 ^ (encNEXPBoundedAcceptanceInstance (mkInstG (β n, x))).length ^ a₀) + c_g ≤
      2 ^ (n + 1) ^ (a₀ + 2) := by
    have h1 : T_g (β n, x) ≤ C_g * (3 * n + 2) ^ d_g :=
      (hCg (β n, x)).trans (Nat.mul_le_mul_left C_g (Nat.pow_le_pow_left
        (by simp only [length_encProd, encBits_apply, hx_len]; omega) d_g))
    have h3 : 2 ^ (encNEXPBoundedAcceptanceInstance (mkInstG (β n, x))).length ^ a₀ ≤
        2 ^ (L_lin * (n + 1)) ^ a₀ :=
      Nat.pow_le_pow_right Nat.two_pos
        (Nat.pow_le_pow_left (by simpa only [hx_len] using hlen_instG (β n, x)) a₀)
    have := Nat.mul_le_mul_left c_g (Nat.add_le_add h1 h3)
    omega
  obtain ⟨hhalt_g, hout_g⟩ := (htm_g (β n, x)).runFrom_of_le ht_g_le
  have hdiag : adviceDiagonal a₀ x = !(g_nb (mkInstG (β n, x))) := by
    unfold adviceDiagonal
    dsimp only
    rw [show undelimit x = code by
        simp only [x, pref, List.append_assoc, undelimit_delimit_append],
      show undelimit (dropDelimited x) = β n by
        simp only [x, pref, List.append_assoc, dropDelimited_delimit_append,
          undelimit_delimit_append],
      hx_len, Universal.decodeDesc_eDesc, Universal.universal_desc, hout_g]
    simp only [Cfg.Halted] at hhalt_g ⊢
    rw [hhalt_g]
    cases hgb : g_nb (mkInstG (β n, x)) <;>
      simp [hgb, Diagonal.verdict, encBool_apply, Universal.eBit.injective.eq_iff]
  rw [hdiag] at hg_iff
  cases g_nb (mkInstG (β n, x)) <;> simp at hg_iff

/-- Pad any single-output circuit from `q` inputs to `m ≥ q` inputs by ignoring the last `m - q`
inputs; preserves gate count, depth upper bound, fan-in upper bound, and acceptance probability. -/
private def padCircuit {σ : Signature} {q m : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) :
    Circuit σ m 1 :=
  c.comp (Circuit.wiring σ (Fin.castLE hqm))

private theorem size_padCircuit {σ : Signature} {q m : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) :
    (padCircuit c hqm).size = c.size := by
  simp only [padCircuit, Circuit.size_comp, Circuit.size_wiring, zero_add]

private theorem depth_padCircuit_le {σ : Signature} {q m : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) :
    (padCircuit c hqm).depth ≤ c.depth :=
  (Circuit.depth_comp_le _ _).trans (by simp only [Circuit.depth_wiring, add_zero, le_rfl])

private theorem fanInAtMost_padCircuit {σ : Signature} {q m K : ℕ} (c : Circuit σ q 1)
    (hqm : q ≤ m) (hfan : c.FanInAtMost K) : (padCircuit c hqm).FanInAtMost K :=
  hfan.comp (Program.fanInAtMost_iff.2 fun k => k.elim0)

private theorem satCount_padCircuit_div {σ : Signature} (I : Interpretation σ Bool) {q m : ℕ}
    (c : Circuit σ q 1) (hqm : q ≤ m) :
    ((padCircuit c hqm).satCount I : ℚ) / (2 : ℚ) ^ m =
      (c.satCount I : ℚ) / (2 : ℚ) ^ q := by
  have heval (r : BitString m) :
      (padCircuit c hqm).eval I r 0 = c.eval I (fun i : Fin q => r (Fin.castLE hqm i)) 0 := by
    simp only [padCircuit, Circuit.eval_comp, Circuit.eval_wiring]; rfl
  let e : BitString m ≃ BitString q × BitString (m - q) :=
    (Equiv.piCongrLeft' (fun _ => Bool) (finCongr (Nat.add_sub_of_le hqm).symm)).trans
      (Fin.appendEquiv q (m - q)).symm
  have hcard : (padCircuit c hqm).satCount I = c.satCount I * 2 ^ (m - q) := by
    unfold Circuit.satCount
    have hbij : #{r : BitString m | (padCircuit c hqm).eval I r 0 = true} =
        #((Finset.univ.filter fun r₀ : BitString q => c.eval I r₀ 0 = true) ×ˢ
          (Finset.univ : Finset (BitString (m - q)))) := by
      refine Finset.card_equiv e fun r => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true, heval]
      have hfst : (e r).1 = fun i : Fin q => r (Fin.castLE hqm i) := by
        funext i
        simp only [e, Equiv.trans_apply]
        rfl
      rw [hfst]
    rw [hbij, Finset.card_product, Finset.card_univ, BitString.card]
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hm_eq : (2 : ℚ) ^ m = (2 : ℚ) ^ q * (2 : ℚ) ^ (m - q) := by
    rw [← pow_add, Nat.add_sub_of_le hqm]
  rw [hm_eq, mul_div_mul_right _ _ (by positivity : (2 : ℚ) ^ (m - q) ≠ 0)]

/-- **Amplified `MA` uniform De Morgan circuit compiler for any `H ∈ EXP encBits`** under
`NEXP encBits ⊆ PPolyOn encBits`: compiles the error-`1 / 8` `MA` verifier into a polytime-uniform
De Morgan circuit family `C_ma u` with acceptance `≥ 7 / 8` on `x ∈ H` and `≤ 1 / 8` on `x ∉ H`. -/
private theorem exists_amplified_MA_circuit_of_mem_EXP
    (hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits)
    {H : Set (List Bool)} (hH_EXP : H ∈ EXP encBits) :
    ∃ (q_ma p_ma : Polynomial ℕ)
      (C_ma : ∀ u : List Bool,
        Circuit Boolean.signature (p_ma.eval (undelimit u).length + (undelimit u).length + 1) 1)
      (C_v : ℕ),
      ComputableInPolyTime (fun u => (C_ma u).code) encBits Boolean.encCode ∧
      (∀ u, (C_ma u).size ≤ C_v * (u.length + 1) ^ C_v + C_v) ∧
      ∀ x : List Bool,
        let Q := q_ma.eval x.length
        let P := p_ma.eval x.length + x.length + 1
        (x ∈ H → ∃ y : List Bool, y.length = Q ∧
          (7 : ℚ) / 8 ≤
            ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P) ∧
        (x ∉ H → ∀ y : List Bool, y.length = Q →
          ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P ≤
            (1 : ℚ) / 8) := by
  have hH_MA : H ∈ MA encBits := by
    rw [← NEXP_eq_MA_of_NEXP_subset_PPoly (fun L hL => mem_PPolyOn_encBits_iff.mp (hNEXP_PPoly hL))
      encBits]
    exact EXP_subset_NEXP hH_EXP
  obtain ⟨q_ma, hMA_all⟩ := mem_MA_iff_exists_forall_errorExponent.mp hH_MA
  obtain ⟨p_ma, V, hV, hMA⟩ := hMA_all (Polynomial.C 3)
  let q_pad (u : List Bool) : ℕ := p_ma.eval (undelimit u).length + (undelimit u).length + 1
  let f_ma (s : List Bool × List Bool) : List Bool :=
    let x := undelimit s.1
    [V (x, (dropDelimited s.1).take (q_ma.eval x.length) ++ s.2.take (p_ma.eval x.length))]
  have hq_pad_pt : ComputableInPolyTime q_pad encBits encUnary := by
    open ComputableInPolyTime in
    have hxlen := length_bits.comp Internal.DecoderWords.undelimit_degree.computableInPolyTime
    exact unary_add' (unary_add' ((unary_eval p_ma).comp hxlen) hxlen) (const 1)
  have hf_ma_pt : ComputableInPolyTime f_ma (encProd encBits encBits) encBits := by
    open ComputableInPolyTime in
    let encIn := encProd encBits encBits
    have hu : ComputableInPolyTime (fun s : List Bool × List Bool => s.1) encIn encBits :=
      fst encBits encBits
    have hx := Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp hu
    have hdrop := Internal.DecoderWords.dropDelimited_degree.computableInPolyTime.comp hu
    have hxlen := length_bits.comp hx
    have hy := bitsTakeWithInput hdrop ((unary_eval q_ma).comp hxlen)
    have hr' := bitsTakeWithInput (snd encBits encBits) ((unary_eval p_ma).comp hxlen)
    exact (hV.comp (hx.prod (bitsAppend hy hr'))).of_enc_eq fun _ => rfl
  obtain ⟨C_ma, hC_code, hC_eval⟩ :=
    CircuitValue.exists_uniformCircuitFamily hq_pad_pt (ComputableInPolyTime.const 1) hf_ma_pt
  have hCsize_pt : ComputableInPolyTime (fun u => (C_ma u).size) encBits encUnary :=
    ((ComputableInPolyTime.length Boolean.encGate).comp hC_code.fst').of_enc_eq fun u =>
      congrArg encUnary (Circuit.length_code_fst (C_ma u)).symm
  obtain ⟨cu, du, hCsize⟩ := hCsize_pt.polyBounded_length.exists_le
  let C_v : ℕ := max cu du
  have hC_sz (u : List Bool) : (C_ma u).size ≤ C_v * (u.length + 1) ^ C_v + C_v := by
    have h1 : (C_ma u).size ≤ cu * (u.length + 1) ^ du := by
      simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hCsize u
    exact (h1.trans (Nat.mul_le_mul (le_max_left cu du)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right cu du)))).trans (Nat.le_add_right _ _)
  refine ⟨q_ma, p_ma, C_ma, C_v, hC_code, hC_sz, fun x => ?_⟩
  set Q := q_ma.eval x.length
  set P₀ := p_ma.eval x.length
  set pad := x.length + 1
  have hsat_of_y (y : List Bool) (hy : y.length = Q) :
      (C_ma (delimit x ++ y)).satCount Boolean.interpretation =
        (Finset.univ.filter fun r₀ : BitString P₀ => V (x, y ++ List.ofFn r₀) = true).card *
          2 ^ pad := by
    have hu_eq : undelimit (delimit x ++ y) = x := undelimit_delimit_append x y
    have hd_eq : dropDelimited (delimit x ++ y) = y := dropDelimited_delimit_append x y
    have hqp_eq : q_pad (delimit x ++ y) = P₀ + pad := by
      simp only [q_pad, hu_eq, P₀, pad, Nat.add_assoc]
    let e : BitString (q_pad (delimit x ++ y)) ≃ BitString P₀ × BitString pad :=
      (Equiv.piCongrLeft' (fun _ => Bool) (finCongr hqp_eq)).trans (Fin.appendEquiv P₀ pad).symm
    have hcard : (C_ma (delimit x ++ y)).satCount Boolean.interpretation =
        #((Finset.univ.filter fun r₀ : BitString P₀ => V (x, y ++ List.ofFn r₀) = true) ×ˢ
          (Finset.univ : Finset (BitString pad))) := by
      unfold Circuit.satCount
      refine Finset.card_equiv e fun r => ?_
      have hyQ : y.length ≤ q_ma.eval x.length := hy.le
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
        hC_eval (delimit x ++ y), f_ma, Fin.val_zero, List.getD_cons_zero, hu_eq, hd_eq,
        List.take_of_length_le hyQ]
      have htake : (List.ofFn r).take P₀ = List.ofFn (e r).1 := by
        refine List.ext_getElem
          (by simp only [List.length_take, List.length_ofFn, hqp_eq]; omega) fun i hi₁ hi₂ => ?_
        simp only [List.length_ofFn] at hi₂
        simp only [List.getElem_take, List.getElem_ofFn, e, Equiv.trans_apply]
        rfl
      rw [htake]
    rw [hcard, Finset.card_product, Finset.card_univ, BitString.card]
  have h2pow_pos : (0 : ℚ) < (2 : ℚ) ^ (P₀ + pad) := by positivity
  have h2P_split : (2 : ℚ) ^ (P₀ + pad) = (2 : ℚ) ^ P₀ * (2 : ℚ) ^ pad := pow_add 2 P₀ pad
  have hcard_split (y : List Bool) :
      (Finset.univ.filter fun r₀ : BitString P₀ => V (x, y ++ List.ofFn r₀) = true).card +
      (Finset.univ.filter fun r₀ : BitString P₀ => V (x, y ++ List.ofFn r₀) = false).card =
        2 ^ P₀ := by
    simpa only [Bool.not_eq_true, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString P₀))) (p := fun r₀ => V (x, y ++ List.ofFn r₀) = true)
  constructor
  · intro hxH
    obtain ⟨y₀, hy₀⟩ := (hMA x).1 hxH
    refine ⟨List.ofFn y₀, List.length_ofFn, ?_⟩
    have herr : 8 * (Finset.univ.filter fun r₀ : BitString P₀ =>
        V (x, List.ofFn y₀ ++ List.ofFn r₀) = false).card ≤ 2 ^ P₀ := by
      simp only [ErrorExponentAt, Polynomial.eval_C, Bool.not_true, encBits_apply,
        show (2 : ℕ) ^ 3 = 8 by decide] at hy₀
      have heq : (Finset.univ.filter fun r₀ : BitString P₀ =>
          V (x, List.ofFn y₀ ++ List.ofFn r₀) = false).card =
          #{r : BitString (p_ma.eval x.length) |
            V (x, List.ofFn y₀ ++ List.ofFn r) = false} :=
        Finset.card_bij (fun r _ => r)
          (fun _ hr => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2⟩)
          (fun _ _ _ _ h => h)
          (fun r hr => ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2⟩,
            rfl⟩)
      exact heq.symm ▸ hy₀
    have hgood : 7 * 2 ^ P₀ ≤ 8 * (Finset.univ.filter fun r₀ : BitString P₀ =>
        V (x, List.ofFn y₀ ++ List.ofFn r₀) = true).card := by
      have := hcard_split (List.ofFn y₀); omega
    rw [show p_ma.eval x.length + x.length + 1 = P₀ + pad by dsimp only [P₀, pad]; omega,
      le_div_iff₀ h2pow_pos, hsat_of_y (List.ofFn y₀) List.length_ofFn,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2P_split]
    have hgoodQ : (7 : ℚ) * (2 : ℚ) ^ P₀ ≤ 8 * ((Finset.univ.filter fun r₀ : BitString P₀ =>
        V (x, List.ofFn y₀ ++ List.ofFn r₀) = true).card : ℚ) := by exact_mod_cast hgood
    have hmul := mul_le_mul_of_nonneg_right hgoodQ (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ pad)
    linarith
  · intro hxnot y hy
    let y₀ : Fin Q → Bool := fun i => y[i.val]'(by rw [hy]; exact i.isLt)
    have hy₀_eq : List.ofFn y₀ = y := List.ext_getElem (by simp only [List.length_ofFn, hy])
      fun i _ _ => by simp only [List.getElem_ofFn, y₀]
    have herr : 8 * (Finset.univ.filter fun r₀ : BitString P₀ =>
        V (x, y ++ List.ofFn r₀) = true).card ≤ 2 ^ P₀ := by
      have h := (hMA x).2 hxnot y₀
      simp only [ErrorExponentAt, Polynomial.eval_C, Bool.not_false, encBits_apply, hy₀_eq,
        show (2 : ℕ) ^ 3 = 8 by decide] at h
      have heq : (Finset.univ.filter fun r₀ : BitString P₀ =>
          V (x, y ++ List.ofFn r₀) = true).card =
          #{r : BitString (p_ma.eval x.length) | V (x, y ++ List.ofFn r) = true} :=
        Finset.card_bij (fun r _ => r)
          (fun _ hr => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2⟩)
          (fun _ _ _ _ h => h)
          (fun r hr => ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2⟩,
            rfl⟩)
      exact heq.symm ▸ h
    rw [show p_ma.eval x.length + x.length + 1 = P₀ + pad by dsimp only [P₀, pad]; omega,
      div_le_iff₀ h2pow_pos, hsat_of_y y hy, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2P_split]
    have herrQ : 8 * ((Finset.univ.filter fun r₀ : BitString P₀ =>
        V (x, y ++ List.ofFn r₀) = true).card : ℚ) ≤ (2 : ℚ) ^ P₀ := by exact_mod_cast herr
    have hmul := mul_le_mul_of_nonneg_right herrQ (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ pad)
    linarith

end AdviceDiagonalization


/-! ### 2. Uniform Polynomial-Time `TC⁰ → De Morgan` Compiler and `CAPP` Transfers -/

section TC0ToDeMorganCompiler

/-- Build `mapInp` in `ComputableInO` running in linear time in `arity, advice, witness` and
polynomial time in `circuit` only, avoiding any superlinear blowup in witness length `|π|`. -/
private theorem computableInO_mapNondetCAPP_majorityToDeMorgan :
    ∃ (C_c d_c : ℕ),
      ComputableInO
        (fun inp : NondetCAPPInput Unbounded.extSignature =>
          (⟨inp.arity, inp.advice, compileMajorityToDeMorgan inp.circuit, inp.witness⟩ :
            NondetCAPPInput Boolean.signature))
        (encNondetCAPPInput Unbounded.extSignature Unbounded.encExtOp)
        (encNondetCAPPInput Boolean.signature Boolean.encOp)
        (fun inp => (encNondetCAPPInput Unbounded.extSignature Unbounded.encExtOp inp).length +
          C_c * ((Unbounded.encExtCircuit 1 inp.circuit).length + 1) ^ d_c)
        (fun inp => (encNondetCAPPInput Unbounded.extSignature Unbounded.encExtOp inp).length +
          C_c * ((Unbounded.encExtCircuit 1 inp.circuit).length + 1) ^ d_c) := by
  obtain ⟨Tc, Sc, hTc, hSc, hcO⟩ :=
    computableInPolyTime_compileMajorityToDeMorgan.exists_computableInO
  obtain ⟨C1, d1, hC1⟩ := hTc.exists_le
  obtain ⟨C2, d2, hC2⟩ := hSc.exists_le
  let Cc := max C1 C2 + 1
  let dc := max d1 d2
  have hcO' : ComputableInO compileMajorityToDeMorgan
      (Unbounded.encExtCircuit 1) (Boolean.encCircuit 1)
      (fun c => Cc * ((Unbounded.encExtCircuit 1 c).length + 1) ^ dc)
      (fun c => Cc * ((Unbounded.encExtCircuit 1 c).length + 1) ^ dc) := by
    refine hcO.mono 1 (fun c => ?_) (fun c => ?_)
    · have h1 := hC1 c
      have hp : ((Unbounded.encExtCircuit 1 c).length + 1) ^ d1 ≤
          ((Unbounded.encExtCircuit 1 c).length + 1) ^ dc :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d1 d2)
      have hm := Nat.mul_le_mul (show C1 ≤ Cc by dsimp only [Cc]; omega) hp
      omega
    · have h2 := hC2 c
      have hp : ((Unbounded.encExtCircuit 1 c).length + 1) ^ d2 ≤
          ((Unbounded.encExtCircuit 1 c).length + 1) ^ dc :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d1 d2)
      have hm := Nat.mul_le_mul (show C2 ≤ Cc by dsimp only [Cc]; omega) hp
      omega
  have ha := encNondetCAPPInput_arity_inO Unbounded.extSignature Unbounded.encExtOp
  have hadv := encNondetCAPPInput_advice_inO Unbounded.extSignature Unbounded.encExtOp
  have hcirc := hcO'.comp (encNondetCAPPInput_circuit_inO Unbounded.extSignature Unbounded.encExtOp)
  have hwit := encNondetCAPPInput_witness_inO Unbounded.extSignature Unbounded.encExtOp
  have hmk := (encNondetCAPPInput_mk_inO Boolean.signature Boolean.encOp ha hadv hcirc hwit)
  refine ⟨Cc, dc, hmk.mono 16 (fun inp => ?_) (fun inp => ?_)⟩ <;> omega

/-- Infinitely-often subexponential nondeterministic `CAPP` for `P/poly` implies the same for
Muroga-normalized `TC⁰` circuits via `compileMajorityToDeMorgan`. -/
private theorem hasIOSubexpNondetCAPP_TC0_of_PPoly
    (h : HasIOSubexpNondetCAPPForPPoly) : HasIOSubexpNondetCAPPForTC0 := by
  intro d Δ r hr
  obtain ⟨V, T, S, α, C₀, hVO, hα, hfreq⟩ := h (3 * d + 3) r hr
  obtain ⟨Cc, dc, hmapO⟩ := computableInO_mapNondetCAPP_majorityToDeMorgan
  let mapInp (inp : NondetCAPPInput Unbounded.extSignature) : NondetCAPPInput Boolean.signature :=
    ⟨inp.arity, inp.advice, compileMajorityToDeMorgan inp.circuit, inp.witness⟩
  have hV' := hVO.comp hmapO
  let E_ext (m : ℕ) : ℕ :=
    2 * m + 1 + 32 * ((m + 1) ^ d + 1) * (m + (m + 1) ^ d + 1) * ((m + 1) ^ d + 2)
  let P_poly (m : ℕ) : ℕ := 3 * m + 2 * E_ext m + 5 + Cc * (E_ext m + 1) ^ dc
  have hev_poly : ∀ᶠ m : ℕ in atTop, P_poly m ≤ 2 ^ Nat.nthRoot r m :=
    (QuasipolynomiallyBounded.of_polynomiallyBounded
      (by dsimp only [P_poly, E_ext]; fun_prop)).eventually_le_two_pow_nthRoot (by omega)
  refine ⟨V ∘ mapInp, _, _, α, C₀ + 4, hV', hα, ?_⟩
  refine (hfreq.and_eventually (hev_poly.and (eventually_ge_atTop 4))).mono
    fun m ⟨hgood, hPm, hm4⟩ c ⟨hc_sz, _, hc_fan⟩ => ?_
  obtain ⟨_, hsz', _, hsat'⟩ := compileMajorityToDeMorganCircuit_spec c hc_fan
  have hc'_sz : (compileMajorityToDeMorganCircuit c).size ≤ (m + 1) ^ (3 * d + 3) := by
    have h1 : ((m + 1) ^ d) ^ 2 + (m + 1) ^ d + 2 ≤ 4 * (m + 1) ^ (2 * d) := by
      have hsq : ((m + 1) ^ d) ^ 2 = (m + 1) ^ (2 * d) := by rw [← pow_mul, mul_comm]
      have hle : (m + 1) ^ d ≤ (m + 1) ^ (2 * d) :=
        Nat.pow_le_pow_right (Nat.succ_pos m) (by omega)
      have h1p : 1 ≤ (m + 1) ^ (2 * d) := Nat.one_le_pow _ _ (Nat.succ_pos m)
      omega
    have h4le : 4 ≤ (m + 1) ^ 3 :=
      (by decide : 4 ≤ 5 ^ 3).trans (Nat.pow_le_pow_left (by omega) 3)
    calc (compileMajorityToDeMorganCircuit c).size
        ≤ c.size * (((m + 1) ^ d) ^ 2 + (m + 1) ^ d + 2) := hsz'
      _ ≤ (m + 1) ^ d * (4 * (m + 1) ^ (2 * d)) := Nat.mul_le_mul hc_sz h1
      _ = 4 * (m + 1) ^ (3 * d) := by rw [show 3 * d = d + 2 * d by omega, pow_add]; ring
      _ ≤ (m + 1) ^ 3 * (m + 1) ^ (3 * d) := Nat.mul_le_mul_right _ h4le
      _ = (m + 1) ^ (3 * d + 3) := by rw [← pow_add, add_comm 3]
  have hclen : (Unbounded.encExtCircuit 1 ⟨m, c⟩).length ≤ E_ext m :=
    length_encExtCircuit_le_of_size_fanIn c hc_sz hc_fan
  have hmap_eq (π : List Bool) :
      mapInp ⟨m, α m, ⟨m, c⟩, π⟩ = ⟨m, α m, ⟨m, compileMajorityToDeMorganCircuit c⟩, π⟩ := by
    dsimp only [mapInp]; rw [compileMajorityToDeMorgan_eq c]
  obtain ⟨⟨π₀, hπ₀_len, hπ₀_some⟩, hall⟩ := hgood (compileMajorityToDeMorganCircuit c) hc'_sz
  refine ⟨⟨π₀, hπ₀_len, by simpa only [Function.comp_apply, hmap_eq π₀] using hπ₀_some⟩,
    fun π hπ => ?_⟩
  obtain ⟨hT, herr⟩ := hall π hπ
  refine ⟨?_, fun μ hμ => ?_⟩
  · have hαm : (α m).length ≤ m :=
      (hα m).trans ((Nat.le_self_pow (by omega : r ≠ 0) _).trans
        (Nat.pow_nthRoot_le (Or.inl (by omega))))
    have hinp_len :
        (encNondetCAPPInput Unbounded.extSignature Unbounded.encExtOp ⟨m, α m, ⟨m, c⟩, π⟩).length ≤
          4 * m + 2 * (Unbounded.encExtCircuit 1 ⟨m, c⟩).length + π.length + 5 := by
      rw [encNondetCAPPInput_apply]
      simp only [encNondetCAPPInputFields, length_encProd, encUnary_apply, encBits_apply,
        List.length_replicate, Unbounded.encExtCircuit]
      omega
    have hCpow : Cc * ((Unbounded.encExtCircuit 1 ⟨m, c⟩).length + 1) ^ dc ≤
        Cc * (E_ext m + 1) ^ dc :=
      Nat.mul_le_mul_left Cc (Nat.pow_le_pow_left (by omega) dc)
    have hT' : T (mapInp ⟨m, α m, ⟨m, c⟩, π⟩) ≤ C₀ * 2 ^ Nat.nthRoot r m + C₀ := by
      rw [hmap_eq π]; exact hT
    have hexp : (C₀ + 4) * 2 ^ Nat.nthRoot r m + (C₀ + 4) =
        C₀ * 2 ^ Nat.nthRoot r m + 4 * 2 ^ Nat.nthRoot r m + C₀ + 4 := by ring
    dsimp only [Function.comp_apply, P_poly, mapInp] at hPm hT' ⊢
    omega
  · rw [Function.comp_apply, hmap_eq π] at hμ
    rw [← hsat']
    exact herr μ hμ

/-- Infinitely-often subexponential nondeterministic `CAPP` for `P/poly` trivially restricts to
`NCᵏ` for every `k`. -/
private theorem hasIOSubexpNondetCAPP_NC_of_PPoly (k : ℕ)
    (h : HasIOSubexpNondetCAPPForPPoly) : HasIOSubexpNondetCAPPForNC k := by
  intro d c_d r hr
  obtain ⟨V, T, S, α, C₀, hVO, hα, hfreq⟩ := h d r hr
  exact ⟨V, T, S, α, C₀, hVO, hα, hfreq.mono fun m hm c hc => hm c hc.1⟩

end TC0ToDeMorganCompiler

/-! ### 3. Sufficiency `(⟸)`: Infinitely-Often Subexponential Nondeterministic `CAPP` Implies
`NEXP ⊄ 𝒞` -/

section Sufficiency

/-- Helper: given `C_p ≥ 1`, `d_p ≥ 1`, and `m ≥ C_p * 2 ^ d_p`, there exists `n ≥ 1` with
`C_p * (n + 1) ^ d_p ≤ m < C_p * (n + 2) ^ d_p`. -/
private theorem exists_bucket_of_ge {C_p d_p m : ℕ} (hCp : 1 ≤ C_p) (hdp : 1 ≤ d_p)
    (hm : C_p * 2 ^ d_p ≤ m) :
    ∃ n : ℕ, 1 ≤ n ∧ C_p * (n + 1) ^ d_p ≤ m ∧ m < C_p * (n + 2) ^ d_p := by
  have hne : (Finset.filter (fun n => C_p * (n + 1) ^ d_p ≤ m) (Finset.range (m + 2))).Nonempty :=
    ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
      have : 2 ≤ 2 ^ d_p := Nat.le_self_pow (by omega) 2
      have : 2 ≤ C_p * 2 ^ d_p := by nlinarith only [hCp, this]
      omega), hm⟩⟩
  let n := (Finset.filter (fun n => C_p * (n + 1) ^ d_p ≤ m) (Finset.range (m + 2))).max' hne
  have hn_mem := Finset.max'_mem _ hne
  rw [Finset.mem_filter, Finset.mem_range] at hn_mem
  have hn1 : 1 ≤ n :=
    Finset.le_max' _ 1 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
      have : 2 ≤ 2 ^ d_p := Nat.le_self_pow (by omega) 2
      have : 2 ≤ C_p * 2 ^ d_p := by nlinarith only [hCp, this]
      omega), hm⟩)
  have hlt : m < C_p * (n + 2) ^ d_p := by
    by_contra! hle
    have hn_lt : n + 1 < m + 2 := by
      have : n + 2 ≤ (n + 2) ^ d_p := Nat.le_self_pow (by omega) (n + 2)
      have : n + 2 ≤ C_p * (n + 2) ^ d_p := by nlinarith only [hCp, this]
      omega
    have hmem' : n + 1 ∈ Finset.filter (fun n => C_p * (n + 1) ^ d_p ≤ m) (Finset.range (m + 2)) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hn_lt, hle⟩
    have := Finset.le_max' _ (n + 1) hmem'
    omega
  exact ⟨n, hn1, hn_mem.2, hlt⟩

/-- From infinitely many good arities `m`, extract infinitely many bucket indices `n` admitting a
good `m ∈ [C_p * (n + 1) ^ d_p, C_p * (n + 2) ^ d_p)`. -/
private theorem frequently_bucket_of_frequently {C_p d_p : ℕ} (hCp : 1 ≤ C_p) (hdp : 1 ≤ d_p)
    {P : ℕ → Prop} (hP : ∃ᶠ m : ℕ in atTop, P m) :
    ∃ᶠ n : ℕ in atTop, ∃ m : ℕ, C_p * (n + 1) ^ d_p ≤ m ∧ m < C_p * (n + 2) ^ d_p ∧ P m := by
  rw [frequently_atTop] at hP ⊢
  intro N₀
  obtain ⟨m, hm_ge, hmP⟩ := hP (max (C_p * 2 ^ d_p) (C_p * (N₀ + 2) ^ d_p))
  obtain ⟨n, _, hlo, hhi⟩ := exists_bucket_of_ge hCp hdp ((le_max_left _ _).trans hm_ge)
  have hn_ge : N₀ ≤ n := by
    by_contra! hlt
    have hpow : (n + 2) ^ d_p ≤ (N₀ + 2) ^ d_p := Nat.pow_le_pow_left (by omega) d_p
    have hmul : C_p * (n + 2) ^ d_p ≤ C_p * (N₀ + 2) ^ d_p := Nat.mul_le_mul_left C_p hpow
    have h2 : C_p * (N₀ + 2) ^ d_p ≤ m := (le_max_right _ _).trans hm_ge
    omega
  exact ⟨n, hn_ge, m, hlo, hhi, hmP⟩

/-- Asymptotic root and advice bound for bucketed arities: with `r = 4 * d_p + 4` and any fixed
multiplier `K_div ≥ 1`, for all large `n` and all `m ∈ [C_p * (n + 1)^d_p, C_p * (n + 2)^d_p)`,
we have `K_div * Nat.nthRoot r m ≤ n / 4` and
`2 * (encNat (m - C_p * (n + 1) ^ d_p)).length + 1 + Nat.nthRoot r m ≤ n / 4`. -/
private theorem eventually_bucket_advice_and_root_le (C_p d_p K_div : ℕ)
    (hCp : 1 ≤ C_p) (hdp : 1 ≤ d_p) (hK : 1 ≤ K_div) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      C_p * (n + 1) ^ d_p ≤ m → m < C_p * (n + 2) ^ d_p →
      K_div * Nat.nthRoot (4 * d_p + 4) m ≤ n / 4 ∧
      2 * (encNat (m - C_p * (n + 1) ^ d_p)).length + 1 + Nat.nthRoot (4 * d_p + 4) m ≤ n / 4 := by
  let r := 4 * d_p + 4
  have hr_pos : 0 < r := by omega
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      2 * (C_p.size + d_p * (Nat.log 2 (n + 2) + 1) + 2) + 1 ≤ n / 8 := by
    have h1 := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 1 2 1
      (K := (16 * (C_p.size + d_p + 4) : ℝ)) (by positivity) (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h1, eventually_ge_atTop 16] with n hn hn16
    simp only [Real.rpow_one, pow_one] at hn
    have hnat : 16 * (C_p.size + d_p + 4) * (Nat.log 2 (n + 1) + 2) ≤ n := by exact_mod_cast hn
    have hlog2 : Nat.log 2 (n + 2) ≤ Nat.log 2 (n + 1) + 1 := Nat.log_add_one_le 2 (n + 1)
    have hnat2 : 16 * (C_p.size + d_p + 4) * (Nat.log 2 (n + 2) + 1) ≤ n :=
      (Nat.mul_le_mul_left _ (by omega)).trans hnat
    have hmul : 2 * (C_p.size + d_p * (Nat.log 2 (n + 2) + 1) + 2) + 1 ≤
        2 * (C_p.size + d_p + 4) * (Nat.log 2 (n + 2) + 1) := by
      have : 1 ≤ Nat.log 2 (n + 2) + 1 := Nat.succ_pos _
      nlinarith only [this]
    have h16 : 8 * (2 * (C_p.size + d_p + 4) * (Nat.log 2 (n + 2) + 1)) =
        16 * (C_p.size + d_p + 4) * (Nat.log 2 (n + 2) + 1) := by ring
    omega
  let M_div := max (8 * K_div) 8
  filter_upwards [hlog_ev, eventually_ge_atTop (max (M_div ^ 2 * (C_p + 4)) (64 * M_div))]
    with n hlog hbig m hm_lo hm_hi
  have hM1 : 8 ≤ M_div := le_max_right _ _
  have hMK : 8 * K_div ≤ M_div := le_max_left _ _
  have hnM : 64 * M_div ≤ n := (le_max_right _ _).trans hbig
  have hnCp : M_div ^ 2 * (C_p + 4) ≤ n := (le_max_left _ _).trans hbig
  have hroot_div : Nat.nthRoot r m ≤ n / M_div := by
    by_contra! hgt
    have hge : n / M_div + 1 ≤ Nat.nthRoot r m := hgt
    have hpow := (Nat.pow_le_pow_left hge r).trans (Nat.pow_nthRoot_le (Or.inl hr_pos.ne'))
    have hq_ge : M_div ≤ n / M_div + 1 := by
      have : M_div * M_div ≤ n := by
        have h1 : M_div ^ 2 * 1 ≤ M_div ^ 2 * (C_p + 4) := Nat.mul_le_mul_left _ (by omega)
        rw [sq] at h1; linarith
      have := Nat.div_le_div_right (c := M_div) this
      rw [Nat.mul_div_cancel _ (by omega)] at this
      omega
    have hCp_le : C_p ≤ n / M_div + 1 := by
      have : C_p * M_div ≤ n := by
        have h1 : M_div ≤ M_div ^ 2 := Nat.le_self_pow (by decide) M_div
        have h2 : M_div * C_p ≤ M_div ^ 2 * (C_p + 4) := Nat.mul_le_mul h1 (by omega)
        rw [mul_comm] at h2; omega
      have := Nat.div_le_div_right (c := M_div) this
      rw [Nat.mul_div_cancel _ (by omega)] at this
      omega
    have hn2 : n + 2 ≤ (n / M_div + 1) ^ 3 := by
      have h1 : n + 2 ≤ (M_div + 1) * (n / M_div + 1) := by
        have hdiv : n < M_div * (n / M_div + 1) := by
          have := Nat.lt_div_mul_add (a := n) (b := M_div) (by omega)
          rw [mul_comm] at this; rw [Nat.mul_succ]; omega
        have : 2 ≤ n / M_div + 1 := by omega
        rw [Nat.add_one_mul]; omega
      have h2 : M_div + 1 ≤ (n / M_div + 1) ^ 2 := by
        have : 2 ≤ n / M_div + 1 := by omega
        nlinarith only [hq_ge, this]
      calc n + 2 ≤ (M_div + 1) * (n / M_div + 1) := h1
        _ ≤ (n / M_div + 1) ^ 2 * (n / M_div + 1) := Nat.mul_le_mul_right _ h2
        _ = (n / M_div + 1) ^ 3 := by ring
    have hCpow : C_p * (n + 2) ^ d_p ≤ (n / M_div + 1) ^ r := by
      calc C_p * (n + 2) ^ d_p
          ≤ (n / M_div + 1) * ((n / M_div + 1) ^ 3) ^ d_p :=
            Nat.mul_le_mul hCp_le (Nat.pow_le_pow_left hn2 d_p)
        _ = (n / M_div + 1) ^ (3 * d_p + 1) := by rw [← pow_mul, ← pow_succ']
        _ ≤ (n / M_div + 1) ^ r := Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [r]; omega)
    omega
  have hKroot : K_div * Nat.nthRoot r m ≤ n / 8 := by
    have h1 : K_div * (n / M_div) ≤ n / 8 := by
      have hmul : 8 * (K_div * (n / M_div)) ≤ n := by
        calc 8 * (K_div * (n / M_div)) = (8 * K_div) * (n / M_div) := by ring
          _ ≤ M_div * (n / M_div) := Nat.mul_le_mul_right _ hMK
          _ ≤ n := Nat.mul_div_le n M_div
      omega
    exact (Nat.mul_le_mul_left K_div hroot_div).trans h1
  have hroot8 : Nat.nthRoot r m ≤ n / 8 :=
    (Nat.le_mul_of_pos_left _ hK).trans hKroot
  have hδ_len : (encNat (m - C_p * (n + 1) ^ d_p)).length ≤
      C_p.size + d_p * (Nat.log 2 (n + 2) + 1) + 2 := by
    rw [length_encNat_eq_size]
    refine Nat.size_le.2 ?_
    have hlt1 : m - C_p * (n + 1) ^ d_p < C_p * (n + 2) ^ d_p := by omega
    have hC2 : C_p < 2 ^ C_p.size := Nat.lt_size_self C_p
    have hn2 : (n + 2) ^ d_p ≤ 2 ^ (d_p * (Nat.log 2 (n + 2) + 1)) := by
      calc (n + 2) ^ d_p ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d_p :=
            Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le d_p
        _ = 2 ^ (d_p * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, mul_comm]
    calc m - C_p * (n + 1) ^ d_p < C_p * (n + 2) ^ d_p := hlt1
      _ ≤ 2 ^ C_p.size * 2 ^ (d_p * (Nat.log 2 (n + 2) + 1)) := Nat.mul_le_mul hC2.le hn2
      _ = 2 ^ (C_p.size + d_p * (Nat.log 2 (n + 2) + 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (C_p.size + d_p * (Nat.log 2 (n + 2) + 1) + 2) :=
          Nat.pow_le_pow_right Nat.two_pos (by omega)
  have h2δ : 2 * (encNat (m - C_p * (n + 1) ^ d_p)).length + 1 ≤ n / 8 := by omega
  exact ⟨by dsimp only [r] at hKroot; omega, by dsimp only [r] at hroot8; omega⟩

private theorem sigma_cast_eq {α : Type*} {P : α → Type*} {a : α} (x : Σ i, P i) (h : x.1 = a) :
    (⟨a, h ▸ x.2⟩ : Σ i, P i) = x := by cases x; cases h; rfl

private theorem satCount_cast {σ : Signature} (I : Interpretation σ Bool) {m m' : ℕ}
    (c : Circuit σ m' 1) (h : m' = m) : (h ▸ c).satCount I = c.satCount I := by
  subst h; rfl

private theorem size_cast_circuit {σ : Signature} {m₁ m₂ : ℕ} (c : Circuit σ m₁ 1)
    (h : m₁ = m₂) : (h ▸ c).size = c.size := by
  subst h; rfl

private theorem depth_cast_circuit {σ : Signature} {m₁ m₂ : ℕ} (c : Circuit σ m₁ 1)
    (h : m₁ = m₂) : (h ▸ c).depth = c.depth := by
  subst h; rfl

private theorem fanInAtMost_cast_circuit {σ : Signature} {m₁ m₂ K : ℕ} (c : Circuit σ m₁ 1)
    (h : m₁ = m₂) : (h ▸ c).FanInAtMost K ↔ c.FanInAtMost K := by
  subst h; rfl

private theorem satCount_padCircuit_eq_zero {σ : Signature} (I : Interpretation σ Bool)
    {q m : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) (h0 : c.satCount I = 0) :
    (padCircuit c hqm).satCount I = 0 := by
  have hsc := satCount_padCircuit_div I c hqm
  rw [h0, Nat.cast_zero, zero_div] at hsc
  exact_mod_cast (div_eq_zero_iff.1 hsc).resolve_right (by positivity : (2 : ℚ) ^ m ≠ 0)

private theorem satCount_padCircuit_div_eq {σ : Signature} (I : Interpretation σ Bool)
    {q q' m m' : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) (hq : q = q') (hm : m = m') :
    ((padCircuit c hqm).satCount I : ℚ) / (2 : ℚ) ^ m' =
      (c.satCount I : ℚ) / (2 : ℚ) ^ q' := by
  subst hq; subst hm; exact satCount_padCircuit_div I c hqm

private theorem mul_pow_le_succ_pow {C d₀ n m : ℕ} (hn : 1 ≤ n) (hmn : n + 1 ≤ m) :
    C * (n + 1) ^ d₀ ≤ (m + 1) ^ (C.size + d₀ + 2) := by
  have hC : C ≤ (n + 1) ^ C.size :=
    (Nat.lt_size_self C).le.trans (Nat.pow_le_pow_left (by omega) _)
  calc C * (n + 1) ^ d₀ ≤ (n + 1) ^ C.size * (n + 1) ^ d₀ := Nat.mul_le_mul_right _ hC
    _ = (n + 1) ^ (C.size + d₀) := (pow_add _ _ _).symm
    _ ≤ (m + 1) ^ (C.size + d₀ + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos m) (by omega))

private def bucketParseM (C_p d_p : ℕ) (p : List Bool × List Bool) : ℕ :=
  C_p * (p.2.length + 1) ^ d_p +
    min (Decoder.nat.decode (undelimit p.1)) (C_p * (p.2.length + 2) ^ d_p)

private theorem computableInPolyTime_bucketParseM (C_p d_p : ℕ) :
    ComputableInPolyTime (bucketParseM C_p d_p) (encProd encBits encBits) encUnary := by
  open ComputableInPolyTime in
  have hδB := Decoder.nat.computableInPolyTime.comp
    (Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp (fst encBits encBits))
  have hnU := length_bits.comp (snd encBits encBits)
  have hhiU := unary_mul' (const C_p) ((unary_pow d_p).comp (unary_add' hnU (const 2)))
  have hloU := unary_mul' (const C_p) ((unary_pow d_p).comp (unary_add' hnU (const 1)))
  exact (unary_add' hloU (binary_min_unary' hhiU hδB)).of_enc_eq fun p =>
    congrArg encUnary (by simp only [bucketParseM, Function.comp_apply, Nat.min_comm])

private theorem bucketParseM_eq {C_p d_p n m : ℕ} {adv x : List Bool}
    (hx : x.length = n) (hm_lo : C_p * (n + 1) ^ d_p ≤ m) (hm_hi : m < C_p * (n + 2) ^ d_p)
    (hadv : undelimit adv = encNat (m - C_p * (n + 1) ^ d_p)) :
    bucketParseM C_p d_p (adv, x) = m := by
  simp only [bucketParseM, hx, hadv, Decoder.nat.decode_enc]
  rw [Nat.min_eq_left (by omega)]
  omega

private theorem computableInPolyTime_padCircuitOrFallback {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {α : Type} {enc : α ↪ List Bool} {q m : α → ℕ}
    (cRaw : ∀ a, Circuit σ (q a) 1) (opC : σ.Op) (fallback : ∀ k, Circuit σ k 1)
    (hfb : ∀ k, (fallback k).code = ([(opC, ([] : List ℕ))], [k]))
    (hq : ComputableInPolyTime q enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hRaw : ComputableInPolyTime (fun a => (⟨q a, cRaw a⟩ : Σ n, Circuit σ n 1))
      enc (Circuit.encCircuit encOp 1)) :
    ComputableInPolyTime
      (fun a : α =>
        if hle : q a ≤ m a then (⟨m a, padCircuit (cRaw a) hle⟩ : Σ n, Circuit σ n 1)
        else ⟨m a, fallback (m a)⟩)
      enc (Circuit.encCircuit encOp 1) := by
  open ComputableInPolyTime in
  let encC := Circuit.encCode encOp
  have hmB : ComputableInPolyTime m enc encNat := unary_to_binary.comp hm
  have hrangeQ : ComputableInPolyTime (fun a : α => (([] : List (σ.Op × List ℕ)), List.range (q a)))
      enc encC :=
    (const (encOut := encList (Circuit.encGate encOp)) []).prod
      ((unary_to_binary.map.comp (range.comp hq)).of_enc_eq fun _ =>
        congrArg (encList encNat) (by simp only [Function.comp_apply, List.map_id']))
  have hcode : ComputableInPolyTime (fun a : α => (cRaw a).code) enc encC :=
    ((Circuit.computableInPolyTime_arity_code (σ := σ) encOp 1).comp hRaw).snd'
  have hpadCode := Circuit.computableInPolyTime_compCode (encOp := encOp) hmB hcode hrangeQ
  have hconstC : ComputableInPolyTime (fun a : α => ([(opC, ([] : List ℕ))], [m a])) enc encC :=
    (const (encOut := encList (Circuit.encGate encOp)) [(opC, ([] : List ℕ))]).prod
      (hmB.cons' (const (encOut := encList encNat) []))
  refine (hm.prod ((unary_le' hq hm).ite hpadCode hconstC)).of_enc_eq fun a => ?_
  by_cases hle : q a ≤ m a
  · have hw : (Circuit.wiring σ (Fin.castLE hle)).code = ([], List.range (q a)) := by
      simpa using Circuit.code_wiring_eq_map (σ := σ) (f := Fin.castLE hle) (g := id) fun _ => rfl
    simp only [hle, ↓reduceDIte, decide_true, ↓reduceIte, Circuit.encCircuit_apply,
      padCircuit, Circuit.code_comp, hw]
  · simp only [hle, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte,
      Circuit.encCircuit_apply, hfb]

private theorem computableInPolyTime_maQueryArity (p_ma : Polynomial ℕ) :
    ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool => delimit q.1.2 ++ undelimit q.2)
      (encProd (encProd encBits encBits) encBits) encBits ∧
    ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool =>
        p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
          (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1)
      (encProd (encProd encBits encBits) encBits) encUnary := by
  open ComputableInPolyTime in
  have hx := (snd encBits encBits).comp (fst (encProd encBits encBits) encBits)
  have hy := Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp
    (snd (encProd encBits encBits) encBits)
  have hu : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool => delimit q.1.2 ++ undelimit q.2)
      (encProd (encProd encBits encBits) encBits) encBits :=
    (of_eq (encIn := encProd encBits encBits) (encOut := encBits)
      (f := encProd encBits encBits) fun _ => rfl).comp (hx.prod hy)
  have hxu := length_bits.comp (Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp hu)
  exact ⟨hu, unary_add' (unary_add' ((unary_eval p_ma).comp hxu) hxu) (const 1)⟩

private theorem exists_ma_bucket_setup_of_NEXP_subset_PPoly
    (hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits) :
    ∃ (a₀ C_p d_p C_q d_q C_v : ℕ) (q_ma p_ma : Polynomial ℕ)
      (C_ma : ∀ u : List Bool,
        Circuit Boolean.signature (p_ma.eval (undelimit u).length + (undelimit u).length + 1) 1),
      1 ≤ C_p ∧ 1 ≤ d_p ∧
      NEXPBoundedAcceptance ∈ DTIME encNEXPBoundedAcceptanceInstance (fun L => 2 ^ L ^ a₀) ∧
      ComputableInPolyTime (fun u => (C_ma u).code) encBits Boolean.encCode ∧
      (∀ u, (C_ma u).size ≤ C_v * (u.length + 1) ^ C_v + C_v) ∧
      (∀ n, p_ma.eval n + n + 1 ≤ C_p * (n + 1) ^ d_p) ∧
      (∀ n, q_ma.eval n ≤ C_q * (n + 1) ^ d_q) ∧
      ∀ x : List Bool,
        let Q := q_ma.eval x.length
        let P := p_ma.eval x.length + x.length + 1
        (adviceDiagonal a₀ x = true → ∃ y : List Bool, y.length = Q ∧
          (7 : ℚ) / 8 ≤
            ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P) ∧
        (adviceDiagonal a₀ x ≠ true → ∀ y : List Bool, y.length = Q →
          ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P ≤
            (1 : ℚ) / 8) := by
  have hNBA_EXP : NEXPBoundedAcceptance ∈ EXP encNEXPBoundedAcceptanceInstance := by
    rw [← NEXP_eq_EXP_of_NEXP_subset_PPoly
      (fun L hL => mem_PPolyOn_encBits_iff.mp (hNEXP_PPoly hL)) encNEXPBoundedAcceptanceInstance]
    exact NEXPBoundedAcceptance.mem_NEXP
  obtain ⟨a₀, hNBA_DTIME⟩ := mem_EXP_iff.1 hNBA_EXP
  obtain ⟨q_ma, p_ma, C_ma, C_v, hC_code, hC_sz, hC_gap⟩ :=
    exists_amplified_MA_circuit_of_mem_EXP hNEXP_PPoly (setOf_adviceDiagonal_mem_EXP a₀)
  obtain ⟨C_p0, d_p0, hCp0⟩ := polynomiallyBounded_iff_le.mp
    (by fun_prop : PolynomiallyBounded fun n => p_ma.eval n + n + 1)
  obtain ⟨C_q, d_q, hCq_bd⟩ := polynomiallyBounded_iff_le.mp
    (by fun_prop : PolynomiallyBounded fun n => q_ma.eval n)
  refine ⟨a₀, max C_p0 1, max d_p0 1, C_q, d_q, C_v, q_ma, p_ma, C_ma,
    le_max_right _ _, le_max_right _ _, hNBA_DTIME, hC_code, hC_sz, fun n =>
      (hCp0 n).trans (Nat.mul_le_mul (le_max_left _ _)
        (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _))),
    hCq_bd, fun x => by simpa only [Set.mem_ofPred_eq] using hC_gap x⟩

private def maBucketPad {σ : Signature} (C_p d_p : ℕ) (p_ma : Polynomial ℕ)
    (cRaw : ∀ q : (List Bool × List Bool) × List Bool,
      Circuit σ (p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
        (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1) 1)
    (fallback : ∀ k, Circuit σ k 1) (q : (List Bool × List Bool) × List Bool) :
    Σ m, Circuit σ m 1 :=
  let m := bucketParseM C_p d_p q.1
  if hle : p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
      (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1 ≤ m then
    ⟨m, padCircuit (cRaw q) hle⟩
  else ⟨m, fallback m⟩

private theorem computableInPolyTime_maBucketPad {σ : Signature} {encOp : σ.Op ↪ List Bool}
    (C_p d_p : ℕ) (p_ma : Polynomial ℕ)
    (cRaw : ∀ q : (List Bool × List Bool) × List Bool,
      Circuit σ (p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
        (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1) 1)
    (opC : σ.Op) (fallback : ∀ k, Circuit σ k 1)
    (hfb : ∀ k, (fallback k).code = ([(opC, ([] : List ℕ))], [k]))
    (hRaw : ComputableInPolyTime (fun q => (⟨_, cRaw q⟩ : Σ n, Circuit σ n 1))
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1)) :
    ComputableInPolyTime (maBucketPad C_p d_p p_ma cRaw fallback)
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1) :=
  (computableInPolyTime_padCircuitOrFallback (σ := σ) (encOp := encOp) cRaw opC fallback hfb
    (computableInPolyTime_maQueryArity p_ma).2
    ((computableInPolyTime_bucketParseM C_p d_p).comp
      (ComputableInPolyTime.fst (encProd encBits encBits) encBits)) hRaw).of_enc_eq
    fun _ => congrArg (Circuit.encCircuit encOp 1) rfl

private theorem computableInPolyTime_maSizeAndNMax (C_v C_q d_q C_p d_p : ℕ) :
    let S_B (n : ℕ) : ℕ := C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v
    let P_bd (n : ℕ) : ℕ := C_p * (n + 1) ^ d_p
    ComputableInPolyTime S_B encUnary encUnary ∧
    ComputableInPolyTime (fun n => P_bd n + 124 * (S_B n + 1) * (P_bd n + S_B n + 2))
      encUnary encUnary := by
  intro S_B P_bd
  open ComputableInPolyTime in
  have hSB : ComputableInPolyTime S_B encUnary encUnary :=
    unary_add' (unary_mul' (const C_v) ((unary_pow C_v).comp
      (unary_add' (unary_add' (unary_add' (unary_mul' (const 2) id') (const 1))
        (unary_mul' (const C_q) ((unary_pow d_q).comp (unary_add' id' (const 1))))) (const 1))))
      (const C_v)
  have hPbd : ComputableInPolyTime P_bd encUnary encUnary :=
    unary_mul' (const C_p) ((unary_pow d_p).comp (unary_add' id' (const 1)))
  exact ⟨hSB, unary_add' hPbd (unary_mul' (unary_mul' (const 124) (unary_add' hSB (const 1)))
    (unary_add' (unary_add' hPbd hSB) (const 2)))⟩

private theorem cmpTwo_computableInPolyTime :
    ComputableInPolyTime
      (fun p : Option ℚ × Option ℚ =>
        p.1.isSome && decide (p.1.getD 1 ≤ (1 : ℚ) / 12) &&
          p.2.isSome && decide ((5 : ℚ) / 8 ≤ p.2.getD 0))
      (encProd (encOption encRat) (encOption encRat)) encBool := by
  open ComputableInPolyTime in
  let encR := encProd (encOption encRat) (encOption encRat)
  have h1 : ComputableInPolyTime (fun p : Option ℚ × Option ℚ => p.1) encR (encOption encRat) :=
    fst _ _
  have h2 : ComputableInPolyTime (fun p : Option ℚ × Option ℚ => p.2) encR (encOption encRat) :=
    snd _ _
  exact (bool_and'
    (bool_and'
      (bool_and' (optionIsSome h1)
        (rat_le' (optionGetDWithInput h1 (const (1 : ℚ))) (const ((1 : ℚ) / 12))))
      (optionIsSome h2))
    (rat_le' (const ((5 : ℚ) / 8)) (optionGetDWithInput h2 (const (0 : ℚ))))).of_enc_eq fun _ => rfl

/-- **Basis-parametric two-query sufficiency engine** (used for `P/poly`, `NCᵏ`, and `TC⁰`):
given `NEXPBoundedAcceptance ∈ DTIME(2 ^ L ^ a₀)`, an amplified `MA` circuit family `C_ma` for
`adviceDiagonal a₀`, a class-level `HasIOSubexpNondetCAPPAt I encOp P_adm`, and polynomial-time
compilers `mkBad, mkOut` satisfying the Williams Lemma 3.1 admissibility, sandwich, and completeness
properties on all bucketed arities `m ∈ [C_p * (n + 1)^d_p, C_p * (n + 2)^d_p)`, derives `False`. -/
private theorem false_of_twoQuery_ioSubexpNondetCAPP
    {σ : Signature} {I : Interpretation σ Bool} {encOp : σ.Op ↪ List Bool}
    {P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop}
    {a₀ C_p d_p : ℕ} (hCp1 : 1 ≤ C_p) (hdp1 : 1 ≤ d_p)
    (hNBA_DTIME : NEXPBoundedAcceptance ∈ DTIME encNEXPBoundedAcceptanceInstance fun L =>
      2 ^ L ^ a₀)
    {q_ma p_ma : Polynomial ℕ}
    (C_ma : ∀ u : List Bool,
      Circuit Boolean.signature (p_ma.eval (undelimit u).length + (undelimit u).length + 1) 1)
    (_hCp : ∀ n, p_ma.eval n + n + 1 ≤ C_p * (n + 1) ^ d_p)
    (hC_gap : ∀ x : List Bool,
      let Q := q_ma.eval x.length
      let P := p_ma.eval x.length + x.length + 1
      (adviceDiagonal a₀ x = true → ∃ y : List Bool, y.length = Q ∧
        (7 : ℚ) / 8 ≤
          ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P) ∧
      (adviceDiagonal a₀ x ≠ true → ∀ y : List Bool, y.length = Q →
        ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P ≤
          (1 : ℚ) / 8))
    (hCAPP : HasIOSubexpNondetCAPPAt I encOp P_adm)
    (mkBad mkOut : (List Bool × List Bool) × List Bool → Σ m, Circuit σ m 1)
    (hmkBad_pt : ComputableInPolyTime mkBad
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1))
    (hmkOut_pt : ComputableInPolyTime mkOut
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1))
    {P_G : ℕ → ℕ} (hPG_pb : PolynomiallyBounded P_G)
    (N_adm : ℕ)
    (hSpec : ∀ (n m : ℕ) (adv x : List Bool),
      N_adm ≤ n → x.length = n →
      C_p * (n + 1) ^ d_p ≤ m → m < C_p * (n + 2) ^ d_p →
      undelimit adv = encNat (m - C_p * (n + 1) ^ d_p) →
      (∀ (yG : List Bool), (undelimit yG).length = q_ma.eval n →
        ∃ (hmB : (mkBad ((adv, x), yG)).1 = m) (hmO : (mkOut ((adv, x), yG)).1 = m),
          P_adm m (hmB ▸ (mkBad ((adv, x), yG)).2) ∧
          P_adm m (hmO ▸ (mkOut ((adv, x), yG)).2) ∧
          (((mkOut ((adv, x), yG)).2.satCount I : ℚ) / (2 : ℚ) ^ m ≤
            ((C_ma (delimit x ++ undelimit yG)).satCount Boolean.interpretation : ℚ) /
              (2 : ℚ) ^ (p_ma.eval n + n + 1) +
            ((mkBad ((adv, x), yG)).2.satCount I : ℚ) / (2 : ℚ) ^ m)) ∧
      (∀ (y : List Bool), y.length = q_ma.eval n →
        ∃ G : List Bool, G.length ≤ P_G n ∧
          (mkBad ((adv, x), delimit y ++ G)).2.satCount I = 0 ∧
          ((mkOut ((adv, x), delimit y ++ G)).2.satCount I : ℚ) / (2 : ℚ) ^ m =
            ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) /
              (2 : ℚ) ^ (p_ma.eval n + n + 1))) :
    False := by
  classical
  let r := 4 * d_p + 4
  obtain ⟨V, T_V, S_V, α, C₀, hVO, hα, hfreq⟩ := hCAPP r (by omega)
  let parseM := bucketParseM C_p d_p
  let mkBadInp (q : (List Bool × List Bool) × List Bool) : NondetCAPPInput σ :=
    ⟨parseM q.1, dropDelimited q.1.1, mkBad (q.1, undelimit q.2), undelimit (dropDelimited q.2)⟩
  let mkOutInp (q : (List Bool × List Bool) × List Bool) : NondetCAPPInput σ :=
    ⟨parseM q.1, dropDelimited q.1.1, mkOut (q.1, undelimit q.2), dropDelimited (dropDelimited q.2)⟩
  let checkPre (q : (List Bool × List Bool) × List Bool) : Bool :=
    let m := parseM q.1
    decide ((undelimit (undelimit q.2)).length = q_ma.eval q.1.2.length) &&
      decide ((undelimit (dropDelimited q.2)).length ≤ 2 ^ Nat.nthRoot r m) &&
      decide ((dropDelimited (dropDelimited q.2)).length ≤ 2 ^ Nat.nthRoot r m)
  let cmpTwo (p : Option ℚ × Option ℚ) : Bool :=
    p.1.isSome && decide (p.1.getD 1 ≤ (1 : ℚ) / 12) &&
      p.2.isSome && decide ((5 : ℚ) / 8 ≤ p.2.getD 0)
  let hUnd := Internal.DecoderWords.undelimit_degree.computableInPolyTime
  let hDrp := Internal.DecoderWords.dropDelimited_degree.computableInPolyTime
  have hmkPair_pt : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool => (mkBadInp q, mkOutInp q))
      (encProd (encProd encBits encBits) encBits)
      (encProd (encNondetCAPPInput σ encOp) (encNondetCAPPInput σ encOp)) := by
    open ComputableInPolyTime in
    have h1 := fst (encProd encBits encBits) encBits
    have h2 := snd (encProd encBits encBits) encBits
    have hmU := (computableInPolyTime_bucketParseM C_p d_p).comp h1
    have hα_m := hDrp.comp h1.fst'
    exact (encNondetCAPPInput_mk_polyTime σ encOp hmU hα_m
      (hmkBad_pt.comp (h1.prod (hUnd.comp h2))) (hUnd.comp (hDrp.comp h2))).prod
      (encNondetCAPPInput_mk_polyTime σ encOp hmU hα_m
        (hmkOut_pt.comp (h1.prod (hUnd.comp h2))) (hDrp.comp (hDrp.comp h2)))
  have hcheckPre_pt : ComputableInPolyTime checkPre
      (encProd (encProd encBits encBits) encBits) encBool := by
    open ComputableInPolyTime in
    have h1 := fst (encProd encBits encBits) encBits
    have h2 := snd (encProd encBits encBits) encBits
    have hmU := (computableInPolyTime_bucketParseM C_p d_p).comp h1
    have h2nr := binary_two_pow.comp (binary_to_unary_bounded
      (binary_nthRoot' (const r) (unary_to_binary.comp hmU)) hmU fun _ =>
      (Nat.le_self_pow (by omega) _).trans (Nat.pow_nthRoot_le (Or.inl (by omega))))
    exact (bool_and' (bool_and'
      (decide_eq' (length_bits.comp (hUnd.comp (hUnd.comp h2)))
        ((unary_eval q_ma).comp (length_bits.comp h1.snd')))
      (binary_le' (unary_to_binary.comp (length_bits.comp (hUnd.comp (hDrp.comp h2)))) h2nr))
      (binary_le' (unary_to_binary.comp (length_bits.comp (hDrp.comp (hDrp.comp h2))))
        h2nr)).of_enc_eq fun _ => rfl
  obtain ⟨T_pre, _, hTpre_pb, _, hpreO⟩ := hcheckPre_pt.exists_computableInO
  obtain ⟨T_mk, _, hTmk_pb, _, hmkO⟩ := hmkPair_pt.exists_computableInO
  obtain ⟨T_cmp, _, hTcmp_pb, _, hcmpO⟩ := cmpTwo_computableInPolyTime.exists_computableInO
  obtain ⟨C_pre, d_pre, hCpre⟩ := hTpre_pb.exists_le
  obtain ⟨C_mk, d_mk, hCmk⟩ := hTmk_pb.exists_le
  obtain ⟨C_cmp, d_cmp, hCcmp⟩ := hTcmp_pb.exists_le
  obtain ⟨C_mkL, d_mkL, hCmkL⟩ := hmkPair_pt.polyBounded_length.exists_le
  obtain ⟨C_Vlen, hCVlen⟩ := hVO.length_le_time
  have hchkO := hpreO.ite (hcmpO.comp
    (((hVO.comp (ComputableInO.fst _ _)).prod (hVO.comp (ComputableInO.snd _ _))).comp hmkO))
    (ComputableInO.const false)
  let hasGood (n : ℕ) : Prop :=
    ∃ m : ℕ, C_p * (n + 1) ^ d_p ≤ m ∧ m < C_p * (n + 2) ^ d_p ∧
      ∀ c : Circuit σ m 1, P_adm m c →
        (∃ π : List Bool, π.length ≤ 2 ^ Nat.nthRoot r m ∧ (V ⟨m, α m, ⟨m, c⟩, π⟩).isSome) ∧
        (∀ π : List Bool, π.length ≤ 2 ^ Nat.nthRoot r m →
          T_V ⟨m, α m, ⟨m, c⟩, π⟩ ≤ C₀ * 2 ^ Nat.nthRoot r m + C₀ ∧
          ∀ μ : ℚ, V ⟨m, α m, ⟨m, c⟩, π⟩ = some μ →
            |μ - (c.satCount I : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12)
  let β (n : ℕ) : List Bool :=
    if h : hasGood n then
      delimit (encNat (Classical.choose h - C_p * (n + 1) ^ d_p)) ++ α (Classical.choose h)
    else []
  let D : ℕ := max (max d_pre d_mk) (max d_cmp d_mkL) + 1
  have hev_b := eventually_bucket_advice_and_root_le C_p d_p (2 * D + 2) hCp1 hdp1 (by omega)
  have hβ_ev : ∀ᶠ n in atTop, (β n).length ≤ n / 4 := by
    filter_upwards [hev_b] with n hn
    dsimp only [β]
    split_ifs with h
    · obtain ⟨hlo, hhi, _⟩ := Classical.choose_spec h
      have := (hn _ hlo hhi).2
      have := hα (Classical.choose h)
      simp only [List.length_append, length_delimit]
      dsimp only [r] at *
      omega
    · simp
  obtain ⟨C_q, d_q, hCq_bd⟩ := polynomiallyBounded_iff_le.mp
    (by fun_prop : PolynomiallyBounded fun n => q_ma.eval n)
  obtain ⟨C_G, d_G, hCG_bd⟩ := polynomiallyBounded_iff_le.mp hPG_pb
  let P_n (n : ℕ) : ℕ := 4 * n + 8 * (C_q * (n + 1) ^ d_q) + 4 * (C_G * (n + 1) ^ d_G) + 24
  let B_V : ℕ := 8 * C_Vlen * (C₀ + 1) + 4
  let BigC : ℕ := (C_pre + C_mk + 2 * C_mkL) * 8 ^ D + C_cmp * B_V ^ D + 4 * C₀ + 4
  let C_step : ℕ := BigC.size + 4
  have hpoly_n_ev : ∀ᶠ n in atTop, (P_n n + 2) ^ D ≤ 2 ^ (n / 4) := by
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 (PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => (P_n (4 * n + 3) + 2) ^ D) (by dsimp only [P_n]; fun_prop))
    filter_upwards [eventually_ge_atTop (4 * N1 + 4)] with n hn
    refine (Nat.pow_le_pow_left ?_ D).trans (hN1 (n / 4) (by omega)).le
    have : n ≤ 4 * (n / 4) + 3 := by omega
    dsimp only [P_n]
    gcongr
  refine false_of_io_nondet_advice_decider_adviceDiagonal hNBA_DTIME hchkO β hβ_ev C_step ?_
  refine ((frequently_bucket_of_frequently hCp1 hdp1 hfreq).and_eventually
      (hev_b.and (hβ_ev.and (hpoly_n_ev.and (eventually_ge_atTop (max N_adm 16)))))).mono
    fun n ⟨hgood_n, hbn, hβ4, hPn, hn_big⟩ x hx_len => ?_
  set m := Classical.choose hgood_n with hm_def
  obtain ⟨hm_lo, hm_hi, hm_good⟩ := Classical.choose_spec hgood_n
  rw [← hm_def] at hm_lo hm_hi hm_good
  obtain ⟨hKroot, _⟩ := hbn m hm_lo hm_hi
  have hβ_eq : β n = delimit (encNat (m - C_p * (n + 1) ^ d_p)) ++ α m := dite_eq_left hgood_n
  have hdrop_β : dropDelimited (β n) = α m := by simp only [hβ_eq, dropDelimited_delimit_append]
  have hunf_β : undelimit (β n) = encNat (m - C_p * (n + 1) ^ d_p) := by
    simp only [hβ_eq, undelimit_delimit_append]
  have hparse_eq : parseM (β n, x) = m := bucketParseM_eq hx_len hm_lo hm_hi hunf_β
  obtain ⟨hAdm_all, hComp_all⟩ :=
    hSpec n m (β n) x ((le_max_left _ _).trans hn_big) hx_len hm_lo hm_hi hunf_β
  constructor
  · intro hxH
    obtain ⟨y, hy_len, hgap⟩ := (hC_gap x).1 hxH
    have hy_n : y.length = q_ma.eval n := hx_len ▸ hy_len
    obtain ⟨G, hG_len, hbad0, hout_eq⟩ := hComp_all y hy_n
    let yG := delimit y ++ G
    obtain ⟨hmB, hmO, hPadB, hPadO, _⟩ := hAdm_all yG (by simpa only [yG, undelimit_delimit_append])
    let cB : Circuit σ m 1 := hmB ▸ (mkBad ((β n, x), yG)).2
    let cO : Circuit σ m 1 := hmO ▸ (mkOut ((β n, x), yG)).2
    obtain ⟨⟨πB, hπB_len, hπB_some⟩, hallB⟩ := hm_good cB hPadB
    obtain ⟨⟨πO, hπO_len, hπO_some⟩, hallO⟩ := hm_good cO hPadO
    obtain ⟨μB, hVB_eq⟩ := Option.isSome_iff_exists.1 hπB_some
    obtain ⟨μO, hVO_eq⟩ := Option.isSome_iff_exists.1 hπO_some
    obtain ⟨hTVB, herrB⟩ := hallB πB hπB_len
    obtain ⟨hTVO, herrO⟩ := hallO πO hπO_len
    let cert : List Bool := delimit yG ++ (delimit πB ++ πO)
    have h2nrD : (2 ^ Nat.nthRoot r m) ^ D ≤ 2 ^ (n / 4) := by
      rw [← pow_mul, mul_comm (Nat.nthRoot r m) D]
      exact Nat.pow_le_pow_right Nat.two_pos ((Nat.mul_le_mul_right _ (by omega)).trans hKroot)
    have h2nr4 : 2 ^ Nat.nthRoot r m ≤ 2 ^ (n / 4) :=
      (Nat.le_self_pow (by dsimp only [D]; omega) _).trans h2nrD
    have hcert_len : cert.length ≤ 2 ^ (n + C_step) := by
      have hPn_le : P_n n ≤ 2 ^ (n / 4) :=
        (Nat.le_add_right _ 2).trans ((Nat.le_self_pow (by omega) _).trans hPn)
      have h4 : 4 * 2 ^ (n / 4) ≤ 2 ^ (n + C_step) :=
        (by rw [pow_add]; ring : 4 * 2 ^ (n / 4) = 2 ^ (n / 4 + 2)).le.trans
          (Nat.pow_le_pow_right Nat.two_pos (by omega))
      have := hCq_bd n
      have := hCG_bd n
      simp only [cert, yG, List.length_append, length_delimit]
      dsimp only [P_n] at hPn_le
      omega
    have hmkB_eq : mkBadInp ((β n, x), cert) = ⟨m, α m, ⟨m, cB⟩, πB⟩ := by
      simp only [mkBadInp, hparse_eq, hdrop_β, cert, undelimit_delimit_append,
        dropDelimited_delimit_append, cB, sigma_cast_eq _ hmB]
    have hmkO_eq : mkOutInp ((β n, x), cert) = ⟨m, α m, ⟨m, cO⟩, πO⟩ := by
      simp only [mkOutInp, hparse_eq, hdrop_β, cert, undelimit_delimit_append,
        dropDelimited_delimit_append, cO, sigma_cast_eq _ hmO]
    have hpre_true : checkPre ((β n, x), cert) = true := by
      simp only [checkPre, hparse_eq, cert, yG, undelimit_delimit_append,
        dropDelimited_delimit_append, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hy_len, hπB_len⟩, hπO_len⟩
    have hchk_true : (if checkPre ((β n, x), cert) then
        cmpTwo (V (mkBadInp ((β n, x), cert)), V (mkOutInp ((β n, x), cert))) else false) =
        true := by
      rw [hpre_true, ite_eq_left rfl, hmkB_eq, hmkO_eq, hVB_eq, hVO_eq]
      simp only [cmpTwo, Option.isSome_some, Option.getD_some, Bool.true_and, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq]
      have h1 := (abs_le.1 (herrB μB hVB_eq)).2
      have h2 := (abs_le.1 (herrO μO hVO_eq)).1
      rw [satCount_cast I _ hmB, hbad0, Nat.cast_zero, zero_div, sub_zero] at h1
      rw [satCount_cast I _ hmO, hout_eq, ← hx_len] at h2
      exact ⟨by linarith, by linarith⟩
    refine ⟨cert, hcert_len, ?_, hchk_true⟩
    simp only [hpre_true, ↓reduceIte]
    have hq_len : (encProd (encProd encBits encBits) encBits ((β n, x), cert)).length + 1 ≤
        2 * max (P_n n + 2) (4 * 2 ^ Nat.nthRoot r m) := by
      have := hCq_bd n
      have := hCG_bd n
      simp only [length_encProd, encBits_apply, cert, yG, List.length_append,
        length_delimit, hx_len]
      dsimp only [P_n]
      omega
    have hM_pow : ((encProd (encProd encBits encBits) encBits ((β n, x), cert)).length + 1) ^ D ≤
        8 ^ D * 2 ^ (n / 4) :=
      ((Nat.pow_le_pow_left hq_len D).trans_eq (mul_pow _ _ D)).trans
        ((Nat.mul_le_mul_left _ ((Monotone.map_max (f := (· ^ D)) fun _ _ h =>
          Nat.pow_le_pow_left h D).trans_le (max_le
            (hPn.trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))))
            ((mul_pow 4 _ D).le.trans (Nat.mul_le_mul_left _ h2nrD))))).trans_eq
          (by rw [← mul_assoc, ← mul_pow]; rfl))
    have hpow_le (d : ℕ) (hd : d ≤ D) := (Nat.pow_le_pow_right (Nat.succ_pos _) hd).trans hM_pow
    have hTpre_le := (hCpre ((β n, x), cert)).trans
      (Nat.mul_le_mul_left C_pre (hpow_le d_pre (by dsimp only [D]; omega)))
    have hTmk_le := (hCmk ((β n, x), cert)).trans
      (Nat.mul_le_mul_left C_mk (hpow_le d_mk (by dsimp only [D]; omega)))
    have hpair_le := (hCmkL ((β n, x), cert)).trans
      (Nat.mul_le_mul_left C_mkL (hpow_le d_mkL (by dsimp only [D]; omega)))
    have hV_bd (inp : NondetCAPPInput σ) (hT : T_V inp ≤ C₀ * 2 ^ Nat.nthRoot r m + C₀) :
        T_V inp ≤ 2 * C₀ * 2 ^ (n / 4) ∧
        (encOption encRat (V inp)).length ≤ 2 * C_Vlen * (C₀ + 1) * 2 ^ Nat.nthRoot r m :=
      have h1nr : 1 ≤ 2 ^ Nat.nthRoot r m := Nat.one_le_two_pow
      ⟨by nlinarith only [hT, h2nr4, h1nr],
        (hCVlen inp).trans ((Nat.mul_le_mul_left C_Vlen
          (show T_V inp + 1 ≤ 2 * (C₀ + 1) * 2 ^ Nat.nthRoot r m by
            nlinarith only [hT, h1nr])).trans_eq (by ring))⟩
    obtain ⟨hTVB_le, hlenB⟩ := hV_bd _ hTVB
    obtain ⟨hTVO_le, hlenO⟩ := hV_bd _ hTVO
    have hTcmp_le : T_cmp (V ⟨m, α m, ⟨m, cB⟩, πB⟩, V ⟨m, α m, ⟨m, cO⟩, πO⟩) ≤
        C_cmp * B_V ^ D * 2 ^ (n / 4) := by
      have h1nr : 1 ≤ 2 ^ Nat.nthRoot r m := Nat.one_le_two_pow
      have hlen_p : (encProd (encOption encRat) (encOption encRat)
          (V ⟨m, α m, ⟨m, cB⟩, πB⟩, V ⟨m, α m, ⟨m, cO⟩, πO⟩)).length + 1 ≤
          B_V * 2 ^ Nat.nthRoot r m := by
        rw [length_encProd]
        dsimp only [B_V]
        nlinarith only [hlenB, hlenO, h1nr]
      exact ((hCcmp _).trans (Nat.mul_le_mul_left C_cmp
        ((Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D]; omega)).trans
          (Nat.pow_le_pow_left hlen_p D)))).trans
        ((by rw [mul_pow, ← mul_assoc] : C_cmp * (B_V * 2 ^ Nat.nthRoot r m) ^ D =
          C_cmp * B_V ^ D * (2 ^ Nat.nthRoot r m) ^ D).le.trans (Nat.mul_le_mul_left _ h2nrD))
    have hBig2 : BigC * 2 ^ (n / 4) ≤ 2 ^ (n + C_step) :=
      ((Nat.mul_le_mul_right _ (Nat.lt_size_self BigC).le).trans_eq (pow_add 2 _ _).symm).trans
        (Nat.pow_le_pow_right Nat.two_pos (by dsimp only [C_step]; omega))
    dsimp only [Function.comp_apply]
    rw [hmkB_eq, hmkO_eq] at hpair_le ⊢
    have hring : BigC * 2 ^ (n / 4) =
        C_pre * (8 ^ D * 2 ^ (n / 4)) + C_mk * (8 ^ D * 2 ^ (n / 4)) +
        2 * (C_mkL * (8 ^ D * 2 ^ (n / 4))) + C_cmp * B_V ^ D * 2 ^ (n / 4) +
        (2 * C₀ * 2 ^ (n / 4) + 2 * C₀ * 2 ^ (n / 4)) + 4 * 2 ^ (n / 4) := by
      dsimp only [BigC]
      ring
    omega
  · intro cert hchk
    by_contra hxnot
    split_ifs at hchk with hpre
    simp only [checkPre, hparse_eq, Bool.and_eq_true, decide_eq_true_eq] at hpre
    obtain ⟨⟨hy_len, hπB_len⟩, hπO_len⟩ := hpre
    set yG := undelimit cert
    set πB := undelimit (dropDelimited cert)
    set πO := dropDelimited (dropDelimited cert)
    obtain ⟨hmB, hmO, hPadB, hPadO, hsand⟩ := hAdm_all yG (hx_len ▸ hy_len)
    let cB : Circuit σ m 1 := hmB ▸ (mkBad ((β n, x), yG)).2
    let cO : Circuit σ m 1 := hmO ▸ (mkOut ((β n, x), yG)).2
    have hmkB_eq : mkBadInp ((β n, x), cert) = ⟨m, α m, ⟨m, cB⟩, πB⟩ := by
      simp only [mkBadInp, hparse_eq, hdrop_β, yG, πB, cB, sigma_cast_eq _ hmB]
    have hmkO_eq : mkOutInp ((β n, x), cert) = ⟨m, α m, ⟨m, cO⟩, πO⟩ := by
      simp only [mkOutInp, hparse_eq, hdrop_β, yG, πO, cO, sigma_cast_eq _ hmO]
    change cmpTwo (V (mkBadInp ((β n, x), cert)), V (mkOutInp ((β n, x), cert))) = true at hchk
    rw [hmkB_eq, hmkO_eq] at hchk
    simp only [cmpTwo, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hBsome, hBle⟩, hOsome⟩, hOge⟩ := hchk
    obtain ⟨μB, hVB⟩ := Option.isSome_iff_exists.1 hBsome
    obtain ⟨μO, hVO⟩ := Option.isSome_iff_exists.1 hOsome
    rw [hVB, Option.getD_some] at hBle
    rw [hVO, Option.getD_some] at hOge
    have hb1 := (abs_le.1 (((hm_good cB hPadB).2 πB hπB_len).2 μB hVB)).1
    have ho2 := (abs_le.1 (((hm_good cO hPadO).2 πO hπO_len).2 μO hVO)).2
    have hgap := (hC_gap x).2 hxnot (undelimit yG) hy_len
    rw [satCount_cast I _ hmB] at hb1
    rw [satCount_cast I _ hmO] at ho2
    rw [hx_len] at hgap
    linarith

/-- **Sufficiency for `P/poly`**: infinitely-often subexponential nondeterministic `CAPP` for
polynomial-size De Morgan circuits implies `NEXP ⊄ P/poly`. -/
private theorem exists_mem_NEXP_notMem_PPoly_of_ioSubexpNondetCAPP
    (hCAPP : HasIOSubexpNondetCAPPForPPoly) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  classical
  by_contra hAll
  push Not at hAll
  obtain ⟨a₀, C_p, d_p, C_q, d_q, C_v, q_ma, p_ma, C_ma, hCp1, hdp1, hNBA_DTIME, hC_code, hC_sz,
      hCp, hCq_bd, hC_gap⟩ :=
    exists_ma_bucket_setup_of_NEXP_subset_PPoly fun L hL => mem_PPolyOn_encBits_iff.mpr (hAll L hL)
  let sz_bd (n : ℕ) : ℕ := C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v
  obtain ⟨C_s, d_s0, hCs_bd⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded sz_bd by
      dsimp only [sz_bd]
      fun_prop)
  let d_s := C_s.size + d_s0 + 2
  let fbF (k : ℕ) : Circuit Boolean.signature k 1 :=
    Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0
  let mkBad (q : (List Bool × List Bool) × List Bool) : Σ m, Circuit Boolean.signature m 1 :=
    ⟨bucketParseM C_p d_p q.1, fbF (bucketParseM C_p d_p q.1)⟩
  let mkOut := maBucketPad C_p d_p p_ma (fun q => C_ma (delimit q.1.2 ++ undelimit q.2)) fbF
  have hmU : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool => bucketParseM C_p d_p q.1)
      (encProd (encProd encBits encBits) encBits) encUnary :=
    (computableInPolyTime_bucketParseM C_p d_p).comp (ComputableInPolyTime.fst _ _)
  have hmkBad_pt : ComputableInPolyTime mkBad
      (encProd (encProd encBits encBits) encBits) (Boolean.encCircuit 1) := by
    open ComputableInPolyTime in
    refine (hmU.prod ((const (encOut := encList (Circuit.encGate Boolean.encOp))
      [(Boolean.Op.const false, ([] : List ℕ))]).prod
      ((unary_to_binary.comp hmU).cons' (const (encOut := encList encNat) [])))).of_enc_eq
        fun q => ?_
    simp only [mkBad, fbF, Boolean.encCircuit_apply, Circuit.code_oneGate]
    rfl
  obtain ⟨hu_pt, hqu_pt⟩ := computableInPolyTime_maQueryArity p_ma
  have hC_raw : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool =>
        (⟨p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
            (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1,
          C_ma (delimit q.1.2 ++ undelimit q.2)⟩ : Σ n, Circuit Boolean.signature n 1))
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit Boolean.encOp 1) := by
    refine (hqu_pt.prod (hC_code.comp hu_pt)).of_enc_eq fun q => ?_
    rw [Circuit.encCircuit_apply]
    rfl
  have hmkOut_pt : ComputableInPolyTime mkOut
      (encProd (encProd encBits encBits) encBits) (Boolean.encCircuit 1) :=
    computableInPolyTime_maBucketPad C_p d_p p_ma (fun q => C_ma (delimit q.1.2 ++ undelimit q.2))
      (Boolean.Op.const false) fbF (fun _ => Circuit.code_oneGate _ _) hC_raw
  refine false_of_twoQuery_ioSubexpNondetCAPP hCp1 hdp1 hNBA_DTIME C_ma hCp hC_gap (hCAPP d_s)
    mkBad mkOut hmkBad_pt hmkOut_pt (PolynomiallyBounded.const 0) 4
    fun n m adv x hn4 hx hm_lo hm_hi hadv => ?_
  have hparse : bucketParseM C_p d_p (adv, x) = m := bucketParseM_eq hx hm_lo hm_hi hadv
  have hqu_le : p_ma.eval x.length + x.length + 1 ≤ m := hx ▸ (hCp n).trans hm_lo
  have hmn : n + 1 ≤ m :=
    (Nat.le_self_pow (by omega) (n + 1)).trans ((Nat.le_mul_of_pos_left _ hCp1).trans hm_lo)
  have hsz_ok (y : List Bool) (hy : y.length = q_ma.eval n) :
      (C_ma (delimit x ++ y)).size ≤ (m + 1) ^ d_s := by
    have hulen : (delimit x ++ y).length ≤ 2 * n + 1 + C_q * (n + 1) ^ d_q := by
      have := hCq_bd n
      rw [List.length_append, length_delimit, hx, hy]
      omega
    have h1 : (C_ma (delimit x ++ y)).size ≤ sz_bd n :=
      (hC_sz _).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left C_v (Nat.pow_le_pow_left (by omega) C_v)) C_v)
    exact h1.trans ((hCs_bd n).trans (mul_pow_le_succ_pow (by omega) hmn))
  have hbad0 (yG : List Bool) : (mkBad ((adv, x), yG)).2.satCount Boolean.interpretation = 0 := by
    simp only [mkBad, fbF, Circuit.satCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro idx _
    simp only [Circuit.eval_oneGate, Boolean.interpretation, Bool.false_eq_true, not_false_eq_true]
  constructor
  · intro yG hyG
    have hle : p_ma.eval (undelimit (delimit x ++ undelimit yG)).length +
        (undelimit (delimit x ++ undelimit yG)).length + 1 ≤ bucketParseM C_p d_p (adv, x) := by
      rw [hparse]
      simpa only [undelimit_delimit_append] using hqu_le
    have hmkO : mkOut ((adv, x), yG) =
        ⟨bucketParseM C_p d_p (adv, x), padCircuit (C_ma (delimit x ++ undelimit yG)) hle⟩ :=
      dite_eq_left hle
    have hmB : (mkBad ((adv, x), yG)).1 = m := hparse
    have hmO : (mkOut ((adv, x), yG)).1 = m := hmkO ▸ hparse
    refine ⟨hmB, hmO, ?_, ?_, ?_⟩
    · rw [size_cast_circuit _ hmB]
      simp only [mkBad, fbF, Circuit.size_oneGate]
      exact Nat.one_le_pow _ _ (Nat.succ_pos m)
    · rw [size_cast_circuit _ hmO, hmkO]
      dsimp only
      rw [size_padCircuit]
      exact hsz_ok (undelimit yG) hyG
    · rw [hmkO, hbad0]
      dsimp only
      rw [satCount_padCircuit_div_eq Boolean.interpretation _ hle
        (show _ = p_ma.eval n + n + 1 by simp only [undelimit_delimit_append, hx]) hparse]
      simp only [Nat.cast_zero, zero_div, add_zero, le_rfl]
  · intro y hy_n
    have hle : p_ma.eval (undelimit (delimit x ++ y)).length +
        (undelimit (delimit x ++ y)).length + 1 ≤ bucketParseM C_p d_p (adv, x) := by
      rw [hparse]
      simpa only [undelimit_delimit_append] using hqu_le
    refine ⟨[], le_rfl, hbad0 _, ?_⟩
    have hmkO : mkOut ((adv, x), delimit y ++ []) =
        ⟨bucketParseM C_p d_p (adv, x), padCircuit (C_ma (delimit x ++ y)) hle⟩ := by
      dsimp only [mkOut, maBucketPad]
      rw [undelimit_delimit_append y []]
      exact dite_eq_left hle
    rw [hmkO, satCount_padCircuit_div_eq Boolean.interpretation _ hle
      (show _ = p_ma.eval n + n + 1 by simp only [undelimit_delimit_append, hx]) hparse]

/-- **Sufficiency for `NCᵏ` (`k ≥ 1`)**: infinitely-often subexponential nondeterministic `CAPP`
for `NCᵏ` circuits implies `NEXP ⊄ NCᵏ`. -/
private theorem exists_mem_NEXP_notMem_NC_of_ioSubexpNondetCAPP {k : ℕ} (hk : 1 ≤ k)
    (hCAPP : HasIOSubexpNondetCAPPForNC k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ NC k := by
  classical
  by_contra hAll
  push Not at hAll
  obtain ⟨a₀, C_p, d_p, C_q, d_q, C_v, q_ma, p_ma, C_ma, hCp1, hdp1, hNBA_DTIME, hC_code, hC_sz,
      hCp, hCq_bd, hC_gap⟩ :=
    exists_ma_bucket_setup_of_NEXP_subset_PPoly fun L hL =>
      mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly k (hAll L hL))
  obtain ⟨cE, sE_raw, hsE_poly, hU_NC⟩ :=
    hAll circuitEvalLanguage (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
  obtain ⟨CE, dE, hsE_le⟩ := polynomiallyBounded_iff_le.mp hsE_poly
  let sE_fn (N : ℕ) : ℕ := CE * (N + 1) ^ dE
  let dE_fn (N : ℕ) : ℕ := cE * (Nat.log 2 N + 1) ^ k
  have hsE_mono : Monotone sE_fn := fun _ _ h =>
    Nat.mul_le_mul_left CE (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) dE)
  have hdE_mono : Monotone dE_fn := fun _ _ h =>
    Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) k)
  have hEval (N : ℕ) : ∃ U : Circuit Boolean.signature N 1,
      U.Computes Boolean.interpretation (single (circuitEvalLanguage.slice N)) ∧
      U.size ≤ sE_fn N ∧ U.depth ≤ dE_fn N := by
    obtain ⟨U, hUc, hUd, hUs⟩ := hU_NC N
    exact ⟨U, hUc, hUs.trans (hsE_le N), hUd⟩
  let S_B (n : ℕ) : ℕ := C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v
  let P_bd (n : ℕ) : ℕ := C_p * (n + 1) ^ d_p
  let N_max (n : ℕ) : ℕ := P_bd n + 124 * (S_B n + 1) * (P_bd n + S_B n + 2)
  let sE_bd (n : ℕ) : ℕ := S_B n * (sE_fn (N_max n) + 2)
  obtain ⟨eN, heN⟩ := PolynomiallyBounded.exists_clog_le_mul_log
    (show PolynomiallyBounded fun n => N_max n + 1 by
      dsimp only [N_max, P_bd, S_B]
      fun_prop)
  let cE_tot : ℕ := cE * (eN + 1) ^ k + 1
  let dE_bd (n : ℕ) : ℕ := cE_tot * (Nat.log 2 n + 1) ^ k
  obtain ⟨eB, heB⟩ := PolynomiallyBounded.exists_clog_le_mul_log
    (show PolynomiallyBounded S_B by
      dsimp only [S_B]
      fun_prop)
  let c_d_tot : ℕ := cE_tot + eB + 6
  let tot_sz (n : ℕ) : ℕ := sE_bd n + 8 * S_B n + 2
  obtain ⟨C_sz, d_sz0, hCsz⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded tot_sz by
      dsimp only [tot_sz, sE_bd, sE_fn, N_max, P_bd, S_B]
      fun_prop)
  let d_s := C_sz.size + d_sz0 + 2
  let fb (b : Bool) (m : ℕ) : Circuit Boolean.signature m 1 :=
    Circuit.oneGate (σ := Boolean.signature) (.const b) Fin.elim0
  let mkBad := maBucketPad C_p d_p p_ma (fun q => verifyCircuitBM
    (C_ma (delimit q.1.2 ++ undelimit q.2)) (sE_bd q.1.2.length) (dE_bd q.1.2.length)
    (dropDelimited q.2)) (fb true)
  let mkOut := maBucketPad C_p d_p p_ma (fun q => outputCircuitBM
    (C_ma (delimit q.1.2 ++ undelimit q.2)) (sE_bd q.1.2.length) (dE_bd q.1.2.length)
    (dropDelimited q.2)) (fb false)
  obtain ⟨hSB_pt, hNmax_pt⟩ := computableInPolyTime_maSizeAndNMax C_v C_q d_q C_p d_p
  have hsE_pt : ComputableInPolyTime sE_bd encUnary encUnary := by
    open ComputableInPolyTime in
    exact unary_mul' hSB_pt (unary_add' (unary_mul' (const CE)
      ((unary_pow dE).comp (unary_add' hNmax_pt (const 1)))) (const 2))
  have hdE_pt : ComputableInPolyTime dE_bd encUnary encUnary := by
    open ComputableInPolyTime in
    exact unary_mul' (const cE_tot)
      ((unary_pow k).comp (unary_add' (binary_log_two.comp unary_to_binary) (const 1)))
  obtain ⟨hu_pt, hqu_pt⟩ := computableInPolyTime_maQueryArity p_ma
  have hmk_pt : ComputableInPolyTime mkBad (encProd (encProd encBits encBits) encBits)
        (Boolean.encCircuit 1) ∧
      ComputableInPolyTime mkOut (encProd (encProd encBits encBits) encBits)
        (Boolean.encCircuit 1) := by
    open ComputableInPolyTime in
    let encQ := encProd (encProd encBits encBits) encBits
    have hxn : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => q.1.2.length)
        encQ encUnary := length_bits.comp (fst (encProd encBits encBits) encBits).snd'
    have hdrop := Internal.DecoderWords.dropDelimited_degree.computableInPolyTime.comp
      (snd (encProd encBits encBits) encBits)
    have hB_q : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool =>
          (C_ma (delimit q.1.2 ++ undelimit q.2)).code)
        encQ Boolean.encCode := hC_code.comp hu_pt
    have hv : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool =>
          (⟨p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
              (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1,
            verifyCircuitBM (C_ma (delimit q.1.2 ++ undelimit q.2)) (sE_bd q.1.2.length)
              (dE_bd q.1.2.length) (dropDelimited q.2)⟩ : Σ n, Circuit Boolean.signature n 1))
        encQ (Circuit.encCircuit Boolean.encOp 1) :=
      ((computableInPolyTime_verifyCircuitBM
        (fun q : (List Bool × List Bool) × List Bool => C_ma (delimit q.1.2 ++ undelimit q.2))
        hqu_pt hB_q (hsE_pt.comp hxn) (hdE_pt.comp hxn)).comp (id'.prod hdrop)).of_enc_eq
        fun _ => rfl
    have ho : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool =>
          (⟨p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
              (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1,
            outputCircuitBM (C_ma (delimit q.1.2 ++ undelimit q.2)) (sE_bd q.1.2.length)
              (dE_bd q.1.2.length) (dropDelimited q.2)⟩ : Σ n, Circuit Boolean.signature n 1))
        encQ (Circuit.encCircuit Boolean.encOp 1) :=
      ((computableInPolyTime_outputCircuitBM
        (fun q : (List Bool × List Bool) × List Bool => C_ma (delimit q.1.2 ++ undelimit q.2))
        hqu_pt hB_q (hsE_pt.comp hxn) (hdE_pt.comp hxn)).comp (id'.prod hdrop)).of_enc_eq
        fun _ => rfl
    exact ⟨computableInPolyTime_maBucketPad (σ := Boolean.signature) (encOp := Boolean.encOp)
        C_p d_p p_ma
        (fun q => verifyCircuitBM (C_ma (delimit q.1.2 ++ undelimit q.2)) (sE_bd q.1.2.length)
          (dE_bd q.1.2.length) (dropDelimited q.2))
        (Boolean.Op.const true) (fb true) (fun _ => Circuit.code_oneGate _ _) hv,
      computableInPolyTime_maBucketPad (σ := Boolean.signature) (encOp := Boolean.encOp)
        C_p d_p p_ma
        (fun q => outputCircuitBM (C_ma (delimit q.1.2 ++ undelimit q.2)) (sE_bd q.1.2.length)
          (dE_bd q.1.2.length) (dropDelimited q.2))
        (Boolean.Op.const false) (fb false) (fun _ => Circuit.code_oneGate _ _) ho⟩
  let L_E (n : ℕ) : ℕ :=
    2 * sE_bd n * (23 + 8 * (P_bd n + sE_bd n)) + 1 + S_B n * (2 * (P_bd n + sE_bd n) + 1)
  let P_G (n : ℕ) : ℕ := 2 * L_E n + 1
  refine false_of_twoQuery_ioSubexpNondetCAPP hCp1 hdp1 hNBA_DTIME C_ma hCp hC_gap
    (hCAPP d_s c_d_tot) mkBad mkOut hmk_pt.1 hmk_pt.2
    (show PolynomiallyBounded P_G by
      dsimp only [P_G, L_E, sE_bd, sE_fn, N_max, P_bd, S_B]
      fun_prop) 4
    fun n m adv x hn4 hx hm_lo hm_hi hadv => ?_
  have hparse : bucketParseM C_p d_p (adv, x) = m := bucketParseM_eq hx hm_lo hm_hi hadv
  have hqu_le : p_ma.eval x.length + x.length + 1 ≤ m := hx ▸ (hCp n).trans hm_lo
  have hmn : n + 1 ≤ m :=
    (Nat.le_self_pow (by omega) (n + 1)).trans ((Nat.le_mul_of_pos_left _ hCp1).trans hm_lo)
  have hlog_nm : Nat.log 2 n + 1 ≤ Nat.log 2 m + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hB_sz (y : List Bool) (hy : y.length = q_ma.eval n) :
      (C_ma (delimit x ++ y)).size ≤ S_B n := by
    have hulen : (delimit x ++ y).length ≤ 2 * n + 1 + C_q * (n + 1) ^ d_q := by
      have := hCq_bd n
      rw [List.length_append, length_delimit, hx, hy]
      omega
    refine (hC_sz (delimit x ++ y)).trans ?_
    dsimp only [S_B]
    gcongr
  have htot_le : tot_sz n ≤ (m + 1) ^ d_s :=
    (hCsz n).trans (mul_pow_le_succ_pow (by omega) hmn)
  constructor
  · intro yG hyG
    have hle : p_ma.eval (undelimit (delimit x ++ undelimit yG)).length +
        (undelimit (delimit x ++ undelimit yG)).length + 1 ≤ bucketParseM C_p d_p (adv, x) := by
      rw [hparse]
      simpa only [undelimit_delimit_append] using hqu_le
    have hmkB : mkBad ((adv, x), yG) = ⟨bucketParseM C_p d_p (adv, x),
        padCircuit (verifyCircuitBM (C_ma (delimit x ++ undelimit yG)) (sE_bd x.length)
          (dE_bd x.length) (dropDelimited yG)) hle⟩ := dite_eq_left hle
    have hmkO : mkOut ((adv, x), yG) = ⟨bucketParseM C_p d_p (adv, x),
        padCircuit (outputCircuitBM (C_ma (delimit x ++ undelimit yG)) (sE_bd x.length)
          (dE_bd x.length) (dropDelimited yG)) hle⟩ := dite_eq_left hle
    have hmB : (mkBad ((adv, x), yG)).1 = m := hmkB ▸ hparse
    have hmO : (mkOut ((adv, x), yG)).1 = m := hmkO ▸ hparse
    have hdep_base : dE_bd n + eB * (Nat.log 2 n + 1) + 6 ≤ c_d_tot * (Nat.log 2 m + 1) ^ k := by
      have h1pow : 1 ≤ (Nat.log 2 m + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpow_le : (Nat.log 2 n + 1) ^ k ≤ (Nat.log 2 m + 1) ^ k := Nat.pow_le_pow_left hlog_nm k
      have hlog1 : Nat.log 2 n + 1 ≤ (Nat.log 2 m + 1) ^ k :=
        hlog_nm.trans (Nat.le_self_pow (by omega) _)
      dsimp only [dE_bd, c_d_tot]
      nlinarith only [h1pow, hpow_le, hlog1]
    refine ⟨hmB, hmO, ?_, ?_, ?_⟩
    · rw [size_cast_circuit _ hmB, depth_cast_circuit _ hmB, hmkB]
      dsimp only
      have hBs := hB_sz (undelimit yG) hyG
      have hcl := (Nat.clog_mono_right 2 hBs).trans (heB n)
      refine ⟨?_, (depth_padCircuit_le _ _).trans ?_⟩
      · rw [size_padCircuit, hx]
        have := size_verifyCircuitBM_le (C_ma (delimit x ++ undelimit yG)) (sE_bd n) (dE_bd n)
          (dropDelimited yG)
        dsimp only [tot_sz] at htot_le
        omega
      · rw [hx]
        have := depth_verifyCircuitBM_le (C_ma (delimit x ++ undelimit yG)) (sE_bd n) (dE_bd n)
          (dropDelimited yG)
        omega
    · rw [size_cast_circuit _ hmO, depth_cast_circuit _ hmO, hmkO]
      dsimp only
      refine ⟨?_, (depth_padCircuit_le _ _).trans ?_⟩
      · rw [size_padCircuit, hx]
        have := size_outputCircuitBM_le (C_ma (delimit x ++ undelimit yG)) (sE_bd n) (dE_bd n)
          (dropDelimited yG)
        dsimp only [tot_sz] at htot_le
        omega
      · rw [hx]
        have := depth_outputCircuitBM_le (C_ma (delimit x ++ undelimit yG)) (sE_bd n) (dE_bd n)
          (dropDelimited yG)
        omega
    · rw [hmkB, hmkO]
      dsimp only
      have hqu_eq : p_ma.eval (undelimit (delimit x ++ undelimit yG)).length +
          (undelimit (delimit x ++ undelimit yG)).length + 1 = p_ma.eval n + n + 1 := by
        simp only [undelimit_delimit_append, hx]
      rw [satCount_padCircuit_div_eq Boolean.interpretation _ hle hqu_eq hparse,
        satCount_padCircuit_div_eq Boolean.interpretation _ hle hqu_eq hparse, ← add_div]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast satCount_outputCircuitBM_le_add_verifyCircuitBM _ _ _ _) (by positivity)
  · intro y hy_n
    let B := C_ma (delimit x ++ y)
    have hB_size : B.size ≤ S_B n := hB_sz y hy_n
    have hqB : p_ma.eval (undelimit (delimit x ++ y)).length +
        (undelimit (delimit x ++ y)).length + 1 = p_ma.eval n + n + 1 := by
      simp only [undelimit_delimit_append, hx]
    have hP_le : p_ma.eval (undelimit (delimit x ++ y)).length +
        (undelimit (delimit x ++ y)).length + 1 ≤ P_bd n := hqB ▸ hCp n
    obtain ⟨E, hE_eval, hE_sz, hE_dep, hE_len⟩ :=
      exists_wireEvaluatorBM_of_evalCircuits hsE_mono hdE_mono hEval B
    have hN_le : (p_ma.eval (undelimit (delimit x ++ y)).length +
          (undelimit (delimit x ++ y)).length + 1) + 124 * (B.size + 1) *
          ((p_ma.eval (undelimit (delimit x ++ y)).length +
            (undelimit (delimit x ++ y)).length + 1) + B.size + 2) ≤ N_max n := by
      dsimp only [N_max]
      gcongr
    have hSE_le : B.size * (sE_fn _ + 2) ≤ sE_bd n :=
      Nat.mul_le_mul hB_size (Nat.add_le_add_right (hsE_mono hN_le) 2)
    have hE_dep' : E.depth ≤ dE_bd n := by
      have hlog : Nat.log 2 (N_max n) + 1 ≤ (eN + 1) * (Nat.log 2 n + 1) := by
        have h1 : Nat.log 2 (N_max n) ≤ Nat.clog 2 (N_max n + 1) :=
          (Nat.log_mono_right (Nat.le_succ (N_max n))).trans (Nat.log_le_clog 2 _)
        have h2 := heN n
        rw [Nat.add_mul, one_mul]
        omega
      have hpow := (Nat.pow_le_pow_left hlog k).trans_eq (Nat.mul_pow _ _ k)
      have h1 : 1 ≤ (Nat.log 2 n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hhd := hE_dep.trans (Nat.add_le_add_right (hdE_mono hN_le) 1)
      dsimp only [dE_bd, cE_tot, dE_fn] at hhd ⊢
      nlinarith only [hhd, hpow, h1]
    have hE_len' : (Boolean.encCode E.code).length ≤ L_E n := by
      refine hE_len.trans ?_
      dsimp only [L_E]
      gcongr
    let G := delimit (Boolean.encCode E.code)
    have hdec : decodeWireEvalBM _ B.size (sE_bd x.length) (dE_bd x.length) G = some E := by
      rw [hx]
      simpa only [G, List.append_nil] using
        decodeWireEvalBM_frame_append E (hE_sz.trans hSE_le) hE_dep' []
    have hle : p_ma.eval (undelimit (delimit x ++ y)).length +
        (undelimit (delimit x ++ y)).length + 1 ≤ bucketParseM C_p d_p (adv, x) := by
      rw [hparse]
      simpa only [undelimit_delimit_append] using hqu_le
    refine ⟨G, by simp only [G, P_G, length_delimit]; omega, ?_, ?_⟩
    · have hmkB_eq : mkBad ((adv, x), delimit y ++ G) = ⟨bucketParseM C_p d_p (adv, x),
          padCircuit (verifyCircuitBM B (sE_bd x.length) (dE_bd x.length) G) hle⟩ := by
        dsimp only [mkBad, maBucketPad]
        rw [undelimit_delimit_append y G, dropDelimited_delimit_append y G]
        exact dite_eq_left hle
      rw [hmkB_eq]
      exact satCount_padCircuit_eq_zero Boolean.interpretation _ hle
        (satCount_verifyCircuitBM_eq_zero_of_decode B hdec hE_eval)
    · have hmkO_eq : mkOut ((adv, x), delimit y ++ G) = ⟨bucketParseM C_p d_p (adv, x),
          padCircuit (outputCircuitBM B (sE_bd x.length) (dE_bd x.length) G) hle⟩ := by
        dsimp only [mkOut, maBucketPad]
        rw [undelimit_delimit_append y G, dropDelimited_delimit_append y G]
        exact dite_eq_left hle
      rw [hmkO_eq, satCount_padCircuit_div_eq Boolean.interpretation _ hle hqB hparse,
        satCount_outputCircuitBM_eq_of_decode B hdec hE_eval]

/-! #### `TC⁰` Lemma 3.1 gate-consistency + output extraction, guarded decoding, and sufficiency -/

private def extNotF {k : ℕ} (a : Formula Unbounded.extSignature k) :
    Formula Unbounded.extSignature k := .gate (.ac .not) fun _ => a
private def extAnd2F {k : ℕ} (a b : Formula Unbounded.extSignature k) :
    Formula Unbounded.extSignature k := .gate (.ac (.and 2)) ![a, b]
private def extAnd3F {k : ℕ} (a b c : Formula Unbounded.extSignature k) :
    Formula Unbounded.extSignature k := .gate (.ac (.and 3)) ![a, b, c]
private def extOr2F {k : ℕ} (a b : Formula Unbounded.extSignature k) :
    Formula Unbounded.extSignature k := .gate (.ac (.or 2)) ![a, b]
private def extOr3F {k : ℕ} (a b c : Formula Unbounded.extSignature k) :
    Formula Unbounded.extSignature k := .gate (.ac (.or 3)) ![a, b, c]

private def mmExtFalse : Formula Unbounded.extSignature 1 := .input 0
private def mmExtTrue : Formula Unbounded.extSignature 1 := extNotF (.input 0)
private def mmExtNot : Formula Unbounded.extSignature 2 :=
  extOr2F (extAnd2F (.input 0) (.input 1)) (extAnd2F (extNotF (.input 0)) (extNotF (.input 1)))
private def mmExtAnd : Formula Unbounded.extSignature 3 :=
  extOr3F (extAnd2F (.input 0) (extNotF (.input 1)))
    (extAnd2F (.input 0) (extNotF (.input 2)))
    (extAnd3F (extNotF (.input 0)) (.input 1) (.input 2))
private def mmExtOr : Formula Unbounded.extSignature 3 :=
  extOr3F (extAnd2F (extNotF (.input 0)) (.input 1))
    (extAnd2F (extNotF (.input 0)) (.input 2))
    (extAnd3F (.input 0) (extNotF (.input 1)) (extNotF (.input 2)))

private def wireToFin {q s : ℕ} (w : Wire q s) : Fin (q + s) :=
  ⟨w.toNat, Wire.toNat_lt w⟩

private def allWiresExt {q s : ℕ} (E : Circuit Unbounded.extSignature q s) :
    Circuit Unbounded.extSignature q (q + s) :=
  (Circuit.wiring Unbounded.extSignature id).append E

private def gateMismatchExt {q : ℕ} (Q : Circuit Boolean.signature q 1) (k : Fin Q.size) :
    Circuit Unbounded.extSignature (q + Q.size) 1 :=
  let outFin : Fin (q + Q.size) := ⟨q + k.val, by omega⟩
  match Q.program.lines k with
  | ⟨.const false, _⟩ => (mmExtFalse.rename fun _ => outFin).toCircuit
  | ⟨.const true, _⟩ => (mmExtTrue.rename fun _ => outFin).toCircuit
  | ⟨.not, ws⟩ => (mmExtNot.rename ![outFin, wireToFin (ws 0)]).toCircuit
  | ⟨.and, ws⟩ =>
      (mmExtAnd.rename ![outFin, wireToFin (ws 0), wireToFin (ws 1)]).toCircuit
  | ⟨.or, ws⟩ =>
      (mmExtOr.rename ![outFin, wireToFin (ws 0), wireToFin (ws 1)]).toCircuit

private def verifyDeMorganExtLocal {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) : Circuit Unbounded.extSignature q 1 :=
  ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).comp
    (Circuit.pi (gateMismatchExt Q))).comp (allWiresExt E)

private def extractOutput0Ext {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) : Circuit Unbounded.extSignature q 1 :=
  (Circuit.wiring Unbounded.extSignature fun _ : Fin 1 => wireToFin (Q.outputs 0)).comp
    (allWiresExt E)

private theorem fanInAtMost_formula_toCircuit {σ : Signature} {n K : ℕ}
    (F : Formula σ n) (hF : F.FanInAtMost K) : F.toCircuit.FanInAtMost K := by
  induction F with
  | input i => exact Circuit.fanInAtMost_wiring _ _
  | gate op sub ih =>
    have hop : σ.Arity op ≤ K := hF.1
    have hsub : ∀ i, (sub i).toCircuit.FanInAtMost K := fun i => ih i (hF.2 i)
    have h1 : (Circuit.oneGate (σ := σ) op id).FanInAtMost K :=
      Program.fanInAtMost_iff.2 fun k => by
        rw [Fin.eq_zero k]; exact hop
    exact h1.comp (Circuit.fanInAtMost_pi hsub)

private theorem fanInAtMost_formula_rename {σ : Signature} {n m K : ℕ} (f : Fin n → Fin m)
    (F : Formula σ n) (hF : F.FanInAtMost K) : (F.rename f).FanInAtMost K := by
  induction F with
  | input _ => trivial
  | gate op sub ih => exact ⟨hF.1, fun i => ih i (hF.2 i)⟩

private theorem eval_gateMismatchExt {q : ℕ} (Q : Circuit Boolean.signature q 1) (k : Fin Q.size)
    (x : BitString q) (e : Fin Q.size → Bool) :
    (gateMismatchExt Q k).eval (Unbounded.extInterpretation majority) (Fin.append x e) 0 =
      (e k != Boolean.interpretation (Q.program.lines k).op
        fun a => Wire.elim x e ((Q.program.lines k).wires a)) := by
  have hwf (w : Wire q Q.size) : Fin.append x e (wireToFin w) = Wire.elim x e w := by
    cases w with
    | input i =>
      have : wireToFin (Wire.input (gateCount := Q.size) i) = Fin.castAdd Q.size i :=
        Fin.ext rfl
      rw [this, Fin.append_left]; rfl
    | gate j =>
      have : wireToFin (Wire.gate (inputCount := q) j) = Fin.natAdd q j := Fin.ext rfl
      rw [this, Fin.append_right]; rfl
  have hout : Fin.append x e ⟨q + k.val, by omega⟩ = e k := hwf (.gate k)
  unfold gateMismatchExt
  rcases hline : Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b <;> simp only [Formula.eval_toCircuit, Formula.eval_rename, mmExtFalse, mmExtTrue,
      extNotF, Formula.eval, Function.comp_apply, hout, Boolean.interpretation,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_not] <;> cases e k <;> rfl
  | not =>
    simp only [Formula.eval_toCircuit, Formula.eval_rename, mmExtNot, extOr2F, extAnd2F, extNotF,
      Formula.eval, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hout, hwf,
      Boolean.interpretation, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
      Unbounded.interpretation_and, Unbounded.interpretation_not, Fin.exists_fin_two,
      Fin.forall_fin_two]
    cases e k <;> cases Wire.elim x e (ws 0) <;> rfl
  | and =>
    simp only [Formula.eval_toCircuit, Formula.eval_rename, mmExtAnd, extOr3F, extAnd2F, extAnd3F,
      extNotF, Formula.eval, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hout, hwf, Boolean.interpretation,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_or, Unbounded.interpretation_and,
      Unbounded.interpretation_not, Fin.exists_fin_succ, Fin.forall_fin_succ, Matrix.cons_val_succ]
    cases e k <;> cases Wire.elim x e (ws 0) <;> cases Wire.elim x e (ws 1) <;> rfl
  | or =>
    simp only [Formula.eval_toCircuit, Formula.eval_rename, mmExtOr, extOr3F, extAnd2F, extAnd3F,
      extNotF, Formula.eval, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hout, hwf, Boolean.interpretation,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_or, Unbounded.interpretation_and,
      Unbounded.interpretation_not, Fin.exists_fin_succ, Fin.forall_fin_succ, Matrix.cons_val_succ]
    cases e k <;> cases Wire.elim x e (ws 0) <;> cases Wire.elim x e (ws 1) <;> rfl

private theorem eval_extractOutput0Ext {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) (idx : BitString q) :
    (extractOutput0Ext Q E).eval (Unbounded.extInterpretation majority) idx 0 =
      Wire.elim idx (E.eval (Unbounded.extInterpretation majority) idx) (Q.outputs 0) := by
  simp only [extractOutput0Ext, allWiresExt, Circuit.eval_comp, Circuit.eval_wiring,
    Circuit.eval_append, Function.comp_apply]
  cases Q.outputs 0 with
  | input i =>
    have : wireToFin (Wire.input (gateCount := Q.size) i) = Fin.castAdd Q.size i := Fin.ext rfl
    rw [this, Fin.append_left]; rfl
  | gate k =>
    have : wireToFin (Wire.gate (inputCount := q) k) = Fin.natAdd q k := Fin.ext rfl
    rw [this, Fin.append_right]; rfl

private theorem verifyDeMorganExtLocal_spec {q K : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) (hEfan : E.FanInAtMost K) :
    (verifyDeMorganExtLocal Q E).depth ≤ E.depth + 4 ∧
    (verifyDeMorganExtLocal Q E).size ≤ E.size + 12 * Q.size + 1 ∧
    (verifyDeMorganExtLocal Q E).FanInAtMost (max K (max Q.size 3)) ∧
    (∀ idx, (verifyDeMorganExtLocal Q E).eval (Unbounded.extInterpretation majority) idx 0 = false ↔
      E.eval (Unbounded.extInterpretation majority) idx =
        Q.program.eval Boolean.interpretation idx) ∧
    (extractOutput0Ext Q E).satCount (Unbounded.extInterpretation majority) ≤
      Q.satCount Boolean.interpretation +
        (verifyDeMorganExtLocal Q E).satCount (Unbounded.extInterpretation majority) := by
  have hgm_d (k : Fin Q.size) : (gateMismatchExt Q k).depth ≤ 3 := by
    unfold gateMismatchExt
    rcases Q.program.lines k with ⟨op, _⟩
    cases op with
    | const b =>
      cases b <;>
        exact (Formula.depth_toCircuit_le _).trans (by rw [Formula.depth_rename]; decide)
    | _ => exact (Formula.depth_toCircuit_le _).trans (by rw [Formula.depth_rename]; decide)
  have hgm_s (k : Fin Q.size) : (gateMismatchExt Q k).size ≤ 12 := by
    unfold gateMismatchExt
    rcases Q.program.lines k with ⟨op, _⟩
    cases op with
    | const b =>
      cases b <;> exact (Formula.size_toCircuit _).le.trans (by rw [Formula.size_rename]; decide)
    | _ => exact (Formula.size_toCircuit _).le.trans (by rw [Formula.size_rename]; decide)
  have hgm_f (k : Fin Q.size) : (gateMismatchExt Q k).FanInAtMost 3 := by
    have h1 {n} {a : Formula Unbounded.extSignature n} (h : a.FanInAtMost 3) :
        (extNotF a).FanInAtMost 3 := ⟨by decide, fun _ => h⟩
    have ha2 {n} {a b : Formula Unbounded.extSignature n} (ha : a.FanInAtMost 3)
        (hb : b.FanInAtMost 3) : (extAnd2F a b).FanInAtMost 3 :=
      ⟨by decide, fun i => by fin_cases i <;> assumption⟩
    have ho2 {n} {a b : Formula Unbounded.extSignature n} (ha : a.FanInAtMost 3)
        (hb : b.FanInAtMost 3) : (extOr2F a b).FanInAtMost 3 :=
      ⟨by decide, fun i => by fin_cases i <;> assumption⟩
    have ha3 {n} {a b c : Formula Unbounded.extSignature n} (ha : a.FanInAtMost 3)
        (hb : b.FanInAtMost 3) (hc : c.FanInAtMost 3) : (extAnd3F a b c).FanInAtMost 3 :=
      ⟨by decide, fun i => by fin_cases i <;> assumption⟩
    have ho3 {n} {a b c : Formula Unbounded.extSignature n} (ha : a.FanInAtMost 3)
        (hb : b.FanInAtMost 3) (hc : c.FanInAtMost 3) : (extOr3F a b c).FanInAtMost 3 :=
      ⟨by decide, fun i => by fin_cases i <;> assumption⟩
    unfold gateMismatchExt
    rcases Q.program.lines k with ⟨op, _⟩
    cases op with
    | const b =>
      cases b
      · exact fanInAtMost_formula_toCircuit _ (fanInAtMost_formula_rename _ _ trivial)
      · exact fanInAtMost_formula_toCircuit _ (fanInAtMost_formula_rename _ _ (h1 trivial))
    | not =>
      exact fanInAtMost_formula_toCircuit _ (fanInAtMost_formula_rename _ _
        (ho2 (ha2 trivial trivial) (ha2 (h1 trivial) (h1 trivial))))
    | and =>
      exact fanInAtMost_formula_toCircuit _ (fanInAtMost_formula_rename _ _
        (ho3 (ha2 trivial (h1 trivial)) (ha2 trivial (h1 trivial))
          (ha3 (h1 trivial) trivial trivial)))
    | or =>
      exact fanInAtMost_formula_toCircuit _ (fanInAtMost_formula_rename _ _
        (ho3 (ha2 (h1 trivial) trivial) (ha2 (h1 trivial) trivial)
          (ha3 trivial (h1 trivial) (h1 trivial))))
  have hdep : (verifyDeMorganExtLocal Q E).depth ≤ E.depth + 4 := by
    unfold verifyDeMorganExtLocal allWiresExt
    have hpi := Circuit.depth_pi_le _ hgm_d
    have hor : ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).comp
        (Circuit.pi (gateMismatchExt Q))).depth ≤ 4 :=
      (Circuit.depth_comp_le _ _).trans (by simp only [Circuit.depth_oneGate]; omega)
    have hall := Circuit.depth_append_le (Circuit.wiring Unbounded.extSignature id) E
    simp only [Circuit.depth_wiring, Nat.zero_max] at hall
    exact (Circuit.depth_comp_le _ _).trans (by omega)
  have hsz : (verifyDeMorganExtLocal Q E).size ≤ E.size + 12 * Q.size + 1 := by
    unfold verifyDeMorganExtLocal allWiresExt
    simp only [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi, Circuit.size_append,
      Circuit.size_wiring, zero_add]
    have hsum : ∑ j : Fin Q.size, (gateMismatchExt Q j).size ≤ 12 * Q.size :=
      (sum_le_sum fun k _ => hgm_s k).trans_eq (by simp [mul_comm])
    exact (Nat.add_le_add_left (Nat.add_le_add_right hsum 1) E.size).trans_eq (by omega)
  have hfan : (verifyDeMorganExtLocal Q E).FanInAtMost (max K (max Q.size 3)) := by
    unfold verifyDeMorganExtLocal allWiresExt
    have h1 : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).FanInAtMost
        (max K (max Q.size 3)) :=
      Program.fanInAtMost_iff.2 fun k => by
        rw [Fin.eq_zero k]
        exact (le_max_left Q.size 3).trans (le_max_right _ _)
    exact (h1.comp (Circuit.fanInAtMost_pi fun k =>
      (hgm_f k).mono ((le_max_right Q.size 3).trans (le_max_right _ _)))).comp
      ((Circuit.fanInAtMost_wiring _ _).append (hEfan.mono (le_max_left _ _)))
  have heval_iff (idx : BitString q) :
      (verifyDeMorganExtLocal Q E).eval (Unbounded.extInterpretation majority) idx 0 = false ↔
        E.eval (Unbounded.extInterpretation majority) idx =
          Q.program.eval Boolean.interpretation idx := by
    set I := Unbounded.extInterpretation majority
    have hval : (verifyDeMorganExtLocal Q E).eval I idx 0 =
        decide (∃ k : Fin Q.size,
          (E.eval I idx k != Boolean.interpretation (Q.program.lines k).op
            fun a => Wire.elim idx (E.eval I idx) ((Q.program.lines k).wires a)) = true) := by
      simp only [I, verifyDeMorganExtLocal, allWiresExt, Circuit.eval_comp, Circuit.eval_oneGate,
        Circuit.eval_pi, Circuit.eval_append, Circuit.eval_wiring, Function.comp_id, id_eq,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_or, eval_gateMismatchExt]
    rw [hval, decide_eq_false_iff_not, not_exists]
    simp only [bne_iff_ne, ne_eq, not_not]
    exact ⟨fun hall => funext fun k =>
        congrFun (Q.program.eq_trace_of_forall_gate (I := Boolean.interpretation)
          (v := Wire.elim idx (E.eval I idx)) (x := idx) (fun _ => rfl) hall) (.gate k),
      fun heq k => heq.symm ▸ Q.program.trace_gate Boolean.interpretation idx k⟩
  have hsand : (extractOutput0Ext Q E).satCount (Unbounded.extInterpretation majority) ≤
      Q.satCount Boolean.interpretation +
        (verifyDeMorganExtLocal Q E).satCount (Unbounded.extInterpretation majority) := by
    set I := Unbounded.extInterpretation majority
    refine (card_le_card fun idx hidx => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union] at hidx ⊢
    by_cases hv : (verifyDeMorganExtLocal Q E).eval I idx 0 = true
    · exact Or.inr hv
    · left
      rw [eval_extractOutput0Ext, (heval_iff idx).1 (Bool.eq_false_iff.2 hv)] at hidx
      exact hidx
  exact ⟨hdep, hsz, hfan, heval_iff, hsand⟩

/-- Transparent local decoder for framed `Unbounded.extSignature` wire-evaluator codes. -/
private def decodeExtWireEvalLocal (q s : ℕ) (u : List Bool) :
    Option (Circuit Unbounded.extSignature q s) :=
  let code := Unbounded.decExtCode.decode (undelimit u)
  if Circuit.encCode Unbounded.encExtOp code = undelimit u then
    Circuit.ofCode (σ := Unbounded.extSignature) q s code
  else none

private theorem decodeExtWireEvalLocal_frame_append {q s : ℕ}
    (E : Circuit Unbounded.extSignature q s) (pad : List Bool) :
    decodeExtWireEvalLocal q s (delimit (Circuit.encCode Unbounded.encExtOp E.code) ++ pad) =
      some E := by
  simp only [decodeExtWireEvalLocal, undelimit_delimit_append, Unbounded.decExtCode.decode_enc,
    ↓reduceIte, Circuit.ofCode_code]

/-- Size- and fan-in-guarded decoder for an `Unbounded.extSignature` wire-evaluator. -/
private def decodeExtWireEvalSzFan (q s sE fE : ℕ) (u : List Bool) :
    Option (Circuit Unbounded.extSignature q s) :=
  match decodeExtWireEvalLocal q s u with
  | some E =>
    if E.size ≤ sE ∧ E.code.1.all (fun g => decide (g.2.length ≤ fE)) then some E
    else none
  | none => none

private def constTrueExtLocal (q : ℕ) : Circuit Unbounded.extSignature q 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 0)) Fin.elim0

private def constFalseExtLocal (q : ℕ) : Circuit Unbounded.extSignature q 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 0)) Fin.elim0

private theorem fanInAtMost_of_code_all_le {q s fE : ℕ}
    (E : Circuit Unbounded.extSignature q s)
    (hall : E.code.1.all (fun g => decide (g.2.length ≤ fE)) = true) :
    E.FanInAtMost fE := by
  refine Program.fanInAtMost_iff.2 fun k => ?_
  have hmem : (E.program.lines k).code ∈ E.code.1 := by
    have hk : k.val < E.code.1.length := by rw [Circuit.length_code_fst]; exact k.isLt
    have hget : E.code.1[k.val]'hk = (E.program.lines k).code := by
      change E.program.code[k.val]'(by rw [Program.length_code]; exact k.isLt) = _
      simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn]
    rw [← hget]; exact List.getElem_mem hk
  have hlen : ((E.program.lines k).code.2).length ≤ fE :=
    of_decide_eq_true (List.all_eq_true.1 hall _ hmem)
  simpa only [Line.code, List.length_ofFn] using hlen

private theorem code_all_le_of_fanInAtMost {q s fE : ℕ}
    (E : Circuit Unbounded.extSignature q s) (hfan : E.FanInAtMost fE) :
    E.code.1.all (fun g => decide (g.2.length ≤ fE)) = true := by
  refine List.all_eq_true.2 fun g hg => decide_eq_true ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have hi' : i < E.size := by rwa [Circuit.length_code_fst] at hi
  have hget : E.code.1[i]'hi = (E.program.lines ⟨i, hi'⟩).code := by
    change E.program.code[i]'(by rw [Program.length_code]; exact hi') = _
    simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn]
  rw [hget]
  simpa only [Line.code, List.length_ofFn] using Program.fanInAtMost_iff.1 hfan ⟨i, hi'⟩

private def verifyExtCert {q : ℕ} (Q : Circuit Boolean.signature q 1) (sE d_tot fE : ℕ)
    (u : List Bool) : Circuit Unbounded.extSignature q 1 :=
  match decodeExtWireEvalSzFan q Q.size sE fE u with
  | some E =>
    let V := verifyDeMorganExtLocal Q E
    let O := extractOutput0Ext Q E
    if V.depth ≤ d_tot ∧ O.depth ≤ d_tot then V else constTrueExtLocal q
  | none => constTrueExtLocal q

private def outputExtCert {q : ℕ} (Q : Circuit Boolean.signature q 1) (sE d_tot fE : ℕ)
    (u : List Bool) : Circuit Unbounded.extSignature q 1 :=
  match decodeExtWireEvalSzFan q Q.size sE fE u with
  | some E =>
    let V := verifyDeMorganExtLocal Q E
    let O := extractOutput0Ext Q E
    if V.depth ≤ d_tot ∧ O.depth ≤ d_tot then O else constFalseExtLocal q
  | none => constFalseExtLocal q

private theorem verifyExtCert_outputExtCert_props {q : ℕ} (Q : Circuit Boolean.signature q 1)
    {sE d_tot fE : ℕ} (hd : 1 ≤ d_tot) (u : List Bool) :
    (verifyExtCert Q sE d_tot fE u).size ≤ sE + 12 * Q.size + 1 ∧
    (verifyExtCert Q sE d_tot fE u).depth ≤ d_tot ∧
    (verifyExtCert Q sE d_tot fE u).FanInAtMost (max fE (max Q.size 3)) ∧
    (outputExtCert Q sE d_tot fE u).size ≤ sE + 1 ∧
    (outputExtCert Q sE d_tot fE u).depth ≤ d_tot ∧
    (outputExtCert Q sE d_tot fE u).FanInAtMost fE ∧
    (outputExtCert Q sE d_tot fE u).satCount (Unbounded.extInterpretation majority) ≤
      Q.satCount Boolean.interpretation +
        (verifyExtCert Q sE d_tot fE u).satCount (Unbounded.extInterpretation majority) := by
  have hfb :
      (constTrueExtLocal q).size ≤ sE + 12 * Q.size + 1 ∧
      (constTrueExtLocal q).depth ≤ d_tot ∧
      (constTrueExtLocal q).FanInAtMost (max fE (max Q.size 3)) ∧
      (constFalseExtLocal q).size ≤ sE + 1 ∧
      (constFalseExtLocal q).depth ≤ d_tot ∧
      (constFalseExtLocal q).FanInAtMost fE ∧
      (constFalseExtLocal q).satCount (Unbounded.extInterpretation majority) ≤
        Q.satCount Boolean.interpretation +
          (constTrueExtLocal q).satCount (Unbounded.extInterpretation majority) := by
    have hcF_sc : (constFalseExtLocal q).satCount (Unbounded.extInterpretation majority) = 0 := by
      rw [Circuit.satCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro idx _
      simp [constFalseExtLocal, Circuit.eval_oneGate, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_or]
    refine ⟨?_, ?_, Program.fanInAtMost_iff.2 fun k => (Fin.eq_zero k).symm ▸ Nat.zero_le _,
      ?_, ?_, Program.fanInAtMost_iff.2 fun k => (Fin.eq_zero k).symm ▸ Nat.zero_le _,
      hcF_sc.symm ▸ Nat.zero_le _⟩
    · simp only [constTrueExtLocal, Circuit.size_oneGate]; omega
    · simpa only [constTrueExtLocal, Circuit.depth_oneGate] using hd
    · simp only [constFalseExtLocal, Circuit.size_oneGate]; omega
    · simpa only [constFalseExtLocal, Circuit.depth_oneGate] using hd
  unfold verifyExtCert outputExtCert
  cases hdec : decodeExtWireEvalSzFan q Q.size sE fE u with
  | none => exact hfb
  | some E =>
    dsimp only
    have hE_ok : E.size ≤ sE ∧ E.code.1.all (fun g => decide (g.2.length ≤ fE)) = true := by
      unfold decodeExtWireEvalSzFan at hdec
      cases hraw : decodeExtWireEvalLocal q Q.size u with
      | none => simp [hraw] at hdec
      | some E' =>
        simp only [hraw] at hdec
        split_ifs at hdec with hcond
        · obtain rfl := Option.some.inj hdec
          exact hcond
    have hEfan : E.FanInAtMost fE := fanInAtMost_of_code_all_le E hE_ok.2
    obtain ⟨_, hVs, hVf, _, hsand⟩ := verifyDeMorganExtLocal_spec Q E hEfan
    have hOs : (extractOutput0Ext Q E).size ≤ sE + 1 := by
      unfold extractOutput0Ext allWiresExt
      simp only [Circuit.size_comp, Circuit.size_wiring, Circuit.size_append, zero_add, add_zero]
      omega
    have hOf : (extractOutput0Ext Q E).FanInAtMost fE := by
      unfold extractOutput0Ext allWiresExt
      exact (Circuit.fanInAtMost_wiring _ _).comp ((Circuit.fanInAtMost_wiring _ _).append hEfan)
    split_ifs with hdep
    · exact ⟨by omega, hdep.1, hVf, hOs, hdep.2, hOf, hsand⟩
    · exact hfb

private def gateMismatchExtCode (nW q k : ℕ) (g : Boolean.Op × List ℕ) :
    List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  match g.1 with
  | .const false => Circuit.formulaCode nW mmExtFalse fun _ => q + k
  | .const true => Circuit.formulaCode nW mmExtTrue fun _ => q + k
  | .not => Circuit.formulaCode nW mmExtNot ![q + k, g.2.getD 0 0]
  | .and => Circuit.formulaCode nW mmExtAnd ![q + k, g.2.getD 0 0, g.2.getD 1 0]
  | .or => Circuit.formulaCode nW mmExtOr ![q + k, g.2.getD 0 0, g.2.getD 1 0]

private theorem code_gateMismatchExt {q : ℕ} (Q : Circuit Boolean.signature q 1) (k : Fin Q.size) :
    (gateMismatchExt Q k).code =
      gateMismatchExtCode (q + Q.size) q k.val (Q.program.lines k).code := by
  unfold gateMismatchExt gateMismatchExtCode
  rcases Q.program.lines k with ⟨op, ws⟩
  cases op with
  | const b => cases b <;> rw [← Circuit.formulaCode_eq_code] <;> rfl
  | not =>
    rw [← Circuit.formulaCode_eq_code]; congr 1; funext i; fin_cases i
    · rfl
    · simp [Line.code, List.ofFn_succ, wireToFin]
  | and =>
    rw [← Circuit.formulaCode_eq_code]; congr 1; funext i; fin_cases i
    · rfl
    · simp [Line.code, List.ofFn_succ, wireToFin]
    · simp [Line.code, List.ofFn_succ, wireToFin]
  | or =>
    rw [← Circuit.formulaCode_eq_code]; congr 1; funext i; fin_cases i
    · rfl
    · simp [Line.code, List.ofFn_succ, wireToFin]
    · simp [Line.code, List.ofFn_succ, wireToFin]

private def verifyDeMorganExtLocalCode (q : ℕ)
    (Qcode : List (Boolean.Op × List ℕ) × List ℕ)
    (Ecode : List (Unbounded.ExtOp × List ℕ) × List ℕ) :
    List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  let s := Qcode.1.length
  let nW := q + s
  let checks := Qcode.1.zipIdx.map fun gk => gateMismatchExtCode nW q gk.2 gk.1
  let piCode := Circuit.appendCodes nW checks
  let orCode : List (Unbounded.ExtOp × List ℕ) × List ℕ := ([(.ac (.or s), List.range s)], [s])
  let allW := Circuit.appendCode q ([], List.range q) Ecode
  Circuit.compCode q (Circuit.compCode nW orCode piCode) allW

private def extractOutput0ExtCode (q : ℕ)
    (Qcode : List (Boolean.Op × List ℕ) × List ℕ)
    (Ecode : List (Unbounded.ExtOp × List ℕ) × List ℕ) :
    List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  let allW := Circuit.appendCode q ([], List.range q) Ecode
  Circuit.compCode q ([], Qcode.2) allW

private theorem code_verifyDeMorganExtLocal {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) :
    (verifyDeMorganExtLocal Q E).code = verifyDeMorganExtLocalCode q Q.code E.code := by
  have hchecks : Q.code.1.zipIdx.map (fun gk => gateMismatchExtCode (q + Q.size) q gk.2 gk.1) =
      List.ofFn fun k : Fin Q.size => (gateMismatchExt Q k).code := by
    have hlen : Q.code.1.length = Q.size := Circuit.length_code_fst Q
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
    have hi : i < Q.size := by simpa using hi₂
    have hget : Q.code.1[i]'(hlen ▸ hi) = (Q.program.lines ⟨i, hi⟩).code := by
      change Q.program.code[i]'(by rw [Program.length_code]; exact hi) = _
      simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn]
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, zero_add, hget,
      code_gateMismatchExt]
  have hall : (allWiresExt E).code = Circuit.appendCode q ([], List.range q) E.code := by
    unfold allWiresExt
    rw [Circuit.code_append,
      Circuit.code_wiring_eq_map (f := (id : Fin q → Fin q)) (g := id) (fun _ => rfl), List.map_id]
  have horS : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or Q.size)) id).code =
      ([(.ac (.or Q.size), List.range Q.size)], [Q.size]) := by
    rw [Circuit.code_oneGate]; congr 1
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  unfold verifyDeMorganExtLocal verifyDeMorganExtLocalCode
  dsimp only
  rw [Circuit.code_comp, Circuit.code_comp, Circuit.code_pi, hall, horS, Circuit.length_code_fst,
    hchecks]

private theorem code_extractOutput0Ext {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) :
    (extractOutput0Ext Q E).code = extractOutput0ExtCode q Q.code E.code := by
  have hall : (allWiresExt E).code = Circuit.appendCode q ([], List.range q) E.code := by
    unfold allWiresExt
    rw [Circuit.code_append,
      Circuit.code_wiring_eq_map (f := (id : Fin q → Fin q)) (g := id) (fun _ => rfl), List.map_id]
  have houtW : (Circuit.wiring Unbounded.extSignature fun _ : Fin 1 =>
      wireToFin (Q.outputs 0)).code = ([], Q.code.2) := by
    simp only [Circuit.code_wiring, List.ofFn_succ, List.ofFn_zero, wireToFin]; rfl
  unfold extractOutput0Ext extractOutput0ExtCode
  rw [Circuit.code_comp, hall, houtW]

private theorem computableInPolyTime_gateMismatchExtCode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ) =>
        gateMismatchExtCode p.1.1 p.1.2 p.2.2 p.2.1)
      (encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary))
      (Circuit.encCode Unbounded.encExtOp) := by
  open ComputableInPolyTime in
  let In := (ℕ × ℕ) × ((Boolean.Op × List ℕ) × ℕ)
  let encIn := encProd (encProd encNat encNat) (encProd Boolean.encGate encUnary)
  have hnW : ComputableInPolyTime (fun p : In => p.1.1) encIn encNat := (fst _ _).fst'
  have hq : ComputableInPolyTime (fun p : In => p.1.2) encIn encNat := (fst _ _).snd'
  have hk : ComputableInPolyTime (fun p : In => p.2.2) encIn encNat :=
    unary_to_binary.comp (snd _ _).snd'
  have hout : ComputableInPolyTime (fun p : In => p.1.2 + p.2.2) encIn encNat := binary_add' hq hk
  have hop : ComputableInPolyTime (fun p : In => p.2.1.1) encIn Boolean.encOp := (snd _ _).fst'.fst'
  have hws : ComputableInPolyTime (fun p : In => p.2.1.2) encIn (encList encNat) :=
    (snd _ _).fst'.snd'
  have hw0 : ComputableInPolyTime (fun p : In => p.2.1.2.getD 0 0) encIn encNat :=
    ((headD (encA := encNat) (encL := encList encNat) 0).comp hws).of_enc_eq fun p =>
      congrArg encNat (by dsimp only [Function.comp_apply]; cases p.2.1.2 <;> rfl)
  have hw1 : ComputableInPolyTime (fun p : In => p.2.1.2.getD 1 0) encIn encNat :=
    ((headD (encA := encNat) (encL := encList encNat) 0).comp
      ((tail (encA := encNat) (encL := encList encNat)).comp hws)).of_enc_eq fun p =>
      congrArg encNat (by
        dsimp only [Function.comp_apply]
        rcases p.2.1.2 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl)
  have hfFalse := Circuit.computableInPolyTime_formulaCode (encOp := Unbounded.encExtOp)
    mmExtFalse hnW fun _ => hout
  have hfTrue := Circuit.computableInPolyTime_formulaCode (encOp := Unbounded.encExtOp)
    mmExtTrue hnW fun _ => hout
  have hfNot := Circuit.computableInPolyTime_formulaCode (encOp := Unbounded.encExtOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0]) mmExtNot hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
  have hfAnd := Circuit.computableInPolyTime_formulaCode (encOp := Unbounded.encExtOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
    mmExtAnd hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
      · exact hw1
  have hfOr := Circuit.computableInPolyTime_formulaCode (encOp := Unbounded.encExtOp)
    (wires := fun p : In => ![p.1.2 + p.2.2, p.2.1.2.getD 0 0, p.2.1.2.getD 1 0])
    mmExtOr hnW fun i => by
      fin_cases i
      · exact hout
      · exact hw0
      · exact hw1
  have isOp (target : Boolean.Op) :
      ComputableInPolyTime (fun p : In => decide (p.2.1.1 = target)) encIn encBool :=
    (of_finite (encIn := Boolean.encOp) (encOut := encBool) fun op => decide (op = target)).comp hop
  exact ((isOp (.const false)).ite hfFalse
    ((isOp (.const true)).ite hfTrue
      ((isOp .not).ite hfNot ((isOp .and).ite hfAnd hfOr)))).of_enc_eq fun p => congrArg _ <| by
    dsimp only [gateMismatchExtCode]
    cases p.2.1.1 with
    | const b => cases b <;> rfl
    | _ => rfl

private theorem computableInPolyTime_extDepth_pair {P : Type} (encP : P ↪ List Bool) (d_tot : ℕ) :
    ComputableInPolyTime
      (fun s : P × ((Σ n, Circuit Unbounded.extSignature n 1) × (Σ n,
        Circuit Unbounded.extSignature n 1)) =>
        decide (s.2.1.2.depth ≤ d_tot) && decide (s.2.2.2.depth ≤ d_tot))
      (encProd encP (encProd (Unbounded.encExtCircuit 1) (Unbounded.encExtCircuit 1))) encBool := by
  open ComputableInPolyTime in
  have hdep := Circuit.computableInPolyTime_circuitDepth (σ := Unbounded.extSignature)
    Unbounded.encExtOp 1
  exact bool_and'
    (unary_le' (hdep.comp (snd encP _).fst') (const d_tot))
    (unary_le' (hdep.comp (snd encP _).snd') (const d_tot))

private theorem computableInPolyTime_verifyExtCert_and_outputExtCert
    {α : Type} {enc : α ↪ List Bool} {q sE fE : α → ℕ}
    (Q : ∀ a, Circuit Boolean.signature (q a) 1) (d_tot : ℕ)
    (hq : ComputableInPolyTime q enc encUnary)
    (hQ : ComputableInPolyTime (fun a => (Q a).code) enc Boolean.encCode)
    (hsE : ComputableInPolyTime sE enc encUnary)
    (hfE : ComputableInPolyTime fE enc encUnary) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (⟨q p.1, verifyExtCert (Q p.1) (sE p.1) d_tot (fE p.1) p.2⟩ :
          Σ n, Circuit Unbounded.extSignature n 1))
      (encProd enc encBits) (Unbounded.encExtCircuit 1) ∧
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (⟨q p.1, outputExtCert (Q p.1) (sE p.1) d_tot (fE p.1) p.2⟩ :
          Σ n, Circuit Unbounded.extSignature n 1))
      (encProd enc encBits) (Unbounded.encExtCircuit 1) := by
  open ComputableInPolyTime in
  let P := α × List Bool
  let encP := encProd enc encBits
  let encC := Circuit.encCode Unbounded.encExtOp
  let encCirc := Unbounded.encExtCircuit 1
  have hqP : ComputableInPolyTime (fun p : P => q p.1) encP encUnary := hq.comp (fst _ _)
  have hqB : ComputableInPolyTime (fun p : P => q p.1) encP encNat := unary_to_binary.comp hqP
  have hQP : ComputableInPolyTime (fun p : P => (Q p.1).code) encP Boolean.encCode :=
    hQ.comp (fst enc encBits)
  have hsU : ComputableInPolyTime (fun p : P => (Q p.1).code.1.length) encP encUnary :=
    (length Boolean.encGate).comp hQP.fst'
  have hsB : ComputableInPolyTime (fun p : P => (Q p.1).code.1.length) encP encNat :=
    unary_to_binary.comp hsU
  have hnWB : ComputableInPolyTime (fun p : P => q p.1 + (Q p.1).code.1.length) encP encNat :=
    binary_add' hqB hsB
  have hraw : ComputableInPolyTime (fun p : P => undelimit p.2) encP encBits :=
    Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp (snd _ _)
  let codeE (p : P) := Unbounded.decExtCode.decode (undelimit p.2)
  have hcE : ComputableInPolyTime codeE encP encC :=
    Unbounded.decExtCode.computableInPolyTime.comp hraw
  have hcanE : ComputableInPolyTime
      (fun p : P => decide (Circuit.encCode Unbounded.encExtOp (codeE p) = undelimit p.2))
      encP encBool := decide_eq' (hcE.of_enc_eq (encD := encBits) fun _ => rfl) hraw
  have hckE := Circuits.computableInPolyTime_codeCheck Unbounded.computableInPolyTime_extArity hqP
    hcE.fst'
  have hlenE : ComputableInPolyTime (fun p : P => decide ((codeE p).2.length = (Q p.1).size))
      encP encBool := decide_eq' ((length encNat).comp hcE.snd')
    (hsU.of_enc_eq fun p => congrArg encUnary (Circuit.length_code_fst (Q p.1)).symm)
  have hlimE : ComputableInPolyTime (fun p : P => q p.1 + (codeE p).1.length) encP encNat :=
    unary_to_binary.comp
      (unary_add' hqP ((length (Circuit.encGate Unbounded.encExtOp)).comp hcE.fst'))
  have houtE : ComputableInPolyTime
      (fun p : P => (codeE p).2.all (· < q p.1 + (codeE p).1.length)) encP encBool :=
    allWithInput hcE.snd' (binary_lt' (snd _ _) (hlimE.comp (fst _ _)))
  have hszOk : ComputableInPolyTime (fun p : P => decide ((codeE p).1.length ≤ sE p.1))
      encP encBool :=
    unary_le' ((length (Circuit.encGate Unbounded.encExtOp)).comp hcE.fst') (hsE.comp (fst _ _))
  have hfanOk : ComputableInPolyTime
      (fun p : P => (codeE p).1.all fun g => decide (g.2.length ≤ fE p.1)) encP encBool :=
    allWithInput
      (test := fun (p : P) (g : Unbounded.ExtOp × List ℕ) => decide (g.2.length ≤ fE p.1))
      hcE.fst' (unary_le' ((length encNat).comp (snd _ _).snd')
        (hfE.comp ((fst _ _).comp (fst _ _))))
  have hvalid := bool_and' (bool_and' hcanE (bool_and' (bool_and' hckE hlenE) houtE))
    (bool_and' hszOk hfanOk)
  have hchecks : ComputableInPolyTime
      (fun p : P => (Q p.1).code.1.zipIdx.map fun gk =>
        gateMismatchExtCode (q p.1 + (Q p.1).code.1.length) (q p.1) gk.2 gk.1)
      encP (encList encC) :=
    mapWithInput ((zipIdx Boolean.encGate).comp hQP.fst')
      (computableInPolyTime_gateMismatchExtCode.comp
        (((hnWB.prod hqB).comp (fst _ _)).prod (snd _ _)))
  have hpi := Circuit.computableInPolyTime_appendCodes hnWB hchecks
  have hrangeS : ComputableInPolyTime (fun p : P => List.range (Q p.1).code.1.length)
      encP (encList encNat) :=
    (unary_to_binary.map.comp (range.comp hsU)).of_enc_eq fun _ =>
      congrArg (encList encNat) (by simp only [Function.comp_apply, List.map_id'])
  have horCode : ComputableInPolyTime
      (fun p : P => ([((Unbounded.ExtOp.ac (.or (Q p.1).code.1.length)),
          List.range (Q p.1).code.1.length)], [(Q p.1).code.1.length])) encP encC :=
    (((Unbounded.computableInPolyTime_extOr.comp hsU).prod hrangeS).cons' (const [])).prod
      (hsB.cons' (const []))
  have hrangeQ : ComputableInPolyTime (fun p : P => (([] : List (Unbounded.ExtOp × List ℕ)),
      List.range (q p.1))) encP encC :=
    (const []).prod ((unary_to_binary.map.comp (range.comp hqP)).of_enc_eq fun _ =>
      congrArg (encList encNat) (by simp only [Function.comp_apply, List.map_id']))
  have hallW := Circuit.computableInPolyTime_appendCode hqB hrangeQ hcE
  have hVcode : ComputableInPolyTime (fun p : P =>
      verifyDeMorganExtLocalCode (q p.1) (Q p.1).code (codeE p)) encP encC :=
    Circuit.computableInPolyTime_compCode hqB (Circuit.computableInPolyTime_compCode hnWB horCode
      hpi) hallW
  have hOcode : ComputableInPolyTime (fun p : P =>
      extractOutput0ExtCode (q p.1) (Q p.1).code (codeE p)) encP encC :=
    Circuit.computableInPolyTime_compCode hqB ((const []).prod hQP.snd') hallW
  let rawVO (p : P) : Option ((Σ n, Circuit Unbounded.extSignature n 1) ×
      (Σ n, Circuit Unbounded.extSignature n 1)) :=
    (decodeExtWireEvalSzFan (q p.1) (Q p.1).size (sE p.1) (fE p.1) p.2).map fun E =>
      (⟨q p.1, verifyDeMorganExtLocal (Q p.1) E⟩, ⟨q p.1, extractOutput0Ext (Q p.1) E⟩)
  have hrawVO : ComputableInPolyTime rawVO encP (encOption (encProd encCirc encCirc)) := by
    refine (hvalid.ite ((optionSome (encProd (encProd encUnary encC) (encProd encUnary encC))).comp
      ((hqP.prod hVcode).prod (hqP.prod hOcode))) (const none)).of_enc_eq fun p => ?_
    dsimp only [rawVO, decodeExtWireEvalSzFan, decodeExtWireEvalLocal, Function.comp_apply, codeE]
    by_cases hcan :
        Circuit.encCode Unbounded.encExtOp (Unbounded.decExtCode.decode (undelimit p.2)) =
        undelimit p.2
    · have hE_eq : (codeCheck Unbounded.extSignature (q p.1)
            (Unbounded.decExtCode.decode (undelimit p.2)).1 &&
          decide ((Unbounded.decExtCode.decode (undelimit p.2)).2.length = (Q p.1).size) &&
          (Unbounded.decExtCode.decode (undelimit p.2)).2.all
            (· < q p.1 + (Unbounded.decExtCode.decode (undelimit p.2)).1.length)) =
          (Circuit.ofCode (σ := Unbounded.extSignature) (q p.1) (Q p.1).size
            (Unbounded.decExtCode.decode (undelimit p.2))).isSome := by
        rw [Bool.eq_iff_iff, Circuit.isSome_ofCode_iff, Bool.and_eq_true, Bool.and_eq_true,
          codeCheck_eq_true_iff, decide_eq_true_eq, List.all_eq_true]
        simp only [decide_eq_true_eq, and_assoc]
      rw [ite_eq_left hcan]
      simp only [hcan, decide_true, Bool.true_and, hE_eq]
      rcases hE : Circuit.ofCode (σ := Unbounded.extSignature) (q p.1) (Q p.1).size
          (Unbounded.decExtCode.decode (undelimit p.2)) with _ | E
      · simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Option.map_none]; rfl
      · have hcEq := Circuit.code_of_ofCode_eq_some hE
        simp only [Option.isSome_some, Bool.true_and, ← hcEq]
        rw [Circuit.length_code_fst]
        by_cases hcond : E.size ≤ sE p.1 ∧
            E.code.1.all (fun g => decide (g.2.length ≤ fE p.1)) = true
        · rw [ite_eq_left hcond, ite_eq_left
            (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hcond)]
          simp only [Option.map_some, encOption_some, encProd_apply, encCirc,
            Unbounded.encExtCircuit, Circuit.encCircuit_apply, encC,
            code_verifyDeMorganExtLocal, code_extractOutput0Ext]
        · rw [ite_eq_right hcond, ite_eq_right
            (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hcond)]
          simp only [Option.map_none]; rfl
    · rw [ite_eq_right hcan]
      simp only [hcan, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.map_none]; rfl
  have hconst (op : Unbounded.ExtOp) (c : ∀ k, Circuit Unbounded.extSignature k 1)
      (hc : ∀ k, (c k).code = ([(op, ([] : List ℕ))], [k])) :
      ComputableInPolyTime
        (fun p : P => (⟨q p.1, c (q p.1)⟩ : Σ n, Circuit Unbounded.extSignature n 1))
        encP encCirc := by
    have hc' : ComputableInPolyTime (fun p : P => (c (q p.1)).code) encP encC :=
      ((const (encOut := encList (Circuit.encGate Unbounded.encExtOp)) [(op, ([] : List ℕ))]).prod
        (hqB.cons' (const (encOut := encList encNat) []))).of_enc_eq fun p =>
          congrArg encC (hc (q p.1))
    exact (hqP.prod hc').of_enc_eq fun _ => rfl
  have hdepBoth := computableInPolyTime_extDepth_pair encP d_tot
  have hpick (pick : ((Σ n, Circuit Unbounded.extSignature n 1) ×
        (Σ n, Circuit Unbounded.extSignature n 1)) → Σ n, Circuit Unbounded.extSignature n 1)
      (hproj : ComputableInPolyTime (fun s : P × ((Σ n, Circuit Unbounded.extSignature n 1) ×
        (Σ n, Circuit Unbounded.extSignature n 1)) => pick s.2)
        (encProd encP (encProd encCirc encCirc)) encCirc)
      (op : Unbounded.ExtOp) (fb : ∀ k, Circuit Unbounded.extSignature k 1)
      (hfb : ∀ k, (fb k).code = ([(op, ([] : List ℕ))], [k])) :
      ComputableInPolyTime
        (fun p : P => match decodeExtWireEvalSzFan (q p.1) (Q p.1).size (sE p.1) (fE p.1) p.2 with
          | some E =>
            let V := verifyDeMorganExtLocal (Q p.1) E
            let O := extractOutput0Ext (Q p.1) E
            if V.depth ≤ d_tot ∧ O.depth ≤ d_tot then pick (⟨q p.1, V⟩, ⟨q p.1, O⟩)
            else ⟨q p.1, fb (q p.1)⟩
          | none => ⟨q p.1, fb (q p.1)⟩) encP encCirc := by
    have hfb_pt := hconst op fb hfb
    refine (hrawVO.optionElimWithInput
        (body := fun p vo =>
          if decide (vo.1.2.depth ≤ d_tot) && decide (vo.2.2.depth ≤ d_tot) then pick vo
          else ⟨q p.1, fb (q p.1)⟩)
        hfb_pt (hdepBoth.ite hproj (hfb_pt.comp (fst _ _)))).of_enc_eq
      fun p => congrArg encCirc ?_
    dsimp only [rawVO]
    cases decodeExtWireEvalSzFan (q p.1) (Q p.1).size (sE p.1) (fE p.1) p.2 with
    | none => rfl
    | some E =>
      simp only [Option.map_some, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨(hpick Prod.fst (snd encP (encProd encCirc encCirc)).fst' (.ac (.and 0)) constTrueExtLocal
      fun _ => by simp [constTrueExtLocal, Circuit.code_oneGate]).of_enc_eq fun p =>
      congrArg encCirc (by
        dsimp only [verifyExtCert]
        cases decodeExtWireEvalSzFan _ _ _ _ _ with
        | none => rfl
        | some E => dsimp only; split_ifs <;> rfl),
    (hpick Prod.snd (snd encP (encProd encCirc encCirc)).snd' (.ac (.or 0)) constFalseExtLocal
      fun _ => by simp [constFalseExtLocal, Circuit.code_oneGate]).of_enc_eq fun p =>
      congrArg encCirc (by
        dsimp only [outputExtCert]
        cases decodeExtWireEvalSzFan _ _ _ _ _ with
        | none => rfl
        | some E => dsimp only; split_ifs <;> rfl)⟩

private theorem length_encCode_ext_le_of_totalFanIn {n k : ℕ}
    (C : Circuit Unbounded.extSignature n k) :
    (Circuit.encCode Unbounded.encExtOp C.code).length ≤
      32 * (C.size + k + 1) * (C.totalFanIn + 1) * (n + C.size + 2) := by
  have h1 := Unbounded.length_encCode_le_of_arity_le C
    (Program.fanInAtMost_iff.mp C.fanInAtMost_totalFanIn)
  calc (Circuit.encCode Unbounded.encExtOp C.code).length
      ≤ 32 * (C.totalFanIn + 1) * (n + C.size + 1) * (C.size + k + 1) := h1
    _ ≤ 32 * (C.totalFanIn + 1) * (n + C.size + 2) * (C.size + k + 1) := by gcongr; omega
    _ = 32 * (C.size + k + 1) * (C.totalFanIn + 1) * (n + C.size + 2) := by ring

/-- Construct a `TC⁰` wire-evaluator `E` for every gate wire of a De Morgan circuit `B` from a
constant-depth polynomial-wire `circuitEvalLanguage` family. -/
private theorem exists_wireEvaluatorExt_majority {d cE kE : ℕ}
    (hEval : ∀ N, ∃ U : Circuit Unbounded.extSignature N 1,
      U.Computes (Unbounded.extInterpretation majority) (single (circuitEvalLanguage.slice N)) ∧
      U.depth ≤ d ∧ U.size ≤ cE * (N + 1) ^ kE ∧ U.totalFanIn ≤ cE * (N + 1) ^ kE)
    {q : ℕ} (B : Circuit Boolean.signature q 1) :
    let S_one := cE * (q + 124 * (B.size + 1) * (q + B.size + 2) + 1) ^ kE + 2
    ∃ E : Circuit Unbounded.extSignature q B.size,
      E.eval (Unbounded.extInterpretation majority) = B.program.eval Boolean.interpretation ∧
      E.depth ≤ d + 1 ∧ E.size ≤ B.size * S_one ∧ E.FanInAtMost (B.size * S_one) ∧
      (Circuit.encCode Unbounded.encExtOp E.code).length ≤
        32 * (B.size * S_one + B.size + 1) * (B.size * S_one + 1) * (q + B.size * S_one + 2) := by
  classical
  intro S_one
  have hgate (k : Fin B.size) : ∃ Ek : Circuit Unbounded.extSignature q 1,
      (∀ idx, Ek.eval (Unbounded.extInterpretation majority) idx 0 =
        B.program.eval Boolean.interpretation idx k) ∧
      Ek.depth ≤ d + 1 ∧ Ek.size ≤ S_one ∧ Ek.totalFanIn ≤ S_one := by
    let Bk : Circuit Boolean.signature q 1 := ⟨B.program, fun _ => Wire.gate k⟩
    obtain ⟨U, hUc, hUd, hUs, hUw⟩ := hEval ((evalPrefix Bk).length + q)
    let Ek := hardwirePrefix Unbounded.toExt (evalPrefix Bk) U
    have hlog : Nat.log 2 (q + B.size + 1) + 1 ≤ q + B.size + 2 :=
      Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
    have hpref : (evalPrefix Bk).length ≤ 124 * (B.size + 1) * (q + B.size + 2) :=
      (length_evalPrefix_le Bk).trans (Nat.mul_le_mul_left _ hlog)
    have hN_le : (evalPrefix Bk).length + q ≤ q + 124 * (B.size + 1) * (q + B.size + 2) := by omega
    have hbd : cE * ((evalPrefix Bk).length + q + 1) ^ kE ≤
        cE * (q + 124 * (B.size + 1) * (q + B.size + 2) + 1) ^ kE :=
      Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.add_le_add_right hN_le 1) kE)
    refine ⟨Ek, fun idx => ?_,
      (depth_hardwirePrefix_le Unbounded.toExt _ U).trans (by omega), ?_, ?_⟩
    · rw [congrFun (eval_hardwirePrefix (I := Unbounded.extInterpretation majority)
          (evalPrefix Bk) U idx) 0,
        Circuit.computes_single_iff.mp hUc, Bool.eq_iff_iff, Language.slice_eq_true_iff,
        BitString.ofFn_ofList (by simp), mem_circuitEvalLanguage_evalPrefix]
      rfl
    · rw [size_hardwirePrefix]; dsimp only [S_one]; omega
    · have htw : Ek.totalFanIn = U.totalFanIn :=
        totalFanIn_hardwirePrefix Unbounded.toExt _ U
      rw [htw]; dsimp only [S_one]; omega
  let E : Circuit Unbounded.extSignature q B.size := Circuit.pi fun k => Classical.choose (hgate k)
  have hE_eval : E.eval (Unbounded.extInterpretation majority) =
    B.program.eval Boolean.interpretation := by
    funext idx k; rw [Circuit.eval_pi]; exact (Classical.choose_spec (hgate k)).1 idx
  have hE_dep : E.depth ≤ d + 1 :=
    Circuit.depth_pi_le _ fun k => (Classical.choose_spec (hgate k)).2.1
  have hE_sz : E.size ≤ B.size * S_one := by
    rw [Circuit.size_pi]
    calc _ ≤ ∑ _k : Fin B.size, S_one :=
      sum_le_sum fun k _ => (Classical.choose_spec (hgate k)).2.2.1
      _ = B.size * S_one := by simp
  have hE_tw : E.totalFanIn ≤ B.size * S_one := by
    rw [Circuit.totalFanIn, Circuit.cost_program_pi]
    change ∑ k : Fin B.size, (Classical.choose (hgate k)).totalFanIn ≤ B.size * S_one
    calc _ ≤ ∑ _k : Fin B.size, S_one :=
      sum_le_sum fun k _ => (Classical.choose_spec (hgate k)).2.2.2
      _ = B.size * S_one := by simp
  have hE_fan : E.FanInAtMost (B.size * S_one) := E.fanInAtMost_totalFanIn.mono hE_tw
  have hE_len : (Circuit.encCode Unbounded.encExtOp E.code).length ≤
      32 * (B.size * S_one + B.size + 1) * (B.size * S_one + 1) * (q + B.size * S_one + 2) :=
    (length_encCode_ext_le_of_totalFanIn E).trans (by gcongr)
  exact ⟨E, hE_eval, hE_dep, hE_sz, hE_fan, hE_len⟩

/-- **Sufficiency for `TC⁰`**: infinitely-often subexponential nondeterministic `CAPP` for
Muroga-normalized `TC⁰` circuits implies `NEXP ⊄ TC⁰`. -/
private theorem exists_mem_NEXP_notMem_TC0_of_ioSubexpNondetCAPP
    (hCAPP : HasIOSubexpNondetCAPPForTC0) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0 := by
  classical
  by_contra hAll
  push Not at hAll
  obtain ⟨a₀, C_p, d_p, C_q, d_q, C_v, q_ma, p_ma, C_ma, hCp1, hdp1, hNBA_DTIME, hC_code, hC_sz,
      hCp, hCq_bd, hC_gap⟩ :=
    exists_ma_bucket_setup_of_NEXP_subset_PPoly fun L hL =>
      mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly 1 (TC0_subset_NC_one (hAll L hL)))
  obtain ⟨d₀, sE_raw, hsE_poly, hU_raw⟩ := TC0_eq_TC0Wires ▸ hAll circuitEvalLanguage
    (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
  obtain ⟨cE, kE, hsE_le⟩ := polynomiallyBounded_iff_le.mp hsE_poly
  have hEval (N : ℕ) : ∃ U : Circuit Unbounded.extSignature N 1,
      U.Computes (Unbounded.extInterpretation majority) (single (circuitEvalLanguage.slice N)) ∧
      U.depth ≤ d₀ ∧ U.size ≤ cE * (N + 1) ^ kE ∧ U.totalFanIn ≤ cE * (N + 1) ^ kE := by
    obtain ⟨U, hUc, hUd, hUs, hUw⟩ := hU_raw N
    exact ⟨U, hUc, hUd, hUs.trans (hsE_le N), hUw.trans (hsE_le N)⟩
  let S_B (n : ℕ) : ℕ := C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v
  let P_bd (n : ℕ) : ℕ := C_p * (n + 1) ^ d_p
  let S_one (n : ℕ) : ℕ := cE * (P_bd n + 124 * (S_B n + 1) * (P_bd n + S_B n + 2) + 1) ^ kE + 2
  let sE_bd (n : ℕ) : ℕ := S_B n * S_one n
  let d_tot : ℕ := d₀ + 5
  let L_E (n : ℕ) : ℕ := 32 * (sE_bd n + S_B n + 1) * (sE_bd n + 1) * (P_bd n + sE_bd n + 2)
  let P_G (n : ℕ) : ℕ := 2 * L_E n + 1
  let tot_bd (n : ℕ) : ℕ := sE_bd n + 12 * S_B n + 4
  obtain ⟨C_sz, d_sz0, hCsz⟩ := polynomiallyBounded_iff_le.mp
    (by dsimp only [tot_bd, sE_bd, S_one, P_bd, S_B]; fun_prop : PolynomiallyBounded tot_bd)
  let d_s : ℕ := C_sz.size + d_sz0 + 2
  let mkBad := maBucketPad C_p d_p p_ma (fun q => verifyExtCert
    (C_ma (delimit q.1.2 ++ undelimit q.2)) (sE_bd q.1.2.length) d_tot (sE_bd q.1.2.length)
    (dropDelimited q.2)) constTrueExtLocal
  let mkOut := maBucketPad C_p d_p p_ma (fun q => outputExtCert
    (C_ma (delimit q.1.2 ++ undelimit q.2)) (sE_bd q.1.2.length) d_tot (sE_bd q.1.2.length)
    (dropDelimited q.2)) constFalseExtLocal
  obtain ⟨hSB_pt, hNmax_pt⟩ := computableInPolyTime_maSizeAndNMax C_v C_q d_q C_p d_p
  have hsE_u : ComputableInPolyTime sE_bd encUnary encUnary := by
    open ComputableInPolyTime in
    exact unary_mul' hSB_pt (unary_add' (unary_mul' (const cE)
      ((unary_pow kE).comp (unary_add' hNmax_pt (const 1)))) (const 2))
  obtain ⟨hu_pt, hqu_pt⟩ := computableInPolyTime_maQueryArity p_ma
  have hmk_pt : ComputableInPolyTime mkBad (encProd (encProd encBits encBits) encBits)
        (Unbounded.encExtCircuit 1) ∧
      ComputableInPolyTime mkOut (encProd (encProd encBits encBits) encBits)
        (Unbounded.encExtCircuit 1) := by
    open ComputableInPolyTime in
    let encQ := encProd (encProd encBits encBits) encBits
    have hsE_q := hsE_u.comp (length_bits.comp (fst (encProd encBits encBits) encBits).snd')
    have hdrop := Internal.DecoderWords.dropDelimited_degree.computableInPolyTime.comp
      (snd (encProd encBits encBits) encBits)
    obtain ⟨hv_pt, ho_pt⟩ := computableInPolyTime_verifyExtCert_and_outputExtCert
      (enc := encQ) (Q := fun q => C_ma (delimit q.1.2 ++ undelimit q.2)) d_tot hqu_pt
      (hC_code.comp hu_pt) hsE_q hsE_q
    exact ⟨computableInPolyTime_maBucketPad C_p d_p p_ma _ (Unbounded.ExtOp.ac (.and 0))
        constTrueExtLocal (fun _ => by simp [constTrueExtLocal, Circuit.code_oneGate])
        ((hv_pt.comp (id'.prod hdrop)).of_enc_eq fun _ => rfl),
      computableInPolyTime_maBucketPad C_p d_p p_ma _ (Unbounded.ExtOp.ac (.or 0))
        constFalseExtLocal (fun _ => by simp [constFalseExtLocal, Circuit.code_oneGate])
        ((ho_pt.comp (id'.prod hdrop)).of_enc_eq fun _ => rfl)⟩
  refine false_of_twoQuery_ioSubexpNondetCAPP hCp1 hdp1 hNBA_DTIME C_ma hCp hC_gap
    (hCAPP d_s d_tot) mkBad mkOut hmk_pt.1 hmk_pt.2
    (by dsimp only [P_G, L_E, sE_bd, S_one, P_bd, S_B]; fun_prop : PolynomiallyBounded P_G) 4
    fun n m adv x hn4 hx hm_lo hm_hi hadv => ?_
  have hparse : bucketParseM C_p d_p (adv, x) = m := bucketParseM_eq hx hm_lo hm_hi hadv
  have hqu_le : p_ma.eval x.length + x.length + 1 ≤ m := hx ▸ (hCp n).trans hm_lo
  have hmn : n + 1 ≤ m :=
    (Nat.le_self_pow (by omega) (n + 1)).trans ((Nat.le_mul_of_pos_left _ hCp1).trans hm_lo)
  have hB_sz (y : List Bool) (hy : y.length = q_ma.eval n) :
      (C_ma (delimit x ++ y)).size ≤ S_B n := by
    have hulen : (delimit x ++ y).length ≤ 2 * n + 1 + C_q * (n + 1) ^ d_q := by
      have := hCq_bd n
      rw [List.length_append, length_delimit, hx, hy]
      omega
    exact (hC_sz (delimit x ++ y)).trans (by dsimp only [S_B]; gcongr)
  have htot_le : tot_bd n ≤ (m + 1) ^ d_s :=
    (hCsz n).trans (mul_pow_le_succ_pow (by omega) hmn)
  constructor
  · intro yG hyG
    have hle : p_ma.eval (undelimit (delimit x ++ undelimit yG)).length +
        (undelimit (delimit x ++ undelimit yG)).length + 1 ≤ bucketParseM C_p d_p (adv, x) := by
      rw [hparse]
      simpa only [undelimit_delimit_append] using hqu_le
    let B := C_ma (delimit x ++ undelimit yG)
    have hBs : B.size ≤ S_B n := hB_sz (undelimit yG) hyG
    have hmkB : mkBad ((adv, x), yG) = ⟨bucketParseM C_p d_p (adv, x),
        padCircuit (verifyExtCert B (sE_bd n) d_tot (sE_bd n) (dropDelimited yG)) hle⟩ := by
      simp only [mkBad, maBucketPad, hle, ↓reduceDIte, hx, B]
    have hmkO : mkOut ((adv, x), yG) = ⟨bucketParseM C_p d_p (adv, x),
        padCircuit (outputExtCert B (sE_bd n) d_tot (sE_bd n) (dropDelimited yG)) hle⟩ := by
      simp only [mkOut, maBucketPad, hle, ↓reduceDIte, hx, B]
    have hmB : (mkBad ((adv, x), yG)).1 = m := hmkB ▸ hparse
    have hmO : (mkOut ((adv, x), yG)).1 = m := hmkO ▸ hparse
    obtain ⟨hVs, hVd, hVf, hOs, hOd, hOf, hsand⟩ :=
      verifyExtCert_outputExtCert_props B (show 1 ≤ d_tot by dsimp only [d_tot]; omega)
        (dropDelimited yG)
    have hmax_le : max (sE_bd n) (max B.size 3) ≤ (m + 1) ^ d_s :=
      (show max (sE_bd n) (max B.size 3) ≤ tot_bd n by dsimp only [tot_bd]; omega).trans htot_le
    refine ⟨hmB, hmO, ?_, ?_, ?_⟩
    · rw [size_cast_circuit _ hmB, depth_cast_circuit _ hmB, fanInAtMost_cast_circuit _ hmB, hmkB]
      dsimp only
      exact ⟨(size_padCircuit _ _).le.trans ((hVs.trans (by dsimp only [tot_bd]; omega)).trans
        htot_le), (depth_padCircuit_le _ _).trans hVd,
        (fanInAtMost_padCircuit _ _ hVf).mono hmax_le⟩
    · rw [size_cast_circuit _ hmO, depth_cast_circuit _ hmO, fanInAtMost_cast_circuit _ hmO, hmkO]
      dsimp only
      exact ⟨(size_padCircuit _ _).le.trans ((hOs.trans (by dsimp only [tot_bd]; omega)).trans
        htot_le), (depth_padCircuit_le _ _).trans hOd,
        (fanInAtMost_padCircuit _ _ hOf).mono ((le_max_left _ _).trans hmax_le)⟩
    · rw [hmkB, hmkO]
      dsimp only
      have hqu_eq : p_ma.eval (undelimit (delimit x ++ undelimit yG)).length +
          (undelimit (delimit x ++ undelimit yG)).length + 1 = p_ma.eval n + n + 1 := by
        simp only [undelimit_delimit_append, hx]
      rw [satCount_padCircuit_div_eq (Unbounded.extInterpretation majority) _ hle hqu_eq hparse,
        satCount_padCircuit_div_eq (Unbounded.extInterpretation majority) _ hle hqu_eq hparse,
        ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hsand) (by positivity)
  · intro y hy_n
    let B := C_ma (delimit x ++ y)
    have hBs : B.size ≤ S_B n := hB_sz y hy_n
    have hqB : p_ma.eval (undelimit (delimit x ++ y)).length +
        (undelimit (delimit x ++ y)).length + 1 = p_ma.eval n + n + 1 := by
      simp only [undelimit_delimit_append, hx]
    have hP_le : p_ma.eval (undelimit (delimit x ++ y)).length +
        (undelimit (delimit x ++ y)).length + 1 ≤ P_bd n := hqB ▸ hCp n
    obtain ⟨E, hE_eval, hE_dep, hE_sz, hE_fan, hE_len⟩ := exists_wireEvaluatorExt_majority hEval B
    have hS1_le : cE * ((p_ma.eval (undelimit (delimit x ++ y)).length +
          (undelimit (delimit x ++ y)).length + 1) + 124 * (B.size + 1) *
          ((p_ma.eval (undelimit (delimit x ++ y)).length +
            (undelimit (delimit x ++ y)).length + 1) + B.size + 2) + 1) ^ kE + 2 ≤ S_one n := by
      dsimp only [S_one]
      gcongr
    have hE_sz' : E.size ≤ sE_bd n := hE_sz.trans (Nat.mul_le_mul hBs hS1_le)
    have hE_fan' : E.FanInAtMost (sE_bd n) := hE_fan.mono (Nat.mul_le_mul hBs hS1_le)
    have hE_len' : (Circuit.encCode Unbounded.encExtOp E.code).length ≤ L_E n :=
      hE_len.trans (by
        have : B.size * _ ≤ sE_bd n := Nat.mul_le_mul hBs hS1_le
        dsimp only [L_E]
        gcongr)
    let G := delimit (Circuit.encCode Unbounded.encExtOp E.code)
    have hdec : decodeExtWireEvalSzFan _ B.size (sE_bd n) (sE_bd n) G = some E := by
      unfold decodeExtWireEvalSzFan
      rw [show decodeExtWireEvalLocal _ B.size G = some E by
        simpa only [G, List.append_nil] using decodeExtWireEvalLocal_frame_append E []]
      exact ite_eq_left ⟨hE_sz', code_all_le_of_fanInAtMost E hE_fan'⟩
    obtain ⟨hVdep, _, _, hViff, _⟩ := verifyDeMorganExtLocal_spec B E hE_fan'
    have hOdep' : (extractOutput0Ext B E).depth ≤ d_tot := by
      unfold extractOutput0Ext allWiresExt
      have h1 := Circuit.depth_comp_le
        (Circuit.wiring Unbounded.extSignature fun _ : Fin 1 => wireToFin (B.outputs 0))
        ((Circuit.wiring Unbounded.extSignature id).append E)
      have h2 := Circuit.depth_append_le (Circuit.wiring Unbounded.extSignature id) E
      simp only [Circuit.depth_wiring, zero_add, Nat.zero_max] at h1 h2
      dsimp only [d_tot]
      omega
    have hle : p_ma.eval (undelimit (delimit x ++ y)).length +
        (undelimit (delimit x ++ y)).length + 1 ≤ bucketParseM C_p d_p (adv, x) := by
      rw [hparse]
      simpa only [undelimit_delimit_append] using hqu_le
    refine ⟨G, by simp only [G, P_G, length_delimit]; omega, ?_, ?_⟩
    · have hmkB_eq : mkBad ((adv, x), delimit y ++ G) = ⟨bucketParseM C_p d_p (adv, x),
          padCircuit (verifyExtCert B (sE_bd n) d_tot (sE_bd n) G) hle⟩ := by
        dsimp only [mkBad, maBucketPad]
        rw [undelimit_delimit_append y G, dropDelimited_delimit_append y G, dite_eq_left hle, hx]
      rw [hmkB_eq]
      refine satCount_padCircuit_eq_zero (Unbounded.extInterpretation majority) _ hle ?_
      unfold verifyExtCert
      rw [hdec]
      dsimp only
      rw [ite_eq_left ⟨by dsimp only [d_tot]; omega, hOdep'⟩, Circuit.satCount,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro idx _
      rw [(hViff idx).2 (congrFun hE_eval idx)]
      decide
    · have hmkO_eq : mkOut ((adv, x), delimit y ++ G) = ⟨bucketParseM C_p d_p (adv, x),
          padCircuit (outputExtCert B (sE_bd n) d_tot (sE_bd n) G) hle⟩ := by
        dsimp only [mkOut, maBucketPad]
        rw [undelimit_delimit_append y G, dropDelimited_delimit_append y G, dite_eq_left hle, hx]
      rw [hmkO_eq,
        satCount_padCircuit_div_eq (Unbounded.extInterpretation majority) _ hle hqB hparse]
      congr 2
      unfold outputExtCert
      rw [hdec]
      dsimp only
      rw [ite_eq_left ⟨by dsimp only [d_tot]; omega, hOdep'⟩]
      exact congrArg Finset.card (Finset.filter_congr fun idx _ => by
        rw [eval_extractOutput0Ext, congrFun hE_eval idx]
        rfl)

end Sufficiency





/-! ### 4. Necessity `(⟹)`: IKW Hard-Witness `NondetCAPP` Under `EXP ⊆ P/poly ∧ NEXP ⊄ P/poly` -/

section IKWNondetCAPP

open Cslib.Code Cslib.HardnessEncoding Cslib.Crypto.PRG.NisanWigderson

/-- Under `EXP ⊆ P/poly` and `NEXP ⊄ P/poly`, some `A ∈ NEXP encBits` has a polytime-uniform
succinct 3-CNF decoder `(q, r_v, D)` with `q x ≤ r_v x + 2` whose satisfying assignments beat every
polynomial circuit-size bound at arbitrarily large lengths. -/
private theorem exists_hard_succinctDecoder_of_EXP_subset_PPoly_of_not_NEXP_subset_PPoly
    (hEXP : EXP encBits ⊆ PPolyOn encBits) (hNEXP : ¬ (NEXP encBits ⊆ PPolyOn encBits)) :
    ∃ (A : Set (List Bool)) (q r_v : List Bool → ℕ)
      (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1))),
      A ∈ NEXP encBits ∧
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r_v encBits encUnary ∧
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, q x ≤ r_v x + 2) ∧
      (∀ x, x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) ∧
      (∀ (s : Polynomial ℕ) (M₀ : ℕ), ∃ x ∈ A, M₀ ≤ x.length ∧
        ∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
          s.eval x.length < complexity Boolean.interpretation (single f)) := by
  obtain ⟨A, hA_nexp, hA_notPP⟩ := Set.not_subset.mp hNEXP
  have hA_notEXP : A ∉ EXP encBits := fun h => hA_notPP (hEXP h)
  obtain ⟨k, State, hF, hDec, tm, n_tab, T_tab, hn_pt, hT_pt, -, hmem⟩ :=
    MIP.exists_succinctCNF_of_mem_NEXP hA_nexp
  let q : List Bool → ℕ := fun x => @Tableau.clauseBits k State hF (T_tab x)
  let r_v : List Bool → ℕ := fun x => @Tableau.labelBits k State hF (T_tab x)
  have hex (x : List Bool) :=
    @Tableau.Decoder.exists_decoder k State hF hDec tm (delimit x) (n_tab x) (T_tab x)
      (hmem x).2.1 (hmem x).1
  let D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1)) :=
    fun x => Classical.choose (hex x)
  let sb : ℕ := @Tableau.slotBits k State hF
  have hst_pt : ComputableInPolyTime
      (fun x : List Bool => sb + Tableau.colBits (T_tab x) + Tableau.timeBits (T_tab x))
      encBits encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const sb)
        (ComputableInPolyTime.binary_size.comp
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hT_pt)))
      (ComputableInPolyTime.binary_size.comp hT_pt)
  have hq_pt : ComputableInPolyTime q encBits encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 4) hst_pt
  have hr_pt : ComputableInPolyTime r_v encBits encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) hst_pt
  have hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode :=
    ((@MIP.computableInPolyTime_decoderCode k State hF hDec tm).comp
      ((ComputableInPolyTime.bitsFrame encBits).prod (hn_pt.prod hT_pt))).of_enc_eq fun x =>
        congrArg Boolean.encCode (Classical.choose_spec (hex x)).1
  have hqr (x : List Bool) : q x ≤ r_v x + 2 := by
    simp only [q, r_v, Tableau.clauseBits, Tableau.labelBits]; omega
  have hA_sat (x : List Bool) : x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable :=
    ((hmem x).2.2).trans
      (@MIP.satisfiable_toCNF_iff_succinctCNF k State hF hDec tm (delimit x) (n_tab x) (T_tab x)
        (hmem x).2.1 (hmem x).1 (D x) (Classical.choose_spec (hex x)).2.2).symm
  have hfail (s : Polynomial ℕ) : ∃ x ∈ A,
      ∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
        s.eval x.length < complexity Boolean.interpretation (single f) := by
    by_contra! hall
    let s_fn : List Bool → ℕ := fun x => s.eval x.length
    let K : List Bool → ℕ := fun x => Boolean.certLength (r_v x) (s_fn x)
    let L_pad : List Bool → ℕ := fun x => K x + q x + 1
    let Ψ : List Bool × ℕ → Bool := fun p =>
      (List.range p.2).any fun j =>
        let Q := certificateQuery D s_fn (p.1, BitString.lowBits (K p.1) j)
        (List.range p.2).all fun i =>
          !decide (i < 2 ^ q p.1) ||
            !(Q.2.eval Boolean.interpretation
              (BitString.ofList Q.1 (BitString.lowBits (q p.1) i)) 0)
    have hs_pt : ComputableInPolyTime s_fn encBits encUnary :=
      (ComputableInPolyTime.unary_eval s).comp ComputableInPolyTime.length_bits
    have hK_pt : ComputableInPolyTime K encBits encUnary := by
      unfold K Boolean.certLength; fun_prop
    have hL_pt : ComputableInPolyTime L_pad encBits encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hK_pt hq_pt)
        (ComputableInPolyTime.const 1)
    have hΨ_pt : ComputableInPolyTime Ψ (encProd encBits encUnary) encBool := by
      open ComputableInPolyTime in
      let encP := encProd encBits encUnary
      let encJ := encProd encP encUnary
      let encI := encProd encJ encUnary
      have hQ_pt := computableInPolyTime_certificateQuery hq_pt hr_pt hs_pt hD_pt
      have hlow_j : ComputableInPolyTime
          (fun u : (List Bool × ℕ) × ℕ => BitString.lowBits (K u.1.1) u.2) encJ encBits :=
        bitsLow (hK_pt.comp (fst _ _).fst') (unary_to_binary.comp (snd _ _))
      have hQ_j : ComputableInPolyTime
          (fun u : (List Bool × ℕ) × ℕ =>
            certificateQuery D s_fn (u.1.1, BitString.lowBits (K u.1.1) u.2))
          encJ (Boolean.encCircuit 1) :=
        hQ_pt.comp (((fst _ _).fst').prod hlow_j)
      have hlt_i : ComputableInPolyTime
          (fun v : ((List Bool × ℕ) × ℕ) × ℕ => decide (v.2 < 2 ^ q v.1.1.1)) encI encBool :=
        unary_lt_two_pow' (hq_pt.comp (fst _ _).fst'.fst') (snd _ _)
      have hlow_i : ComputableInPolyTime
          (fun v : ((List Bool × ℕ) × ℕ) × ℕ => BitString.lowBits (q v.1.1.1) v.2) encI encBits :=
        bitsLow (hq_pt.comp (fst _ _).fst'.fst') (unary_to_binary.comp (snd _ _))
      have heval_i : ComputableInPolyTime
          (fun v : ((List Bool × ℕ) × ℕ) × ℕ =>
            (certificateQuery D s_fn (v.1.1.1, BitString.lowBits (K v.1.1.1) v.1.2)).2.eval
              Boolean.interpretation (BitString.ofList _ (BitString.lowBits (q v.1.1.1) v.2)) 0)
          encI encBool :=
        Boolean.computableInPolyTime_evalCircuit (hQ_j.comp (fst _ _)) hlow_i
      have htest_i : ComputableInPolyTime
          (fun v : ((List Bool × ℕ) × ℕ) × ℕ =>
            !decide (v.2 < 2 ^ q v.1.1.1) ||
              !((certificateQuery D s_fn (v.1.1.1, BitString.lowBits (K v.1.1.1) v.1.2)).2.eval
                Boolean.interpretation
                (BitString.ofList _ (BitString.lowBits (q v.1.1.1) v.2)) 0))
          encI encBool :=
        (bool_or' (bool_not.comp hlt_i) (bool_not.comp heval_i)).of_enc_eq fun _ => rfl
      have hall_j := allWithInput
        (test := fun (u : (List Bool × ℕ) × ℕ) (i : ℕ) =>
          !decide (i < 2 ^ q u.1.1) ||
            !((certificateQuery D s_fn (u.1.1, BitString.lowBits (K u.1.1) u.2)).2.eval
              Boolean.interpretation
              (BitString.ofList _ (BitString.lowBits (q u.1.1) i)) 0))
        (range.comp (fst _ _).snd') htest_i
      exact anyWithInput
        (test := fun (p : List Bool × ℕ) (j : ℕ) =>
          let Q := certificateQuery D s_fn (p.1, BitString.lowBits (K p.1) j)
          (List.range p.2).all fun i =>
            !decide (i < 2 ^ q p.1) ||
              !(Q.2.eval Boolean.interpretation
                (BitString.ofList Q.1 (BitString.lowBits (q p.1) i)) 0))
        (range.comp (snd _ _)) hall_j
    have hA_eq : A = {x | Ψ (x, 2 ^ L_pad x) = true} := by
      ext x
      have h2K : 2 ^ K x ≤ 2 ^ L_pad x :=
        Nat.pow_le_pow_right Nat.two_pos (by dsimp only [L_pad]; omega)
      have h2q : 2 ^ q x ≤ 2 ^ L_pad x :=
        Nat.pow_le_pow_right Nat.two_pos (by dsimp only [L_pad]; omega)
      simp only [Set.mem_ofPred_eq, Ψ, List.any_eq_true, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      constructor
      · intro hxA
        obtain ⟨f, hf_sat, hf_le⟩ := hall x hxA
        obtain ⟨W, hW_comp, hW_sz⟩ := complexity_le_iff.1 hf_le
        have hW_sat : (SuccinctVerifier.toCNF (D x)).eval
            (fun y => W.eval Boolean.interpretation y 0) = true := by
          rwa [funext (Circuit.computes_single_iff.1 hW_comp)]
        obtain ⟨w, hw_len, hunsat⟩ :=
          (SuccinctVerifier.exists_not_mem_CircuitSAT_certificateCircuit_iff (D x) (s_fn x)).2
            ⟨W, hW_sz, hW_sat⟩
        refine ⟨BitString.lsbValue w, (BitString.lsbValue_lt w).trans_le (hw_len ▸ h2K),
          fun i _ => ?_⟩
        by_cases hi : i < 2 ^ q x
        · right
          have hlw : BitString.lowBits (K x) (BitString.lsbValue w) = w := by
            dsimp only [K]; rw [← hw_len]; exact BitString.lowBits_lsbValue w
          simp only [certificateQuery, hlw]
          by_contra hne
          have ht : (SuccinctVerifier.certificateCircuit (D x) (s_fn x) w).eval
              Boolean.interpretation (BitString.ofList (q x) (BitString.lowBits (q x) i)) 0 =
              true := Bool.eq_true_of_not_eq_false hne
          exact hunsat ⟨BitString.ofList (q x) (BitString.lowBits (q x) i), ht⟩
        · exact Or.inl (Nat.le_of_not_lt hi)
      · rintro ⟨j, -, hj⟩
        let w := BitString.lowBits (K x) j
        have hw_len : w.length = K x := BitString.length_lowBits (K x) j
        have hunsat : ⟨q x, SuccinctVerifier.certificateCircuit (D x) (s_fn x) w⟩ ∉ CircuitSAT := by
          rintro ⟨idx, hidx⟩
          let i := BitString.lsbValue (List.ofFn idx)
          have hi_lt : i < 2 ^ q x := by
            simpa only [List.length_ofFn] using BitString.lsbValue_lt (List.ofFn idx)
          have hlow : BitString.lowBits (q x) i = List.ofFn idx := by
            simpa only [List.length_ofFn] using BitString.lowBits_lsbValue (List.ofFn idx)
          have hfalse := (hj i (hi_lt.trans_le h2q)).resolve_left (not_le.mpr hi_lt)
          simp only [certificateQuery, hlow, BitString.ofList_ofFn] at hfalse
          exact Bool.false_ne_true (hfalse.symm.trans hidx)
        obtain ⟨W, -, hW_sat⟩ :=
          (SuccinctVerifier.exists_not_mem_CircuitSAT_certificateCircuit_iff (D x) (s_fn x)).1
            ⟨w, hw_len, hunsat⟩
        exact (hA_sat x).2 ⟨_, hW_sat⟩
    exact hA_notEXP (hA_eq ▸ setOf_mem_EXP_of_computableInPolyTime_pad hΨ_pt hL_pt)
  refine ⟨A, q, r_v, D, hA_nexp, hq_pt, hr_pt, hD_pt, hqr, hA_sat, fun s M₀ => ?_⟩
  let S : Finset (List Bool) := (Finset.range M₀).biUnion fun n => (BitString.enumList n).toFinset
  let B_fin : ℕ := S.sup fun x => 2 ^ r_v x * (2 * r_v x + 3) + 1
  obtain ⟨x, hxA, hx_hard⟩ := hfail (s + Polynomial.C B_fin)
  have hx_ge : M₀ ≤ x.length := by
    by_contra! hlt
    obtain ⟨f, hf⟩ := (hA_sat x).1 hxA
    have hxS : x ∈ S := Finset.mem_biUnion.2
      ⟨x.length, Finset.mem_range.2 hlt, List.mem_toFinset.2 (BitString.mem_enumList.2 rfl)⟩
    have hle := (complexity_le_two_pow_mul_add_one f).trans
      (Finset.le_sup (f := fun z => 2 ^ r_v z * (2 * r_v z + 3) + 1) hxS)
    have hgt := hx_hard f hf
    simp only [Polynomial.eval_add, Polynomial.eval_C] at hgt; omega
  refine ⟨x, hxA, hx_ge, fun f hf => ?_⟩
  have hgt := hx_hard f hf
  simp only [Polynomial.eval_add, Polynomial.eval_C] at hgt; omega

private def TableGeneratorFoolsTwelfth (c : ℕ) : Prop :=
  ∀ (n S m : ℕ) (f : BooleanFunction n),
    c * (n + S + m + 1) ^ c < complexity Boolean.interpretation (single f) →
    ∀ test : BooleanFunction m, complexity Boolean.interpretation (single test) ≤ S →
      |(#{z | test (tableGenerator n S m f z) = true} : ℝ) / 2 ^ tableSeedLength n S m -
        #{r | test r = true} / 2 ^ m| < 1 / 12

/-- Tighter `1 / 12`-error fooling for `NisanWigderson.tableGenerator`: since
`tableHardness S m = S + 20 * (m + 1) ^ 3 + 2 > 12 * m`, the same hardness-to-PRG construction
that yields `1 / 6` in `TableGenerator.exists_tableGenerator_fools` achieves error `< 1 / 12`. -/
private theorem exists_tableGenerator_fools_twelfth :
    ∃ c : ℕ, TableGeneratorFoolsTwelfth c := by
  obtain ⟨c0, hc0⟩ := exists_isAverageCaseHard_polyEncode
  refine ⟨c0 * 23 ^ c0 + 3 * c0, fun n S m f hhard test htest => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have e : BitString 0 := fun i => Fin.elim0 i
    have h2 : ∀ r : BitString 0, r = e := fun r => Subsingleton.elim _ _
    simp only [h2]
    generalize tableSeedLength n S 0 = s
    cases test e
    · simp
    · simp [Finset.card_univ]
  have hs2 : 2 ≤ tableHardness S m := by unfold tableHardness; omega
  have hX1 : 1 ≤ n + S + m + 1 := by omega
  have hadd_le : n + tableHardness S m + 1 ≤ 23 * (n + S + m + 1) ^ 3 := by
    have h1 : n + S + m + 1 ≤ (n + S + m + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (m + 1) ^ 3 ≤ (n + S + m + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : 1 ≤ (n + S + m + 1) ^ 3 := Nat.one_le_pow _ _ hX1
    unfold tableHardness; omega
  have hH : c0 * (n + tableHardness S m + 1) ^ c0 <
      complexity Boolean.interpretation (single f) := by
    refine lt_of_le_of_lt ?_ hhard
    calc c0 * (n + tableHardness S m + 1) ^ c0
        ≤ c0 * (23 * (n + S + m + 1) ^ 3) ^ c0 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hadd_le _)
      _ = c0 * 23 ^ c0 * (n + S + m + 1) ^ (3 * c0) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (c0 * 23 ^ c0 + 3 * c0) * (n + S + m + 1) ^ (3 * c0) :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ ≤ (c0 * 23 ^ c0 + 3 * c0) * (n + S + m + 1) ^ (c0 * 23 ^ c0 + 3 * c0) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
  have hf := hc0 n (tableHardness S m) f hs2 hH
  have hm0 : m ≠ 0 := by omega
  have ha1 : 2 ^ (tableLog m - 1) ≤ m := by
    simpa [tableLog] using Nat.pow_log_le_self 2 hm0
  have ha2 : tableLog m - 1 ≤ m := by
    have := Nat.lt_two_pow_self (n := tableLog m - 1); omega
  have hcoef : 2 ^ (tableLog m - 1) * (2 * (tableLog m - 1) + 3) + 1 ≤ m * (2 * m + 3) + 1 := by
    have := Nat.mul_le_mul ha1 (by omega : 2 * (tableLog m - 1) + 3 ≤ 2 * m + 3)
    omega
  have hsum : S + 1 + m * (2 ^ (tableLog m - 1) * (2 * (tableLog m - 1) + 3) + 1) + 1 ≤
      tableHardness S m := by
    have h1 := Nat.mul_le_mul_left m hcoef
    have h2 : m * (m * (2 * m + 3) + 1) ≤ 20 * (m + 1) ^ 3 := by nlinarith [Nat.zero_le (m ^ 3)]
    unfold tableHardness; omega
  have hmε : (m : ℝ) < 1 / 12 * (tableHardness S m : ℕ) := by
    have h1 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : 12 * m < tableHardness S m := by unfold tableHardness; omega
    have h3 : (12 * m : ℝ) < (tableHardness S m : ℕ) := by exact_mod_cast h2
    linarith
  exact abs_card_div_sub_card_div_lt (tableDesign n S m) hf hsum hmε test htest

/-- Check whether literal `j ∈ {0, 1, 2}` decoded in `outBits` (of length `3 * (r + 1)`) is
satisfied by the truth table `w`. -/
private def litSat (r : ℕ) (w outBits : List Bool) (j : ℕ) : Bool :=
  MCSP.tableValue w ((outBits.drop (j * (r + 1))).take r) == outBits.getD (j * (r + 1) + r) false

/-- Check whether the 3-CNF clause decoded from `code` at clause address `idxList` is satisfied by
the truth table `w`. -/
private def clauseSat (code : CircuitCode) (r : ℕ) (w idxList : List Bool) : Bool :=
  let outBits := evalCircuitOutputs code idxList
  litSat r w outBits 0 || litSat r w outBits 1 || litSat r w outBits 2

private theorem clauseSat_ofFn_iff {q r : ℕ} (D : Circuit Boolean.signature q (3 * (r + 1)))
    (w : List Bool) (idx : BitString q) :
    clauseSat D.code r w (List.ofFn idx) = true ↔
      (SuccinctVerifier.clause D idx).eval (MCSP.tableFunction r w) = true := by
  rw [clauseSat, evalCircuitOutputs_code, SuccinctVerifier.eval_clause_eq_true_iff]
  have hlit (j : Fin 3) :
      litSat r w (List.ofFn (D.eval Boolean.interpretation idx)) j.val = true ↔
        MCSP.tableFunction r w
          (fun i => D.eval Boolean.interpretation idx (SuccinctVerifier.addressWire r j i)) =
          D.eval Boolean.interpretation idx (SuccinctVerifier.signWire r j) := by
    simp only [litSat, beq_iff_eq, MCSP.tableFunction]
    have haddr :
        ((List.ofFn (D.eval Boolean.interpretation idx)).drop (j.val * (r + 1))).take r =
          List.ofFn fun i : Fin r =>
            D.eval Boolean.interpretation idx (SuccinctVerifier.addressWire r j i) := by
      refine List.ext_getElem ?_ fun k h₁ h₂ => ?_
      · simp only [List.length_take, List.length_drop, List.length_ofFn]
        have := Nat.mul_le_mul_right (r + 1) j.isLt
        rw [Nat.succ_mul] at this; omega
      · simp only [List.length_ofFn] at h₂
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
          SuccinctVerifier.addressWire]
    have hsign :
        (List.ofFn (D.eval Boolean.interpretation idx)).getD (j.val * (r + 1) + r) false =
          D.eval Boolean.interpretation idx (SuccinctVerifier.signWire r j) := by
      have hlt : j.val * (r + 1) + r < 3 * (r + 1) := (SuccinctVerifier.signWire r j).isLt
      rw [List.getD_ofFn_of_lt _ hlt]; rfl
    rw [haddr, hsign]
  rw [Bool.or_eq_true, Bool.or_eq_true]
  have h0 := hlit ⟨0, by decide⟩
  have h1 := hlit ⟨1, by decide⟩
  have h2 := hlit ⟨2, by decide⟩
  dsimp only at h0 h1 h2
  rw [h0, h1, h2]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨⟨0, by decide⟩, h⟩
    · exact ⟨⟨1, by decide⟩, h⟩
    · exact ⟨⟨2, by decide⟩, h⟩
  · rintro ⟨⟨j, hj⟩, h⟩
    interval_cases j
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

private theorem all_clauseSat_iff {q r : ℕ} (D : Circuit Boolean.signature q (3 * (r + 1)))
    (w : List Bool) :
    (BitString.enumList q).all (clauseSat D.code r w) = true ↔
      (SuccinctVerifier.toCNF D).eval (MCSP.tableFunction r w) = true := by
  rw [SuccinctVerifier.eval_toCNF_eq_true_iff, List.all_eq_true]
  constructor
  · intro h idx
    exact (clauseSat_ofFn_iff D w idx).1 (h _ (BitString.mem_enumList.2 List.length_ofFn))
  · intro h z hz
    have hlen := BitString.mem_enumList.1 hz
    have hof : List.ofFn (BitString.ofList q z) = z := BitString.ofFn_ofList hlen
    rw [← hof]
    exact (clauseSat_ofFn_iff D w _).2 (h _)

private theorem polyBounded_two_pow_min_of_bound {α : Type} {enc : α ↪ List Bool}
    {cap bound : α → ℕ} (hbound : ComputableInPolyTime bound enc encUnary)
    (hcap_le : ∀ p, 2 ^ cap p ≤ bound p) (f : α → ℕ) :
    PolyBounded (fun p => (enc p).length) (fun p => 2 ^ min (f p) (cap p)) := by
  obtain ⟨t, _, ht, _, hts⟩ := hbound
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 ht
  refine PolyBounded.of_forall_le c d fun p => ?_
  have h1 : 2 ^ min (f p) (cap p) ≤ 2 ^ cap p :=
    Nat.pow_le_pow_right Nat.two_pos (min_le_right _ _)
  have h2 : bound p ≤ t (enc p).length := by
    simpa only [encUnary_apply, List.length_replicate] using hts.length_le p
  exact (h1.trans (hcap_le p)).trans (h2.trans (hcd (enc p).length))

private def cnfCheckCore (q_D r_D : List Bool → ℕ)
    (D : ∀ x, Circuit Boolean.signature (q_D x) (3 * (r_D x + 1)))
    (x tbl : List Bool) (cap : ℕ) : Bool :=
  (BitString.enumList (min (q_D x) cap)).all (clauseSat (D x).code (r_D x) tbl)

private theorem computableInPolyTime_cnfCheckCore {α : Type} {enc : α ↪ List Bool}
    {q_D r_D : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q_D x) (3 * (r_D x + 1)))
    (hq : ComputableInPolyTime q_D encBits encUnary)
    (hr : ComputableInPolyTime r_D encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    {inst tbl : α → List Bool} {cap bound : α → ℕ}
    (hinst : ComputableInPolyTime inst enc encBits)
    (htbl : ComputableInPolyTime tbl enc encBits)
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hbound : ComputableInPolyTime bound enc encUnary)
    (hcap_le : ∀ p, 2 ^ cap p ≤ bound p) :
    ComputableInPolyTime (fun p => cnfCheckCore q_D r_D D (inst p) (tbl p) (cap p))
      enc encBool := by
  open ComputableInPolyTime in
  have hq' := unary_min' (hq.comp hinst) hcap
  have hlist := bitsEnumList_of_polyBounded hq'
    (polyBounded_two_pow_min_of_bound hbound hcap_le fun p => q_D (inst p))
  have htest : ComputableInPolyTime
      (fun p : α × List Bool => clauseSat (D (inst p.1)).code (r_D (inst p.1)) (tbl p.1) p.2)
      (encProd enc encBits) encBool := by
    let encQ := encProd enc encBits
    have hinp : ComputableInPolyTime (fun p : α × List Bool => p.1) encQ enc := fst _ _
    have hxQ := hinst.comp hinp
    have hwQ := htbl.comp hinp
    have hrQ := hr.comp hxQ
    have hout := computableInPolyTime_evalCircuitOutputs (hD.comp hxQ) (snd _ _)
    have hlit (j : ℕ) : ComputableInPolyTime
        (fun p : α × List Bool =>
          litSat (r_D (inst p.1)) (tbl p.1) (evalCircuitOutputs (D (inst p.1)).code p.2) j)
        encQ encBool := by
      unfold litSat
      have hoff := unary_mul' (const j) (unary_add' hrQ (const 1))
      have haddr := bitsTakeWithInput (bitsDropWithInput hout hoff) hrQ
      have hval := MCSP.computableInPolyTime_tableValue.comp (hwQ.prod haddr)
      have hsign := bitsGetDWithInput hout (unary_add' hoff hrQ) false
      exact hval.beq hsign
    unfold clauseSat
    exact bool_or' (bool_or' (hlit 0) (hlit 1)) (hlit 2)
  unfold cnfCheckCore
  exact allWithInput hlist htest

private abbrev IKWPadIn := NondetCAPPInput Boolean.signature × ℕ

private abbrev encIKWPadIn : IKWPadIn ↪ List Bool :=
  encProd (encNondetCAPPInput Boolean.signature Boolean.encOp) encUnary

/-- Padded polynomial-time STV+NW `CAPP` verifier for `P/poly` given a succinct 3-CNF decoder `D`,
built directly on `NisanWigderson.tableGeneratorList`. -/
private def ikwCappPad (d : ℕ) {q r_v : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1))) (inp : IKWPadIn) : Option ℚ :=
  let m := inp.1.arity
  let x := inp.1.advice
  let c := inp.1.circuit
  let w := inp.1.witness
  let N := Nat.log 2 inp.2
  let S := (m + 1) ^ d
  let ℓ := tableSeedLength (r_v x) S m
  let ℓ' := min ℓ N
  let okPar := decide (q x ≤ N) && decide (r_v x ≤ N) &&
    decide (w.length = 2 ^ min (r_v x) N) && decide (ℓ ≤ N)
  let okCnf := cnfCheckCore q r_v D x w N
  if okPar && okCnf then
    let acc := ((BitString.enumList ℓ').filter fun seed =>
      c.2.eval Boolean.interpretation
        (BitString.ofList c.1 (tableGeneratorList S m w seed)) 0).length
    some ((acc : ℚ) / ((2 ^ ℓ' : ℕ) : ℚ))
  else none

private theorem computableInPolyTime_ikwCappPad (d : ℕ) {q r_v : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1)))
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r_v encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode) :
    ComputableInPolyTime (ikwCappPad d D) encIKWPadIn (encOption encRat) := by
  open ComputableInPolyTime in
  have hP : ComputableInPolyTime (fun inp : IKWPadIn => inp.2) encIKWPadIn encUnary := snd _ _
  have h1 : ComputableInPolyTime (fun inp : IKWPadIn => inp.1) encIKWPadIn
      (encNondetCAPPInput Boolean.signature Boolean.encOp) := fst _ _
  have hm : ComputableInPolyTime (fun inp : IKWPadIn => inp.1.arity) encIKWPadIn encUnary :=
    encNondetCAPPInput_arity_polyTime Boolean.signature Boolean.encOp h1
  have hx : ComputableInPolyTime (fun inp : IKWPadIn => inp.1.advice) encIKWPadIn encBits :=
    encNondetCAPPInput_advice_polyTime Boolean.signature Boolean.encOp h1
  have hc : ComputableInPolyTime (fun inp : IKWPadIn => inp.1.circuit) encIKWPadIn
      (Boolean.encCircuit 1) :=
    encNondetCAPPInput_circuit_polyTime Boolean.signature Boolean.encOp h1
  have hw : ComputableInPolyTime (fun inp : IKWPadIn => inp.1.witness) encIKWPadIn encBits :=
    encNondetCAPPInput_witness_polyTime Boolean.signature Boolean.encOp h1
  have hN : ComputableInPolyTime (fun inp : IKWPadIn => Nat.log 2 inp.2) encIKWPadIn encUnary :=
    binary_log_two.comp (unary_to_binary.comp hP)
  have hcap_le (inp : IKWPadIn) : 2 ^ Nat.log 2 inp.2 ≤ inp.2 + 1 := by
    rcases Nat.eq_zero_or_pos inp.2 with h0 | hpos
    · simp [h0]
    · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _)
  have hbound : ComputableInPolyTime (fun inp : IKWPadIn => inp.2 + 1) encIKWPadIn encUnary :=
    unary_add' hP (const 1)
  have hrX := hr.comp hx
  have hqX := hq.comp hx
  have hS : ComputableInPolyTime (fun inp : IKWPadIn => (inp.1.arity + 1) ^ d) encIKWPadIn
      encUnary := (unary_pow d).comp (unary_add' hm (const 1))
  have hℓ : ComputableInPolyTime
      (fun inp : IKWPadIn => tableSeedLength (r_v inp.1.advice) ((inp.1.arity + 1) ^ d) inp.1.arity)
      encIKWPadIn encUnary :=
    computableInPolyTime_tableSeedLength hrX hS hm
  have hℓ' := unary_min' hℓ hN
  have h2r : ComputableInPolyTime
      (fun inp : IKWPadIn => 2 ^ min (r_v inp.1.advice) (Nat.log 2 inp.2))
      encIKWPadIn encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp (unary_min' hrX hN)) hbound
      fun inp => (Nat.pow_le_pow_right Nat.two_pos (min_le_right _ _)).trans (hcap_le inp)
  have hokPar := bool_and' (bool_and' (bool_and'
    (unary_le' hqX hN) (unary_le' hrX hN)) (decide_eq' (length_bits.comp hw) h2r))
    (unary_le' hℓ hN)
  have hcnf : ComputableInPolyTime
      (fun inp : IKWPadIn => cnfCheckCore q r_v D inp.1.advice inp.1.witness (Nat.log 2 inp.2))
      encIKWPadIn encBool :=
    computableInPolyTime_cnfCheckCore D hq hr hD hx hw hN hbound hcap_le
  have hgen : ComputableInPolyTime
      (fun p : IKWPadIn × List Bool =>
        tableGeneratorList ((p.1.1.arity + 1) ^ d) p.1.1.arity p.1.1.witness p.2)
      (encProd encIKWPadIn encBits) encBits :=
    computableInPolyTime_tableGeneratorList (hS.comp (fst _ _)) (hm.comp (fst _ _))
      (hw.comp (fst _ _)) (snd _ _)
  have heval_raw := Boolean.computableInPolyTime_evalCircuit (hc.comp (fst _ _)) hgen
  have hacc := (length encBits).comp (filterWithInput
    (test := fun inp seed =>
      inp.1.circuit.2.eval Boolean.interpretation
        (BitString.ofList inp.1.circuit.1
          (tableGeneratorList ((inp.1.arity + 1) ^ d) inp.1.arity inp.1.witness seed)) 0)
    (bitsEnumList_of_polyBounded hℓ' (polyBounded_two_pow_min_of_bound hbound hcap_le _))
    heval_raw)
  have hrat := rat_div' (rat_natCast.comp (unary_to_binary.comp hacc))
    (rat_natCast.comp (binary_two_pow.comp hℓ'))
  exact ((bool_and' hokPar hcnf).ite ((optionSome encRat).comp hrat) (const none)).of_enc_eq
    fun inp => congrArg (encOption encRat) (by simp only [ikwCappPad, Function.comp_apply])

/-- Standalone arithmetic threshold for IKW hard-witness parameter domination under
`NisanWigderson.tableSeedLength_le`. -/
private theorem eventually_ikw_params {d c_seed c_r d_r K_pad E M_time : ℕ}
    (hc_seed : 1 ≤ c_seed) (hc_r : 1 ≤ c_r) (hd_r : 1 ≤ d_r) (hK : 1 ≤ K_pad)
    (hE : 2 * d_r + 2 ≤ E) :
    ∀ᶠ k : ℕ in atTop,
      M_time ≤ (k + 2) ^ E ∧
      c_r * (k + 1) ^ d_r ≤ (k + 2) ^ E ∧
      c_seed * (c_r * (k + 1) ^ d_r +
          Nat.log 2 (c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1) + 1) ^ 2 +
        (c_r * (k + 1) ^ d_r + 2) ≤ (k + 2) ^ (2 * d_r + 2) / K_pad := by
  let C_log : ℕ := E * (d + 1) + 4
  let B_all : ℕ := c_r + C_log + 2
  filter_upwards [eventually_ge_atTop (max M_time (K_pad * (c_seed * B_all ^ 2 + c_r + 4) + 16))]
    with k hk
  have hk_big : K_pad * (c_seed * B_all ^ 2 + c_r + 4) + 16 ≤ k := (le_max_right _ _).trans hk
  have hk2 : k + 2 ≤ (k + 2) ^ E := Nat.le_self_pow (by omega) _
  have hpow_d : k + 2 ≤ (k + 2) ^ d_r := Nat.le_self_pow (by omega) _
  have hpow_k1 : (k + 1) ^ d_r ≤ (k + 2) ^ d_r := Nat.pow_le_pow_left (by omega) d_r
  have hcr_le : c_r ≤ k + 2 := by
    have := Nat.mul_le_mul hK (show c_r ≤ c_seed * B_all ^ 2 + c_r + 4 by omega)
    omega
  have hcr_m : c_r * (k + 1) ^ d_r ≤ (k + 2) ^ E :=
    ((Nat.mul_le_mul hcr_le hpow_k1).trans_eq (pow_succ' _ _).symm).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hlog_bd : Nat.log 2 (c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1) ≤
      C_log * (k + 2) ^ d_r := by
    have h1 : (k + 2) ^ E ≤ 2 ^ (E * (k + 2)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le E
    have h2' : ((k + 2) ^ E + 1) ^ d ≤ 2 ^ (d * (E * (k + 2)) + d) := by
      have hm1 : (k + 2) ^ E + 1 ≤ 2 * (k + 2) ^ E := by
        have : 1 ≤ (k + 2) ^ E := Nat.one_le_pow _ _ (by omega)
        omega
      calc ((k + 2) ^ E + 1) ^ d ≤ (2 * 2 ^ (E * (k + 2))) ^ d :=
            Nat.pow_le_pow_left (hm1.trans (Nat.mul_le_mul_left 2 h1)) d
        _ = 2 ^ (d * (E * (k + 2)) + d) := by
            rw [mul_pow, ← pow_mul, mul_comm (E * (k + 2)) d, ← pow_add, add_comm]
    have harg : c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1 ≤
        2 ^ ((d + 1) * (E * (k + 2)) + d + 3) := by
      have hbig1 : 2 ^ (E * (k + 2)) ≤ 2 ^ ((d + 1) * (E * (k + 2)) + d) :=
        Nat.pow_le_pow_right Nat.two_pos (by rw [Nat.add_mul, one_mul]; omega)
      have hbig2 : 2 ^ (d * (E * (k + 2)) + d) ≤ 2 ^ ((d + 1) * (E * (k + 2)) + d) :=
        Nat.pow_le_pow_right Nat.two_pos (by rw [Nat.add_mul, one_mul]; omega)
      have hbig3 : 1 ≤ 2 ^ ((d + 1) * (E * (k + 2)) + d) := Nat.one_le_two_pow
      have h8 : 2 ^ ((d + 1) * (E * (k + 2)) + d + 3) =
          8 * 2 ^ ((d + 1) * (E * (k + 2)) + d) := by
        rw [pow_add]
        ring
      omega
    have hlog1 := (Nat.log_mono_right harg).trans_eq (Nat.log_pow Nat.one_lt_two _)
    have hd_le : d + 3 ≤ 4 * (k + 2) := by
      have hB_cs : B_all ≤ c_seed * B_all ^ 2 :=
        (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ hc_seed)
      have hB_k := Nat.mul_le_mul hK (show B_all ≤ c_seed * B_all ^ 2 + c_r + 4 by omega)
      have hB_le : B_all ≤ k := by omega
      have : d + 1 ≤ E * (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [B_all, C_log] at hB_le
      omega
    have hmul_eq : (d + 1) * (E * (k + 2)) + 4 * (k + 2) = C_log * (k + 2) := by
      dsimp only [C_log]
      ring
    exact (show _ ≤ C_log * (k + 2) by omega).trans (Nat.mul_le_mul_left C_log hpow_d)
  refine ⟨((le_max_left _ _).trans hk).trans (by omega), hcr_m, (Nat.le_div_iff_mul_le hK).2 ?_⟩
  have h1p : 1 ≤ (k + 2) ^ d_r := Nat.one_le_pow _ _ (by omega)
  have h1p2 : 1 ≤ (k + 2) ^ (2 * d_r) := Nat.one_le_pow _ _ (by omega)
  have hinner : c_r * (k + 1) ^ d_r +
      Nat.log 2 (c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1) + 1 ≤
      B_all * (k + 2) ^ d_r := by
    have := Nat.mul_le_mul_left c_r hpow_k1
    have hBexp : B_all * (k + 2) ^ d_r =
        c_r * (k + 2) ^ d_r + C_log * (k + 2) ^ d_r + 2 * (k + 2) ^ d_r := by
      dsimp only [B_all]
      ring
    omega
  have hsq : (c_r * (k + 1) ^ d_r +
      Nat.log 2 (c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1) + 1) ^ 2 ≤
      B_all ^ 2 * (k + 2) ^ (2 * d_r) :=
    (Nat.pow_le_pow_left hinner 2).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm d_r 2])
  have hsum : c_seed * (c_r * (k + 1) ^ d_r +
      Nat.log 2 (c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1) + 1) ^ 2 +
      (c_r * (k + 1) ^ d_r + 2) ≤
      (c_seed * B_all ^ 2 + c_r + 4) * (k + 2) ^ (2 * d_r) := by
    have hA := Nat.mul_le_mul_left c_seed hsq
    have hB : c_r * (k + 1) ^ d_r ≤ c_r * (k + 2) ^ (2 * d_r) :=
      Nat.mul_le_mul_left c_r (hpow_k1.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    have hr : (c_seed * B_all ^ 2 + c_r + 4) * (k + 2) ^ (2 * d_r) =
        c_seed * (B_all ^ 2 * (k + 2) ^ (2 * d_r)) + c_r * (k + 2) ^ (2 * d_r) +
          4 * (k + 2) ^ (2 * d_r) := by ring
    omega
  have hbig : K_pad * (c_seed * B_all ^ 2 + c_r + 4) ≤ (k + 2) ^ 2 := by
    have : k + 2 ≤ (k + 2) ^ 2 := Nat.le_self_pow (by decide) _
    omega
  calc _ ≤ (K_pad * (c_seed * B_all ^ 2 + c_r + 4)) * (k + 2) ^ (2 * d_r) := by
        rw [mul_comm, mul_assoc]
        exact Nat.mul_le_mul_left K_pad hsum
    _ ≤ (k + 2) ^ 2 * (k + 2) ^ (2 * d_r) := Nat.mul_le_mul_right _ hbig
    _ = (k + 2) ^ (2 * d_r + 2) := by rw [← pow_add, Nat.add_comm 2 (2 * d_r)]

/-- Standalone padding-threshold lemma for `hasIOSubexpNondetCAPP_PPoly`. -/
private theorem eventually_ikw_plen {r C_cap d_cap C_pad D_p K_pad : ℕ}
    {P_len : ℕ → ℕ} (hP_pb : PolynomiallyBounded P_len)
    (hr0 : r ≠ 0) (hK4 : 4 ≤ K_pad) :
    ∀ᶠ m : ℕ in atTop,
      C_cap * (m + 1) ^ d_cap + P_len m + (C_pad + 1) * 8 ^ D_p ≤
        2 ^ (Nat.nthRoot r m / K_pad) ∧
      2 ^ (Nat.nthRoot r m / K_pad + 1) * (Nat.nthRoot r m + 2) ≤ 2 ^ Nat.nthRoot r m := by
  have h1 := (QuasipolynomiallyBounded.of_polynomiallyBounded (f := fun m =>
    (2 * (C_cap * (m + 1) ^ d_cap + P_len m + (C_pad + 1) * 8 ^ D_p)) ^ K_pad)
    (by fun_prop)).eventually_le_two_pow_nthRoot (Nat.pos_of_ne_zero hr0)
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.1
    (PolynomiallyBounded.eventually_lt_two_pow (f := fun a => 2 * a + 4) (by fun_prop))
  filter_upwards [h1, eventually_ge_atTop ((2 * A₀ + 8) ^ r)] with m hm hmA
  have hnr_ge : 2 * A₀ + 8 ≤ Nat.nthRoot r m := (Nat.le_nthRoot_iff hr0).2 hmA
  constructor
  · have hdiv_up : Nat.nthRoot r m ≤ K_pad * (Nat.nthRoot r m / K_pad + 1) := by
      have := Nat.div_add_mod (Nat.nthRoot r m) K_pad
      have := Nat.mod_lt (Nat.nthRoot r m) (by omega : 0 < K_pad)
      rw [mul_add, mul_one]
      omega
    have hpow := hm.trans ((Nat.pow_le_pow_right Nat.two_pos hdiv_up).trans_eq
      (by rw [mul_comm, pow_mul, pow_succ']))
    have h2le := (Nat.pow_le_pow_iff_left (by omega : K_pad ≠ 0)).1 hpow
    omega
  · have hq : Nat.nthRoot r m / K_pad + 1 + Nat.nthRoot r m / 2 ≤ Nat.nthRoot r m := by
      have := Nat.div_le_div_left (a := Nat.nthRoot r m) hK4 (by decide : 0 < 4)
      omega
    have hlog_nr : Nat.nthRoot r m + 2 ≤ 2 ^ (Nat.nthRoot r m / 2) := by
      have := hA₀ (Nat.nthRoot r m / 2) (by omega)
      omega
    exact ((Nat.mul_le_mul_left _ hlog_nr).trans_eq (pow_add 2 _ _).symm).trans
      (Nat.pow_le_pow_right Nat.two_pos hq)

private theorem count_filter_enumList_eq_card_filter {ℓ : ℕ}
    (p : List Bool → Bool) (q : BitString ℓ → Bool)
    (hpq : ∀ z : BitString ℓ, p (List.ofFn z) = q z) :
    ((BitString.enumList ℓ).filter p).length = #{z : BitString ℓ | q z = true} := by
  have hnodup : (BitString.enumList ℓ).Nodup := BitString.nodup_enumList ℓ
  rw [← List.toFinset_card_of_nodup (hnodup.filter p)]
  refine Finset.card_bij (fun s _ => BitString.ofList ℓ s) ?_ ?_ ?_
  · intro s hs
    simp only [List.mem_toFinset, List.mem_filter, BitString.mem_enumList] at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hpq (BitString.ofList ℓ s), BitString.ofFn_ofList hs.1]
    exact hs.2
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [List.mem_toFinset, List.mem_filter, BitString.mem_enumList] at hs₁ hs₂
    rw [← BitString.ofFn_ofList hs₁.1, ← BitString.ofFn_ofList hs₂.1, heq]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨List.ofFn z, ?_, BitString.ofList_ofFn z⟩
    simp only [List.mem_toFinset, List.mem_filter, BitString.mem_enumList,
      List.length_ofFn, true_and, hpq z, hz]

/-- Standalone completeness and soundness helper for `ikwCappPad` on a hard succinct 3-CNF
instance `x` and bounded-size De Morgan circuit `c`. -/
private theorem ikwCappPad_complete_and_sound {d m N c_G : ℕ}
    (hfool_G : TableGeneratorFoolsTwelfth c_G)
    {q r_v : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1)))
    (x : List Bool) (c : Circuit Boolean.signature m 1) (hc : c.size ≤ (m + 1) ^ d)
    (hhard : ∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
      c_G * (r_v x + (m + 1) ^ d + m + 1) ^ c_G <
        complexity Boolean.interpretation (single f))
    (hq_N : q x ≤ N) (hr_N : r_v x ≤ N)
    (hℓ_N : tableSeedLength (r_v x) ((m + 1) ^ d) m ≤ N) :
    (∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
      (ikwCappPad d D (⟨m, x, ⟨m, c⟩, List.ofFn (MCSP.truthTable (r_v x) f)⟩, 2 ^ N)).isSome) ∧
    (∀ w : List Bool, ∀ μ : ℚ,
      ikwCappPad d D (⟨m, x, ⟨m, c⟩, w⟩, 2 ^ N) = some μ →
        |μ - (c.satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12) := by
  have hP_log : Nat.log 2 (2 ^ N) = N := Nat.log_pow Nat.one_lt_two N
  have hpar_eq (w : List Bool) :
      ikwCappPad d D (⟨m, x, ⟨m, c⟩, w⟩, 2 ^ N) =
        if w.length = 2 ^ r_v x ∧
            (BitString.enumList (q x)).all (clauseSat (D x).code (r_v x) w) = true then
          let acc := ((BitString.enumList (tableSeedLength (r_v x) ((m + 1) ^ d) m)).filter
            fun seed => c.eval Boolean.interpretation
              (BitString.ofList m (tableGeneratorList ((m + 1) ^ d) m w seed)) 0).length
          some ((acc : ℚ) / ((2 ^ tableSeedLength (r_v x) ((m + 1) ^ d) m : ℕ) : ℚ))
        else none := by
    unfold ikwCappPad cnfCheckCore
    dsimp only
    rw [hP_log]
    simp only [hq_N, hr_N, hℓ_N, decide_true, Bool.true_and, Bool.and_true,
      min_eq_left hq_N, min_eq_left hr_N, min_eq_left hℓ_N, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro f hf_sat
    rw [hpar_eq]
    have hlen : (List.ofFn (MCSP.truthTable (r_v x) f)).length = 2 ^ r_v x := List.length_ofFn
    have hcnf : (BitString.enumList (q x)).all
        (clauseSat (D x).code (r_v x) (List.ofFn (MCSP.truthTable (r_v x) f))) = true :=
      (all_clauseSat_iff (D x) _).2 (by rwa [MCSP.tableFunction_ofFn_truthTable])
    rw [ite_eq_left ⟨hlen, hcnf⟩]; rfl
  · intro w μ hμ
    rw [hpar_eq] at hμ
    clear hpar_eq
    by_cases hcond : w.length = 2 ^ r_v x ∧
        (BitString.enumList (q x)).all (clauseSat (D x).code (r_v x) w) = true
    · rw [ite_eq_left hcond] at hμ
      obtain rfl := Option.some.inj hμ
      have hsat_w : (SuccinctVerifier.toCNF (D x)).eval (MCSP.tableFunction (r_v x) w) = true :=
        (all_clauseSat_iff (D x) w).1 hcond.2
      have htest : complexity Boolean.interpretation
          (single fun r_bits : BitString m => c.eval Boolean.interpretation r_bits 0) ≤
          (m + 1) ^ d :=
        (complexity_le_of_computes c fun _ => funext fun o => by
          rw [Subsingleton.elim o 0]; rfl).trans hc
      have hfoil := hfool_G (r_v x) ((m + 1) ^ d) m (MCSP.tableFunction (r_v x) w)
        (hhard _ hsat_w) (fun r_bits => c.eval Boolean.interpretation r_bits 0) htest
      rw [count_filter_enumList_eq_card_filter _
        (fun z : BitString (tableSeedLength (r_v x) ((m + 1) ^ d) m) =>
          c.eval Boolean.interpretation
            (tableGenerator (r_v x) ((m + 1) ^ d) m (MCSP.tableFunction (r_v x) w) z) 0)
        fun z => by
          rw [tableGeneratorList_eq ((m + 1) ^ d) m w hcond.1 z, BitString.ofList_ofFn]]
      have hfoil' :
          |(((#{z : BitString (tableSeedLength (r_v x) ((m + 1) ^ d) m) |
            c.eval Boolean.interpretation
              (tableGenerator (r_v x) ((m + 1) ^ d) m (MCSP.tableFunction (r_v x) w) z) 0 =
              true} : ℚ) / ((2 ^ tableSeedLength (r_v x) ((m + 1) ^ d) m : ℕ) : ℚ) -
            (c.satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ m) : ℝ)| ≤ (1 / 12 : ℝ) := by
        push_cast; exact hfoil.le
      exact Rat.cast_le (K := ℝ).1 (by
        simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
          Rat.cast_ofNat, Rat.cast_one] using hfoil')
    · rw [ite_eq_right hcond] at hμ; cases hμ

/-- **IKW hard-witness `NondetCAPP` necessity branch**: if `EXP ⊆ P/poly` and `NEXP ⊄ P/poly`,
then `P/poly` admits infinitely-often subexponential nondeterministic `CAPP` with `≤ m^{1/r}`
bits of advice. -/
private theorem hasIOSubexpNondetCAPP_PPoly_of_EXP_subset_PPoly_of_not_NEXP_subset_PPoly
    (hEXP : EXP encBits ⊆ PPolyOn encBits) (hNEXP : ¬ (NEXP encBits ⊆ PPolyOn encBits)) :
    HasIOSubexpNondetCAPPForPPoly := by
  classical
  obtain ⟨A, q, r_v, D, _, hq_pt, hr_pt, hD_pt, hqr, hA_sat, hHard⟩ :=
    exists_hard_succinctDecoder_of_EXP_subset_PPoly_of_not_NEXP_subset_PPoly hEXP hNEXP
  obtain ⟨c_G, hfool_G⟩ := exists_tableGenerator_fools_twelfth
  obtain ⟨c_seed0, hc_seed0⟩ := tableSeedLength_le
  let c_seed := max c_seed0 1
  have hc_seed (n S m : ℕ) :
      tableSeedLength n S m ≤ c_seed * (n + Nat.log 2 (n + S + m + 1) + 1) ^ 2 :=
    (hc_seed0 n S m).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  obtain ⟨c_r0, d_r0, hcr0⟩ := hr_pt.polyBounded.exists_le
  let c_r := max c_r0 1
  let d_r := max d_r0 1
  have hcr (x : List Bool) : r_v x ≤ c_r * (x.length + 1) ^ d_r :=
    (hcr0 x).trans (Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
  intro d r hr
  have hr0 : r ≠ 0 := by omega
  obtain ⟨E_c, hEc_pb, hEc⟩ := Boolean.exists_polynomiallyBounded_length_encCircuit 1
    (q := id) (g := fun m => (m + 1) ^ d) (by fun_prop) (by fun_prop)
  obtain ⟨T_pad, S_pad, hT_pb, hS_pb, hpadO⟩ :=
    (computableInPolyTime_ikwCappPad d D hq_pt hr_pt hD_pt).exists_computableInO
  obtain ⟨C_pad, D_pad, hC_pad⟩ := hT_pb.exists_le
  obtain ⟨C_sp, D_sp, hC_sp⟩ := hS_pb.exists_le
  let D_p := max (max D_pad D_sp) 2
  let K_pad := 2 * D_p + 4
  let cap_exp (m : ℕ) : ℕ := Nat.nthRoot r m / K_pad
  have hcap_pt : ComputableInPolyTime cap_exp encUnary encUnary := by
    open ComputableInPolyTime in
    exact (unary_div_const K_pad).comp (binary_to_unary_bounded
      (binary_nthRoot' (const r) unary_to_binary) id' fun _ =>
      (Nat.le_self_pow hr0 _).trans (Nat.pow_nthRoot_le (Or.inl hr0)))
  obtain ⟨T_cap, S_cap, hTcap_pb, _, hcapO⟩ := hcap_pt.exists_computableInO
  obtain ⟨C_cap, d_cap, hCcap⟩ := hTcap_pb.exists_le
  let encIn := encNondetCAPPInput Boolean.signature Boolean.encOp
  have hAr := encNondetCAPPInput_arity_inO Boolean.signature Boolean.encOp
  have hAd := encNondetCAPPInput_advice_inO Boolean.signature Boolean.encOp
  have hCi := encNondetCAPPInput_circuit_inO Boolean.signature Boolean.encOp
  have hWi := encNondetCAPPInput_witness_inO Boolean.signature Boolean.encOp
  have hPuO := ComputableInO.unary_two_pow.comp (hcapO.comp hAr)
  have hwTruncO := ComputableInDegree.listToBits.inO_one.comp_linear
    (ComputableInO.take' (ComputableInDegree.bitsToList.inO_one.comp_linear hWi) hPuO)
  have hVO := hpadO.comp
    ((encNondetCAPPInput_mk_inO Boolean.signature Boolean.encOp hAr hAd hCi hwTruncO).prod hPuO)
  let E : ℕ := r * (2 * d_r + 2) + 1
  let P_len (m : ℕ) : ℕ := 12 * m + 2 * E_c m + 32
  have hPlen_pb : PolynomiallyBounded P_len := by
    dsimp only [P_len]
    fun_prop
  obtain ⟨M_time, hM_time⟩ := eventually_atTop.1 (eventually_ikw_plen
    (C_cap := C_cap) (d_cap := d_cap) (C_pad := C_pad) (D_p := D_p) (K_pad := K_pad)
    hPlen_pb hr0 (by dsimp only [K_pad, D_p]; omega))
  obtain ⟨M_big, hM_big⟩ := eventually_atTop.1 (eventually_ikw_params
    (d := d) (c_seed := c_seed) (c_r := c_r) (d_r := d_r) (K_pad := K_pad) (E := E)
    (M_time := M_time) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    (by dsimp only [K_pad]; omega) (by dsimp only [E]; nlinarith))
  let P_m : Polynomial ℕ := (Polynomial.X + 2) ^ E + 1
  let s_star : Polynomial ℕ := Polynomial.C c_G * (Polynomial.C 4 * P_m ^ (max d 1)) ^ c_G
  let goodX (m : ℕ) : Prop :=
    ∃ x ∈ A, m = (x.length + 2) ^ E ∧ M_big ≤ x.length ∧
      ∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
        s_star.eval x.length < complexity Boolean.interpretation (single f)
  let α (m : ℕ) : List Bool := if h : goodX m then Classical.choose h else []
  have hα_len (m : ℕ) : (α m).length ≤ Nat.nthRoot r m := by
    dsimp only [α]
    split_ifs with h
    · obtain ⟨_, hm_eq, _, _⟩ := Classical.choose_spec h
      refine (Nat.le_nthRoot_iff hr0).2 ?_
      exact ((Nat.pow_le_pow_left (by omega) r).trans
        (Nat.pow_le_pow_right (by omega) (by dsimp only [E]; nlinarith))).trans_eq hm_eq.symm
    · simp
  refine ⟨_, _, _, α, 40, hVO, hα_len, frequently_atTop.2 fun M₀ => ?_⟩
  obtain ⟨x₀, hx₀A, hx₀_ge, hx₀_hard⟩ := hHard s_star (max M₀ M_big)
  let m := (x₀.length + 2) ^ E
  have hm_ge : M₀ ≤ m := ((le_max_left _ _).trans hx₀_ge).trans
    ((by omega : x₀.length ≤ x₀.length + 2).trans (Nat.le_self_pow (by dsimp only [E]; omega) _))
  have hgm : goodX m := ⟨x₀, hx₀A, rfl, (le_max_right _ _).trans hx₀_ge, hx₀_hard⟩
  refine ⟨m, hm_ge, fun c hc => ?_⟩
  set x := Classical.choose hgm
  obtain ⟨hxA, hm_eq, hx_big, hx_hard⟩ := Classical.choose_spec hgm
  have hαm : α m = x := dite_eq_left hgm
  obtain ⟨hm_time, hrx_m, hparam_div⟩ := hM_big x.length hx_big
  rw [← hm_eq] at hm_time hrx_m
  have hnr_ge : (x.length + 2) ^ (2 * d_r + 2) ≤ Nat.nthRoot r m :=
    (Nat.le_nthRoot_iff hr0).2 (by
      rw [hm_eq, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by dsimp only [E]; nlinarith))
  set N := cap_exp m with hN_def
  have hrx_le : r_v x ≤ c_r * (x.length + 1) ^ d_r := hcr x
  have hseed_le : tableSeedLength (r_v x) ((m + 1) ^ d) m ≤
      c_seed * (c_r * (x.length + 1) ^ d_r +
        Nat.log 2 (c_r * (x.length + 1) ^ d_r + ((x.length + 2) ^ E + 1) ^ d +
          (x.length + 2) ^ E + 1) + 1) ^ 2 :=
    (hc_seed (r_v x) ((m + 1) ^ d) m).trans (by rw [hm_eq]; gcongr)
  have hparam_N : c_seed * (c_r * (x.length + 1) ^ d_r +
      Nat.log 2 (c_r * (x.length + 1) ^ d_r + ((x.length + 2) ^ E + 1) ^ d +
        (x.length + 2) ^ E + 1) + 1) ^ 2 + (c_r * (x.length + 1) ^ d_r + 2) ≤ N :=
    hparam_div.trans (Nat.div_le_div_right hnr_ge)
  have hq_N : q x ≤ N := by
    have := hqr x
    omega
  have hr_N : r_v x ≤ N := by omega
  have hℓ_N : tableSeedLength (r_v x) ((m + 1) ^ d) m ≤ N := by omega
  have hhard_le : c_G * (r_v x + (m + 1) ^ d + m + 1) ^ c_G ≤ s_star.eval x.length := by
    have hpm : P_m.eval x.length = m + 1 := by
      simp only [P_m, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      rw [← hm_eq]
    have hbase : r_v x + (m + 1) ^ d + m + 1 ≤ 4 * (m + 1) ^ (max d 1) := by
      have h1 : m + 1 ≤ (m + 1) ^ (max d 1) := Nat.le_self_pow (by omega) _
      have h2 : (m + 1) ^ d ≤ (m + 1) ^ (max d 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left _ _)
      have h3 : r_v x ≤ m := hrx_le.trans hrx_m
      omega
    simp only [s_star, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, hpm]
    exact Nat.mul_le_mul_left c_G (Nat.pow_le_pow_left hbase c_G)
  obtain ⟨hComp, hSound⟩ := ikwCappPad_complete_and_sound hfool_G D x c hc
    (fun f hf => hhard_le.trans_lt (hx_hard f hf)) hq_N hr_N hℓ_N
  constructor
  · obtain ⟨f, hf_sat⟩ := (hA_sat x).1 hxA
    let π := List.ofFn (MCSP.truthTable (r_v x) f)
    have hπ_cap : π.length ≤ 2 ^ N := List.length_ofFn ▸ Nat.pow_le_pow_right Nat.two_pos hr_N
    refine ⟨π, hπ_cap.trans (Nat.pow_le_pow_right Nat.two_pos (Nat.div_le_self _ _)), ?_⟩
    dsimp only [Function.comp_apply]
    rw [hαm, List.take_of_length_le hπ_cap]
    exact hComp f hf_sat
  · intro π hπ
    refine ⟨?_, fun μ hμ => hSound (π.take (2 ^ N)) μ (by rwa [hαm] at hμ)⟩
    obtain ⟨hPlen_bd, h2q_bd⟩ := hM_time m hm_time
    have hN_eq : Nat.nthRoot r m / K_pad = N := hN_def.symm
    rw [hN_eq] at hPlen_bd h2q_bd
    have hclen : (Boolean.encCircuit 1 ⟨m, c⟩).length ≤ E_c m := hEc m ⟨m, c⟩ le_rfl hc
    have hα_m : (α m).length ≤ m :=
      (hα_len m).trans ((Nat.le_self_pow hr0 _).trans (Nat.pow_nthRoot_le (Or.inl hr0)))
    have hinp_bd (w : List Bool) : (encIn ⟨m, α m, ⟨m, c⟩, w⟩).length ≤ P_len m + w.length := by
      rw [encNondetCAPPInput_apply]
      simp only [encNondetCAPPInputFields, length_encProd, encUnary_apply, encBits_apply,
        List.length_replicate]
      dsimp only [Boolean.encCircuit] at hclen
      dsimp only [P_len]
      omega
    have hinp_le := (hinp_bd π).trans (Nat.add_le_add_left hπ _)
    have htrunc_le : (encIKWPadIn (⟨m, α m, ⟨m, c⟩, π.take (2 ^ N)⟩, 2 ^ N)).length + 1 ≤
        8 * 2 ^ N := by
      have ht := List.length_take_le (2 ^ N) π
      have hsub := hinp_bd (π.take (2 ^ N))
      have h1n : 1 ≤ 2 ^ N := Nat.one_le_two_pow
      simp only [encIKWPadIn, length_encProd, encUnary_apply, List.length_replicate]
      dsimp only [encIn] at hsub
      omega
    have hTpad_le : T_pad (⟨m, α m, ⟨m, c⟩, π.take (2 ^ N)⟩, 2 ^ N) ≤ 2 ^ Nat.nthRoot r m := by
      have hDle : D_pad ≤ D_p := (le_max_left _ _).trans (le_max_left _ _)
      have h2 : (8 * 2 ^ N) ^ D_pad ≤ 8 ^ D_p * 2 ^ (D_p * N) := by
        rw [mul_pow, ← pow_mul, mul_comm N D_pad]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hDle)
          (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right N hDle))
      have hC8 : C_pad * 8 ^ D_p ≤ 2 ^ N :=
        (Nat.mul_le_mul_right _ (Nat.le_add_right C_pad 1)).trans (by omega)
      have hDN : N + D_p * N ≤ Nat.nthRoot r m := by
        have hmul : K_pad * N ≤ Nat.nthRoot r m := hN_eq ▸ Nat.mul_div_le _ _
        have : (1 + D_p) * N ≤ K_pad * N :=
          Nat.mul_le_mul_right N (by dsimp only [K_pad]; omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      calc T_pad _ ≤ C_pad * (8 * 2 ^ N) ^ D_pad :=
            (hC_pad _).trans (Nat.mul_le_mul_left C_pad (Nat.pow_le_pow_left htrunc_le D_pad))
        _ ≤ (C_pad * 8 ^ D_p) * 2 ^ (D_p * N) :=
            (Nat.mul_le_mul_left C_pad h2).trans_eq (mul_assoc _ _ _).symm
        _ ≤ 2 ^ N * 2 ^ (D_p * N) := Nat.mul_le_mul_right _ hC8
        _ = 2 ^ (N + D_p * N) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ Nat.nthRoot r m := Nat.pow_le_pow_right Nat.two_pos hDN
    have hTcap_le : T_cap m ≤ 2 ^ N := by
      have := hCcap m
      simp only [encUnary_apply, List.length_replicate] at this
      omega
    have h2N_le : 2 ^ N ≤ 2 ^ Nat.nthRoot r m :=
      Nat.pow_le_pow_right Nat.two_pos (hN_eq ▸ Nat.div_le_self _ _)
    have he_le : (N + 1) * 2 ^ N ≤ 2 ^ Nat.nthRoot r m := by
      have h1 : N + 1 ≤ Nat.nthRoot r m + 2 := by
        have := Nat.div_le_self (Nat.nthRoot r m) K_pad
        rw [hN_eq] at this
        omega
      rw [mul_comm]
      exact (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ N)) h1).trans h2q_bd
    have hbl_le : (encList encBool π).length = 3 * π.length := by
      simp only [length_encList, encBool_apply, List.length_singleton, List.map_const',
        List.sum_replicate, smul_eq_mul]
      ring
    dsimp only [Function.comp_apply]
    rw [← hN_def]
    dsimp only [encIn] at hinp_le
    simp only [length_encProd, encUnary_apply, List.length_replicate, hbl_le]
    have hPlen_2 : P_len m ≤ 2 ^ Nat.nthRoot r m := (by omega : P_len m ≤ 2 ^ N).trans h2N_le
    omega

end IKWNondetCAPP

/-! ### 5. Headline Group B: Exact Two-Way `NEXP ⊄ 𝒞 ↔ i.o.-NSUBEXP-sv CAPP_𝒞` Equivalences -/

section ExactEquivalences

/-- **Exact two-way `NEXP ⊄ P/poly` equivalence** ([ImpagliazzoKabanetsWigderson2002];
[Williams2016]): `NEXP` fails to have polynomial-size Boolean circuits if and only if `P/poly`
admits infinitely-often subexponential single-valued nondeterministic `±1/12`-`CAPP` with
`≤ m^{1/r}` bits of advice. -/
theorem not_NEXP_subset_PPoly_iff_ioSubexpNondetCAPP :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ↔
      HasIOSubexpNondetCAPPForPPoly := by
  constructor
  · rintro ⟨L, hL, hnotL⟩
    have hNEXP : ¬ (NEXP encBits ⊆ PPolyOn encBits) := fun hsub =>
      hnotL (mem_PPolyOn_encBits_iff.mp (hsub hL))
    by_cases hEXP : EXP encBits ⊆ PPolyOn encBits
    · exact hasIOSubexpNondetCAPP_PPoly_of_EXP_subset_PPoly_of_not_NEXP_subset_PPoly hEXP hNEXP
    · have hnotEXP : ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ PPoly) :=
        fun h => hEXP fun L hL => mem_PPolyOn_encBits_iff.mpr (h L hL)
      exact (hasIOSubexpDetCAPP_PPoly_of_not_EXP_subset_PPoly hnotEXP).toNondet
  · exact exists_mem_NEXP_notMem_PPoly_of_ioSubexpNondetCAPP

/-- **Exact two-way `NEXP ⊄ TC⁰` equivalence** ([Williams2016]): `NEXP` fails to lie in `TC⁰` if
and only if Muroga-normalized `TC⁰` circuits admit infinitely-often subexponential single-valued
nondeterministic `±1/12`-`CAPP` with `≤ m^{1/r}` bits of advice. -/
theorem not_NEXP_subset_TC0_iff_ioSubexpNondetCAPP :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0) ↔
      HasIOSubexpNondetCAPPForTC0 := by
  constructor
  · rintro ⟨L, hL, hnotL⟩
    by_cases hPPoly : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly
    · have hnotEXP : ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ TC0) :=
        fun h => hnotL (h L ((NEXP_eq_EXP_of_NEXP_subset_PPoly hPPoly encBits).subset hL))
      exact (hasIOSubexpDetCAPP_TC0_of_not_EXP_subset_TC0 hnotEXP).toNondet
    · push Not at hPPoly
      exact hasIOSubexpNondetCAPP_TC0_of_PPoly
        (not_NEXP_subset_PPoly_iff_ioSubexpNondetCAPP.1 hPPoly)
  · exact exists_mem_NEXP_notMem_TC0_of_ioSubexpNondetCAPP

/-- **Exact two-way `NEXP ⊄ NCᵏ` equivalence** (`k ≥ 1`, [Williams2016]): `NEXP` fails to lie in
`NCᵏ` if and only if `NCᵏ` circuits admit infinitely-often subexponential single-valued
nondeterministic `±1/12`-`CAPP` with `≤ m^{1/r}` bits of advice. -/
theorem not_NEXP_subset_NC_iff_ioSubexpNondetCAPP {k : ℕ} (hk : 1 ≤ k) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ NC k) ↔
      HasIOSubexpNondetCAPPForNC k := by
  constructor
  · rintro ⟨L, hL, hnotL⟩
    by_cases hPPoly : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly
    · have hnotEXP : ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ NC k) :=
        fun h => hnotL (h L ((NEXP_eq_EXP_of_NEXP_subset_PPoly hPPoly encBits).subset hL))
      exact (hasIOSubexpDetCAPP_NC_of_not_EXP_subset_NC hk hnotEXP).toNondet
    · push Not at hPPoly
      exact hasIOSubexpNondetCAPP_NC_of_PPoly k
        (not_NEXP_subset_PPoly_iff_ioSubexpNondetCAPP.1 hPPoly)
  · exact exists_mem_NEXP_notMem_NC_of_ioSubexpNondetCAPP hk

/-- **Exact two-way `NEXP ⊄ BWBP(5)` equivalence** ([Barrington1989]; [Williams2016]): `NEXP` fails
to lie in polynomial-length width-5 permutation branching programs
(`PolyLength Bool (Equiv.Perm (Fin 5))`) if and only if `NC¹` circuits admit infinitely-often
subexponential nondeterministic `CAPP`. -/
theorem not_NEXP_subset_polyLength_perm_five_iff_ioSubexpNondetCAPP :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧
        L ∉ PolyLength Bool (Equiv.Perm (Fin 5))) ↔
      HasIOSubexpNondetCAPPForNC 1 := by
  rw [← NC_one_eq_polyLength_perm_five]
  exact not_NEXP_subset_NC_iff_ioSubexpNondetCAPP le_rfl

/-- **Exact two-way `NEXP ⊄ NC/poly` (`⋃ k, NC k`) equivalence** ([Williams2016]): `NEXP` fails to
lie in `⋃ k, NC k` if and only if every level `NCᵏ` (`k ≥ 1`) admits infinitely-often
subexponential nondeterministic `CAPP`. -/
theorem not_NEXP_subset_iUnion_NC_iff_forall_ioSubexpNondetCAPP :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ⋃ k, NC k) ↔
      ∀ k : ℕ, 1 ≤ k → HasIOSubexpNondetCAPPForNC k := by
  constructor
  · rintro ⟨L, hL, hnotL⟩ k hk
    exact (not_NEXP_subset_NC_iff_ioSubexpNondetCAPP hk).1
      ⟨L, hL, fun hNC => hnotL (Set.mem_iUnion.2 ⟨k, hNC⟩)⟩
  · intro hCAPP
    by_contra hAll
    push Not at hAll
    have hEval_u : circuitEvalLanguage ∈ ⋃ k, NC k :=
      hAll circuitEvalLanguage
        (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hEval_u
    obtain ⟨cE, sE_raw, hsE_poly, hU⟩ := NC_mono (le_max_left k₀ 1) hk₀
    obtain ⟨CE, dE, hsE_le⟩ := polynomiallyBounded_iff_le.1 hsE_poly
    have hNEXP_NC : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits →
        L ∈ NC (max k₀ 1) := by
      intro L hL
      obtain ⟨kL, hkL⟩ := Set.mem_iUnion.1 (hAll L hL)
      obtain ⟨Cfam, p, hp, hCfam⟩ := mem_PPoly_iff_exists_circuits.1 (NC_subset_PPoly kL hkL)
      let N_bd (n : ℕ) : ℕ := n + 124 * (p n + 1) * (n + p n + 2)
      obtain ⟨eN, heN⟩ := PolynomiallyBounded.exists_clog_le_mul_log
        (by dsimp only [N_bd]; fun_prop : PolynomiallyBounded fun n => N_bd n + 1)
      refine ⟨cE * (eN + 1) ^ max k₀ 1 + 1, fun n => CE * (N_bd n + 1) ^ dE + 2, by fun_prop,
        fun n => ?_⟩
      obtain ⟨hCs, hCc⟩ := hCfam n
      let pref := evalPrefix (Cfam n)
      have hpref : pref.length + n ≤ N_bd n := by
        have h1 := length_evalPrefix_le (Cfam n)
        have hlog : Nat.log 2 (n + (Cfam n).size + 1) + 1 ≤ n + p n + 2 :=
          Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (by omega)) 1
        have h2 := h1.trans (Nat.mul_le_mul_left _ hlog)
        have h3 : 124 * ((Cfam n).size + 1) * (n + p n + 2) ≤ 124 * (p n + 1) * (n + p n + 2) := by
          gcongr
        dsimp only [N_bd, pref]
        omega
      obtain ⟨U, hUc, hUd, hUs⟩ := hU (pref.length + n)
      let C' := Boolean.prefixCircuit pref U
      refine ⟨C', fun x => ?_, ?_, ?_⟩
      · funext o
        rw [Subsingleton.elim o 0, Boolean.eval_prefixCircuit, Circuit.computes_single_iff.1 hUc,
          Bool.eq_iff_iff, Language.slice_eq_true_iff, List.ofFn_fin_append, List.ofFn_getElem,
          mem_circuitEvalLanguage_evalPrefix, Circuit.computes_single_iff.1 hCc]
        rfl
      · have hdep_pref : C'.depth ≤ U.depth + 1 := by
          have h1 := Circuit.depth_comp_le U (substituteCircuit (prefixInputs pref n))
          have h2 := depth_substituteCircuit_le (prefixInputs pref n)
          change (U.comp (substituteCircuit (prefixInputs pref n))).depth ≤ _
          omega
        have hd1 := hdep_pref.trans (Nat.add_le_add_right hUd 1)
        have hlog1 : Nat.log 2 (pref.length + n) + 1 ≤ (eN + 1) * (Nat.log 2 n + 1) := by
          have h1 : Nat.log 2 (pref.length + n) ≤ Nat.clog 2 (N_bd n + 1) :=
            (Nat.log_mono_right (hpref.trans (Nat.le_succ _))).trans (Nat.log_le_clog 2 _)
          have h2 := heN n
          rw [Nat.add_mul, one_mul]
          omega
        have hpow : (Nat.log 2 (pref.length + n) + 1) ^ max k₀ 1 ≤
            (eN + 1) ^ max k₀ 1 * (Nat.log 2 n + 1) ^ max k₀ 1 :=
          (Nat.pow_le_pow_left hlog1 _).trans_eq (Nat.mul_pow _ _ _)
        have hmul : cE * (Nat.log 2 (pref.length + n) + 1) ^ max k₀ 1 ≤
            cE * (eN + 1) ^ max k₀ 1 * (Nat.log 2 n + 1) ^ max k₀ 1 :=
          (Nat.mul_le_mul_left cE hpow).trans_eq (Nat.mul_assoc _ _ _).symm
        have h1 : 1 ≤ (Nat.log 2 n + 1) ^ max k₀ 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        dsimp only [C'] at hd1 ⊢
        rw [Nat.add_mul, one_mul]
        omega
      · rw [Boolean.size_prefixCircuit, add_comm 2]
        exact Nat.add_le_add_right ((hUs.trans (hsE_le _)).trans
          (Nat.mul_le_mul_left CE (Nat.pow_le_pow_left (Nat.add_le_add_right hpref 1) dE))) 2
    obtain ⟨L, hL, hnotL⟩ := (not_NEXP_subset_NC_iff_ioSubexpNondetCAPP (le_max_right k₀ 1)).2
      (hCAPP (max k₀ 1) (le_max_right k₀ 1))
    exact hnotL (hNEXP_NC L hL)

end ExactEquivalences

/-! ### 6. Headline Group C: Unconditional Subexponential `AC⁰`-`CAPP` via Braverman's Theorem -/

section UnconditionalAC0CAPP

open Cslib.Probability Cslib.AffineDisperser

/-- Padded polynomial-time `AC⁰`-`CAPP` estimator enumerating all `2 ^ (k * w)` seeds of the
Braverman `k`-wise independent polynomial hash over `BinaryField w`. -/
private def ac0CappPad (d Δ : ℕ) (p : (Σ n, Circuit Unbounded.signature n 1) × ℕ) : ℚ :=
  let m := p.1.1
  let c := p.1.2
  let N := Nat.log 2 p.2
  let k := Braverman.ac0Independence d Δ m
  let w := Braverman.ac0FieldWidth m
  let w' := min w N
  let kw' := min (k * w) N
  let tab := fieldTable w'
  let acc := ((BitString.enumList kw').filter fun seed =>
    c.eval Unbounded.interpretation
      (BitString.ofList m
        (Braverman.polyHashBits tab m w' (Braverman.seedCoeffs k w' seed))) 0).length
  (acc : ℚ) / ((2 ^ kw' : ℕ) : ℚ)

/-- Embedding `Unbounded.signature` into `Unbounded.extSignature` via `Unbounded.ExtOp.ac`. -/
private def acToExtHom : Signature.Hom Unbounded.signature Unbounded.extSignature :=
  ⟨Unbounded.ExtOp.ac, fun _ => rfl⟩

private instance : acToExtHom.Preserves Unbounded.interpretation
    (Unbounded.extInterpretation majority) where
  interpret_eq _ _ := rfl

private theorem computableInPolyTime_evalAC0Circuit {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → Σ n, Circuit Unbounded.signature n 1} {x : γ → List Bool}
    (hc : ComputableInPolyTime c encIn (Unbounded.encCircuit 1))
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime
      (fun a => (c a).2.eval Unbounded.interpretation (BitString.ofList (c a).1 (x a)) 0)
      encIn encBool := by
  open ComputableInPolyTime in
  have hop : ComputableInPolyTime Unbounded.ExtOp.ac Unbounded.encOp Unbounded.encExtOp := by
    have htag : ComputableInPolyTime Unbounded.Op.toNat Unbounded.encOp encUnary :=
      of_enc_eq (f := id) (id' (encIn := Unbounded.encOp)) fun _ => rfl
    have hmap : ComputableInPolyTime
        (fun op : Unbounded.Op =>
          let t := op.toNat
          if t = 0 then 0
          else if t % 2 = 1 then 3 * (t / 2) + 1
          else 3 * ((t - 1) / 2) + 2) Unbounded.encOp encUnary :=
      ite_decide (decide_eq' htag (const 0)) (const 0)
        (ite_decide (decide_eq' (unary_mod' htag (const 2)) (const 1))
          (unary_add' (unary_mul' (const 3) (unary_div' htag (const 2))) (const 1))
          (unary_add' (unary_mul' (const 3) (unary_div' (unary_sub' htag (const 1)) (const 2)))
            (const 2)))
    refine hmap.of_enc_eq fun op => ?_
    cases op with
    | not => rfl
    | and k =>
      have h1 : (2 * k + 1) % 2 = 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp [Unbounded.encExtOp, Unbounded.Op.toNat, Unbounded.ExtOp.toNat, h1, h2]
    | or k =>
      have h0 : 2 * k + 2 ≠ 0 := by omega
      have h1 : (2 * k + 2) % 2 ≠ 1 := by omega
      have h2 : (2 * k + 2 - 1) / 2 = k := by omega
      simp only [Unbounded.encExtOp, Unbounded.Op.toNat, Unbounded.ExtOp.toNat,
        Function.Embedding.coeFn_mk, h0, h1, h2, ↓reduceIte]
  let encG := Circuit.encGate Unbounded.encOp
  let encEG := Circuit.encGate Unbounded.encExtOp
  have hgate : ComputableInPolyTime
      (fun g : Unbounded.Op × List ℕ => (Unbounded.ExtOp.ac g.1, g.2)) encG encEG :=
    (hop.comp (fst Unbounded.encOp (encList encNat))).prod (snd Unbounded.encOp (encList encNat))
  have hc_pair : ComputableInPolyTime
      (fun a => ((c a).1, (c a).2.code)) encIn
      (encProd encUnary (encProd (encList encG) (encList encNat))) :=
    (Circuit.computableInPolyTime_arity_code (σ := Unbounded.signature) Unbounded.encOp 1).comp hc
  have hgates : ComputableInPolyTime
      (fun a => (c a).2.code.1.map fun g => (Unbounded.ExtOp.ac g.1, g.2))
      encIn (encList encEG) :=
    mapWith (hgate.comp (snd encBool encG)) (const false) hc_pair.snd'.fst'
  have hlifted : ComputableInPolyTime
      (fun a => (⟨(c a).1, (c a).2.mapOp acToExtHom⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encIn (Unbounded.encExtCircuit 1) := by
    refine (hc_pair.fst'.prod (hgates.prod hc_pair.snd'.snd')).of_enc_eq fun a => ?_
    rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply, Circuit.code_mapOp]
    rfl
  exact (Unbounded.computableInPolyTime_evalExtMajorityCircuit hlifted hx).of_enc_eq fun a =>
    congrArg encBool (congrFun (Circuit.eval_mapOp (φ := acToExtHom) (c a).2
      (BitString.ofList (c a).1 (x a))) 0).symm

private theorem computableInPolyTime_ac0CappPad (d Δ : ℕ) :
    ComputableInPolyTime (ac0CappPad d Δ)
      (encProd (Unbounded.encCircuit 1) encUnary) encRat := by
  open ComputableInPolyTime in
  let In := (Σ n, Circuit Unbounded.signature n 1) × ℕ
  let encIn := encProd (Unbounded.encCircuit 1) encUnary
  let encIB := encProd encIn encBits
  have hc : ComputableInPolyTime (fun p : In => p.1) encIn (Unbounded.encCircuit 1) :=
    fst (Unbounded.encCircuit 1) encUnary
  have hm : ComputableInPolyTime (fun p : In => p.1.1) encIn encUnary :=
    (((Circuit.computableInPolyTime_arity_code (σ := Unbounded.signature)
      Unbounded.encOp 1).fst').comp hc).of_enc_eq fun _ => rfl
  have hP : ComputableInPolyTime (fun p : In => p.2) encIn encUnary :=
    snd (Unbounded.encCircuit 1) encUnary
  have hN : ComputableInPolyTime (fun p : In => Nat.log 2 p.2) encIn encUnary :=
    (binary_log_two.comp (unary_to_binary.comp hP)).of_enc_eq fun _ => rfl
  have hk : ComputableInPolyTime (fun p : In => Braverman.ac0Independence d Δ p.1.1)
      encIn encUnary :=
    ((Braverman.computableInPolyTime_ac0Independence d Δ).comp hm).of_enc_eq fun _ => rfl
  have hw : ComputableInPolyTime (fun p : In => Braverman.ac0FieldWidth p.1.1) encIn encUnary :=
    (Braverman.computableInPolyTime_ac0FieldWidth.comp hm).of_enc_eq fun _ => rfl
  have hw' :
      ComputableInPolyTime (fun p : In => min (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2))
        encIn encUnary := (unary_min' hw hN).of_enc_eq fun _ => rfl
  have hkw' : ComputableInPolyTime
      (fun p : In => min (Braverman.ac0Independence d Δ p.1.1 * Braverman.ac0FieldWidth p.1.1)
        (Nat.log 2 p.2))
      encIn encUnary := (unary_min' (unary_mul' hk hw) hN).of_enc_eq fun _ => rfl
  have h2pb (f : In → ℕ) : PolyBounded (fun p => (encIn p).length)
      (fun p => 2 ^ min (f p) (Nat.log 2 p.2)) :=
    PolyBounded.of_forall_le 1 1 fun p => by
      have h1 : 2 ^ min (f p) (Nat.log 2 p.2) ≤ p.2 + 1 := by
        rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
        · simp [h0]
        · exact (Nat.pow_le_pow_right Nat.two_pos (min_le_right _ _)).trans
            ((Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _))
      have h2 : p.2 ≤ (encIn p).length := by
        simp only [encIn, length_encProd, encUnary_apply, List.length_replicate]; omega
      simp only [one_mul, pow_one]; omega
  have hpowW :
      ComputableInPolyTime
        (fun p : In => 2 ^ (min (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2) + 1))
        encIn encUnary :=
    (binary_to_unary_bounded (binary_two_pow.comp (unary_add' hw' (const 1)))
      (unary_add' (unary_mul' (const 2) hP) (const 2)) fun p => by
        dsimp only [Function.comp_apply]
        rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
        · simp [h0]
        · have h1 : 2 ^ min (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2) ≤ p.2 :=
            (Nat.pow_le_pow_right Nat.two_pos
              (min_le_right (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2))).trans
              (Nat.pow_log_le_self 2 hpos.ne')
          rw [pow_succ]; omega).of_enc_eq fun _ => rfl
  have htab : ComputableInPolyTime
      (fun p : In => fieldTable (min (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2)))
      encIn encTable :=
    (computableInPolyTime_powerMulTable.comp (computableInPolyTime_bits_unary.comp
      (computableInPolyTime_leastIrreducibleCode.comp (hpowW.prod hw')))).of_enc_eq fun _ => rfl
  have hcoeffs : ComputableInPolyTime
      (fun p : In × List Bool =>
        Braverman.seedCoeffs (Braverman.ac0Independence d Δ p.1.1.1)
          (min (Braverman.ac0FieldWidth p.1.1.1) (Nat.log 2 p.1.2)) p.2)
      encIB (encList encBits) :=
    (Braverman.computableInPolyTime_seedCoeffs' (hk.comp (fst encIn encBits))
      (hw'.comp (fst encIn encBits)) (snd encIn encBits)).of_enc_eq fun p =>
      congrArg (encList encBits) (by dsimp only [Function.comp_apply])
  have hbits : ComputableInPolyTime
      (fun p : In × List Bool =>
        Braverman.polyHashBits
          (fieldTable (min (Braverman.ac0FieldWidth p.1.1.1) (Nat.log 2 p.1.2)))
          p.1.1.1 (min (Braverman.ac0FieldWidth p.1.1.1) (Nat.log 2 p.1.2))
          (Braverman.seedCoeffs (Braverman.ac0Independence d Δ p.1.1.1)
            (min (Braverman.ac0FieldWidth p.1.1.1) (Nat.log 2 p.1.2)) p.2))
      encIB encBits :=
    (Braverman.computableInPolyTime_polyHashBits' (htab.comp (fst encIn encBits))
      (hm.comp (fst encIn encBits)) (hw'.comp (fst encIn encBits)) hcoeffs).of_enc_eq fun p =>
      congrArg encBits (by dsimp only [Function.comp_apply])
  have hc_ib : ComputableInPolyTime (fun p : In × List Bool => p.1.1)
      encIB (Unbounded.encCircuit 1) :=
    (hc.comp (fst encIn encBits)).of_enc_eq fun _ => rfl
  have heval_ib := computableInPolyTime_evalAC0Circuit hc_ib hbits
  have hacc := (length encBits).comp (filterWithInput
    (test := fun (p : In) (seed : List Bool) =>
      p.1.2.eval Unbounded.interpretation
        (BitString.ofList p.1.1
          (Braverman.polyHashBits
            (fieldTable (min (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2)))
            p.1.1 (min (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2))
            (Braverman.seedCoeffs (Braverman.ac0Independence d Δ p.1.1)
              (min (Braverman.ac0FieldWidth p.1.1) (Nat.log 2 p.2)) seed))) 0)
    (bitsEnumList_of_polyBounded hkw' (h2pb _)) heval_ib)
  exact (rat_div' (rat_natCast.comp (unary_to_binary.comp hacc))
    (rat_natCast.comp (binary_two_pow.comp hkw'))).of_enc_eq fun p =>
    congrArg encRat (by dsimp only [ac0CappPad, Function.comp_apply])

/-- Asymptotic quasipolynomial-vs-subexponential runtime domination for Braverman's `AC⁰` `CAPP`. -/
private theorem eventually_ac0_braverman_time {d Δ r C_pad D_pad : ℕ} (hr0 : r ≠ 0)
    {E : ℕ → ℕ} (hE_pb : PolynomiallyBounded E) :
    ∀ᶠ m : ℕ in atTop,
      C_pad * 2 ^ (D_pad * (Braverman.ac0Independence d Δ m * Braverman.ac0FieldWidth m)) *
        (E m + 1) ^ D_pad ≤ 2 ^ Nat.nthRoot r m := by
  let E_brav : ℕ := (2 * Δ + 3) * (Δ + 7) + 1
  have hkw_qp : QuasipolynomiallyBounded
      (fun m => 2 ^ (D_pad * (Braverman.ac0Independence d Δ m * Braverman.ac0FieldWidth m))) := by
    refine ⟨D_pad * (2 * (64 * (d + 5)) ^ E_brav), E_brav + 1, fun m =>
      Nat.pow_le_pow_right Nat.two_pos ?_⟩
    have hlog_mono : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + 2) := Nat.log_mono_right (by omega)
    have hq_le : Braverman.ac0ParamQ d m ≤ (d + 5) * (Nat.log 2 (m + 2) + 1) := by
      dsimp only [Braverman.ac0ParamQ]
      have h1 : 1 ≤ Nat.log 2 (m + 2) + 1 := Nat.succ_pos _
      exact max_le (by nlinarith) (by nlinarith)
    have hk_le : Braverman.ac0Independence d Δ m ≤
        (64 * (d + 5)) ^ E_brav * (Nat.log 2 (m + 2) + 1) ^ E_brav := by
      have h1 := Braverman.independence_le
        (show 1 ≤ Braverman.ac0ParamQ d m by dsimp only [Braverman.ac0ParamQ]; omega) Δ
      calc _ ≤ (64 * Braverman.ac0ParamQ d m) ^ E_brav := h1
        _ ≤ (64 * ((d + 5) * (Nat.log 2 (m + 2) + 1))) ^ E_brav :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left 64 hq_le) _
        _ = (64 * (d + 5)) ^ E_brav * (Nat.log 2 (m + 2) + 1) ^ E_brav := by
            rw [← mul_assoc, mul_pow]
    have hw_le : Braverman.ac0FieldWidth m ≤ 2 * (Nat.log 2 (m + 2) + 1) := by
      dsimp only [Braverman.ac0FieldWidth]
      have hcl : Nat.clog 2 (m + 1) ≤ Nat.log 2 (m + 1) + 1 :=
        (Nat.clog_le_iff_le_pow Nat.one_lt_two).2
          (Nat.lt_pow_succ_log_self Nat.one_lt_two (m + 1)).le
      omega
    calc D_pad * (Braverman.ac0Independence d Δ m * Braverman.ac0FieldWidth m)
        ≤ D_pad * (((64 * (d + 5)) ^ E_brav * (Nat.log 2 (m + 2) + 1) ^ E_brav) *
            (2 * (Nat.log 2 (m + 2) + 1))) :=
          Nat.mul_le_mul_left D_pad (Nat.mul_le_mul hk_le hw_le)
      _ = D_pad * (2 * (64 * (d + 5)) ^ E_brav) * (Nat.log 2 (m + 2) + 1) ^ (E_brav + 1) := by
          rw [pow_succ]; ring
  exact (((QuasipolynomiallyBounded.const C_pad).mul hkw_qp).mul
    (.of_polynomiallyBounded (by fun_prop))).eventually_le_two_pow_nthRoot (Nat.pos_of_ne_zero hr0)

/-- Polynomial encoding-length upper bound for bounded-size, bounded-fan-in `AC⁰` circuits. -/
private theorem length_encAC0Circuit_le {m s F : ℕ} (c : Circuit Unbounded.signature m 1)
    (hsz : c.size ≤ s) (hfan : c.FanInAtMost F) :
    (Unbounded.encCircuit 1 ⟨m, c⟩).length ≤
      2 * m + 1 + 32 * (F + 1) * (m + s + 1) * (s + 2) := by
  have hop (op : Unbounded.Op) :
      (Unbounded.encOp op).length ≤ (Unbounded.encExtOp (Unbounded.ExtOp.ac op)).length := by
    cases op <;> simp only [Unbounded.encOp, Unbounded.encExtOp, Function.Embedding.coeFn_mk,
      encUnary_apply, List.length_replicate, Unbounded.Op.toNat, Unbounded.ExtOp.toNat] <;> omega
  have hle_ext : (Unbounded.encCircuit 1 ⟨m, c⟩).length ≤
      (Unbounded.encExtCircuit 1 ⟨m, c.mapOp acToExtHom⟩).length := by
    simp only [Unbounded.encCircuit, Unbounded.encExtCircuit, Circuit.encCircuit_apply,
      Circuit.code_mapOp, Circuit.encCode, length_encProd, length_encList, List.map_map]
    have hsum : (c.code.1.map fun g =>
        2 * (2 * (Unbounded.encOp g.1).length + 1 +
          (g.2.map fun a => 2 * (encNat a).length + 1).sum) + 1).sum ≤
        (c.code.1.map fun g =>
        2 * (2 * (Unbounded.encExtOp (acToExtHom g.1)).length + 1 +
          (g.2.map fun a => 2 * (encNat a).length + 1).sum) + 1).sum :=
      List.sum_le_sum fun g _ => by
        have : (Unbounded.encOp g.1).length ≤ (Unbounded.encExtOp (acToExtHom g.1)).length :=
          hop g.1
        omega
    exact Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsum) 1) _) _
  have hfan_ext : (c.mapOp acToExtHom).FanInAtMost F := by
    change (c.program.mapOp acToExtHom).FanInAtMost F
    rw [Program.fanInAtMost_iff]
    intro k
    rw [Program.lines_mapOp]
    exact Program.fanInAtMost_iff.1 hfan k
  exact hle_ext.trans (length_encExtCircuit_le_of_size_fanIn (c.mapOp acToExtHom) hsz hfan_ext)

/-- Braverman `k`-wise independent polynomial-hash soundness bound for `ac0CappPad`. -/
private theorem ac0CappPad_err_le_one_twelfth {d Δ m : ℕ} (c : Circuit Unbounded.signature m 1)
    (hc : c.size ≤ (m + 1) ^ d ∧ c.depth ≤ Δ ∧ c.FanInAtMost ((m + 1) ^ d)) :
    |ac0CappPad d Δ (⟨m, c⟩, 2 ^ (Braverman.ac0Independence d Δ m * Braverman.ac0FieldWidth m)) -
      (c.satCount Unbounded.interpretation : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12 := by
  set k := Braverman.ac0Independence d Δ m
  set w := Braverman.ac0FieldWidth m
  have hq1 : 1 ≤ Braverman.ac0ParamQ d m := le_trans (by decide) (le_max_right _ _)
  have hk1 : 1 ≤ k := by
    dsimp only [k, Braverman.ac0Independence, Braverman.independence, Braverman.level]
    exact Nat.mul_pos (by decide)
      (Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
        (Nat.pow_pos (by omega))))
  have hcnt_eq := count_filter_enumList_eq_card_filter (ℓ := k * w)
    (fun seed => c.eval Unbounded.interpretation
      (BitString.ofList m
        (Braverman.polyHashBits (fieldTable w) m w (Braverman.seedCoeffs k w seed))) 0)
    (fun z => c.eval Unbounded.interpretation
      (BitString.ofList m
        (Braverman.polyHashBits (fieldTable w) m w (Braverman.seedCoeffs k w (List.ofFn z)))) 0)
    fun _ => rfl
  have hpad_eq : ac0CappPad d Δ (⟨m, c⟩, 2 ^ (k * w)) =
      (#{z : BitString (k * w) |
          c.eval Unbounded.interpretation
            (BitString.ofList m
              (Braverman.polyHashBits (fieldTable w) m w
                (Braverman.seedCoeffs k w (List.ofFn z)))) 0 = true} : ℚ) /
        ((2 ^ (k * w) : ℕ) : ℚ) := by
    dsimp only [ac0CappPad]
    rw [Nat.log_pow Nat.one_lt_two _, min_eq_left (Nat.le_mul_of_pos_left w hk1), min_self, hcnt_eq]
  rw [hpad_eq]
  exact Rat.cast_le (K := ℝ).1 (by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
      Braverman.polyHashBits_fools c hc)

/-- **Unconditional zero-advice deterministic subexponential `AC⁰`-`CAPP`** ([Braverman2010];
[Vadhan2012], Section 3.5.5): polynomial-size, polynomial-fan-in, constant-depth `AC⁰` circuits
admit zero-advice deterministic `±1/12`-`CAPP` in time `O(2 ^ Nat.nthRoot r m)` for every `r ≥ 1`
(in fact quasipolynomial time `2 ^ polylog(m)` for all sufficiently large `m`). -/
theorem hasIOSubexpDetCAPP_AC0_unconditional : HasIOSubexpDetCAPPForAC0 := by
  intro d Δ r hr
  have hr0 : r ≠ 0 := by omega
  let ν (p : Σ n, Circuit Unbounded.signature n 1) : ℕ :=
    Braverman.ac0Independence d Δ p.1 * Braverman.ac0FieldWidth p.1
  have hν_pt : ComputableInPolyTime ν (Unbounded.encCircuit 1) encUnary := by
    have hm : ComputableInPolyTime (fun p : Σ n, Circuit Unbounded.signature n 1 => p.1)
        (Unbounded.encCircuit 1) encUnary :=
      (Circuit.computableInPolyTime_arity_code (σ := Unbounded.signature) Unbounded.encOp 1).fst'
    exact ComputableInPolyTime.unary_mul'
      ((Braverman.computableInPolyTime_ac0Independence d Δ).comp hm)
      (Braverman.computableInPolyTime_ac0FieldWidth.comp hm)
  obtain ⟨C_pad, D_pad, hpadO⟩ :=
    (computableInPolyTime_ac0CappPad d Δ).exists_computableInO_pad hν_pt
  let E_ac0 (m : ℕ) : ℕ :=
    2 * m + 1 + 32 * ((m + 1) ^ d + 1) * (m + (m + 1) ^ d + 1) * ((m + 1) ^ d + 2)
  have htime_ev := eventually_ac0_braverman_time (d := d) (Δ := Δ) (C_pad := C_pad) (D_pad := D_pad)
    hr0 (E := E_ac0) (by dsimp only [E_ac0]; fun_prop)
  refine ⟨fun p => ac0CappPad d Δ (p, 2 ^ ν p), _, _, 1, hpadO, ?_⟩
  refine (htime_ev.and (eventually_ge_atTop 1)).frequently.mono fun m ⟨htime_m, _hm1⟩ c hc => ?_
  have hclen : (Unbounded.encCircuit 1 ⟨m, c⟩).length ≤ E_ac0 m :=
    length_encAC0Circuit_le c hc.1 hc.2.2
  refine ⟨?_, ac0CappPad_err_le_one_twelfth c hc⟩
  have hstep :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hclen 1) D_pad)).trans htime_m
  dsimp only [ν] at hstep ⊢; omega

end UnconditionalAC0CAPP

end Cslib.Complexity
