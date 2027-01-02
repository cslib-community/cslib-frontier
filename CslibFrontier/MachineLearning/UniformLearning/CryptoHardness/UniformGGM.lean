/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic.Modular
public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
public import CslibFrontier.Crypto.Computational.ElGamal.KDF
public import CslibFrontier.Crypto.Computational.NaorReingold
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.MachineLearning.UniformLearning.CryptoHardness.UniformPRF
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Crypto.Computational.GGM.Security
import CslibFrontier.Crypto.Computational.NaorReingold.PRF
import CslibFrontier.Crypto.Computational.OneWayToPRF
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Nat.Bitwise

/-!
# Uniform cryptographic unlearnability of `P/poly` and `TC⁰`

Connects the uniform oracle-PPT PRF unlearnability theorem of
`CslibFrontier.MachineLearning.UniformLearning.CryptoHardness.UniformPRF` to polynomial-size
Boolean circuits (`P/poly`, `SIZE`) and constant-depth polynomial-size threshold circuits (`TC⁰`):

1. **`P/poly` forward unlearnability from PRFs, PRGs, OWFs, and DDH:**
   Any uniform `PseudorandomFunction` has first-output-bit functions of polynomial De Morgan
   circuit size (`KabanetsCai.exists_complexity_restriction_le`), so no uniform oracle-PPT learner
   even weakly learns `circuitSizeClass n (s n)` for the resulting polynomially bounded `s`
   (`PseudorandomFunction.exists_polySize_not_weaklyUniformQueryLearnable`). Combining with
   `PseudorandomGenerator.exists_pseudorandomFunction` ([GGM1986, Sections 3.1-3.3, Theorem 3]),
   `OneWay.exists_pseudorandomFunction`, and
   `PrimeOrderGroupFamily.DDH.exists_pseudorandomFunction` gives uniform polynomial-time forward
   unlearnability of `P/poly` from:
   - any uniform polynomially secure `PseudorandomGenerator` (forward PRF-to-unlearnability
     direction motivated by [Valiant1984] and [GGM1986]; [Valiant1984] and [GGM1986] Section 4
     locators are unchecked),
   - any uniform `OneWay` function, and
   - any deterministic polynomial-time `PrimeOrderGroupFamily` satisfying `DDH`.
   This supplies the uniform polynomial-time forward PRF-to-unlearnability endpoints addressing the
   three model and assumption gaps noted in
   `CslibFrontier.MachineLearning.UniformLearning.CryptoHardness.GGM` (uniform polynomial-time
   learners, polynomial PRG security, and multi-point testing for weak learners); the converse
   direction of [GGM1986] (unpredictability to pseudorandomness), supersession of
   `CryptoHardness.GGM`, and result registration under `CslibFrontierResults/Entries/` remain open
   on [#4927](https://github.com/cslib-community/cslib-frontier/issues/4927).
2. **Constant-depth `TC⁰` forward unlearnability from Schnorr-group DDH:**
   Over `schnorrGroups`, for any fixed group description `(p, q, g)`, secret exponents
   `(α₀, α)`, and universal-hash seed `seed`, the 1-bit hashed Naor-Reingold function
   `x ↦ (linearHashKDF 1 size ((d, seed), encode d (naorReingoldEval d α₀ α x))).headD false`
   is computed by a fixed-depth (`depth ≤ 199`) unweighted threshold circuit `nrTC0Circuit` built
   from two `Threshold.modSubsetProdCircuit` layers (exponent subset product mod `q` followed by
   binary-power subset product `g ^ e % p`), a depth-1 `padWord` framing layer, and
   `Threshold.parityCircuit` for the linear-hash inner product ([NaorReingold2004, Section 4.3,
   Theorem 4.5], author copy `gdh.pdf`, printed p. 21 / PDF p. 22).
   Under `schnorrGroups.DDH setup` with polynomially bounded descriptions, using the internal
   ideal-key-sampling DDH step
   `PrimeOrderGroupFamily.DDH.negligible_naorReingoldHashedGame_ideal_const` (exact uniform
   `ZMod d.order` exponents; `#5293`) strictly as an internal hard-distribution witness gives
   uniform oracle-PPT weak unlearnability of constant-depth threshold circuits
   (`thresholdCircuitClass n 199 (s n)`) and constant-depth majority circuits
   (`majorityCircuitClass n 398 (3 * s n)`), in the forward PRF-to-unlearnability direction
   motivated by [GGM1986] (Section 4 locators unchecked; converse open on `#4927`). Using exact
   uniform exponents in the internal witness does not weaken either `TC⁰` unlearnability corollary,
   since every function in its support is computed by `nrTC0Circuit`.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.circuitSizeClass`: `n`-bit Boolean functions of De Morgan
  circuit size at most `s`.
* `Cslib.MachineLearning.UniformLearning.thresholdCircuitClass`: `n`-bit Boolean functions of
  unweighted threshold circuit depth at most `d` and size at most `s`.
* `Cslib.MachineLearning.UniformLearning.majorityCircuitClass`: `n`-bit Boolean functions of
  majority-basis (`TC⁰`) circuit depth at most `d` and size at most `s`.
* `Cslib.MachineLearning.UniformLearning.schnorrNRBit`: the 1-bit universal-hash Naor-Reingold
  function over `schnorrGroups`.
* `Cslib.MachineLearning.UniformLearning.nrTC0Circuit`: explicit depth-`≤ 199` unweighted
  threshold circuit computing `schnorrNRBit`.

## Main results

* `PseudorandomFunction.exists_polySize_not_weaklyUniformQueryLearnable`: any uniform
  `PseudorandomFunction` implies weak unlearnability of polynomial-size circuits.
* `PseudorandomGenerator.exists_polySize_not_weaklyUniformQueryLearnable`: forward-only uniform
  polynomial-time unlearnability of `P/poly` from any uniform `PseudorandomGenerator` (motivated
  by [Valiant1984] and the forward direction of [GGM1986]; converse open on `#4927`).
* `OneWay.exists_polySize_not_weaklyUniformQueryLearnable`: uniform polynomial-time unlearnability
  of `P/poly` from any uniform `OneWay` function.
* `PrimeOrderGroupFamily.DDH.exists_polySize_not_weaklyUniformQueryLearnable`: uniform
  polynomial-time unlearnability of `P/poly` from DDH.
* `computes_nrTC0Circuit`, `depth_nrTC0Circuit_le`, `size_nrTC0Circuit_le`: correctness and
  depth/size bounds for `nrTC0Circuit`.
* `schnorrGroups_ddh_exists_tc0_not_weaklyUniformQueryLearnable`,
  `schnorrGroups_ddh_exists_majority_tc0_not_weaklyUniformQueryLearnable`: forward-only uniform
  polynomial-time weak unlearnability of constant-depth `TC⁰` circuits under Schnorr-group DDH
  (combining the `nrTC0Circuit` evaluation of [NaorReingold2004, Section 4.3, Theorem 4.5] with
  the internal ideal-key-sampling DDH hard-distribution witness and the forward
  PRF-to-unlearnability direction motivated by [GGM1986]).

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986],
  Sections 3.1-3.3, Theorem 3 (J. ACM 33(4), pp. 796-801, PRG-to-PRF construction); background
  motivation for the forward PRF-to-unlearnability direction (Section 4 locators unchecked;
  converse remains open on `#4927`).
* [L. G. Valiant, *A Theory of the Learnable*][Valiant1984] (STOC '84, pp. 436-445; background
  motivation only, paper uninspected and no section or theorem locator claimed).
* [M. Naor, O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Section 4.3, Theorem 4.5 (author copy `gdh.pdf`, printed p. 21 /
  PDF p. 22, `TC⁰` two-subset-product circuit evaluation); background context for the DDH-based
  PRF construction (Section 4.1 locators unchecked).
* Reuses in-repo interfaces authored by Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, and
  Renfei Zhou (`Probability.PMF.Uniform`).
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Probability PACLearning
open Turing.MultiTapeTM Filter Finset
open scoped BigOperators ENNReal NNReal

/-! ### Circuit concept classes (`P/poly` and `TC⁰`) -/

/-- The concept class of `n`-bit Boolean functions computable by a De Morgan circuit with at most
`s` gates. -/
def circuitSizeClass (n s : ℕ) : ConceptClass (BitString n) Bool :=
  {f | complexity Boolean.interpretation (single f) ≤ s}

/-- Membership in `circuitSizeClass n s`. -/
@[simp, scoped grind =]
theorem mem_circuitSizeClass_iff {n s : ℕ} {f : BooleanFunction n} :
    f ∈ circuitSizeClass n s ↔ complexity Boolean.interpretation (single f) ≤ s :=
  Iff.rfl

/-- `circuitSizeClass` is monotone in the gate-count bound `s`. -/
theorem circuitSizeClass_mono {n s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    circuitSizeClass n s₁ ⊆ circuitSizeClass n s₂ :=
  fun _ hf => hf.trans h

/-- Every slice of a language in `SIZE s` lies in `circuitSizeClass n (s n)`. -/
theorem slice_mem_circuitSizeClass_of_mem_SIZE {s : ℕ → ℕ} {L : Language Bool}
    (hL : L ∈ SIZE s) (n : ℕ) : L.slice n ∈ circuitSizeClass n (s n) :=
  hL n

/-- Any family of slices in `circuitSizeClass n (s n)` for polynomially bounded `s` defines a
language in `PPoly`. -/
theorem ofSlices_mem_PPoly_of_mem_circuitSizeClass {s : ℕ → ℕ} (hs : PolynomiallyBounded s)
    {f : ∀ n, BooleanFunction n} (hf : ∀ n, f n ∈ circuitSizeClass n (s n)) :
    Language.ofSlices f ∈ PPoly :=
  hs.mono_of_le fun n => by
    simpa only [Language.slice_ofSlices, mem_circuitSizeClass_iff] using hf n

/-- The concept class of `n`-bit Boolean functions computable by an unweighted threshold circuit
(`Threshold.signature`) of depth at most `d` and gate count at most `s`. -/
def thresholdCircuitClass (n d s : ℕ) : ConceptClass (BitString n) Bool :=
  {f | ∃ C : Circuit Threshold.signature n 1,
    C.Computes Threshold.interpretation (single f) ∧ C.depth ≤ d ∧ C.size ≤ s}

/-- Membership in `thresholdCircuitClass n d s`. -/
@[simp, scoped grind =]
theorem mem_thresholdCircuitClass_iff {n d s : ℕ} {f : BooleanFunction n} :
    f ∈ thresholdCircuitClass n d s ↔
      ∃ C : Circuit Threshold.signature n 1,
        C.Computes Threshold.interpretation (single f) ∧ C.depth ≤ d ∧ C.size ≤ s :=
  Iff.rfl

/-- The concept class of `n`-bit Boolean functions computable by a majority-basis (`TC⁰`) circuit
of depth at most `d` and gate count at most `s`. -/
def majorityCircuitClass (n d s : ℕ) : ConceptClass (BitString n) Bool :=
  {f | ∃ C : Circuit Unbounded.extSignature n 1,
    C.Computes (Unbounded.extInterpretation majority) (single f) ∧ C.depth ≤ d ∧ C.size ≤ s}

/-- Membership in `majorityCircuitClass n d s`. -/
@[simp, scoped grind =]
theorem mem_majorityCircuitClass_iff {n d s : ℕ} {f : BooleanFunction n} :
    f ∈ majorityCircuitClass n d s ↔
      ∃ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation majority) (single f) ∧ C.depth ≤ d ∧ C.size ≤ s :=
  Iff.rfl

/-- Lowering unweighted threshold circuits to majority circuits embeds
`thresholdCircuitClass n d s` into `majorityCircuitClass n (2 * d) (3 * s)`. -/
theorem thresholdCircuitClass_subset_majorityCircuitClass (n d s : ℕ) :
    thresholdCircuitClass n d s ⊆ majorityCircuitClass n (2 * d) (3 * s) := by
  rintro f ⟨C, hcomp, hdepth, hsize⟩
  obtain ⟨D, heval, -, hDdepth, hDsize, -⟩ := exists_majorityCircuit_of_thresholdCircuit C
  refine ⟨D, fun x => (congrFun heval x).trans (hcomp x),
    hDdepth.trans (Nat.mul_le_mul_left 2 hdepth),
    hDsize.trans (Nat.mul_le_mul_left 3 hsize)⟩

/-- Any family of slices in `majorityCircuitClass n d (s n)` for fixed `d` and polynomially bounded
`s` defines a language in `TC0`. -/
theorem ofSlices_mem_TC0_of_mem_majorityCircuitClass {d : ℕ} {s : ℕ → ℕ}
    (hs : PolynomiallyBounded s) {f : ∀ n, BooleanFunction n}
    (hf : ∀ n, f n ∈ majorityCircuitClass n d (s n)) :
    Language.ofSlices f ∈ TC0 :=
  ConstDepth.mem_iff.mpr ⟨d, s, hs, fun n => by
    obtain ⟨C, hcomp, hd, hsz⟩ := hf n
    exact ⟨C, by rwa [Language.slice_ofSlices], hd, hsz⟩⟩

/-! ### Uniform polynomial-time unlearnability of `P/poly` -/

/-- **Uniform PRF unlearnability of `P/poly`**: every uniform `PseudorandomFunction` yields a
polynomially bounded circuit-size bound `s` such that `circuitSizeClass n (s n)` is not
`WeaklyUniformQueryLearnable`. -/
theorem PseudorandomFunction.exists_polySize_not_weaklyUniformQueryLearnable
    {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
      ¬ WeaklyUniformQueryLearnable (fun n => circuitSizeClass n (s n)) := by
  obtain ⟨c, hc⟩ := KabanetsCai.exists_complexity_restriction_le hF.polyTime
  refine ⟨fun n => c * (3 * n + 2) ^ c + 2, by fun_prop, ?_⟩
  refine PseudorandomFunction.not_weaklyUniformQueryLearnable hF
    (Eventually.of_forall fun n key hlen => ?_)
  simpa only [mem_circuitSizeClass_iff, hlen] using hc key n (hlen ▸ le_rfl)

/-- **Uniform forward PRG-to-`P/poly` unlearnability** (forward PRF-to-unlearnability direction
motivated by [Valiant1984] and [GGM1986], combining the PRG-to-PRF construction of
[GGM1986, Sections 3.1-3.3, Theorem 3] with `UniformPRF`; [Valiant1984] and [GGM1986] Section 4
locators are unchecked, and the converse of GGM Theorem 4 remains open on `#4927`): from any
uniform polynomially secure `PseudorandomGenerator`, there exists a polynomially bounded `s` such
that polynomial-size De Morgan circuits (`circuitSizeClass n (s n)`) are not weakly uniformly
oracle-PPT learnable. -/
theorem PseudorandomGenerator.exists_polySize_not_weaklyUniformQueryLearnable
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
      ¬ WeaklyUniformQueryLearnable (fun n => circuitSizeClass n (s n)) :=
  let ⟨_, hF⟩ := hG.exists_pseudorandomFunction
  PseudorandomFunction.exists_polySize_not_weaklyUniformQueryLearnable hF

/-- **Uniform OWF unlearnability of `P/poly`**: from any uniform `OneWay` function, there exists a
polynomially bounded `s` such that `circuitSizeClass n (s n)` is not
`WeaklyUniformQueryLearnable`. -/
theorem OneWay.exists_polySize_not_weaklyUniformQueryLearnable
    {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
      ¬ WeaklyUniformQueryLearnable (fun n => circuitSizeClass n (s n)) :=
  let ⟨_, hF⟩ := hf.exists_pseudorandomFunction
  PseudorandomFunction.exists_polySize_not_weaklyUniformQueryLearnable hF

/-- **Uniform DDH unlearnability of `P/poly`**: from any deterministic polynomial-time
`PrimeOrderGroupFamily` satisfying `DDH`, there exists a polynomially bounded `s` such that
`circuitSizeClass n (s n)` is not `WeaklyUniformQueryLearnable`. -/
theorem PrimeOrderGroupFamily.DDH.exists_polySize_not_weaklyUniformQueryLearnable
    {F : PrimeOrderGroupFamily} {desc : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (desc n)))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
      ¬ WeaklyUniformQueryLearnable (fun n => circuitSizeClass n (s n)) :=
  let ⟨_, hF⟩ := hDDH.exists_pseudorandomFunction hdesc
  PseudorandomFunction.exists_polySize_not_weaklyUniformQueryLearnable hF

/-! ### Fixed-depth `TC⁰` circuit for 1-bit hashed Naor-Reingold over Schnorr groups -/

/-- The 1-bit universal-hash Naor-Reingold function over a Schnorr group `d : SchnorrGroup.Desc`
with exponents `(α₀, α)` and hash seed `seed`, padding encoded residues to `d.modulus.size` bits. -/
def schnorrNRBit (d : SchnorrGroup.Desc) {n : ℕ} (seed : List Bool)
    (α₀ : ZMod d.order) (α : Fin n → ZMod d.order) : BooleanFunction n :=
  fun x =>
    (schnorrGroups.linearHashKDF (fun _ => 1) (fun d => d.modulus.size)
      ((d, seed), schnorrGroups.encode d (schnorrGroups.naorReingoldEval d α₀ α x))).headD false

/-- Pointwise evaluation of `schnorrNRBit`. -/
@[simp, scoped grind =]
theorem schnorrNRBit_apply (d : SchnorrGroup.Desc) {n : ℕ} (seed : List Bool)
    (α₀ : ZMod d.order) (α : Fin n → ZMod d.order) (x : BitString n) :
    schnorrNRBit d seed α₀ α x =
      (schnorrGroups.linearHashKDF (fun _ => 1) (fun d => d.modulus.size)
        ((d, seed), schnorrGroups.encode d (schnorrGroups.naorReingoldEval d α₀ α x))).headD
        false := by
  unfold schnorrNRBit
  rfl

private theorem prod_pow_two_pow_of_testBit (g ℓ e : ℕ) (he : e < 2 ^ ℓ) :
    (∏ j : Fin ℓ, if e.testBit j.val then g ^ (2 ^ j.val) else 1) = g ^ e := by
  induction ℓ generalizing g e with
  | zero => simp [show e = 0 by omega]
  | succ ℓ ih =>
    rw [Fin.prod_univ_succ, Fin.val_zero, pow_zero, pow_one, Nat.testBit_zero]
    have htail : (∏ j : Fin ℓ, if e.testBit j.succ.val then g ^ (2 ^ j.succ.val) else 1) =
        g ^ (2 * (e / 2)) := by
      rw [pow_mul, ← ih (g ^ 2) (e / 2) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))]
      exact Finset.prod_congr rfl fun j _ => by
        simp only [Fin.val_succ, Nat.testBit_succ, pow_succ', pow_mul]
    rw [htail, show (if decide (e % 2 = 1) then g else 1) = g ^ (e % 2) by
      rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h], ← pow_add, Nat.mod_add_div]

private theorem modSubsetProdVal_pow_mod (p g ℓ e : ℕ) (he : e < 2 ^ ℓ) :
    Threshold.modSubsetProdVal p 1 (fun j : Fin ℓ => g ^ (2 ^ j.val) % p)
        (fun j => e.testBit j.val) = g ^ e % p := by
  unfold Threshold.modSubsetProdVal
  rw [one_mul, ← prod_pow_two_pow_of_testBit g ℓ e he, Finset.prod_nat_mod]
  conv_rhs => rw [Finset.prod_nat_mod]
  exact congrArg (· % p) (Finset.prod_congr rfl fun j _ => by split_ifs <;> simp)

private theorem schnorr_encode_naorReingoldEval (d : SchnorrGroup.Desc) {n : ℕ}
    (α₀ : ZMod d.order) (α : Fin n → ZMod d.order) (x : BitString n) :
    schnorrGroups.encode d (schnorrGroups.naorReingoldEval d α₀ α x) =
      (d.generatorResidue ^
        Threshold.modSubsetProdVal d.order α₀.val (fun i => (α i).val) x % d.modulus).bits := by
  set e := Threshold.modSubsetProdVal d.order α₀.val (fun i => (α i).val) x
  have he : (e : ZMod d.order) = schnorrGroups.naorReingoldExp d α₀ α x := by
    simp only [e, Threshold.modSubsetProdVal, ZMod.natCast_mod,
      PrimeOrderGroupFamily.naorReingoldExp, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_prod]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => by
      cases x i <;> simp
      rfl)
  unfold PrimeOrderGroupFamily.naorReingoldEval
  rw [← he]
  change SchnorrGroup.encode d ((e : ZMod d.order) • SchnorrGroup.generator d) = _
  rw [← SchnorrGroup.smul_encode d e (SchnorrGroup.generator d),
    SchnorrGroup.encode_generator, SchnorrGroup.smul, Nat.powMod_def,
    show ofBits d.generatorResidue.bits = d.generatorResidue from Nat.foldr_bit_bits _]

private def padWordBitCircuit (ℓ : ℕ) (idx : Fin (2 * ℓ + 1)) :
    Circuit Threshold.signature ℓ 1 :=
  if h : idx.val < 2 * ℓ then
    if idx.val % 2 = 0 then
      Circuit.oneGate (σ := Threshold.signature) (.threshold (ℓ - idx.val / 2) 1)
        fun j : Fin (ℓ - idx.val / 2) => ⟨idx.val / 2 + j.val, by omega⟩
    else
      Circuit.wiring Threshold.signature fun _ => ⟨idx.val / 2, by omega⟩
  else
    Threshold.constGate ℓ false

private def padWordCircuit (ℓ : ℕ) : Circuit Threshold.signature ℓ (2 * ℓ + 1) :=
  Circuit.pi (padWordBitCircuit ℓ)

private theorem exists_testBit_iff_lt_size {ℓ y k : ℕ} (hy : y < 2 ^ ℓ) (hk : k < ℓ) :
    (∃ j : Fin (ℓ - k), y.testBit (k + j.val) = true) ↔ k < y.size := by
  constructor
  · rintro ⟨j, hj⟩
    by_contra hge
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (i := k + j.val)
      ((Nat.lt_size_self y).trans_le (Nat.pow_le_pow_right two_pos (by omega)))).symm.trans hj)
  · intro hky
    have hys : y.size ≤ ℓ := Nat.size_le.mpr hy
    refine ⟨⟨y.size - 1 - k, by omega⟩, ?_⟩
    rw [show k + (y.size - 1 - k) = y.size - 1 by omega, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt_le (k := 1) (by simpa using Nat.lt_size.mp (by omega))
        (by simpa [← pow_succ', Nat.sub_add_cancel (by omega : 0 < y.size)] using
          Nat.lt_size_self y)]
    rfl

private theorem getD_padWord_eq_getD_delimit (bound : ℕ) (w : List Bool) (i : ℕ) :
    (BitString.padWord bound w).getD i false = (delimit w).getD i false := by
  simp only [BitString.padWord, List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with hi
  · rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_replicate]
    split_ifs <;> rfl

private theorem eval_padWordCircuit {ℓ y : ℕ} (hy : y < 2 ^ ℓ) (idx : Fin (2 * ℓ + 1)) :
    (padWordCircuit ℓ).eval Threshold.interpretation (fun k : Fin ℓ => y.testBit k.val) idx =
      (BitString.padWord ℓ y.bits).getD idx.val false := by
  rw [padWordCircuit, Circuit.eval_pi, getD_padWord_eq_getD_delimit]
  dsimp only [padWordBitCircuit]
  split_ifs with hlt heven
  · conv_rhs => rw [show idx.val = 2 * (idx.val / 2) by omega]
    rw [getD_delimit_two_mul, Nat.size_eq_bits_len, Circuit.eval_oneGate,
      Threshold.interpretation_threshold, Bool.eq_iff_iff, Cslib.threshold_one_right,
      decide_eq_true_eq]
    simpa [Function.comp_def] using exists_testBit_iff_lt_size hy (by omega : idx.val / 2 < ℓ)
  · conv_rhs => rw [show idx.val = 2 * (idx.val / 2) + 1 by omega]
    rw [getD_delimit_two_mul_add_one, Circuit.eval_wiring]
    simp [Nat.testBit_eq_inth, List.getI, List.getD_eq_getElem?_getD]
  · conv_rhs => rw [show idx.val = 2 * ℓ by omega]
    rw [getD_delimit_two_mul, Threshold.eval_constGate, Nat.size_eq_bits_len,
      decide_eq_false (not_lt.mpr (Nat.size_le.mpr hy))]

private theorem depth_padWordCircuit_le (ℓ : ℕ) : (padWordCircuit ℓ).depth ≤ 1 := by
  refine Circuit.depth_pi_le _ fun idx => ?_
  dsimp only [padWordBitCircuit]
  split_ifs
  · exact (Circuit.depth_oneGate _ _).le
  · simp
  · exact (Threshold.depth_constGate ℓ false).le

private theorem size_padWordCircuit_le (ℓ : ℕ) : (padWordCircuit ℓ).size ≤ 2 * ℓ + 1 := by
  rw [padWordCircuit, Circuit.size_pi]
  refine (Finset.sum_le_card_nsmul Finset.univ _ 1 fun idx _ => ?_).trans_eq (by simp)
  dsimp only [padWordBitCircuit]
  split_ifs
  · simp
  · simp
  · exact (Threshold.size_constGate ℓ false).le

private def dotSeedCircuit (m : ℕ) (seed : List Bool) : Circuit Threshold.signature m 1 :=
  (Threshold.parityCircuit m).comp (Circuit.pi fun i : Fin m =>
    if seed.getD i.val false then Circuit.wiring Threshold.signature fun _ => i
    else Threshold.constGate m false)

private theorem eval_dotSeedCircuit (m : ℕ) (seed : List Bool) (u : BitString m) :
    (dotSeedCircuit m seed).eval Threshold.interpretation u 0 =
      (BitString.LinearHash.wordHash 1 seed (List.ofFn u)).headD false := by
  rw [dotSeedCircuit, Circuit.eval_comp,
    Circuit.computes_single_iff.mp Threshold.computes_parityCircuit,
    BitString.LinearHash.wordHash_eq_ofFn, List.ofFn_succ, List.ofFn_zero, List.headD_cons,
    BitString.LinearHash.hash, parity, parityOn_eq_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Circuit.eval_pi]
  cases h : seed.getD i.val false <;>
    simp [BitString.ofList, -List.getD_eq_getElem?_getD, h, Threshold.eval_constGate,
      Bool.mul_eq_and]

private theorem depth_dotSeedCircuit_le (m : ℕ) (seed : List Bool) :
    (dotSeedCircuit m seed).depth ≤ 4 := by
  have hmask : (Circuit.pi fun i : Fin m =>
      if seed.getD i.val false then Circuit.wiring Threshold.signature fun _ => i
      else Threshold.constGate m false).depth ≤ 1 := by
    refine Circuit.depth_pi_le _ fun i => ?_
    split_ifs
    · simp
    · exact (Threshold.depth_constGate m false).le
  exact (Circuit.depth_comp_le _ _).trans (Nat.add_le_add Threshold.depth_parityCircuit_le hmask)

private theorem size_dotSeedCircuit_le (m : ℕ) (seed : List Bool) :
    (dotSeedCircuit m seed).size ≤ 3 * m + 1 := by
  have hmask : (Circuit.pi fun i : Fin m =>
      if seed.getD i.val false then Circuit.wiring Threshold.signature fun _ => i
      else Threshold.constGate m false).size ≤ m := by
    rw [Circuit.size_pi]
    refine (Finset.sum_le_card_nsmul Finset.univ _ 1 fun i _ => ?_).trans_eq (by simp)
    split_ifs
    · simp
    · exact (Threshold.size_constGate m false).le
  rw [dotSeedCircuit, Circuit.size_comp, Threshold.size_parityCircuit]
  omega

/-- **Fixed-depth unweighted threshold (`TC⁰`) circuit for 1-bit hashed Naor-Reingold over
`schnorrGroups`** ([NaorReingold2004, Section 4.3, Theorem 4.5], author copy `gdh.pdf`, printed
p. 21 / PDF p. 22): composes exponent subset product mod `q`, binary-power subset product
`g ^ e % p`, depth-1 `padWord` framing, and `Threshold.parityCircuit` for the linear-hash inner
product. -/
noncomputable def nrTC0Circuit (d : SchnorrGroup.Desc) {n : ℕ} (seed : List Bool)
    (α₀ : ZMod d.order) (α : Fin n → ZMod d.order) : Circuit Threshold.signature n 1 :=
  (dotSeedCircuit (2 * d.modulus.size + 1) seed).comp
    ((padWordCircuit d.modulus.size).comp
      ((Threshold.modSubsetProdCircuit d.order.size d.modulus 1
          (fun j : Fin d.order.size => d.generatorResidue ^ (2 ^ j.val) % d.modulus)).comp
        (Threshold.modSubsetProdCircuit n d.order α₀.val (fun i => (α i).val))))

/-- `nrTC0Circuit` computes `schnorrNRBit d seed α₀ α` exactly. -/
theorem computes_nrTC0Circuit (d : SchnorrGroup.Desc) {n : ℕ} (seed : List Bool)
    (α₀ : ZMod d.order) (α : Fin n → ZMod d.order) :
    (nrTC0Circuit d seed α₀ α).Computes Threshold.interpretation
      (single (schnorrNRBit d seed α₀ α)) := by
  refine Circuit.computes_single_iff.mpr fun x => ?_
  set e := Threshold.modSubsetProdVal d.order α₀.val (fun i => (α i).val) x
  have he_lt : e < 2 ^ d.order.size := (Nat.mod_lt _ d.prime_order.pos).trans (Nat.lt_size_self _)
  set y := d.generatorResidue ^ e % d.modulus
  have hy_lt : y < 2 ^ d.modulus.size :=
    (Nat.mod_lt _ d.prime_modulus.pos).trans (Nat.lt_size_self _)
  have h3 : List.ofFn ((padWordCircuit d.modulus.size).eval Threshold.interpretation
      (fun k : Fin d.modulus.size => y.testBit k.val)) = BitString.padWord d.modulus.size y.bits :=
    List.ext_getElem (by simp [BitString.length_padWord (Nat.size_eq_bits_len (n := y) ▸
        Nat.size_le.mpr hy_lt)]) fun i hi₁ hi₂ => by
      simp only [List.getElem_ofFn, eval_padWordCircuit hy_lt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi₂, Option.getD_some]
  simp only [nrTC0Circuit, Circuit.eval_comp,
    show (Threshold.modSubsetProdCircuit n d.order α₀.val (fun i => (α i).val)).eval
      Threshold.interpretation x = fun j : Fin d.order.size => e.testBit j.val from
      funext fun j => Threshold.eval_modSubsetProdCircuit α₀.val (fun i => (α i).val) x j,
    show (Threshold.modSubsetProdCircuit d.order.size d.modulus 1
      (fun j : Fin d.order.size => d.generatorResidue ^ (2 ^ j.val) % d.modulus)).eval
      Threshold.interpretation (fun j : Fin d.order.size => e.testBit j.val) =
      fun k : Fin d.modulus.size => y.testBit k.val from funext fun k => by
        rw [Threshold.eval_modSubsetProdCircuit, modSubsetProdVal_pow_mod _ _ _ _ he_lt],
    eval_dotSeedCircuit, h3, schnorrNRBit, PrimeOrderGroupFamily.linearHashKDF,
    PrimeOrderGroupFamily.SeededDesc.desc, PrimeOrderGroupFamily.SeededDesc.seed,
    schnorr_encode_naorReingoldEval, y, e]

/-- `nrTC0Circuit` has fixed depth at most `199`, independent of `n`, `d`, `seed`, `α₀`, and `α`. -/
theorem depth_nrTC0Circuit_le (d : SchnorrGroup.Desc) {n : ℕ} (seed : List Bool)
    (α₀ : ZMod d.order) (α : Fin n → ZMod d.order) :
    (nrTC0Circuit d seed α₀ α).depth ≤ 199 := by
  unfold nrTC0Circuit
  refine (Circuit.depth_comp_le _ _).trans ?_
  refine (Nat.add_le_add (depth_dotSeedCircuit_le _ _) (Circuit.depth_comp_le _ _)).trans ?_
  refine (Nat.add_le_add_left
    (Nat.add_le_add (depth_padWordCircuit_le _) (Circuit.depth_comp_le _ _)) _).trans ?_
  have h1 := Threshold.depth_modSubsetProdCircuit_le n d.order α₀.val (fun i => (α i).val)
  have h2 := Threshold.depth_modSubsetProdCircuit_le d.order.size d.modulus 1
    (fun j : Fin d.order.size => d.generatorResidue ^ (2 ^ j.val) % d.modulus)
  omega

/-- Gate-count upper bound for `nrTC0Circuit` in terms of `n`, `d.order.size`, and
`d.modulus.size`. -/
theorem size_nrTC0Circuit_le (d : SchnorrGroup.Desc) {n : ℕ} (seed : List Bool)
    (α₀ : ZMod d.order) (α : Fin n → ZMod d.order) :
    (nrTC0Circuit d seed α₀ α).size ≤
      Threshold.modSubsetProdWireBound n d.order.size +
        Threshold.modSubsetProdWireBound d.order.size d.modulus.size +
        8 * d.modulus.size + 5 := by
  simp only [nrTC0Circuit, Circuit.size_comp]
  have h1 := (Threshold.size_and_totalFanIn_modSubsetProdCircuit_le n d.order α₀.val
    (fun i => (α i).val)).1
  have h2 := (Threshold.size_and_totalFanIn_modSubsetProdCircuit_le d.order.size d.modulus 1
    (fun j : Fin d.order.size => d.generatorResidue ^ (2 ^ j.val) % d.modulus)).1
  have h3 := size_padWordCircuit_le d.modulus.size
  have h4 := size_dotSeedCircuit_le (2 * d.modulus.size + 1) seed
  omega

private theorem modSubsetProdWireBound_mono {n₁ n₂ ℓ₁ ℓ₂ : ℕ} (hn : n₁ ≤ n₂) (hℓ : ℓ₁ ≤ ℓ₂) :
    Threshold.modSubsetProdWireBound n₁ ℓ₁ ≤ Threshold.modSubsetProdWireBound n₂ ℓ₂ := by
  simp only [Threshold.modSubsetProdWireBound, Threshold.iteratedMulWireBound,
    Threshold.modConstWireBound]
  gcongr

private theorem polynomiallyBounded_modSubsetProdWireBound {a b : ℕ → ℕ}
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded fun n => Threshold.modSubsetProdWireBound (a n) (b n) := by
  simp only [Threshold.modSubsetProdWireBound, Threshold.iteratedMulWireBound,
    Threshold.modConstWireBound]
  have ha1 : PolynomiallyBounded fun n => a n + 1 := ha.add (PolynomiallyBounded.const 1)
  have hmul : PolynomiallyBounded fun n => (a n + 1) * b n := ha1.mul hb
  have hs : PolynomiallyBounded fun n => (a n + 1) * b n + 1 :=
    hmul.add (PolynomiallyBounded.const 1)
  have h1 : PolynomiallyBounded fun n =>
      200000 * (a n + 1 + 1) ^ 4 * (b n + 1) ^ 4 * ((a n + 1) * b n + 1 + 1) ^ 10 :=
    ((((PolynomiallyBounded.const 200000).mul
      ((ha1.add (PolynomiallyBounded.const 1)).pow 4)).mul
      ((hb.add (PolynomiallyBounded.const 1)).pow 4)).mul
      ((hs.add (PolynomiallyBounded.const 1)).pow 10))
  have h2 : PolynomiallyBounded fun n => 200000 * ((a n + 1) * b n + b n + 2) ^ 5 + 20000 :=
    ((PolynomiallyBounded.const 200000).mul
      (((hmul.add hb).add (PolynomiallyBounded.const 2)).pow 5)).add
      (PolynomiallyBounded.const 20000)
  exact ((hmul.add ((h1.add hmul).add (PolynomiallyBounded.const 20000))).add h2)

/-! ### `TC⁰` unlearnability from Schnorr-group DDH -/

-- Internal hard-distribution witness for the `TC⁰` unlearnability corollaries: draws exact uniform
-- `ZMod d.order` exponents matching `DDH.negligible_naorReingoldHashedGame_ideal_const` (#5293).
private noncomputable def schnorrNRBooleanEnsemble (setup : ℕ → PMF schnorrGroups.Desc)
    (n : ℕ) : PMF (BooleanFunction n) :=
  (schnorrGroups.seededSetup setup
    (schnorrGroups.linearHashSeedLen (fun _ => 1) (fun d => d.modulus.size)) n).bind fun ds =>
    (PMF.uniformOfFintype (ZMod (schnorrGroups.order ds.1))).bind fun α₀ =>
      (PMF.uniformOfFintype (Fin n → ZMod (schnorrGroups.order ds.1))).map fun α =>
        schnorrNRBit ds.1 ds.2 α₀ α

private theorem computableInPolyTime_modulus_size :
    ComputableInPolyTime (fun d : schnorrGroups.Desc => d.modulus.size)
      schnorrGroups.encDesc encUnary := by
  have hmod : ComputableInPolyTime SchnorrGroup.Desc.modulus schnorrGroups.encDesc encNat :=
    SchnorrGroup.computableInPolyTime_modulus
  have hlen := (ComputableInPolyTime.encoding_length encNat).comp hmod
  exact hlen.of_enc_eq fun d => congrArg encUnary (Nat.size_eq_bits_len d.modulus).symm

private theorem length_schnorr_encode_le_modulus_size (d : schnorrGroups.Desc)
    (x : schnorrGroups.Carrier d) :
    (schnorrGroups.encode d x).length ≤ d.modulus.size := by
  have : NeZero d.modulus := ⟨d.prime_modulus.ne_zero⟩
  change (((((Additive.toMul x : Subgroup.zpowers (SchnorrGroup.generatorUnit d)) :
    (ZMod d.modulus)ˣ) : ZMod d.modulus).val).bits).length ≤ d.modulus.size
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le_size
    (ZMod.val_lt (((Additive.toMul x : Subgroup.zpowers (SchnorrGroup.generatorUnit d)) :
      (ZMod d.modulus)ˣ) : ZMod d.modulus)).le

private theorem modulus_and_order_size_le_encDesc (d : schnorrGroups.Desc) :
    d.modulus.size ≤ (schnorrGroups.encDesc d).length ∧
      d.order.size ≤ (schnorrGroups.encDesc d).length := by
  have h1 : (encNat d.modulus).length ≤
      (encProd encNat (encProd encNat encNat) (d.modulus, d.order, d.generatorResidue)).length :=
    length_le_encProd_left encNat (encProd encNat encNat) (d.modulus, d.order, d.generatorResidue)
  have h2 : (encNat d.order).length ≤
      (encProd encNat (encProd encNat encNat) (d.modulus, d.order, d.generatorResidue)).length :=
    (length_le_encProd_left encNat encNat (d.order, d.generatorResidue)).trans
      (length_le_encProd_right encNat (encProd encNat encNat)
        (d.modulus, d.order, d.generatorResidue))
  exact ⟨(Nat.size_eq_bits_len d.modulus).symm.trans_le h1,
    (Nat.size_eq_bits_len d.order).symm.trans_le h2⟩

private theorem booleanPRFRealGame_schnorrNR_eq (setup : ℕ → PMF schnorrGroups.Desc)
    (adversary : OracleDistinguisher) (n : ℕ) :
    booleanPRFRealGame (schnorrNRBooleanEnsemble setup) adversary n =
      schnorrGroups.naorReingoldHashedRealGame setup id (fun _ => 1) (fun d => d.modulus.size)
        (fun k _ => adversary k []) n := by
  simp only [booleanPRFRealGame, schnorrNRBooleanEnsemble,
    PrimeOrderGroupFamily.naorReingoldHashedRealGame, PMF.monad_bind_eq_bind, PMF.bind_bind, id_eq]
  refine congrArg (PMF.bind _) (funext fun ds => congrArg (PMF.bind _) (funext fun α₀ => ?_))
  refine (PMF.bind_map _ _ _).trans (congrArg (PMF.bind _) (funext fun α => ?_))
  simp only [Function.comp_def, evalBooleanOracle, ProbOracleComp.eval_run, ProbComp.eval_pure]
  refine congrArg (OracleComp.interpret · _) (funext fun q => ?_)
  cases q with
  | inl _ => rfl
  | inr req =>
    dsimp only [OracleComp.sumHandler, booleanOracle]
    split_ifs <;> congr 1

private theorem booleanPRFIdealGame_eq_schnorrNR_ideal (setup : ℕ → PMF schnorrGroups.Desc)
    (adversary : OracleDistinguisher) (n : ℕ) :
    booleanPRFIdealGame adversary n =
      schnorrGroups.naorReingoldHashedIdealGame setup id (fun _ => 1) (fun d => d.modulus.size)
        (fun k _ => adversary k []) n := by
  let e : (BitString n → BitString 1) ≃ BooleanFunction n :=
    { toFun := fun g x => g x 0
      invFun := fun f x _ => f x
      left_inv := fun g => funext fun x => funext fun i => by rw [Subsingleton.elim i 0]
      right_inv := fun _ => rfl }
  rw [booleanPRFIdealGame, ← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  simp only [PrimeOrderGroupFamily.naorReingoldHashedIdealGame, PMF.monad_bind_eq_bind,
    PMF.bind_const, Function.comp_def, id_eq]
  refine congrArg (PMF.bind _) (funext fun g => ?_)
  simp only [evalBooleanOracle, ProbOracleComp.eval_run, ProbComp.eval_pure]
  refine congrArg (OracleComp.interpret · _) (funext fun q => ?_)
  cases q with
  | inl _ => rfl
  | inr req =>
    dsimp only [OracleComp.sumHandler, booleanOracle, e]
    split_ifs <;> simp [List.ofFn_succ]

-- Internal ideal-key-sampling step (not a cited PRF-security headline; #5293): wraps
-- `DDH.negligible_naorReingoldHashedGame_ideal_const` to supply a `BooleanPRF` hard-distribution
-- witness supported on functions computable by `nrTC0Circuit`.
private theorem schnorrGroups_ddh_booleanPRF_nr {setup : ℕ → PMF schnorrGroups.Desc}
    {descBound : ℕ → ℕ} (hDDH : schnorrGroups.DDH setup)
    (hdesc_poly : PolynomiallyBounded descBound)
    (hdesc : ∀ n, ∀ d ∈ (setup n).support, (schnorrGroups.encDesc d).length ≤ descBound n) :
    BooleanPRF (schnorrNRBooleanEnsemble setup) := by
  intro adversary hadversary
  have hadv' : IsOraclePPT encBool (fun k _ => adversary k []) :=
    (hadversary.on.preprocess (prepare := fun p : ℕ × List Bool => (p.1, []))
      (by realize_ppt)).isOraclePPT
  simpa only [booleanPRFRealGame_schnorrNR_eq, booleanPRFIdealGame_eq_schnorrNR_ideal setup] using
    PrimeOrderGroupFamily.DDH.negligible_naorReingoldHashedGame_ideal_const (F := schnorrGroups)
      (inLen := id) (bound := fun d : schnorrGroups.Desc => d.modulus.size)
      (descBound := descBound) 1 hDDH ComputableInPolyTime.id' computableInPolyTime_modulus_size
      hdesc_poly hdesc (fun _ d _ x => length_schnorr_encode_le_modulus_size d x) hadv'

/-- **Uniform polynomial-time `TC⁰` unlearnability from Schnorr-group DDH** (forward
PRF-to-unlearnability direction motivated by [GGM1986], Section 4 locators unchecked and converse
open on `#4927`, combined with the `nrTC0Circuit` evaluation of
[NaorReingold2004, Section 4.3, Theorem 4.5], author copy `gdh.pdf`, printed p. 21 / PDF p. 22):
under `schnorrGroups.DDH setup` with polynomially bounded descriptions, there exists a
polynomially bounded `s` such that unweighted threshold circuits of fixed depth `199` and size `s n`
are not `WeaklyUniformQueryLearnable`.

The proof uses the ideal-key-sampling DDH step
`PrimeOrderGroupFamily.DDH.negligible_naorReingoldHashedGame_ideal_const` (exact uniform
`ZMod d.order` exponents; `#5293`) strictly as an internal hard-distribution witness; this does not
weaken the unlearnability conclusion because every function in its support is computed by
`nrTC0Circuit`. -/
theorem schnorrGroups_ddh_exists_tc0_not_weaklyUniformQueryLearnable
    {setup : ℕ → PMF schnorrGroups.Desc} {descBound : ℕ → ℕ}
    (hDDH : schnorrGroups.DDH setup) (hdesc_poly : PolynomiallyBounded descBound)
    (hdesc : ∀ n, ∀ d ∈ (setup n).support, (schnorrGroups.encDesc d).length ≤ descBound n) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
      ¬ WeaklyUniformQueryLearnable (fun n => thresholdCircuitClass n 199 (s n)) := by
  let s (n : ℕ) : ℕ :=
    Threshold.modSubsetProdWireBound n (descBound n) +
      Threshold.modSubsetProdWireBound (descBound n) (descBound n) +
      8 * descBound n + 5
  have hs : PolynomiallyBounded s :=
    (((polynomiallyBounded_modSubsetProdWireBound PolynomiallyBounded.id hdesc_poly).add
      (polynomiallyBounded_modSubsetProdWireBound hdesc_poly hdesc_poly)).add
      ((PolynomiallyBounded.const 8).mul hdesc_poly)).add (PolynomiallyBounded.const 5)
  refine ⟨s, hs,
    BooleanPRF.not_weaklyUniformQueryLearnable
      (schnorrGroups_ddh_booleanPRF_nr hDDH hdesc_poly hdesc)
      (Eventually.of_forall fun n f hf => ?_)⟩
  simp only [schnorrNRBooleanEnsemble, PrimeOrderGroupFamily.seededSetup, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hf
  obtain ⟨⟨d, seed⟩, ⟨d', hd', _, _, hds⟩, α₀, -, hfα⟩ := hf
  cases hds
  obtain ⟨α, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hfα
  obtain ⟨hmod, hord⟩ := modulus_and_order_size_le_encDesc d
  have hB := hdesc n d hd'
  refine ⟨nrTC0Circuit d seed α₀ α, computes_nrTC0Circuit d seed α₀ α,
    depth_nrTC0Circuit_le d seed α₀ α, (size_nrTC0Circuit_le d seed α₀ α).trans ?_⟩
  dsimp only [s]
  have hm1 := modSubsetProdWireBound_mono (le_refl n) (hord.trans hB)
  have hm2 := modSubsetProdWireBound_mono (hord.trans hB) (hmod.trans hB)
  omega

/-- Majority-basis (`TC⁰`) counterpart of
`schnorrGroups_ddh_exists_tc0_not_weaklyUniformQueryLearnable`: under `schnorrGroups.DDH setup` with
polynomially bounded descriptions, there exists a polynomially bounded `s` such that majority
circuits of fixed depth `398` and size `s n` are not `WeaklyUniformQueryLearnable` (using the same
internal ideal-key-sampling DDH hard-distribution witness). -/
theorem schnorrGroups_ddh_exists_majority_tc0_not_weaklyUniformQueryLearnable
    {setup : ℕ → PMF schnorrGroups.Desc} {descBound : ℕ → ℕ}
    (hDDH : schnorrGroups.DDH setup) (hdesc_poly : PolynomiallyBounded descBound)
    (hdesc : ∀ n, ∀ d ∈ (setup n).support, (schnorrGroups.encDesc d).length ≤ descBound n) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
      ¬ WeaklyUniformQueryLearnable (fun n => majorityCircuitClass n 398 (s n)) := by
  obtain ⟨s, hs, hnot⟩ := schnorrGroups_ddh_exists_tc0_not_weaklyUniformQueryLearnable
    hDDH hdesc_poly hdesc
  refine ⟨fun n => 3 * s n, by fun_prop, fun hlearn =>
    hnot (hlearn.mono (Eventually.of_forall fun n =>
      thresholdCircuitClass_subset_majorityCircuitClass n 199 (s n)))⟩

/-! ### Inline boundary witnesses -/

-- Non-vacuity witness: the constant-false function on `n` bits lies in `circuitSizeClass n 1`,
-- `thresholdCircuitClass n 1 1`, and `majorityCircuitClass n 2 3`.
private example (n : ℕ) :
    (fun _ : BitString n => false) ∈ circuitSizeClass n 1 ∧
      (fun _ : BitString n => false) ∈ thresholdCircuitClass n 1 1 ∧
      (fun _ : BitString n => false) ∈ majorityCircuitClass n 2 3 := by
  have htc : (fun _ : BitString n => false) ∈ thresholdCircuitClass n 1 1 :=
    ⟨Threshold.constGate n false,
      Circuit.computes_single_iff.mpr fun x => Threshold.eval_constGate n false x 0,
      (Threshold.depth_constGate n false).le, (Threshold.size_constGate n false).le⟩
  refine ⟨?_, htc, thresholdCircuitClass_subset_majorityCircuitClass n 1 1 htc⟩
  exact (Synthesis.of_forall_eq_const (n := n) false fun _ => rfl).complexity_le

end Cslib.MachineLearning.UniformLearning
