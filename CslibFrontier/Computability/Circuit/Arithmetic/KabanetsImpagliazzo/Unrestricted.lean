/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.ModPIT
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Encoding.Check
import CslibFrontier.Computability.Circuit.Arithmetic.EncodingSize
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.LaplaceCheck
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.TruthTable
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Time.Subexp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Rpow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.NumberTheory.Bertrand

/-!
# Kabanets–Impagliazzo lower bounds for unrestricted-constant `ℤ`-circuits (`VP ℤ`)

This module extends the division-free Kabanets–Impagliazzo theorem
(`CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo`) from bounded-bit-size
integer arithmetic circuits to **unrestricted-constant** division-free integer arithmetic circuits:
Valiant's class `VP ℤ` and its subexponential-gate-count counterpart
`PolynomialFamily.HasSubexpSizeCircuits` (#16470, #891), following [KabanetsImpagliazzo2004] and
the 2007-01-08 web draft [AroraBarak07].

## Proof idea

A circuit `c` in `VP ℤ` (or with subexponential gate count) may contain arbitrarily large integer
constants whose binary encodings are far larger than `c.size`. However, for any prime `p`, the
canonical reduction `ℤ →+* ZMod p` is a total ring homomorphism, so replacing every constant `z`
by `z % p` (`reduceIntCircuitMod`) preserves the gate count and the formal polynomial modulo `p`
while capping every constant's magnitude below `p`
(`length_encIntArithCode_reduceIntCircuitMod_le`).

To certify bit `i` of `ZeroOnePermanent A` for an `m`-row Boolean table `A`, given a chain
`c 0, …, c m` of integer circuits of size at most `S` computing the generic permanents:

1. By Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), choose a prime `p` in
   `(2 ^ E, 2 ^ (E + 1)]` with `E = m * m + (S + (m + 1) * (S + 2) + 4) + 1`. Then `p` exceeds
   `2 ^ (m * m + 1) > ZeroOnePermanent A`, exceeds `2 ^ (s_k + 1)` for every Laplace-check circuit
   of the reduced chain, and has only `O((m + S + 1) ^ 2)` bits.
2. Guess `p` together with the raw codes of `reduceIntCircuitMod p (c k)` for `k ≤ m`; the entire
   witness has encoded length at most `512 * (m + S + 1) ^ 4`, independent of the original
   constants' bit lengths.
3. Verify `2 ^ (m * m + 1) ≤ p`, well-formedness of all `m + 1` codes, and bit `i` of candidate
   `m` evaluated on `A` modulo `p` (`intModularOutputs`), and query `ModPIT` conjunctively on all
   `m + 1` Laplace-expansion checks (`laplaceBaseCode`, `laplaceStepCode`). Because
   `forall_polynomial_laplaceCheck_eq_zero_iff` holds over every commutative ring (in particular
   `ZMod p`), membership of all `m + 1` checks in `ModPIT` certifies both primality of `p` and
   `C k ≡ perm_k (mod p)` for every `k ≤ m`, recovering `ZeroOnePermanent A` exactly.
4. Plugging the resulting `NP ∩ coNP` and `NSUBEXP ∩ coNSUBEXP` bounds for
   `bitGraph encBoolTable ZeroOnePermanent` into
   `exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP` (and combining with `image_ModPIT_mem_coRP`
   and `polyTimeReducible_ModPIT_image`) yields the unrestricted-constant Kabanets–Impagliazzo
   disjunctions under `ModPIT ∈ NSUBEXP`, `ModPIT ∈ NP`, `coRP ⊆ NSUBEXP`, `coRP ⊆ NP`, and
   `BPP = P`.

## Scope and limitations

* **Exact identity-testing hypothesis (`ModPIT`, not `IntPIT`).** The direct identity-testing
  hypotheses here are on large-prime modular PIT (`ModPIT` over `ZMod p`, `2 ^ (c.size + 1) ≤ p`).
  This module does **not** claim that `IntPIT ∈ P` (or `PITInP`) over `ℤ`/`ℚ` alone implies
  `NEXP ⊄ P/poly ∨ permFamily ℤ ∉ VP ℤ`; rather, `ModPIT ∈ coRP` (`image_ModPIT_mem_coRP`) yields
  the `coRP ⊆ NSUBEXP`, `coRP ⊆ NP`, and `BPP = P` consequences unconditionally from those
  derandomization assumptions.
* **Division-free `ℤ`-circuits and 0/1 permanent oracle.** Constants are arbitrary integers (not
  arbitrary rationals with unboundedly large denominators, which could be divisible by every small
  prime), circuits are division-free (`arithSignature ℤ`), and the verification theorems target
  `bitGraph encBoolTable ZeroOnePermanent`. Arithmetic circuits with division and integer-matrix
  permanent oracles are outside this module.
* **Independence from `Separation/*`.** This module does not import any
  `Circuit/Arithmetic/Separation/*` module (directly or transitively).

## Main definitions

* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasSubexpSizeCircuits`: division-free arithmetic
  circuits of gate count `2 ^ n ^ o(1)` with unrestricted scalar constants.
* `Cslib.Circuits.Arithmetic.reduceIntCircuitMod`: replace every integer constant gate `z` by
  `z % p`.

## Main results

* `Cslib.Circuits.Arithmetic.VP.hasSubexpSizeCircuits`,
  `Cslib.Circuits.Arithmetic.PolynomialFamily.HasSubexpBitSizeIntCircuits.hasSubexpSizeCircuits`:
  `VP K` and `HasSubexpBitSizeIntCircuits` both imply `HasSubexpSizeCircuits`.
* `Cslib.Circuits.Arithmetic.size_reduceIntCircuitMod`,
  `Cslib.Circuits.Arithmetic.map_polynomial_reduceIntCircuitMod`,
  `Cslib.Circuits.Arithmetic.length_encIntArithCode_reduceIntCircuitMod_le`: modular constant
  reduction preserves gate count and polynomial modulo `p`, and bounds encoded code length solely
  in terms of `n`, `m`, `c.size`, and the bit width of `p`.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NP_of_ModPIT`,
  `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_coNP_of_ModPIT`,
  `Cslib.Circuits.Arithmetic.PWithOracle_bitGraph_zeroOnePermanent_subset_of_ModPIT`: under
  `ModPIT ∈ NP encModPIT` and `permFamily ℤ ∈ VP ℤ`, the 0/1 permanent bit graph lies in
  `NP ∩ coNP` and `P` with that oracle lies in `NP ∩ coNP`.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP`,
  `Cslib.Circuits.Arithmetic.compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP`:
  under `ModPIT ∈ NSUBEXP encModPIT` and `permFamily ℤ ∈ VP ℤ`, the 0/1 permanent bit graph and its
  complement lie in `NSUBEXP`.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits`,
  `Cslib.Circuits.Arithmetic.compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits`:
  under `ModPIT ∈ NP encModPIT` and `(permFamily ℤ).HasSubexpSizeCircuits`, the 0/1 permanent bit
  graph and its complement lie in `NSUBEXP`.
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_VP_of_ModPIT_mem_NSUBEXP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_VP_of_coRP_subset_NSUBEXP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_VP_of_BPP_eq_P`: disjunctions yielding
  `NEXP ⊄ P/poly ∨ permFamily ℤ ∉ VP ℤ`.
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_subexp_of_ModPIT_mem_NP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_subexp_of_coRP_subset_NP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_subexp_of_BPP_eq_P`: disjunctions yielding
  `NEXP ⊄ P/poly ∨ ¬ (permFamily ℤ).HasSubexpSizeCircuits`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds*][KabanetsImpagliazzo2004] (primary PDF not checked offline)
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Complexity Cslib.Circuits.Boolean MvPolynomial Filter _root_.Turing.MultiTapeTM

universe u

/-! ### Subexponential-size arithmetic circuits with unrestricted constants -/

/-- The polynomials of `f` are computed by division-free arithmetic circuits over `K` of gate
count `2 ^ n ^ o(1)`, with no bound on the bit length or size of the scalar constants: for every
`ε > 0`, `(c n).size` is eventually at most `2 ^ ⌈n ^ ε⌉`. One nonuniform choice of circuits
serves every `ε`. -/
@[expose] def PolynomialFamily.HasSubexpSizeCircuits {K : Type u} [CommSemiring K]
    (f : PolynomialFamily K) : Prop :=
  ∃ c : ∀ n, Circuit (arithSignature K) (f.vars n) 1,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (c n).size ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊) ∧
      ∀ n, (c n).polynomial 0 = f.poly n

/-- Every family in `VP K` has subexponential-size division-free arithmetic circuits over `K`. -/
theorem VP.hasSubexpSizeCircuits {K : Type u} [CommSemiring K] {f : PolynomialFamily K}
    (hf : f ∈ VP K) : f.HasSubexpSizeCircuits :=
  let ⟨_, c, hc, hpoly⟩ := hf
  ⟨c, fun _ hε => hc.eventually_le_two_pow_ceil_rpow hε, hpoly⟩

/-- Subexponential encoded bit size implies subexponential gate count, since `encIntArithCircuit`
charges at least one bit per gate. -/
theorem PolynomialFamily.HasSubexpBitSizeIntCircuits.hasSubexpSizeCircuits
    {f : PolynomialFamily ℤ} (hf : f.HasSubexpBitSizeIntCircuits) : f.HasSubexpSizeCircuits :=
  let ⟨c, hc, hpoly⟩ := hf
  ⟨c, fun ε hε => (hc ε hε).mono fun n hn =>
    (Circuit.size_le_length_encCircuit (σ := arithSignature ℤ) (ArithOp.encoding encIntBin)
      (⟨f.vars n, c n⟩ : Σ m, Circuit (arithSignature ℤ) m 1)).trans hn,
    hpoly⟩

/-! ### Reducing integer circuit constants modulo `p` -/

/-- Replace every constant gate `z : ℤ` of an integer arithmetic circuit by its canonical residue
`z % p`, leaving all addition and multiplication gates and wires unchanged. -/
@[expose] def reduceIntCircuitMod (p : ℕ) {n m : ℕ} (c : Circuit (arithSignature ℤ) n m) :
    Circuit (arithSignature ℤ) n m :=
  c.mapOp (ArithOp.map fun z : ℤ => z % (p : ℤ))

/-- Reducing constants modulo `p` preserves the number of gates. -/
@[simp] theorem size_reduceIntCircuitMod (p : ℕ) {n m : ℕ}
    (c : Circuit (arithSignature ℤ) n m) :
    (reduceIntCircuitMod p c).size = c.size :=
  Circuit.size_mapOp _

/-- Reducing constants modulo `p` preserves every output polynomial after reducing coefficients into
`ZMod p`. -/
theorem map_polynomial_reduceIntCircuitMod (p : ℕ) {n m : ℕ}
    (c : Circuit (arithSignature ℤ) n m) (j : Fin m) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) ((reduceIntCircuitMod p c).polynomial j) =
      MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial j) := by
  rw [← Circuit.polynomial_mapOp_ringHom, reduceIntCircuitMod, ← Circuit.mapOp_comp,
    ArithOp.map_comp, ← Circuit.polynomial_mapOp_ringHom]
  have hfn : (Int.castRingHom (ZMod p) ∘ fun z : ℤ => z % (p : ℤ)) =
      (Int.castRingHom (ZMod p) : ℤ → ZMod p) :=
    funext fun z => ZMod.intCast_mod z p
  rw [hfn]

/-- For `0 < p ≤ 2 ^ W`, the raw binary encoding of `reduceIntCircuitMod p c` is bounded solely in
terms of `n`, `m`, `c.size`, and `W`, with no dependence on the original constants of `c`. -/
theorem length_encIntArithCode_reduceIntCircuitMod_le {p n m W : ℕ} (hp : 0 < p) (hpW : p ≤ 2 ^ W)
    (c : Circuit (arithSignature ℤ) n m) :
    (encIntArithCode (reduceIntCircuitMod p c).code).length ≤
      2 * (c.size * (2 * (2 * (W + 2) + 1 + 2 * (2 * (n + c.size) + 1)) + 1)) + 1 +
        m * (2 * (n + c.size) + 1) := by
  have hop : ∀ g ∈ (reduceIntCircuitMod p c).code.1,
      (ArithOp.encoding encIntBin g.1).length ≤ W + 2 := by
    intro g hg
    rw [reduceIntCircuitMod, Circuit.code_mapOp] at hg
    obtain ⟨⟨op, _⟩, -, rfl⟩ := List.mem_map.mp hg
    cases op with
    | add => change (encSum encBool encIntBin (.inl false)).length ≤ W + 2; simp
    | mul => change (encSum encBool encIntBin (.inl true)).length ≤ W + 2; simp
    | const z =>
      change (encSum encBool encIntBin (.inr (z % (p : ℤ)))).length ≤ W + 2
      have h0 : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (by omega)
      have hlt : z % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos z (by omega)
      have hsz : (z % (p : ℤ)).natAbs.size ≤ W := Nat.size_le.mpr (by omega)
      enc_len [length_encIntBin]
  have hwire : ∀ w : Wire n (reduceIntCircuitMod p c).size,
      (encNat w.toNat).length ≤ n + c.size := fun w =>
    (length_encNat_le_self _).trans (by simpa only [size_reduceIntCircuitMod] using w.toNat_lt.le)
  simpa only [size_reduceIntCircuitMod] using
    length_encCode_le encIntBin (reduceIntCircuitMod p c) hop hwire

/-! ### Modular Laplace-expansion check and 0/1-table evaluation -/

private abbrev IntArithCode := List (ArithOp ℤ × List ℕ) × List ℕ

private abbrev ModWitness := ℕ × List IntArithCode

private abbrev encModWitness : ModWitness ↪ List Bool :=
  encProd encNat (encList encIntArithCode)

private abbrev encPermInst : (List (List Bool) × ℕ) ↪ List Bool :=
  encProd encBoolTable encNat

/-- Mapping coefficients of a Laplace check circuit along a ring homomorphism agrees with forming
the Laplace check of the coefficient-mapped chain. -/
private theorem map_polynomial_laplaceCheck {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (C : (k : Fin (m + 1)) → Circuit (arithSignature R) (k * k) 1) (k : Fin (m + 1)) :
    MvPolynomial.map φ ((laplaceCheck C k).polynomial 0) =
      (laplaceCheck (fun j => (C j).mapOp (ArithOp.map φ)) k).polynomial 0 := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [laplaceCheck_zero, polynomial_laplaceBaseCircuit, map_sub, map_one,
      Circuit.polynomial_mapOp_ringHom]
  · simp only [laplaceCheck_succ, polynomial_laplaceStepCircuit, map_sub, map_sum, map_mul,
      Circuit.polynomial_mapOp_ringHom]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hren : MvPolynomial.map φ (rename (minorIndex j i) ((C j.castSucc).polynomial 0)) =
        rename (minorIndex j i) (MvPolynomial.map φ ((C j.castSucc).polynomial 0)) := by
      have hhom : (MvPolynomial.map φ).comp (rename (minorIndex j i)).toRingHom =
          (rename (minorIndex j i)).toRingHom.comp (MvPolynomial.map φ) :=
        MvPolynomial.ringHom_ext (fun r => by simp) (fun v => by simp)
      exact RingHom.congr_fun hhom _
    rw [hren]
    simp [genericMatrix]

/-- Every Laplace check of an integer chain vanishes modulo `p` iff every circuit in the chain
computes the generic permanent modulo `p`. -/
private theorem forall_map_laplaceCheck_eq_zero_iff (p : ℕ) {m : ℕ}
    (C : (k : Fin (m + 1)) → Circuit (arithSignature ℤ) (k * k) 1) :
    (∀ k, MvPolynomial.map (Int.castRingHom (ZMod p)) ((laplaceCheck C k).polynomial 0) = 0) ↔
      ∀ k, MvPolynomial.map (Int.castRingHom (ZMod p)) ((C k).polynomial 0) =
        (genericMatrix (ZMod p) k).permanent := by
  simp_rw [map_polynomial_laplaceCheck (Int.castRingHom (ZMod p)) C]
  rw [forall_polynomial_laplaceCheck_eq_zero_iff]
  simp_rw [Circuit.polynomial_mapOp_ringHom]

/-- Uniform gate-count bound on every Laplace-check circuit of a chain of circuits of size `≤ S`. -/
private theorem size_laplaceCheck_le {m S : ℕ}
    {C : (k : Fin (m + 1)) → Circuit (arithSignature ℤ) (k * k) 1}
    (hS : ∀ k, (C k).size ≤ S) (k : Fin (m + 1)) :
    (laplaceCheck C k).size ≤ S + (m + 1) * (S + 2) + 4 := by
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [laplaceCheck_zero, size_laplaceBaseCircuit]
    have h0 := hS 0
    omega
  · rw [laplaceCheck_succ, size_laplaceStepCircuit]
    have h1 := hS j.castSucc
    have h2 := hS j.succ
    have hj : j.val + 1 ≤ m + 1 := by omega
    have hmul : (j.val + 1) * ((C j.castSucc).size + 2) ≤ (m + 1) * (S + 2) :=
      Nat.mul_le_mul hj (by omega)
    omega

/-- Row-major 0/1 entries of an `m`-row Boolean table `A` (missing entries default to `0`). -/
private def boolTableRowMajor (A : List (List Bool)) : List ℕ :=
  (List.range (A.length * A.length)).map fun idx =>
    ((A.getD (idx / A.length) []).getD (idx % A.length) false).toNat

/-- Evaluating a circuit that computes the generic `m × m` permanent modulo `p` on the row-major
entries of an `m`-row Boolean table `A` recovers `ZeroOnePermanent A` whenever
`2 ^ (m * m + 1) ≤ p`. -/
private theorem intModularOutputs_boolTableRowMajor (A : List (List Bool)) {p : ℕ}
    (hp : 2 ^ (A.length * A.length + 1) ≤ p)
    {C : Circuit (arithSignature ℤ) (A.length * A.length) 1}
    (hC : MvPolynomial.map (Int.castRingHom (ZMod p)) (C.polynomial 0) =
      (genericMatrix (ZMod p) A.length).permanent) :
    intModularOutputs p (boolTableRowMajor A) C.code = [ZeroOnePermanent A] := by
  let m := A.length
  have hp1 : 1 < p := (Nat.one_lt_two_pow (Nat.succ_ne_zero (m * m))).trans_le hp
  have hne : NeZero p := ⟨by omega⟩
  let pt : Fin (m * m) → ℤ := fun q =>
    let ij := finProdFinEquiv.symm q
    (boolTableMatrix A ij.1 ij.2 : ℕ)
  have hinputs : boolTableRowMajor A = List.ofFn fun q => ((pt q : ℤ) : ZMod p).val := by
    refine List.ext_getElem (by simp [boolTableRowMajor, m]) fun idx h₁ _ => ?_
    have hidx : idx < m * m := by simpa [boolTableRowMajor, m] using h₁
    have hdiv : idx / m < m := Nat.div_lt_of_lt_mul hidx
    simp only [boolTableRowMajor, List.getElem_map, List.getElem_range, List.getElem_ofFn, pt, m,
      boolTableMatrix_apply, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat,
      Int.cast_natCast, Fin.getElem_fin]
    rw [ZMod.val_natCast_of_lt ((Bool.toNat_le _).trans_lt hp1), List.getD_eq_getElem _ _ hdiv]
  have heval : ((C.eval (arithInterpretation ℤ) pt 0 : ℤ) : ZMod p) =
      (ZeroOnePermanent A : ZMod p) := by
    have hmap : ((C.eval (arithInterpretation ℤ) pt 0 : ℤ) : ZMod p) =
        MvPolynomial.eval (fun q => (pt q : ZMod p))
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (C.polynomial 0)) := by
      rw [← Circuit.eval_polynomial, MvPolynomial.eval_map]
      change Int.castRingHom (ZMod p) (MvPolynomial.eval₂ (RingHom.id ℤ) pt (C.polynomial 0)) = _
      rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
      rfl
    rw [hmap, hC, RingHom.map_permanent, ZeroOnePermanent, ← Nat.coe_castRingHom,
      (Nat.castRingHom (ZMod p)).map_permanent]
    congr 1; ext i j
    have hpt : pt (finProdFinEquiv (i, j)) = (boolTableMatrix A i j : ℕ) := by
      dsimp only [pt, m]; rw [Equiv.symm_apply_apply]
    simp [genericMatrix, hpt]
  have hperm_lt : ZeroOnePermanent A < p := by
    have hfac : ZeroOnePermanent A ≤ m.factorial := by
      rw [zeroOnePermanent_eq_card]
      exact (Finset.card_filter_le _ _).trans (by simp [Fintype.card_perm, m])
    have hpow : m.factorial ≤ 2 ^ (m * m) :=
      (Nat.factorial_le_pow m).trans
        ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le m).trans_eq (pow_mul _ _ _).symm)
    exact (hfac.trans hpow).trans_lt
      ((Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)).trans_le hp)
  rw [hinputs, intModularOutputs_code, List.ofFn_succ, List.ofFn_zero, heval,
    ZMod.val_natCast_of_lt hperm_lt]

/-! ### Raw candidate chains and polynomial-time modular verification -/

private def modCandidate (codes : List IntArithCode) (k : ℕ) :
    Option (Circuit (arithSignature ℤ) (k * k) 1) :=
  Circuit.ofCode (k * k) 1 (codes.getD k ([], []))

private def modChainValid (m : ℕ) (codes : List IntArithCode) : Bool :=
  (List.range (m + 1)).all fun k => (modCandidate codes k).isSome

private def modFallbackCircuit : Σ n, Circuit (arithSignature ℤ) n 1 :=
  ⟨0, Circuit.oneGate (σ := arithSignature ℤ) (ArithOp.const 0) Fin.elim0⟩

private def modLaplaceQuery (codes : List IntArithCode) :
    ℕ → Σ n, Circuit (arithSignature ℤ) n 1
  | 0 =>
    match modCandidate codes 0 with
    | some C => ⟨0 * 0, laplaceBaseCircuit C⟩
    | none => modFallbackCircuit
  | k + 1 =>
    match modCandidate codes k, modCandidate codes (k + 1) with
    | some C, some C' => ⟨(k + 1) * (k + 1), laplaceStepCircuit k C C'⟩
    | _, _ => modFallbackCircuit

private def modLaplaceQueryCode (codes : List IntArithCode) (k : ℕ) : ℕ × IntArithCode :=
  if k = 0 then
    if (modCandidate codes 0).isSome then (0, laplaceBaseCode 0 (codes.getD 0 ([], [])))
    else (0, ([(ArithOp.const 0, [])], [0]))
  else if (modCandidate codes (k - 1)).isSome && (modCandidate codes k).isSome then
    (k * k, laplaceStepCode (k - 1) (codes.getD (k - 1) ([], [])) (codes.getD k ([], [])))
  else (0, ([(ArithOp.const 0, [])], [0]))

private theorem enc_modLaplaceQuery (codes : List IntArithCode) (k : ℕ) :
    encIntArithCircuit 1 (modLaplaceQuery codes k) =
      encProd encUnary encIntArithCode (modLaplaceQueryCode codes k) := by
  rw [Circuit.encCircuit_apply]
  congr 1
  match k with
  | 0 =>
    rw [modLaplaceQuery, modLaplaceQueryCode, ite_eq_left rfl]
    match h : modCandidate codes 0 with
    | none => simp [modFallbackCircuit, Circuit.code_oneGate]
    | some C => simp [code_laplaceBaseCircuit, Circuit.code_of_ofCode_eq_some h]
  | k + 1 =>
    rw [modLaplaceQuery, modLaplaceQueryCode, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    match h : modCandidate codes k, h' : modCandidate codes (k + 1) with
    | some C, some C' =>
      simp [code_laplaceStepCircuit, Circuit.code_of_ofCode_eq_some h,
        Circuit.code_of_ofCode_eq_some h']
    | none, _ | some _, none => simp [modFallbackCircuit, Circuit.code_oneGate]

private def modChainBit (A : List (List Bool)) (i p : ℕ) (codes : List IntArithCode) : Bool :=
  ((intModularOutputs p (boolTableRowMajor A) (codes.getD A.length ([], []))).headD 0).testBit i

private def modGuard (b : Bool) : (List (List Bool) × ℕ) × ModWitness → Bool
  | ((A, i), (p, codes)) =>
    decide (2 ^ (A.length * A.length + 1) ≤ p) &&
      (modChainValid A.length codes && (modChainBit A i p codes == b))

private def modChecksHold : Set ((List (List Bool) × ℕ) × ModWitness) :=
  {y | match y with
    | ((A, _), (p, codes)) => ∀ k < A.length + 1, (p, modLaplaceQuery codes k) ∈ ModPIT}

private def modCertified (b : Bool) : Set ((List (List Bool) × ℕ) × ModWitness) :=
  {y | modGuard b y = true ∧ y ∈ modChecksHold}

section PolyTime

open ComputableInPolyTime

private theorem computableInPolyTime_modLaplaceQuery {γ : Type} {encIn : γ ↪ List Bool}
    {codes : γ → List IntArithCode} {k : γ → ℕ}
    (hcodes : ComputableInPolyTime codes encIn (encList encIntArithCode))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => modLaplaceQuery (codes a) (k a)) encIn
      (encIntArithCircuit 1) := by
  have hok {j : γ → ℕ} (hj : ComputableInPolyTime j encIn encUnary) :
      ComputableInPolyTime (fun a => (modCandidate (codes a) (j a)).isSome) encIn encBool :=
    computableInPolyTime_isSome_ofCode (unary_mul' hj hj) (const 1)
      (listGetDWithInput hcodes hj ([], []))
  have hz : ComputableInPolyTime (fun _ : γ => (0 : ℕ)) encIn encUnary := const 0
  have hpred : ComputableInPolyTime (fun a => k a - 1) encIn encUnary := by polytime
  have hbase := computableInPolyTime_laplaceBaseCode (const 0)
    (listGetDWithInput hcodes hz ([], []))
  have hstep := computableInPolyTime_laplaceStepCode hpred
    (listGetDWithInput hcodes hpred ([], [])) (listGetDWithInput hcodes hk ([], []))
  have hok0 := hok hz
  have hokp := hok hpred
  have hokk := hok hk
  have hraw : ComputableInPolyTime (fun a => modLaplaceQueryCode (codes a) (k a)) encIn
      (encProd encUnary encIntArithCode) := by
    polytime [modLaplaceQueryCode]
  exact hraw.of_enc_eq fun a => enc_modLaplaceQuery (codes a) (k a)

attribute [local fun_prop] binary_mod' binary_div' in
private theorem computableInPolyTime_boolTableRowMajor :
    ComputableInPolyTime boolTableRowMajor encBoolTable (encList encNat) := by
  have hm : ComputableInPolyTime List.length encBoolTable encUnary :=
    length_list' id'
  have hentry : ComputableInPolyTime
      (fun q : List (List Bool) × ℕ =>
        ((q.1.getD (q.2 / q.1.length) []).getD (q.2 % q.1.length) false).toNat)
      (encProd encBoolTable encUnary) encNat := by
    have hrow : ComputableInPolyTime
        (fun q : List (List Bool) × ℕ => q.1.getD (q.2 / q.1.length) [])
        (encProd encBoolTable encUnary) (encList encBool) :=
      listGetD_binary (encA := encList encBool) (encL := encBoolTable)
        (d := ([] : List Bool)) (.fst _ _) (by polytime)
    have hbit : ComputableInPolyTime
        (fun q : List (List Bool) × ℕ =>
          (q.1.getD (q.2 / q.1.length) []).getD (q.2 % q.1.length) false)
        (encProd encBoolTable encUnary) encBool :=
      listGetD_binary (encA := encBool) (encL := encList encBool) (d := false)
        hrow (by polytime)
    polytime
  exact listTabulate (unary_mul' hm hm) hentry

private theorem computableInPolyTime_modGuard (b : Bool) :
    ComputableInPolyTime (modGuard b) (encProd encPermInst encModWitness) encBool := by
  let encIn := encProd encPermInst encModWitness
  have hinst : ComputableInPolyTime Prod.fst encIn encPermInst := .fst _ _
  have hwit : ComputableInPolyTime Prod.snd encIn encModWitness := .snd _ _
  have hA := hinst.fst'
  have hi := hinst.snd'
  have hp := hwit.fst'
  have hcodes := hwit.snd'
  have hm := length_list' hA
  have hbound := binary_le' (binary_pow' (const 2) (unary_add' (unary_mul' hm hm) (const 1))) hp
  have hpairFst : ComputableInPolyTime Prod.fst (encProd encIn encUnary) encIn := .fst _ _
  have hpairSnd : ComputableInPolyTime Prod.snd (encProd encIn encUnary) encUnary := .snd _ _
  have hvalidStep : ComputableInPolyTime
      (fun q : ((List (List Bool) × ℕ) × ModWitness) × ℕ =>
        (modCandidate (Prod.snd (Prod.snd q.1)) q.2).isSome)
      (encProd encIn encUnary) encBool :=
    computableInPolyTime_isSome_ofCode (unary_mul' hpairSnd hpairSnd) (const 1)
      (listGetDWithInput (hcodes.comp hpairFst) hpairSnd ([], []))
  have hvalid : ComputableInPolyTime
      (fun y : (List (List Bool) × ℕ) × ModWitness =>
        (List.range ((Prod.fst y.1).length + 1)).all fun k =>
          (modCandidate (Prod.snd y.2) k).isSome)
      encIn encBool :=
    allWithInput (range.comp (unary_add' hm (const 1))) hvalidStep
  have hout := computableInPolyTime_intModularOutputs.comp
    (hp.prod ((computableInPolyTime_boolTableRowMajor.comp hA).prod
      (listGetDWithInput hcodes hm ([], []))))
  have hbit := beq (binary_testBit_binary (listHeadDWithInput hout (const 0)) hi) (const b)
  exact (bool_and' hbound (bool_and' hvalid hbit)).of_enc_eq fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

private theorem modChecksHold_ctt :
    PolyTimeCTTReducible (encProd encPermInst encModWitness) encModPIT modChecksHold ModPIT := by
  let encIn := encProd encPermInst encModWitness
  have hinst : ComputableInPolyTime Prod.fst encIn encPermInst := .fst _ _
  have hwit : ComputableInPolyTime Prod.snd encIn encModWitness := .snd _ _
  have hr := unary_add' (length_list' hinst.fst') (const 1)
  have hqFst : ComputableInPolyTime Prod.fst (encProd encIn encUnary) encIn := .fst _ _
  have hqSnd : ComputableInPolyTime Prod.snd (encProd encIn encUnary) encUnary := .snd _ _
  have hquery := (hwit.fst'.comp hqFst).prod
    (computableInPolyTime_modLaplaceQuery (hwit.snd'.comp hqFst) hqSnd)
  exact ⟨_, _, ⟨hr, hquery⟩, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => Iff.rfl⟩

private def decoderModWitness : Decoder encModWitness :=
  Decoder.pair Decoder.nat (Decoder.list
    { decode := fun w => (partialDecoderIntCode.decode w).getD ([], [])
      decode_enc := fun c => by rw [partialDecoderIntCode.decode_enc]; rfl
      computable :=
        (optionGetDWithInput partialDecoderIntCode.computable (const ([], []))).exists_degree })

private abbrev decoderPermInst : Decoder encPermInst :=
  Decoder.pair (Decoder.list (Decoder.list Decoder.bool)) Decoder.nat

end PolyTime

/-! ### Soundness, completeness, and constant-independent witness-length bound -/

private theorem modLaplaceQuery_eq_laplaceCheck {codes : List IntArithCode} {m : ℕ}
    (C : (k : Fin (m + 1)) → Circuit (arithSignature ℤ) (k * k) 1)
    (hC : ∀ k : Fin (m + 1), modCandidate codes k = some (C k)) (k : Fin (m + 1)) :
    modLaplaceQuery codes k = ⟨k * k, laplaceCheck C k⟩ :=
  Fin.cases
    (by simp only [Fin.val_zero, modLaplaceQuery, show modCandidate codes 0 = some (C 0) from hC 0,
      laplaceCheck_zero])
    (fun j => by
      simp only [Fin.val_succ, modLaplaceQuery,
        show modCandidate codes j = some (C j.castSucc) from hC j.castSucc,
        show modCandidate codes (j + 1) = some (C j.succ) from hC j.succ, laplaceCheck_succ]) k

private theorem modCertified_sound {b : Bool} {x : List (List Bool) × ℕ} {w : ModWitness}
    (h : (x, w) ∈ modCertified b) : (ZeroOnePermanent x.1).testBit x.2 = b := by
  rcases x with ⟨A, i⟩
  rcases w with ⟨p, codes⟩
  obtain ⟨hguard, hchecks⟩ := h
  simp only [modGuard, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, modChainValid,
    List.all_eq_true, List.mem_range] at hguard
  obtain ⟨hp, hvalid, hbit⟩ := hguard
  let C : (k : Fin (A.length + 1)) → Circuit (arithSignature ℤ) (k * k) 1 :=
    fun k => (modCandidate codes k).get (hvalid k k.isLt)
  have hC (k : Fin (A.length + 1)) : modCandidate codes k = some (C k) := (Option.some_get _).symm
  have hzero (k : Fin (A.length + 1)) :
      MvPolynomial.map (Int.castRingHom (ZMod p)) ((laplaceCheck C k).polynomial 0) = 0 := by
    have hk := hchecks k k.isLt
    rw [modLaplaceQuery_eq_laplaceCheck C hC k, mem_ModPIT] at hk
    obtain ⟨-, -, h0⟩ := hk
    exact h0
  have hlast := (forall_map_laplaceCheck_eq_zero_iff p C).mp hzero (Fin.last A.length)
  have hcode : codes.getD A.length ([], []) = (C (Fin.last A.length)).code :=
    (Circuit.code_of_ofCode_eq_some (hC (Fin.last A.length))).symm
  rw [modChainBit, hcode, intModularOutputs_boolTableRowMajor A hp hlast, List.headD_cons] at hbit
  exact hbit

/-- Encoded length of `(p, [reduceIntCircuitMod p (c 0), …, reduceIntCircuitMod p (c m)])` for
`0 < p ≤ 2 ^ (E + 1)` with `E = m * m + (S + (m + 1) * (S + 2) + 4) + 1` and `(c k).size ≤ S`. -/
private theorem length_encModWitness_le {m S p : ℕ}
    {c : ∀ k, Circuit (arithSignature ℤ) (k * k) 1}
    (hS : ∀ k ≤ m, (c k).size ≤ S) (hp0 : 0 < p)
    (hp_le : p ≤ 2 ^ (m * m + (S + (m + 1) * (S + 2) + 4) + 1 + 1)) :
    (encModWitness (p, (List.range (m + 1)).map fun k =>
      (reduceIntCircuitMod p (c k)).code)).length ≤ 512 * (m + S + 1) ^ 4 := by
  set T := m + S + 1
  set E := m * m + (S + (m + 1) * (S + 2) + 4) + 1
  have hT1 : 1 ≤ T := by omega
  have hT2 : T ≤ T ^ 2 := by nlinarith
  have hT3 : T ^ 2 ≤ T ^ 3 := by nlinarith
  have hT4 : T ^ 3 ≤ T ^ 4 := by nlinarith
  have hE : E ≤ 9 * T ^ 2 := by dsimp only [E, T]; nlinarith
  have helem : ∀ e ∈ (List.range (m + 1)).map (fun k => (reduceIntCircuitMod p (c k)).code),
      (encIntArithCode e).length ≤ 148 * T ^ 3 := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    have hck : (c k).size ≤ S := hS k hkm
    have hraw := length_encIntArithCode_reduceIntCircuitMod_le hp0 hp_le (c k)
    have hkT : k ≤ T := by omega
    have hcT : (c k).size ≤ T := by omega
    have hkk : k * k + (c k).size ≤ 2 * T ^ 2 := by nlinarith
    have hinner : 2 * (2 * (E + 1 + 2) + 1 + 2 * (2 * (k * k + (c k).size) + 1)) + 1 ≤
        71 * T ^ 2 := by nlinarith
    have hprod : (c k).size * (2 * (2 * (E + 1 + 2) + 1 +
        2 * (2 * (k * k + (c k).size) + 1)) + 1) ≤ T * (71 * T ^ 2) :=
      Nat.mul_le_mul (by omega) hinner
    have hT3eq : T * (71 * T ^ 2) = 71 * T ^ 3 := by ring
    nlinarith
  have hlist := length_encList_le_mul encIntArithCode (n := m + 1) (by simp) helem
  have hlist' : (m + 1) * (2 * (148 * T ^ 3) + 1) ≤ 297 * T ^ 4 := by
    have h1 : 2 * (148 * T ^ 3) + 1 ≤ 297 * T ^ 3 := by nlinarith
    calc (m + 1) * (2 * (148 * T ^ 3) + 1) ≤ T * (297 * T ^ 3) :=
          Nat.mul_le_mul (by omega) h1
      _ = 297 * T ^ 4 := by ring
  have hp_len : (encNat p).length ≤ E + 2 :=
    length_encNat_le_of_lt_two_pow
      (hp_le.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
  rw [encModWitness, length_encProd]
  nlinarith

/-- Completeness with a constant-independent witness-length bound: any chain of integer circuits
computing the generic permanents of size at most `S` up to dimension `A.length` yields a modular
certificate of encoded length at most `512 * (A.length + S + 1) ^ 4`. -/
private theorem exists_modWitness {b : Bool} {c : ∀ k, Circuit (arithSignature ℤ) (k * k) 1}
    (hc : ∀ k, (c k).polynomial 0 = (genericMatrix ℤ k).permanent)
    {x : List (List Bool) × ℕ} {S : ℕ} (hS : ∀ k ≤ x.1.length, (c k).size ≤ S)
    (hx : (ZeroOnePermanent x.1).testBit x.2 = b) :
    ∃ w : ModWitness, (x, w) ∈ modCertified b ∧
      (encModWitness w).length ≤ 512 * (x.1.length + S + 1) ^ 4 := by
  rcases x with ⟨A, i⟩
  let m := A.length
  set Schk := S + (m + 1) * (S + 2) + 4
  set E := m * m + Schk + 1
  obtain ⟨p, hp, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ E) (by positivity)
  have hp_le' : p ≤ 2 ^ (E + 1) := by rwa [pow_succ']
  let rC : (k : Fin (m + 1)) → Circuit (arithSignature ℤ) (k * k) 1 :=
    fun k => reduceIntCircuitMod p (c k)
  let codes := (List.range (m + 1)).map fun k => (reduceIntCircuitMod p (c k)).code
  have hcand (k : Fin (m + 1)) : modCandidate codes k = some (rC k) := by
    have hklt : k.val < codes.length := by simpa [codes] using k.isLt
    have hget : codes[k.val]'hklt = (rC k).code := by
      simp only [codes, List.getElem_map]
      exact congrArg (fun j => (reduceIntCircuitMod p (c j)).code) (List.getElem_range _)
    rw [modCandidate, List.getD_eq_getElem _ _ hklt, hget, Circuit.ofCode_code]
  have hrC_poly (k : Fin (m + 1)) :
      MvPolynomial.map (Int.castRingHom (ZMod p)) ((rC k).polynomial 0) =
        (genericMatrix (ZMod p) k).permanent := by
    rw [map_polynomial_reduceIntCircuitMod, hc k, map_permanent_genericMatrix]
  have hpm : 2 ^ (m * m + 1) ≤ p :=
    (Nat.pow_le_pow_right two_pos (by omega)).trans hp_gt.le
  refine ⟨(p, codes), ⟨?_, ?_⟩, length_encModWitness_le hS hp.pos hp_le'⟩
  · simp only [modGuard, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, modChainValid,
      List.all_eq_true, List.mem_range]
    refine ⟨hpm, fun k hk => ?_, ?_⟩
    · have hk' : modCandidate codes k = some (rC ⟨k, hk⟩) := hcand ⟨k, hk⟩
      rw [hk']; rfl
    · have hcode : codes.getD m ([], []) = (rC (Fin.last m)).code :=
        (Circuit.code_of_ofCode_eq_some (hcand (Fin.last m))).symm
      rw [modChainBit, hcode, intModularOutputs_boolTableRowMajor A hpm (hrC_poly (Fin.last m)),
        List.headD_cons]
      exact hx
  · intro k hk
    rw [show modLaplaceQuery codes k = ⟨k * k, laplaceCheck rC ⟨k, hk⟩⟩ from
      modLaplaceQuery_eq_laplaceCheck rC hcand ⟨k, hk⟩, mem_ModPIT]
    have hsz : (laplaceCheck rC ⟨k, hk⟩).size ≤ Schk :=
      size_laplaceCheck_le (fun j => by
        simpa only [rC, size_reduceIntCircuitMod] using hS j (Nat.lt_succ_iff.mp j.isLt)) ⟨k, hk⟩
    exact ⟨hp, (Nat.pow_le_pow_right two_pos (by omega)).trans hp_gt.le,
      (forall_map_laplaceCheck_eq_zero_iff p rC).mpr hrC_poly ⟨k, hk⟩⟩

private theorem length_fst_le_encPermInst (x : List (List Bool) × ℕ) :
    x.1.length ≤ (encPermInst x).length :=
  (length_le_length_encList (encList encBool) x.1).trans
    (by enc_len [encPermInst, encBoolTable])

private theorem setOf_testBit_eq_exists_modCertified
    {c : ∀ k, Circuit (arithSignature ℤ) (k * k) 1} {B d : ℕ}
    (hB : ∀ k, (c k).size ≤ B * (k + 1) ^ d)
    (hc : ∀ k, (c k).polynomial 0 = (genericMatrix ℤ k).permanent) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} =
      {x | ∃ w : ModWitness, (encModWitness w).length ≤
        (512 * (Polynomial.X + Polynomial.C B * (Polynomial.X + 1) ^ d + 1) ^ 4).eval
          (encPermInst x).length ∧ (x, w) ∈ modCertified b} := by
  ext x
  refine ⟨fun hx => ?_, fun ⟨_, _, hw⟩ => modCertified_sound hw⟩
  have hS : ∀ k ≤ x.1.length, (c k).size ≤ B * (x.1.length + 1) ^ d := fun k hk =>
    (hB k).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) d))
  obtain ⟨w, hw, hlen⟩ := exists_modWitness hc hS hx
  refine ⟨w, hlen.trans ?_, hw⟩
  have hm := length_fst_le_encPermInst x
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  gcongr

/-! ### Permanent verification from `ModPIT` and unrestricted-constant `ℤ`-circuits -/

private theorem setOf_testBit_mem_NP_of_ModPIT (hPIT : ModPIT ∈ NP encModPIT)
    (hperm : permFamily ℤ ∈ VP ℤ) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈ NP encPermInst := by
  obtain ⟨-, c, hbound, hc⟩ := hperm
  obtain ⟨B, d, hB⟩ := polynomiallyBounded_iff_le.mp hbound
  have hcert : modCertified b ∈ NP (encProd encPermInst encModWitness) :=
    mem_NP_of_guard (computableInPolyTime_modGuard b) (modChecksHold_ctt.mem_NP hPIT)
      fun _ => Iff.rfl
  rw [setOf_testBit_eq_exists_modCertified hB hc b]
  exact mem_NP_setOf_exists_mem decoderModWitness hcert _

/-- **Unrestricted-constant permanent verification, `NP` side.** If `ModPIT ∈ NP encModPIT` and
`permFamily ℤ ∈ VP ℤ` (with arbitrarily large integer constants), then the bit graph of the 0/1
permanent lies in `NP encBits`. -/
theorem bitGraph_zeroOnePermanent_mem_NP_of_ModPIT (hPIT : ModPIT ∈ NP encModPIT)
    (hperm : permFamily ℤ ∈ VP ℤ) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits :=
  mem_NP_image decoderPermInst (setOf_testBit_mem_NP_of_ModPIT hPIT hperm true)

/-- **Unrestricted-constant permanent verification, `coNP` side.** Under `ModPIT ∈ NP encModPIT`
and `permFamily ℤ ∈ VP ℤ`, the bit graph of the 0/1 permanent lies in `coNP encBits`. -/
theorem bitGraph_zeroOnePermanent_mem_coNP_of_ModPIT (hPIT : ModPIT ∈ NP encModPIT)
    (hperm : permFamily ℤ ∈ VP ℤ) :
    bitGraph encBoolTable ZeroOnePermanent ∈ coNP encBits := by
  have hfalse := mem_NP_image decoderPermInst (setOf_testBit_mem_NP_of_ModPIT hPIT hperm false)
  have hout : (encPermInst '' Set.univ)ᶜ ∈ NP encBits :=
    P_subset_NP (compl_mem_P (mem_P_image decoderPermInst univ_mem_P))
  rw [mem_coNP]
  refine (Set.ext fun w => ?_ : (bitGraph encBoolTable ZeroOnePermanent)ᶜ = _) ▸
    union_mem_NP hfalse hout
  change w ∉ encPermInst '' {x | (ZeroOnePermanent x.1).testBit x.2 = true} ↔
    w ∈ encPermInst '' {x | (ZeroOnePermanent x.1).testBit x.2 = false} ∨
      w ∉ encPermInst '' Set.univ
  by_cases hw : ∃ x, encPermInst x = w
  · obtain ⟨x, rfl⟩ := hw
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, true_and,
      encPermInst.injective.eq_iff, exists_eq_right, exists_eq, not_true_eq_false, or_false,
      Bool.not_eq_true]
  · exact ⟨fun _ => Or.inr fun ⟨x, _, hx⟩ => hw ⟨x, hx⟩, fun _ ⟨x, _, hx⟩ => hw ⟨x, hx⟩⟩

/-- **Oracle collapse for the 0/1 permanent (unrestricted `VP ℤ` regime).** If
`ModPIT ∈ NP encModPIT` and `permFamily ℤ ∈ VP ℤ`, then every problem decided in polynomial time
with oracle `bitGraph encBoolTable ZeroOnePermanent` lies in `NP ∩ coNP`. -/
theorem PWithOracle_bitGraph_zeroOnePermanent_subset_of_ModPIT (hPIT : ModPIT ∈ NP encModPIT)
    (hperm : permFamily ℤ ∈ VP ℤ) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc ⊆ NP enc ∩ coNP enc :=
  PWithOracle_subset_NP_inter_coNP (bitGraph_zeroOnePermanent_mem_NP_of_ModPIT hPIT hperm)
    (bitGraph_zeroOnePermanent_mem_coNP_of_ModPIT hPIT hperm)

private theorem setOf_testBit_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP
    (hPIT : ModPIT ∈ NSUBEXP encModPIT) (hperm : permFamily ℤ ∈ VP ℤ) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈ NSUBEXP encPermInst := by
  obtain ⟨-, c, hbound, hc⟩ := hperm
  obtain ⟨B, d, hB⟩ := polynomiallyBounded_iff_le.mp hbound
  have hcert : modCertified b ∈ NSUBEXP (encProd encPermInst encModWitness) :=
    mem_NSUBEXP_of_guard (computableInPolyTime_modGuard b) (modChecksHold_ctt.mem_NSUBEXP hPIT)
      fun _ => Iff.rfl
  rw [setOf_testBit_eq_exists_modCertified hB hc b]
  exact mem_NSUBEXP_setOf_exists_mem decoderModWitness hcert _

/-- **Unrestricted-constant permanent verification, subexponential `ModPIT` regime (positive
side).** If `ModPIT ∈ NSUBEXP encModPIT` and `permFamily ℤ ∈ VP ℤ`, then the bit graph of the 0/1
permanent lies in `NSUBEXP encBits`. -/
theorem bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP
    (hPIT : ModPIT ∈ NSUBEXP encModPIT) (hperm : permFamily ℤ ∈ VP ℤ) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits :=
  mem_NSUBEXP_image decoderPermInst
    (setOf_testBit_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP hPIT hperm true)

/-- **Unrestricted-constant permanent verification, subexponential `ModPIT` regime (complement
side).** Under `ModPIT ∈ NSUBEXP encModPIT` and `permFamily ℤ ∈ VP ℤ`, the complement of the bit
graph of the 0/1 permanent lies in `NSUBEXP encBits`. -/
theorem compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP
    (hPIT : ModPIT ∈ NSUBEXP encModPIT) (hperm : permFamily ℤ ∈ VP ℤ) :
    (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits := by
  refine compl_image_mem_NSUBEXP decoderPermInst ?_
  convert setOf_testBit_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP hPIT hperm false using 1
  ext x; simp

private theorem setOf_testBit_mem_NSUBEXP_of_hasSubexpSizeCircuits
    (hPIT : ModPIT ∈ NP encModPIT) (hperm : (permFamily ℤ).HasSubexpSizeCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈ NSUBEXP encPermInst := by
  obtain ⟨c, hsubexp, hc⟩ := hperm
  have hcert : modCertified b ∈ NP (encProd encPermInst encModWitness) :=
    mem_NP_of_guard (computableInPolyTime_modGuard b) (modChecksHold_ctt.mem_NP hPIT)
      fun _ => Iff.rfl
  refine mem_NSUBEXP_of_NP_subexp_witness decoderModWitness hcert
    (fun _ _ => modCertified_sound) fun δ hδ => ?_
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hsubexp (δ / 2) (half_pos hδ))
  let B₀ : ℕ := (Finset.range K₀).sup fun k => (c k).size
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((show PolynomiallyBounded fun n => n + B₀ + 1 by
        fun_prop).eventually_le_two_pow_ceil_rpow (half_pos hδ)).and
      (tendsto_natCast_atTop_atTop.eventually
        (Real.eventually_mul_rpow_add_le_rpow (half_lt_self hδ) hδ 4 17)))
  refine ⟨N₀, fun x hx hbig => ?_⟩
  set n := (encPermInst x).length
  set E := ⌈(n : ℝ) ^ (δ / 2)⌉₊
  obtain ⟨hdom, hexp⟩ := hN₀ n hbig
  have hm : x.1.length ≤ n := length_fst_le_encPermInst x
  have hS : ∀ k ≤ x.1.length, (c k).size ≤ B₀ + 2 ^ E := fun k hk => by
    by_cases hkl : K₀ ≤ k
    · have hmono : ⌈(k : ℝ) ^ (δ / 2)⌉₊ ≤ E :=
        Nat.ceil_mono (Real.rpow_le_rpow k.cast_nonneg
          (by exact_mod_cast hk.trans hm) (half_pos hδ).le)
      exact ((hK₀ k hkl).trans (Nat.pow_le_pow_right two_pos hmono)).trans (Nat.le_add_left _ _)
    · exact (Finset.le_sup (f := fun k => (c k).size) (Finset.mem_range.mpr (by omega))).trans
        (Nat.le_add_right _ _)
  obtain ⟨w, hw, hlen⟩ := exists_modWitness hc hS hx
  have hbase : x.1.length + (B₀ + 2 ^ E) + 1 ≤ 2 ^ (E + 1) := by
    change n + B₀ + 1 ≤ 2 ^ E at hdom
    rw [pow_succ]; omega
  have hpow : 512 * (x.1.length + (B₀ + 2 ^ E) + 1) ^ 4 ≤ 2 ^ (4 * E + 13) := by
    calc 512 * (x.1.length + (B₀ + 2 ^ E) + 1) ^ 4
        ≤ 2 ^ 9 * (2 ^ (E + 1)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hbase 4)
      _ = 2 ^ (4 * E + 13) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hexp' : 4 * E + 13 ≤ ⌈(n : ℝ) ^ δ⌉₊ := by
    have hceil : (E : ℝ) ≤ (n : ℝ) ^ (δ / 2) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg n.cast_nonneg _)).le
    have hcast : ((4 * E + 13 : ℕ) : ℝ) ≤ (⌈(n : ℝ) ^ δ⌉₊ : ℝ) := by
      cast_linarith [Nat.le_ceil ((n : ℝ) ^ δ)]
    exact_mod_cast hcast
  exact ⟨w, hw, hlen.trans (hpow.trans (Nat.pow_le_pow_right two_pos hexp'))⟩

/-- **Unrestricted-constant permanent verification, subexponential-size regime (positive side).**
If `ModPIT ∈ NP encModPIT` and `permFamily ℤ` has subexponential-size division-free integer
arithmetic circuits (with unrestricted integer constants), then the bit graph of the 0/1 permanent
lies in `NSUBEXP encBits`. -/
theorem bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits
    (hPIT : ModPIT ∈ NP encModPIT) (hperm : (permFamily ℤ).HasSubexpSizeCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits :=
  mem_NSUBEXP_image decoderPermInst
    (setOf_testBit_mem_NSUBEXP_of_hasSubexpSizeCircuits hPIT hperm true)

/-- **Unrestricted-constant permanent verification, subexponential-size regime (complement side).**
Under `ModPIT ∈ NP encModPIT` and `(permFamily ℤ).HasSubexpSizeCircuits`, the complement of the bit
graph of the 0/1 permanent lies in `NSUBEXP encBits`. -/
theorem compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits
    (hPIT : ModPIT ∈ NP encModPIT) (hperm : (permFamily ℤ).HasSubexpSizeCircuits) :
    (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits := by
  refine compl_image_mem_NSUBEXP decoderPermInst ?_
  convert setOf_testBit_mem_NSUBEXP_of_hasSubexpSizeCircuits hPIT hperm false using 1
  ext x; simp

/-! ### Kabanets–Impagliazzo disjunctions for unrestricted-constant `ℤ`-circuits -/

/-- **Kabanets–Impagliazzo for unrestricted `VP ℤ` (`ModPIT ∈ NSUBEXP` regime)**
([KabanetsImpagliazzo2004], [AroraBarak07]): if large-prime modular PIT lies in `NSUBEXP`, then
either `NEXP ⊄ P/poly` or `permFamily ℤ ∉ VP ℤ` (no bound on integer constant bit lengths). The
hypothesis is on `ModPIT`, not `IntPIT`; circuits remain division-free. -/
theorem kabanets_impagliazzo_VP_of_ModPIT_mem_NSUBEXP (hPIT : ModPIT ∈ NSUBEXP encModPIT) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      permFamily ℤ ∉ VP ℤ := by
  by_cases hperm : permFamily ℤ ∈ VP ℤ
  · exact Or.inl (exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ModPIT_mem_NSUBEXP hPIT hperm))
  · exact Or.inr hperm

/-- **Kabanets–Impagliazzo for subexponential-size `ℤ`-circuits (`ModPIT ∈ NP` regime)**
([KabanetsImpagliazzo2004], [AroraBarak07]): if large-prime modular PIT lies in `NP`, then either
`NEXP ⊄ P/poly` or `permFamily ℤ` has no division-free integer arithmetic circuits of
subexponential gate count (with unrestricted integer constants). The hypothesis is on `ModPIT`,
not `IntPIT`. -/
theorem kabanets_impagliazzo_subexp_of_ModPIT_mem_NP (hPIT : ModPIT ∈ NP encModPIT) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpSizeCircuits := by
  by_cases hperm : (permFamily ℤ).HasSubexpSizeCircuits
  · exact Or.inl (exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpSizeCircuits hPIT hperm))
  · exact Or.inr hperm

/-- **Kabanets–Impagliazzo for unrestricted `VP ℤ` (`coRP ⊆ NSUBEXP` regime)**
([KabanetsImpagliazzo2004], [AroraBarak07]): if `coRP encBits ⊆ NSUBEXP encBits`, then either
`NEXP ⊄ P/poly` or `permFamily ℤ ∉ VP ℤ` (division-free integer circuits with unrestricted
constants). -/
theorem kabanets_impagliazzo_VP_of_coRP_subset_NSUBEXP (h : coRP encBits ⊆ NSUBEXP encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      permFamily ℤ ∉ VP ℤ :=
  kabanets_impagliazzo_VP_of_ModPIT_mem_NSUBEXP
    (polyTimeReducible_ModPIT_image.mem_NSUBEXP (h image_ModPIT_mem_coRP))

/-- **Kabanets–Impagliazzo for subexponential-size `ℤ`-circuits (`coRP ⊆ NP` regime)**
([KabanetsImpagliazzo2004], [AroraBarak07]): if `coRP encBits ⊆ NP encBits`, then either
`NEXP ⊄ P/poly` or `permFamily ℤ` has no division-free integer arithmetic circuits of
subexponential gate count (with unrestricted integer constants). -/
theorem kabanets_impagliazzo_subexp_of_coRP_subset_NP (h : coRP encBits ⊆ NP encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpSizeCircuits :=
  kabanets_impagliazzo_subexp_of_ModPIT_mem_NP
    (polyTimeReducible_ModPIT_image.mem_NP (h image_ModPIT_mem_coRP))

/-- **Kabanets–Impagliazzo for subexponential-size `ℤ`-circuits (`BPP = P` corollary)**
([KabanetsImpagliazzo2004], [AroraBarak07]): if `BPP encBits = P encBits`, then either
`NEXP ⊄ P/poly` or `permFamily ℤ` has no division-free integer arithmetic circuits of
subexponential gate count (with unrestricted integer constants). -/
theorem kabanets_impagliazzo_subexp_of_BPP_eq_P (h : BPP encBits = P encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℤ).HasSubexpSizeCircuits :=
  kabanets_impagliazzo_subexp_of_coRP_subset_NP
    (coRP_subset_BPP.trans (h.subset.trans P_subset_NP))

/-- **Kabanets–Impagliazzo for unrestricted `VP ℤ` (`BPP = P` corollary)**
([KabanetsImpagliazzo2004], [AroraBarak07]): if `BPP encBits = P encBits`, then either
`NEXP ⊄ P/poly` or `permFamily ℤ ∉ VP ℤ` (division-free integer circuits with unrestricted
constants). -/
theorem kabanets_impagliazzo_VP_of_BPP_eq_P (h : BPP encBits = P encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      permFamily ℤ ∉ VP ℤ :=
  (kabanets_impagliazzo_subexp_of_BPP_eq_P h).imp_right fun hnot hvp =>
    hnot (VP.hasSubexpSizeCircuits hvp)

end Cslib.Circuits.Arithmetic
