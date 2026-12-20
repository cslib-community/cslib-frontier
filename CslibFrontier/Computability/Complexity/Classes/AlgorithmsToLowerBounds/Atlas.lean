/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.CAPPEquivalence.Defs
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.WilliamsNCAndPPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import Mathlib.Data.List.TFAE

import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Williams
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.WilliamsLowDepth
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NEXPNotACC0
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.CAPPEquivalence
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP

/-!
# Conditional-Reduction and Circuit-Barrier Atlas for `NEXP` Lower Bounds

This module synthesizes formalized results from five independent subtrees—nondeterministic `CAPP`
characterizations (`CAPPEquivalence`), exact-SAT algorithm-to-lower-bound bridges
(`WilliamsNCAndPPoly`), Razborov–Rudich / Williams constructive useful-property characterizations
(`NaturalProof.Williams`, `NaturalProof.WilliamsLowDepth`), easy-witness collapses
(`EasyWitness.NEXPEqEXP`), and restricted-model Kabanets–Impagliazzo derandomization
(`Circuit.Arithmetic.KabanetsImpagliazzo`)—into multi-way `List.TFAE` equivalences and cross-area
conditional-reduction chains.

## Proved boundary vs. open regimes

* **Unconditionally proved (`ACC⁰`):** Williams's separation `NEXP ⊄ ACC⁰`
  (`SymAnd.not_forall_NEXP_mem_ACC0`, [Williams2014]) yields an unconditional infinitely-often
  nonempty, `P/O(log N)`-constructive property useful against `ACC⁰`
  (`exists_useful_ACC0_PWithAdvice_log_unconditional`). The inline `private example` at the end of
  this module checks that the constructive useful-property interface is unconditionally inhabited
  at `ACC⁰`.
* **Open regimes (`TC⁰`, `NCᵏ` for `k ≥ 1`, `⋃ k, NC k`, `P/poly`):** For each of these classes,
  the theorems below establish exact multi-way equivalences between `NEXP` lower bounds,
  infinitely-often subexponential nondeterministic `±1/12`-`CAPP` with sublinear advice, and
  `P/O(log N)`-constructive useful properties, and show how fast deterministic SAT algorithms,
  derandomization (`BPP = P`, `coRP ⊆ NSUBEXP`), or uniform separations (`NEXP ≠ EXP`,
  `NEXP ≠ MA`) feed directly into both algorithmic and natural-proof consequences.
  (Formula-level SAT algorithms `HasSuperpolySavingsFormulaSAT` in `WilliamsFormulaPoly` feed into
  the `k = 1` chain via `hasSuperpolySavingsNCSAT_one_of_fast_FormulaSAT` and
  `FormulaPoly_eq_NC_one`.)

## Model and scope notes

* **Usefulness convention (`a.e.` vs. `i.o.`):** As in `NaturalProof.Williams` and
  `NaturalProof.WilliamsLowDepth`, usefulness is `NaturalProof.IsUseful Λ C` (`a.e.`-exclusion,
  matching [Williams2016, Footnote 10]) paired with `∃ᶠ n in Filter.atTop, (C n).Nonempty`; inside
  the existential equivalences this coincides with the `i.o.`-usefulness form of
  [Williams2016, Theorem 1.1].
* **Parity-thinning fourth equivalence at `TC⁰`:** The fourth proposition in
  `tfae_not_NEXP_subset_TC0` adds `¬ IsLarge C ∧ ¬ IsNatural PPoly C` unconditionally (via parity
  thinning of input lengths, exploiting the `∃ᶠ n` vs. `∀ᶠ n` quantifier asymmetry in `IsLarge`)
  with no cryptographic assumption. By contrast, `useful_nonLarge_PPoly_of_fast_CircuitSAT_of_prg`
  uses a subexponentially secure polynomial-size length-doubling PRG
  (`Crypto.PRG.IsSubexponentiallySecure G d`; non-vacuous for `2 ≤ d`, since `d ≤ 1` allows
  size-`2 ^ k` distinguishers that exhaustively search the `k`-bit seed space) to invoke the
  Razborov–Rudich barrier [RazborovRudich1997] directly on the constructed
  `P/O(log N)`-constructive property.
* **Restricted-model Kabanets–Impagliazzo scope:** The algebraic permanent lower-bound disjuncts in
  `ioSubexpNondetCAPP_and_useful_or_perm_not_subexpIntCircuits_of_BPP_eq_P` and
  `ioSubexpNondetCAPP_and_useful_or_perm_not_polyIntCircuits_of_coRP_subset_NSUBEXP` inherit the
  division-free encoded-bit-size integer circuit convention (`HasSubexpBitSizeIntCircuits`,
  `HasPolyBitSizeIntCircuits`) of `Circuit.Arithmetic.KabanetsImpagliazzo` (charging binary
  constant bit lengths, without division gates; division-capable `AlgP/poly` and unrestricted
  `VP ℤ` from `PIT` alone remain open).

## Main results

* `Cslib.Complexity.AlgorithmsToLowerBounds.tfae_not_NEXP_subset_PPoly`:
  3-way `List.TFAE` bridging `NEXP ⊄ P/poly`, `HasIOSubexpNondetCAPPForPPoly`, and
  `P/O(log N)`-constructive properties useful against `P/poly`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.tfae_not_NEXP_subset_TC0`:
  4-way `List.TFAE` bridging `NEXP ⊄ TC⁰`, `HasIOSubexpNondetCAPPForTC0`,
  `P/O(log N)`-constructive properties useful against `TC⁰`, and non-large / non-natural ones.
* `Cslib.Complexity.AlgorithmsToLowerBounds.tfae_not_NEXP_subset_NC`:
  3-way `List.TFAE` for `NCᵏ` (`k ≥ 1`).
* `Cslib.Complexity.AlgorithmsToLowerBounds.tfae_not_NEXP_subset_iUnion_NC`:
  3-way `List.TFAE` for `NC/poly = ⋃ k, NC k`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.ioSubexpNondetCAPP_and_useful_PPoly_of_fast_CircuitSAT`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.ioSubexpNondetCAPP_and_useful_NC_of_fast_NC_SAT`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.ioSubexpNondetCAPP_and_useful_iUnion_NC_of_fast_NC_SAT`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.useful_nonLarge_PPoly_of_fast_CircuitSAT_of_prg`:
  fast deterministic SAT to nondeterministic `CAPP`, constructive useful properties, and
  PRG-backed Razborov–Rudich non-largeness chains.
* `ioSubexpNondetCAPP_and_useful_or_perm_not_subexpIntCircuits_of_BPP_eq_P`,
  `ioSubexpNondetCAPP_and_useful_or_perm_not_polyIntCircuits_of_coRP_subset_NSUBEXP`:
  restricted-model Kabanets–Impagliazzo × Williams synthesis from `BPP = P` and `coRP ⊆ NSUBEXP`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.ioSubexpNondetCAPP_and_useful_PPoly_of_NEXP_ne_EXP`,
  `Cslib.Complexity.AlgorithmsToLowerBounds.ioSubexpNondetCAPP_and_useful_PPoly_of_NEXP_ne_MA`:
  easy-witness contrapositive synthesis from `NEXP ≠ EXP` and `NEXP ≠ MA`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, 2007 web draft][AroraBarak07]
* [O. Goldreich, S. Goldwasser, S. Micali, *How to construct random functions*][GGM1986]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
* [R. Williams, *Improving Exhaustive Search Implies Superpolynomial Lower Bounds*][Williams2010]
* [R. R. Williams, *Nonuniform ACC circuit lower bounds*][Williams2014]
* [R. R. Williams, *Natural proofs versus derandomization*][Williams2016]
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Filter Turing.MultiTapeTM
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.NaturalProof
open Cslib.Circuits.Arithmetic Cslib.Complexity

/-! ### 1. Multi-way `List.TFAE` equivalences across the circuit spine -/

private theorem exists_mem_NEXP_notMem_PPoly_iff_not_subset_PPolyOn :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ↔
      ¬ (NEXP encBits ⊆ PPolyOn encBits) := by
  constructor
  · rintro ⟨L, hL, hnotL⟩ hsub
    exact hnotL (mem_PPolyOn_encBits_iff.mp (hsub hL))
  · intro hnot
    obtain ⟨L, hL, hnotL⟩ := Set.not_subset.mp hnot
    exact ⟨L, hL, fun hPP => hnotL (mem_PPolyOn_encBits_iff.mpr hPP)⟩

private theorem tfae_three {P₁ P₂ P₃ : Prop} (h₁₂ : P₁ ↔ P₂) (h₁₃ : P₁ ↔ P₃) :
    List.TFAE [P₁, P₂, P₃] :=
  List.tfae_of_forall (b := P₁) fun _ hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Iff.rfl
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact h₁₂.symm
      · rcases List.mem_singleton.mp hp with rfl
        exact h₁₃.symm

/-- **Three-way `NEXP ⊄ P/poly` equivalence** unifying `CAPPEquivalence`
([ImpagliazzoKabanetsWigderson2002]; [Williams2016]) and `NaturalProof.Williams`
([Williams2016, Theorem 1.1 & Footnote 10]): `NEXP ⊄ P/poly`, infinitely-often subexponential
nondeterministic `±1/12`-`CAPP` for `P/poly` with sublinear advice, and the existence of an
i.o.-nonempty `P/O(log N)`-constructive property useful against `P/poly` are all equivalent. -/
theorem tfae_not_NEXP_subset_PPoly :
    List.TFAE
      [ ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly
      , HasIOSubexpNondetCAPPForPPoly
      , ∃ C : ∀ n, Set (BooleanFunction n),
          (∃ᶠ n in atTop, (C n).Nonempty) ∧
          IsUseful PPoly C ∧
          ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
            PWithAdvice (fun N => c * (Nat.log 2 N + 1)) ] :=
  tfae_three not_NEXP_subset_PPoly_iff_ioSubexpNondetCAPP
    (exists_mem_NEXP_notMem_PPoly_iff_not_subset_PPolyOn.trans
      not_NEXP_subset_PPolyOn_iff_exists_useful_PWithAdvice_log)

/-- **Four-way `NEXP ⊄ TC⁰` equivalence** unifying `CAPPEquivalence` and
`NaturalProof.WilliamsLowDepth` ([Williams2016, Theorem 1.1 & Footnote 10]): `NEXP ⊄ TC⁰`,
infinitely-often subexponential nondeterministic `CAPP` for polynomial-fan-in `TC⁰`, a
`P/O(log N)`-constructive property useful against `TC⁰`, and a `P/O(log N)`-constructive useful
property that additionally fails `IsLarge` and `IsNatural PPoly` (via unconditional parity
thinning) are all equivalent. -/
theorem tfae_not_NEXP_subset_TC0 :
    List.TFAE
      [ ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0
      , HasIOSubexpNondetCAPPForTC0
      , ∃ C : ∀ n, Set (BooleanFunction n),
          (∃ᶠ n in atTop, (C n).Nonempty) ∧
          IsUseful TC0 C ∧
          ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
            PWithAdvice (fun N => c * (Nat.log 2 N + 1))
      , ∃ C : ∀ n, Set (BooleanFunction n),
          (∃ᶠ n in atTop, (C n).Nonempty) ∧
          IsUseful TC0 C ∧
          (∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
            PWithAdvice (fun N => c * (Nat.log 2 N + 1))) ∧
          ¬ IsLarge C ∧
          ¬ IsNatural PPoly C ] :=
  List.tfae_of_forall
    (b := ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0) fun _ hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Iff.rfl
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact not_NEXP_subset_TC0_iff_ioSubexpNondetCAPP.symm
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact not_NEXP_subset_TC0_iff_exists_useful_PWithAdvice_log.symm
          · rcases List.mem_singleton.mp hp with rfl
            exact not_NEXP_subset_TC0_iff_exists_useful_nonLarge.symm

/-- **Three-way `NEXP ⊄ NCᵏ` equivalence** (`k ≥ 1`) unifying `CAPPEquivalence` and
`NaturalProof.WilliamsLowDepth` ([Williams2016, Theorem 1.1 & Footnote 10]): `NEXP ⊄ NCᵏ`,
infinitely-often subexponential nondeterministic `CAPP` for `NCᵏ`, and an i.o.-nonempty
`P/O(log N)`-constructive property useful against `NCᵏ` are all equivalent. -/
theorem tfae_not_NEXP_subset_NC {k : ℕ} (hk : 1 ≤ k) :
    List.TFAE
      [ ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ NC k
      , HasIOSubexpNondetCAPPForNC k
      , ∃ C : ∀ n, Set (BooleanFunction n),
          (∃ᶠ n in atTop, (C n).Nonempty) ∧
          IsUseful (NC k) C ∧
          ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
            PWithAdvice (fun N => c * (Nat.log 2 N + 1)) ] :=
  tfae_three (not_NEXP_subset_NC_iff_ioSubexpNondetCAPP hk)
    (not_NEXP_subset_NC_iff_exists_useful_PWithAdvice_log k)

/-- **Three-way `NEXP ⊄ ⋃ k, NC k` (`NC/poly`) equivalence** unifying `CAPPEquivalence` and
`NaturalProof.WilliamsLowDepth` ([Williams2016, Theorem 1.1 & Footnote 10]): `NEXP ⊄ ⋃ k, NC k`,
infinitely-often subexponential nondeterministic `CAPP` for every level `NCᵏ` (`k ≥ 1`), and a
single i.o.-nonempty `P/O(log N)`-constructive property useful against `⋃ k, NC k` are all
equivalent. -/
theorem tfae_not_NEXP_subset_iUnion_NC :
    List.TFAE
      [ ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ⋃ k, NC k
      , ∀ k : ℕ, 1 ≤ k → HasIOSubexpNondetCAPPForNC k
      , ∃ C : ∀ n, Set (BooleanFunction n),
          (∃ᶠ n in atTop, (C n).Nonempty) ∧
          IsUseful (⋃ k, NC k) C ∧
          ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
            PWithAdvice (fun N => c * (Nat.log 2 N + 1)) ] :=
  tfae_three not_NEXP_subset_iUnion_NC_iff_forall_ioSubexpNondetCAPP
    not_NEXP_subset_iUnion_NC_iff_exists_useful_PWithAdvice_log

/-! ### 2. Fast SAT to nondeterministic `CAPP` and constructive useful properties -/

private theorem ioSubexpNondetCAPP_and_useful_PPoly_of_sep
    (h : ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) :
    HasIOSubexpNondetCAPPForPPoly ∧
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful PPoly C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  ⟨(tfae_not_NEXP_subset_PPoly.out 1 2).mp h, (tfae_not_NEXP_subset_PPoly.out 1 3).mp h⟩

/-- **Fast `CircuitSAT` yields both `P/poly` nondeterministic `CAPP` and a `P/O(log N)`-constructive
useful property** (combining `WilliamsNCAndPPoly`, `CAPPEquivalence`, and `NaturalProof.Williams`;
[Williams2010], [Williams2016]). -/
theorem ioSubexpNondetCAPP_and_useful_PPoly_of_fast_CircuitSAT
    (hSAT : HasSuperpolySavingsDeMorganSAT) :
    HasIOSubexpNondetCAPPForPPoly ∧
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful PPoly C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  ioSubexpNondetCAPP_and_useful_PPoly_of_sep (exists_mem_NEXP_notMem_PPoly_of_fast_CircuitSAT hSAT)

/-- **Fast `NCᵏ`-`CircuitSAT` (`k ≥ 1`) yields both `NCᵏ` nondeterministic `CAPP` and a
`P/O(log N)`-constructive property useful against `NCᵏ`** (combining `WilliamsNCAndPPoly`,
`CAPPEquivalence`, and `NaturalProof.WilliamsLowDepth`; [Williams2010], [Williams2014],
[Williams2016]). -/
theorem ioSubexpNondetCAPP_and_useful_NC_of_fast_NC_SAT
    {k : ℕ} (hk : 1 ≤ k) (hSAT : HasSuperpolySavingsNCSAT k) :
    HasIOSubexpNondetCAPPForNC k ∧
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful (NC k) C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  let hsep := exists_mem_NEXP_notMem_NC_of_fast_NC_SAT hSAT
  ⟨((tfae_not_NEXP_subset_NC hk).out 1 2).mp hsep, ((tfae_not_NEXP_subset_NC hk).out 1 3).mp hsep⟩

/-- **Fast `NCᵏ`-`CircuitSAT` across all `k ≥ 1` yields levelwise nondeterministic `CAPP` and a
single `P/O(log N)`-constructive property useful against `⋃ k, NC k`** (strictly stronger than
applying `ioSubexpNondetCAPP_and_useful_NC_of_fast_NC_SAT` pointwise, since it produces one
uniform property for the full union `⋃ k, NC k`). -/
theorem ioSubexpNondetCAPP_and_useful_iUnion_NC_of_fast_NC_SAT
    (hSAT : ∀ k : ℕ, 1 ≤ k → HasSuperpolySavingsNCSAT k) :
    (∀ k : ℕ, 1 ≤ k → HasIOSubexpNondetCAPPForNC k) ∧
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful (⋃ k, NC k) C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  let hsep := exists_mem_NEXP_notMem_iUnion_NC_of_fast_NC_SAT hSAT
  ⟨(tfae_not_NEXP_subset_iUnion_NC.out 1 2).mp hsep,
    (tfae_not_NEXP_subset_iUnion_NC.out 1 3).mp hsep⟩

/-- **Fast `CircuitSAT` plus a subexponentially secure PRG forces a non-large, non-natural
constructive useful property against `P/poly`** (combining `WilliamsNCAndPPoly` with
`NaturalProof.Williams` and Razborov–Rudich [Williams2010], [Williams2016],
[RazborovRudich1997], [GGM1986]). As in `NaturalProof.Williams`,
`Crypto.PRG.IsSubexponentiallySecure G d` is non-vacuous for `2 ≤ d` (for `d ≤ 1`, tests of size
`2 ^ k` can exhaustively search the `k`-bit seed space). -/
theorem useful_nonLarge_PPoly_of_fast_CircuitSAT_of_prg
    {G : ∀ k, Crypto.PRG.Generator (BitString k) (BitString (2 * k))} {d : ℕ}
    (hsize : PolynomiallyBounded fun k => complexity interpretation ⇑(G k))
    (hG : Crypto.PRG.IsSubexponentiallySecure G d)
    (hSAT : HasSuperpolySavingsDeMorganSAT) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in atTop, (C n).Nonempty) ∧
      IsUseful PPoly C ∧
      (∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
        PWithAdvice (fun N => c * (Nat.log 2 N + 1))) ∧
      truthTableLanguage C ∈ PPoly ∧
      ¬ IsLarge C ∧
      ¬ IsNatural PPoly C :=
  exists_useful_constructive_not_isLarge_of_not_NEXP_subset_PPolyOn hsize hG
    (exists_mem_NEXP_notMem_PPoly_iff_not_subset_PPolyOn.mp
      (exists_mem_NEXP_notMem_PPoly_of_fast_CircuitSAT hSAT))

/-! ### 3. Kabanets–Impagliazzo × Williams derandomization synthesis -/

/-- **Restricted-model Kabanets–Impagliazzo × Williams synthesis (`BPP = P`)**: if
`BPP encBits = P encBits`, then either `P/poly` admits both infinitely-often subexponential
nondeterministic `CAPP` and an i.o.-nonempty `P/O(log N)`-constructive useful property, or
`(permFamily ℤ)` has no division-free integer arithmetic circuits of subexponential encoded bit
size (`HasSubexpBitSizeIntCircuits`). Combines `Circuit.Arithmetic.KabanetsImpagliazzo`
([KabanetsImpagliazzo2004], [AroraBarak07], restricted to division-free bit-size integer circuits)
with `tfae_not_NEXP_subset_PPoly` ([ImpagliazzoKabanetsWigderson2002], [Williams2016]). -/
theorem ioSubexpNondetCAPP_and_useful_or_perm_not_subexpIntCircuits_of_BPP_eq_P
    (h : BPP encBits = P encBits) :
    (HasIOSubexpNondetCAPPForPPoly ∧
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful PPoly C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          PWithAdvice (fun N => c * (Nat.log 2 N + 1))) ∨
      ¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits :=
  (kabanets_impagliazzo_of_BPP_eq_P h).imp_left ioSubexpNondetCAPP_and_useful_PPoly_of_sep

/-- **Restricted-model Kabanets–Impagliazzo × Williams synthesis (`coRP ⊆ NSUBEXP`)**: if
`coRP encBits ⊆ NSUBEXP encBits`, then either `P/poly` admits both infinitely-often subexponential
nondeterministic `CAPP` and an i.o.-nonempty `P/O(log N)`-constructive useful property, or
`(permFamily ℤ)` has no division-free integer arithmetic circuits of polynomial encoded bit size
(`HasPolyBitSizeIntCircuits`). Combines `Circuit.Arithmetic.KabanetsImpagliazzo`
([KabanetsImpagliazzo2004], [AroraBarak07], restricted to division-free bit-size integer circuits)
with `tfae_not_NEXP_subset_PPoly` ([ImpagliazzoKabanetsWigderson2002], [Williams2016]). -/
theorem ioSubexpNondetCAPP_and_useful_or_perm_not_polyIntCircuits_of_coRP_subset_NSUBEXP
    (h : coRP encBits ⊆ NSUBEXP encBits) :
    (HasIOSubexpNondetCAPPForPPoly ∧
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful PPoly C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          PWithAdvice (fun N => c * (Nat.log 2 N + 1))) ∨
      ¬ (permFamily ℤ).HasPolyBitSizeIntCircuits :=
  (kabanets_impagliazzo_of_coRP_subset_NSUBEXP h).imp_left
    ioSubexpNondetCAPP_and_useful_PPoly_of_sep

/-! ### 4. Easy-witness contrapositive synthesis (`NEXP ≠ EXP`, `NEXP ≠ MA`) -/

/-- **Easy-witness contrapositive (`NEXP ≠ EXP`)**: if `NEXP enc ≠ EXP enc` for any instance
encoding `enc : α ↪ List Bool`, then `P/poly` admits infinitely-often subexponential
nondeterministic `CAPP` and an i.o.-nonempty `P/O(log N)`-constructive useful property
(combining `EasyWitness.NEXPEqEXP`, `CAPPEquivalence`, and `NaturalProof.Williams`;
[ImpagliazzoKabanetsWigderson2002], [Williams2016]). -/
theorem ioSubexpNondetCAPP_and_useful_PPoly_of_NEXP_ne_EXP
    {α : Type} {enc : α ↪ List Bool} (h : NEXP enc ≠ EXP enc) :
    HasIOSubexpNondetCAPPForPPoly ∧
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful PPoly C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          PWithAdvice (fun N => c * (Nat.log 2 N + 1)) := by
  refine ioSubexpNondetCAPP_and_useful_PPoly_of_sep ?_
  by_contra hAll
  push Not at hAll
  exact h (NEXP_eq_EXP_of_NEXP_subset_PPoly hAll enc)

/-- **Easy-witness contrapositive (`NEXP ≠ MA`)**: if `NEXP enc ≠ MA enc` for any instance encoding
`enc : α ↪ List Bool`, then `P/poly` admits infinitely-often subexponential nondeterministic `CAPP`
and an i.o.-nonempty `P/O(log N)`-constructive useful property (combining `EasyWitness.NEXPEqEXP`,
`CAPPEquivalence`, and `NaturalProof.Williams`; [ImpagliazzoKabanetsWigderson2002],
[Williams2016]). -/
theorem ioSubexpNondetCAPP_and_useful_PPoly_of_NEXP_ne_MA
    {α : Type} {enc : α ↪ List Bool} (h : NEXP enc ≠ MA enc) :
    HasIOSubexpNondetCAPPForPPoly ∧
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful PPoly C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          PWithAdvice (fun N => c * (Nat.log 2 N + 1)) := by
  refine ioSubexpNondetCAPP_and_useful_PPoly_of_sep ?_
  by_contra hAll
  push Not at hAll
  exact h (NEXP_eq_MA_of_NEXP_subset_PPoly hAll enc)

/-! ### 5. Unconditional `ACC⁰` non-vacuity anchor -/

/- Unconditional non-vacuity check: at the proved `ACC⁰` boundary (`SymAnd.not_forall_NEXP_mem_ACC0`
and `exists_useful_ACC0_PWithAdvice_log_unconditional`, [Williams2014], [Williams2016]), both
`NEXP ⊄ ACC⁰` and an i.o.-nonempty `P/O(log N)`-constructive property useful against `ACC⁰` hold
with zero unproved hypotheses. -/
private example :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ACC0) ∧
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful ACC0 C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  ⟨by have h := SymAnd.not_forall_NEXP_mem_ACC0; push Not at h; exact h,
    exists_useful_ACC0_PWithAdvice_log_unconditional⟩

end Cslib.Complexity.AlgorithmsToLowerBounds
