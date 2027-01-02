/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import CslibFrontier.Crypto.Primitives.PRG.NextBit
public import CslibFrontier.Crypto.Primitives.PRG.Umans.AugmentedLDE
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein.Codec
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import Cslib.Crypto.Primitives.PRG.Defs

import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Circuit
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Converting `q`-ary pseudorandom generators to binary PRGs (Umans Lemma 13)

This module formalizes Umans Definition 12 and Lemma 13 [Umans2003, pp. 12-14], converting any
list-unpredictable `q`-ary pseudorandom generator (`Cslib.Crypto.PRG.Umans.IsQaryPRG`) into a
standard binary pseudorandom generator against De Morgan circuits via an efficiently encodable and
list-decodable binary code, and instantiates the conversion with the concatenated
Reed-Solomon ∘ Hadamard list code `rsHadamardListCode` over `TrinomialField`.

1. **Generator conversion** (`qaryToBinary`, `qaryToBinaryBits`, `listDecodeCircuitFn`):
   for `G : Seed → Fin m → BitString kbar` and a binary list code
   `C : ListCode (BitString kbar) (BitString s) Bool L` of blocklength `2 ^ s`, the converted
   binary generator maps `(y, j) : Seed × BitString s` to `k ↦ C.encode (G y k) j`.
2. **Umans Lemma 13** (`qaryToBinary_advantage_le`, `qaryToBinary_secure`,
   `qaryToBinaryBits_secure`): if `G` is a `ρ`-`q`-ary PRG for list size `L` and circuit size `w`,
   `C` list-decodes up to radius `1 / 2 - ρ`, each coordinate of `C.encode` has De Morgan circuit
   complexity at most `cEnc`, and `listDecodeCircuitFn C` has De Morgan circuit complexity at most
   `cDec`, then `qaryToBinary G C` fools every De Morgan circuit of size `w'` within `2 * ρ * m`
   whenever `2 ^ s * (w' + m * max 1 cEnc + 2) + cDec ≤ w`. The proof combines sign selection
   (`Generator.exists_xor_advantage_pure_eq`), Yao's next-bit theorem
   (`Generator.exists_half_add_div_le_predictionExperiment`), derandomization of `nextBitPredictor`
   (`exists_nextBitGuess_of_predictionExperiment`), Markov averaging over seeds `y`, and explicit
   circuit compilation (`complexity_qaryListPredictor_le`).
3. **Concatenated RS ∘ Hadamard instantiation** (`rsHadamardPadListCode`,
   `exists_complexity_rsHadamardPadEncode_le`,
   `exists_complexity_rsHadamardPadDecode_bit_le`,
   `exists_complexity_listDecodeCircuitFn_rsHadamardPad_le`,
   `exists_qaryToBinary_rsHadamard_advantage_le`, `exists_qaryToBinaryBits_rsHadamard_secure`):
   pads arbitrary `kbar`-bit messages (`kbar ≤ k_rs * (2 * 3 ^ t)`) via `Cslib.BitString.zeroExtend`
   into `rsHadamardListCode t k_rs M` (list size `4 * M ^ 3`, blocklength `2 ^ (4 * 3 ^ t)`),
   compiles `rsHadamardEncodeWord` and `rsHadamardDecodeWord` into De Morgan circuits via
   `PPoly.exists_of_polyTime` and `complexity_le_of_append_take`, and specializes Lemma 13 with
   universal polynomial constants.

## Main definitions

* `Cslib.Crypto.PRG.Umans.qaryToBinary`, `Cslib.Crypto.PRG.Umans.qaryToBinaryBits`: binary PRG
  obtained by encoding each block of a `q`-ary generator with a binary list code
  [Umans2003, Def 12].
* `Cslib.Crypto.PRG.Umans.listDecodeCircuitFn`: flat multi-output Boolean function of a list
  decoder on `2 ^ s`-bit received words.
* `Cslib.Crypto.PRG.Umans.qaryListPredictor`: multi-output `q`-ary list-predictor compiled from a
  deterministic next-bit test and list code.
* `Cslib.Crypto.PRG.Umans.rsHadamardPadListCode`: zero-padded concatenated RS ∘ Hadamard list code
  for arbitrary message width `kbar ≤ k_rs * (2 * 3 ^ t)` via `Cslib.BitString.zeroExtend`.

## Main results

* `Cslib.Crypto.PRG.Umans.exists_nextBitGuess_of_predictionExperiment`: fixing coins `(r, u)` in
  `nextBitPredictor` preserves strict success-probability lower bounds.
* `Cslib.Crypto.PRG.Umans.complexity_qaryListPredictor_le`: explicit De Morgan circuit-size bound
  for `qaryListPredictor`.
* `Cslib.Crypto.PRG.Umans.qaryToBinary_advantage_le`,
  `Cslib.Crypto.PRG.Umans.qaryToBinary_secure`,
  `Cslib.Crypto.PRG.Umans.qaryToBinaryBits_secure`: **Umans Lemma 13** [Umans2003, p. 13].
* `Cslib.Crypto.PRG.Umans.listDecodes_rsHadamardPadListCode`: list-decoding guarantee for
  `rsHadamardPadListCode`.
* `Cslib.Crypto.PRG.Umans.exists_qaryToBinary_rsHadamard_advantage_le`,
  `Cslib.Crypto.PRG.Umans.exists_qaryToBinaryBits_rsHadamard_secure`: Umans Lemma 13 instantiated
  with `rsHadamardPadListCode` and uniform polynomial circuit-size overhead.

## References

* [C. Umans, *Pseudo-random generators for all hardnesses*][Umans2003], Definition 12 and
  Lemma 13 (pp. 12-14) in author preprint `U02-final.ps`.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.5.
* Reuses `CslibFrontier/Crypto/Primitives/PRG/Umans/AugmentedLDE.lean`,
  `CslibFrontier/Crypto/Primitives/PRG/Circuit.lean`,
  `CslibFrontier/Crypto/Primitives/PRG/NextBit.lean`,
  `CslibFrontier/Crypto/Primitives/PRG/NisanWigderson/Circuit.lean`,
  `CslibFrontier/Foundations/Data/Code/ListDecoding.lean`,
  `CslibFrontier/Computability/Circuit/Boolean/PolynomialTime.lean`,
  `CslibFrontier/Computability/Circuit/Boolean/Substitution.lean`,
  `CslibFrontier/Computability/Circuit/Complexity.lean`,
  `CslibFrontier/Foundations/Data/Finset/SumAveraging.lean` (Samuel Schlesinger),
  `CslibFrontier/Crypto/Primitives/PRG/Deterministic.lean` (Samuel Schlesinger and Christian
  Reitwiessner), `CslibFrontier/Probability/PMF/Expect.lean` (Samuel Schlesinger and Renfei Zhou),
  and `CslibFrontier/Computability/Kolmogorov/KtNonBlackBox/TrinomialRothRuckenstein/Codec.lean`
  (Karn Seth and Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.PRG.Umans

open Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Crypto.PRG Cslib.Kolmogorov.KtNonBlackBox
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators NNReal

/-! ### 1. `q`-ary to binary PRG conversion (Umans Definition 12) -/

section Conversion

/-- **Binary generator from a `q`-ary generator and a binary list code**
[Umans2003, Definition 12, p. 13]: on seed `(y, j)`, outputs coordinate `j` of the encoding of each
of the `m` blocks `G y 0, ..., G y (m - 1)`. -/
def qaryToBinary {Seed : Type*} {m kbar s L : ℕ} (G : Seed → Fin m → BitString kbar)
    (C : ListCode (BitString kbar) (BitString s) Bool L) :
    Generator (Seed × BitString s) (BitString m) :=
  ⟨fun p k => C.encode (G p.1 k) p.2⟩

/-- Coordinate evaluation of `qaryToBinary`. -/
@[simp, scoped grind =]
theorem qaryToBinary_apply {Seed : Type*} {m kbar s L : ℕ} (G : Seed → Fin m → BitString kbar)
    (C : ListCode (BitString kbar) (BitString s) Bool L) (y : Seed) (j : BitString s) (k : Fin m) :
    qaryToBinary G C (y, j) k = C.encode (G y k) j := by
  rfl

/-- Flat bit-string seed version of `qaryToBinary`, splitting a `(t + s)`-bit seed into a `t`-bit
seed for `G` and an `s`-bit code coordinate. -/
def qaryToBinaryBits {t m kbar s L : ℕ} (G : BitString t → Fin m → BitString kbar)
    (C : ListCode (BitString kbar) (BitString s) Bool L) :
    Generator (BitString (t + s)) (BitString m) :=
  ⟨fun z => qaryToBinary G C (fun a => z (Fin.castAdd s a), fun b => z (Fin.natAdd t b))⟩

/-- Coordinate evaluation of `qaryToBinaryBits`. -/
@[simp, scoped grind =]
theorem qaryToBinaryBits_apply {t m kbar s L : ℕ} (G : BitString t → Fin m → BitString kbar)
    (C : ListCode (BitString kbar) (BitString s) Bool L) (z : BitString (t + s)) (k : Fin m) :
    qaryToBinaryBits G C z k =
      C.encode (G (fun a => z (Fin.castAdd s a)) k) (fun b => z (Fin.natAdd t b)) := by
  rfl

/-- Flat bit-string seed splitting preserves the distinguishing advantage of `qaryToBinary`. -/
theorem advantage_qaryToBinaryBits_eq {t m kbar s L : ℕ} (G : BitString t → Fin m → BitString kbar)
    (C : ListCode (BitString kbar) (BitString s) Bool L) (adversary : Adversary (BitString m)) :
    (qaryToBinaryBits G C).advantage adversary = (qaryToBinary G C).advantage adversary := by
  let e : BitString (t + s) ≃ BitString t × BitString s :=
    { toFun := fun z => (fun a => z (Fin.castAdd s a), fun b => z (Fin.natAdd t b))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun z => Fin.append_castAdd_natAdd (f := z)
      right_inv := fun p => Prod.ext (funext fun a => Fin.append_left p.1 p.2 a)
        (funext fun b => Fin.append_right p.1 p.2 b) }
  have hout : (qaryToBinaryBits G C).outputDist = (qaryToBinary G C).outputDist := by
    simp only [Generator.outputDist]
    relabel_uniform e with z
  simp only [Generator.advantage, Generator.realExperiment, hout]

/-- Flat multi-output Boolean function realizing `C.decode` on a `2 ^ s`-bit received word indexed
via `BitString.equivFin s`, returning all `L` candidate `kbar`-bit messages packed into
`BitString (L * kbar)`. -/
def listDecodeCircuitFn {kbar s L : ℕ} (C : ListCode (BitString kbar) (BitString s) Bool L) :
    BitString (2 ^ s) → BitString (L * kbar) :=
  fun w => blocksEquiv.symm (C.decode fun j => w (BitString.equivFin s j))

/-- Defining equation of `listDecodeCircuitFn`. -/
theorem listDecodeCircuitFn_eq {kbar s L : ℕ} (C : ListCode (BitString kbar) (BitString s) Bool L)
    (w : BitString (2 ^ s)) :
    listDecodeCircuitFn C w = blocksEquiv.symm (C.decode fun j => w (BitString.equivFin s j)) := by
  rfl

/-- Block `ℓ` of `listDecodeCircuitFn C w` is the `ℓ`-th decoded candidate of `C`. -/
@[simp, scoped grind =]
theorem block_listDecodeCircuitFn {kbar s L : ℕ}
    (C : ListCode (BitString kbar) (BitString s) Bool L) (w : BitString (2 ^ s)) (ℓ : Fin L) :
    block (listDecodeCircuitFn C w) ℓ = C.decode (fun j => w (BitString.equivFin s j)) ℓ := by
  unfold listDecodeCircuitFn
  rw [block_blocksEquiv_symm]

/-- Deterministic `q`-ary list-predictor built from a next-bit test `test`, index `i`, fixed coins
`(r, u)`, and binary list code `C`: given the first `i` blocks, predicts each codeword bit
`j : BitString s` via `nextBitGuess` and applies `listDecodeCircuitFn C`. -/
def qaryListPredictor {m kbar s L : ℕ} (C : ListCode (BitString kbar) (BitString s) Bool L)
    (test : BooleanFunction m) (i : Fin m) (r : Bool) (u : BitString m) :
    BitString (i.val * kbar) → BitString (L * kbar) :=
  fun pref =>
    listDecodeCircuitFn C fun p : Fin (2 ^ s) =>
      nextBitGuess test i r u fun t : Fin i.val =>
        C.encode (block pref t) ((BitString.equivFin s).symm p)

/-- Defining equation of `qaryListPredictor`. -/
theorem qaryListPredictor_eq {m kbar s L : ℕ}
    (C : ListCode (BitString kbar) (BitString s) Bool L) (test : BooleanFunction m) (i : Fin m)
    (r : Bool) (u : BitString m) (pref : BitString (i.val * kbar)) :
    qaryListPredictor C test i r u pref =
      listDecodeCircuitFn C fun p : Fin (2 ^ s) =>
        nextBitGuess test i r u fun t : Fin i.val =>
          C.encode (block pref t) ((BitString.equivFin s).symm p) := by
  rfl

/-- Block `ℓ` of `qaryListPredictor` is the `ℓ`-th candidate decoded by `C` from the coordinatewise
next-bit predictions. -/
@[simp, scoped grind =]
theorem block_qaryListPredictor {m kbar s L : ℕ}
    (C : ListCode (BitString kbar) (BitString s) Bool L) (test : BooleanFunction m) (i : Fin m)
    (r : Bool) (u : BitString m) (pref : BitString (i.val * kbar)) (ℓ : Fin L) :
    block (qaryListPredictor C test i r u pref) ℓ =
      C.decode (fun j => nextBitGuess test i r u fun t : Fin i.val => C.encode (block pref t) j)
        ℓ := by
  unfold qaryListPredictor
  rw [block_listDecodeCircuitFn]
  congr 1
  funext j
  simp only [Equiv.symm_apply_apply]

end Conversion

/-! ### 2. Umans Lemma 13 (`q`-ary PRG to binary PRG security) -/

section Lemma13

/-- Averaging over the random coins `(r, u)` of `nextBitPredictor` yields a deterministic
`nextBitGuess` with strictly greater success probability than `p`. -/
theorem exists_nextBitGuess_of_predictionExperiment {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {m : ℕ} (G : Generator Seed (BitString m)) (test : BooleanFunction m) (i : Fin m) {p : ℝ}
    (hp : p < (G.predictionExperiment i (nextBitPredictor (fun z => PMF.pure (test z)) i)
      true).toReal) :
    ∃ (r : Bool) (u : BitString m),
      p < (#(Finset.univ.filter fun z : Seed =>
        nextBitGuess test i r u (Fin.take i i.isLt.le (G z)) = G z i) : ℝ) / Fintype.card Seed := by
  have hpmf : G.predictionExperiment i (nextBitPredictor (fun z => PMF.pure (test z)) i) =
      (Cslib.Probability.PMF.uniformOfFintype (Bool × BitString m)).bind fun ru =>
        (Cslib.Probability.PMF.uniformOfFintype Seed).map fun z =>
          decide (nextBitGuess test i ru.1 ru.2 (Fin.take i i.isLt.le (G z)) = G z i) := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [Generator.predictionExperiment_eq_bind, Generator.outputDist, nextBitPredictor_pure,
      pmf_norm]
    pmf_swap
  have hexp :
      (G.predictionExperiment i (nextBitPredictor (fun z => PMF.pure (test z)) i) true).toReal =
        (∑ ru : Bool × BitString m,
          (#(Finset.univ.filter fun z : Seed =>
            nextBitGuess test i ru.1 ru.2 (Fin.take i i.isLt.le (G z)) = G z i) : ℝ) /
            Fintype.card Seed) / Fintype.card (Bool × BitString m) := by
    rw [hpmf, PMF.bind_apply, tsum_fintype]
    ennreal_to_real
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Cslib.Probability.PMF.toReal_uniformOfFintype_map_apply_true,
      nnratCast_dens, decide_eq_true_eq, inv_mul_eq_div, Finset.sum_div]
  rw [hexp, lt_div_iff₀ (by positivity : (0 : ℝ) < Fintype.card (Bool × BitString m)), mul_comm,
    ← Finset.card_univ] at hp
  obtain ⟨⟨r, u⟩, -, hru⟩ := Finset.exists_lt_of_card_mul_lt_sum hp
  exact ⟨r, u, hru⟩

/-- Explicit De Morgan circuit-size upper bound for `qaryListPredictor`: running `2 ^ s` parallel
copies of `nextBitGuess` (each feeding `i` encoded blocks into `test`) followed by
`listDecodeCircuitFn C` costs at most `2 ^ s * (complexity test + m * max 1 cEnc + 1) + cDec`. -/
theorem complexity_qaryListPredictor_le {m kbar s L cEnc cDec : ℕ}
    (C : ListCode (BitString kbar) (BitString s) Bool L) (test : BooleanFunction m) (i : Fin m)
    (r : Bool) (u : BitString m)
    (hEnc : ∀ j : BitString s, complexity interpretation (single fun x => C.encode x j) ≤ cEnc)
    (hDec : complexity interpretation (listDecodeCircuitFn C) ≤ cDec) :
    complexity interpretation (qaryListPredictor C test i r u) ≤
      2 ^ s * (complexity interpretation (single test) + m * max 1 cEnc + 1) + cDec := by
  have h1 : complexity interpretation (fun (pref : BitString (i.val * kbar)) (p : Fin (2 ^ s)) =>
      nextBitGuess test i r u fun t : Fin i.val =>
        C.encode (block pref t) ((BitString.equivFin s).symm p)) ≤
      2 ^ s * (complexity interpretation (single test) + m * max 1 cEnc + 1) := by
    refine (complexity_pi_le _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _
      (complexity interpretation (single test) + m * max 1 cEnc + 1) fun p _ => ?_).trans_eq
      (by simp)
    have hbit : ∀ t : Fin i.val,
        complexity interpretation (single fun pref : BitString (i.val * kbar) =>
          C.encode (block pref t) ((BitString.equivFin s).symm p)) ≤ max 1 cEnc := fun t => by
      have hwir : complexity interpretation (fun pref : BitString (i.val * kbar) =>
          block pref t) = 0 := complexity_wiring fun b => finProdFinEquiv (t, b)
      have h1 : complexity interpretation (single fun pref : BitString (i.val * kbar) =>
          C.encode (block pref t) ((BitString.equivFin s).symm p)) ≤ cEnc :=
        (complexity_comp_le (I := interpretation) (fun pref => block pref t)
          (single fun x => C.encode x ((BitString.equivFin s).symm p))).trans (by
            rw [hwir, zero_add]
            exact hEnc _)
      exact h1.trans (le_max_right 1 cEnc)
    exact NisanWigderson.complexity_nextBitGuess_le test i r u
      (fun t pref => C.encode (block pref t) ((BitString.equivFin s).symm p))
      (le_max_left 1 cEnc) hbit
  exact (complexity_comp_le (I := interpretation) _ (listDecodeCircuitFn C)).trans
    (Nat.add_le_add h1 hDec)

private theorem markov_good_seeds {Seed : Type*} [Fintype Seed] [Nonempty Seed] {s : ℕ}
    (P : Seed → BitString s → Prop) [∀ y j, Decidable (P y j)] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (havg : 1 / 2 + 2 * ρ <
      (#(Finset.univ.filter fun p : Seed × BitString s => P p.1 p.2) : ℝ) /
        (Fintype.card Seed * 2 ^ s)) :
    ρ < (#(Finset.univ.filter fun y : Seed =>
      1 / 2 + ρ ≤ (dens {j : BitString s | P y j} : ℝ)) : ℝ) / Fintype.card Seed := by
  classical
  set a : Seed → ℝ := fun y => (dens {j : BitString s | P y j} : ℝ)
  set Good := Finset.univ.filter fun y => 1 / 2 + ρ ≤ a y
  set Bad := Finset.univ.filter fun y => ¬ 1 / 2 + ρ ≤ a y
  have hsum_gt : (Fintype.card Seed : ℝ) * (1 / 2 + 2 * ρ) < ∑ y : Seed, a y := by
    rw [show ∑ y : Seed, a y =
        (#(Finset.univ.filter fun p : Seed × BitString s => P p.1 p.2) : ℝ) / 2 ^ s by
      simp only [a, nnratCast_dens, BitString.card, Nat.cast_pow, Nat.cast_ofNat, ← Finset.sum_div,
        ← Nat.cast_sum, Finset.card_filter, ← Fintype.sum_prod_type'], lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at havg
    linarith
  have hpart : (#Good : ℝ) + #Bad = Fintype.card Seed := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Finset.univ) _).trans card_univ
  have h1 : ∑ y ∈ Good, a y ≤ #Good := (Finset.sum_le_card_nsmul Good a 1 fun y _ => by
    dsimp only [a]
    exact_mod_cast dens_le_one (s := {j : BitString s | P y j})).trans_eq (by simp)
  have h2 : ∑ y ∈ Bad, a y ≤ #Bad * (1 / 2 + ρ) := (Finset.sum_le_card_nsmul Bad a (1 / 2 + ρ)
    fun y hy => le_of_not_ge (Finset.mem_filter.mp hy).2).trans_eq (nsmul_eq_mul _ _)
  have hsplit : ∑ y ∈ Good, a y + ∑ y ∈ Bad, a y = ∑ y : Seed, a y :=
    Finset.sum_filter_add_sum_filter_not Finset.univ _ (f := a)
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < Fintype.card Seed)]
  nlinarith [(Nat.cast_nonneg #Good : (0 : ℝ) ≤ #Good)]

/-- **Umans Lemma 13 (advantage bound)** [Umans2003, p. 13]: if `G` is a `ρ`-`q`-ary PRG for list
size `L` and circuit size `w`, and `C` list-decodes up to radius `1 / 2 - ρ` with per-coordinate
encoding circuit complexity `≤ cEnc` and list-decoding circuit complexity `≤ cDec`, then every De
Morgan circuit of size at most `w'` has distinguishing advantage at most `2 * ρ * m` against
`qaryToBinary G C`, provided `2 ^ s * (w' + m * max 1 cEnc + 2) + cDec ≤ w`. -/
theorem qaryToBinary_advantage_le {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {m kbar s L w w' cEnc cDec : ℕ} {ρ : ℝ}
    {G : Seed → Fin m → BitString kbar} {C : ListCode (BitString kbar) (BitString s) Bool L}
    (hG : IsQaryPRG G ρ L w) (hC : C.ListDecodes (1 / 2 - ρ))
    (hEnc : ∀ j : BitString s, complexity interpretation (single fun x => C.encode x j) ≤ cEnc)
    (hDec : complexity interpretation (listDecodeCircuitFn C) ≤ cDec)
    (hw : 2 ^ s * (w' + m * max 1 cEnc + 2) + cDec ≤ w)
    (test : BooleanFunction m) (htest : complexity interpretation (single test) ≤ w') :
    (qaryToBinary G C).advantage (fun z => PMF.pure (test z)) ≤ 2 * ρ * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hout : (qaryToBinary G C).outputDist =
        Cslib.Probability.PMF.uniformOfFintype (BitString 0) := PMF.ext fun x => by
      have hx (p : PMF (BitString 0)) : p x = 1 := by
        simpa only [tsum_fintype, Fintype.sum_subsingleton _ x] using p.tsum_coe
      rw [hx, hx]
    simp [Generator.advantage, Generator.realExperiment, Generator.idealExperiment, hout]
  by_contra hgt
  push Not at hgt
  obtain ⟨sign, hsign⟩ := (qaryToBinary G C).exists_xor_advantage_pure_eq test
  let test' : BooleanFunction m := fun z => test z ^^ sign
  have htest'_size : complexity interpretation (single test') ≤ w' + 1 := by
    cases sign
    · exact (by simpa [test'] using htest : complexity interpretation (single test') ≤ w').trans
        (Nat.le_succ _)
    · simpa [test'] using (complexity_not_le test).trans (Nat.add_le_add_right htest 1)
  obtain ⟨i, hi_pred⟩ := (qaryToBinary G C).exists_half_add_div_le_predictionExperiment
    (fun z => PMF.pure (test' z)) hm (le_of_eq hsign)
  obtain ⟨r, u, hru⟩ := exists_nextBitGuess_of_predictionExperiment (qaryToBinary G C) test' i
    (p := 1 / 2 + 2 * ρ) (by linarith [(lt_div_iff₀ (Nat.cast_pos.mpr hm)).mpr hgt])
  let g := qaryListPredictor C test' i r u
  have hg_size : complexity interpretation g ≤ w :=
    (complexity_qaryListPredictor_le C test' i r u hEnc hDec).trans
      ((Nat.add_le_add_right (Nat.mul_le_mul_left (2 ^ s) (by omega)) cDec).trans hw)
  have hG_i : qaryPredictProb G i g ≤ ρ := (isQaryPRG_iff G ρ L w).mp hG i g hg_size
  let P : Seed → BitString s → Prop := fun y j =>
    (nextBitGuess test' i r u fun t : Fin i.val => C.encode (block (qaryPrefix G i y) t) j) =
      C.encode (G y i) j
  have havg : 1 / 2 + 2 * ρ <
      (#(Finset.univ.filter fun p : Seed × BitString s => P p.1 p.2) : ℝ) /
        (Fintype.card Seed * 2 ^ s) := by
    rw [show (Finset.univ.filter fun p : Seed × BitString s => P p.1 p.2) =
        Finset.univ.filter fun p : Seed × BitString s =>
          nextBitGuess test' i r u (Fin.take i i.isLt.le (qaryToBinary G C p)) =
            qaryToBinary G C p i from Finset.filter_congr fun ⟨y, j⟩ _ => by
      simp only [P, block_qaryPrefix]
      rfl]
    simpa only [Fintype.card_prod, BitString.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      using hru
  have hprob_gt : ρ < qaryPredictProb G i g := by
    refine (markov_good_seeds P ((qaryPredictProb_nonneg G i g).trans hG_i) havg).trans_le ?_
    rw [qaryPredictProb_eq]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun y hy => ?_))
      (by positivity)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hy ⊢
    obtain ⟨ℓ, hℓ⟩ := hC.exists_decode_eq_of_half_add_le (x := G y i)
      (w := fun j => nextBitGuess test' i r u fun t : Fin i.val =>
        C.encode (block (qaryPrefix G i y) t) j) (by simpa only [eq_comm] using hy)
    exact ⟨ℓ, (block_qaryListPredictor C test' i r u (qaryPrefix G i y) ℓ).trans hℓ⟩
  linarith

/-- **Umans Lemma 13 (`Generator.Secure` form)** [Umans2003, p. 13]: under the hypotheses of
`qaryToBinary_advantage_le`, `qaryToBinary G C` is `Generator.Secure` against `IsCircuitTest w'`
with error `⟨2 * ρ * m, _⟩`. -/
theorem qaryToBinary_secure {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {m kbar s L w w' cEnc cDec : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {G : Seed → Fin m → BitString kbar} {C : ListCode (BitString kbar) (BitString s) Bool L}
    (hG : IsQaryPRG G ρ L w) (hC : C.ListDecodes (1 / 2 - ρ))
    (hEnc : ∀ j : BitString s, complexity interpretation (single fun x => C.encode x j) ≤ cEnc)
    (hDec : complexity interpretation (listDecodeCircuitFn C) ≤ cDec)
    (hw : 2 ^ s * (w' + m * max 1 cEnc + 2) + cDec ≤ w) :
    (qaryToBinary G C).Secure (IsCircuitTest w') ⟨2 * ρ * m, by positivity⟩ := by
  rintro adversary ⟨test, htest, rfl⟩
  exact qaryToBinary_advantage_le hG hC hEnc hDec hw test htest

/-- **Umans Lemma 13 (flat bit-string seed form)** [Umans2003, p. 13]: `qaryToBinaryBits G C` on
`(t + s)`-bit seeds is `Generator.Secure` against `IsCircuitTest w'` with error `2 * ρ * m`. -/
theorem qaryToBinaryBits_secure {t m kbar s L w w' cEnc cDec : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {G : BitString t → Fin m → BitString kbar} {C : ListCode (BitString kbar) (BitString s) Bool L}
    (hG : IsQaryPRG G ρ L w) (hC : C.ListDecodes (1 / 2 - ρ))
    (hEnc : ∀ j : BitString s, complexity interpretation (single fun x => C.encode x j) ≤ cEnc)
    (hDec : complexity interpretation (listDecodeCircuitFn C) ≤ cDec)
    (hw : 2 ^ s * (w' + m * max 1 cEnc + 2) + cDec ≤ w) :
    (qaryToBinaryBits G C).Secure (IsCircuitTest w') ⟨2 * ρ * m, by positivity⟩ := by
  intro adversary hadv
  rw [advantage_qaryToBinaryBits_eq]
  exact qaryToBinary_secure hρ hG hC hEnc hDec hw adversary hadv

end Lemma13

/-! ### 3. Instantiation with concatenated `RS ∘ Hadamard` (`rsHadamardListCode`) -/

section RSHadamard

/-- Zero-padded concatenated Reed-Solomon ∘ Hadamard list code over `TrinomialField t` for
arbitrary message width `kbar ≤ k_rs * (2 * 3 ^ t)`, blocklength `2 ^ (4 * 3 ^ t)`, and list size
`4 * M ^ 3`. -/
noncomputable def rsHadamardPadListCode (t k_rs M kbar : ℕ) (hk : kbar ≤ k_rs * (2 * 3 ^ t)) :
    ListCode (BitString kbar) (BitString (2 * (2 * 3 ^ t))) Bool (4 * M ^ 3) where
  encode x z := (rsHadamardListCode t k_rs M).encode (zeroExtend x) z
  decode f ℓ i := (rsHadamardListCode t k_rs M).decode f ℓ (Fin.castLE hk i)

/-- Encoding under `rsHadamardPadListCode` zero-extends `x` via `BitString.zeroExtend` and calls
`rsHadamardEncode`. -/
@[simp, scoped grind =]
theorem rsHadamardPadListCode_encode_apply (t k_rs M kbar : ℕ) (hk : kbar ≤ k_rs * (2 * 3 ^ t))
    (x : BitString kbar) (z : BitString (2 * (2 * 3 ^ t))) :
    (rsHadamardPadListCode t k_rs M kbar hk).encode x z =
      rsHadamardEncode t k_rs (zeroExtend x) z := by
  rfl

/-- Decoding under `rsHadamardPadListCode` slices the first `kbar` bits of `rsHadamardDecode`. -/
@[simp, scoped grind =]
theorem rsHadamardPadListCode_decode_apply (t k_rs M kbar : ℕ) (hk : kbar ≤ k_rs * (2 * 3 ^ t))
    (f : BitString (2 * (2 * 3 ^ t)) → Bool) (ℓ : Fin (4 * M ^ 3)) (i : Fin kbar) :
    (rsHadamardPadListCode t k_rs M kbar hk).decode f ℓ i =
      rsHadamardDecode t k_rs M f ℓ (Fin.castLE hk i) := by
  rfl

/-- Exact agreement between `rsHadamardPadListCode.encode` and the executable word-level encoder
`rsHadamardEncodeWord`. -/
theorem rsHadamardPadListCode_encode_eq_word (t k_rs M kbar : ℕ) (hk : kbar ≤ k_rs * (2 * 3 ^ t))
    (x : BitString kbar) (z : BitString (2 * (2 * 3 ^ t))) :
    (rsHadamardPadListCode t k_rs M kbar hk).encode x z =
      rsHadamardEncodeWord (3 ^ t) k_rs (List.ofFn x) (List.ofFn z) := by
  have hpad : BitString.ofList (k_rs * (2 * 3 ^ t)) (List.ofFn x) = zeroExtend x :=
    funext fun i => by
      simp only [BitString.ofList, zeroExtend, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      split_ifs <;> rfl
  rw [rsHadamardPadListCode_encode_apply, ← hpad]
  conv_lhs => rw [← BitString.ofList_ofFn z]
  exact rsHadamardEncode_eq_rsHadamardEncodeWord t k_rs (List.ofFn x) (List.ofFn z)

/-- List-decoding guarantee for `rsHadamardPadListCode` at radius `1 / 2 - 1 / M`, inherited
directly from `listDecodes_rsHadamardListCode`. -/
theorem listDecodes_rsHadamardPadListCode {t k_rs M kbar : ℕ} (hM : 2 ≤ M)
    (hk : kbar ≤ k_rs * (2 * 3 ^ t))
    (hQ_large : 16 * max 1 (k_rs - 1) * M ^ 4 ≤ 2 ^ (2 * 3 ^ t)) :
    (rsHadamardPadListCode t k_rs M kbar hk).ListDecodes (1 / 2 - 1 / (M : ℝ)) := by
  intro x f hdist
  obtain ⟨ℓ, hℓ⟩ := listDecodes_rsHadamardListCode hM hQ_large (zeroExtend x) f hdist
  refine ⟨ℓ, funext fun i => ?_⟩
  rw [rsHadamardPadListCode_decode_apply]
  have hi := congrFun hℓ (Fin.castLE hk i)
  simpa [rsHadamardListCode, zeroExtend, i.isLt] using hi

/-- Uniform polynomial De Morgan circuit-size upper bound for single-coordinate encoding under
`rsHadamardPadListCode`, obtained by compiling `rsHadamardEncodeWord` via
`PPoly.exists_of_polyTime` and hardwiring `(3 ^ t, k_rs, z)`. -/
theorem exists_complexity_rsHadamardPadEncode_le :
    ∃ C e : ℕ, ∀ (t k_rs M kbar : ℕ) (hk : kbar ≤ k_rs * (2 * 3 ^ t))
      (z : BitString (2 * (2 * 3 ^ t))),
      complexity interpretation
        (single fun x : BitString kbar => (rsHadamardPadListCode t k_rs M kbar hk).encode x z) ≤
        C * (3 ^ t + k_rs + kbar + 1) ^ e := by
  let encPre : ((ℕ × ℕ) × List Bool) ↪ List Bool := encProd (encProd encUnary encUnary) encBits
  let fEnc : ((ℕ × ℕ) × List Bool) × List Bool → Bool :=
    fun p => rsHadamardEncodeWord p.1.1.1 p.1.1.2 p.2 p.1.2
  have hfEnc : ComputableInPolyTime fEnc (encProd encPre encBits) encBool :=
    computableInPolyTime_rsHadamardEncodeWord
      (by polytime) (by polytime) (by polytime) (by polytime)
  obtain ⟨L, hL, hLf⟩ := PPoly.exists_of_polyTime hfEnc
  obtain ⟨C, e, hCe⟩ := polynomiallyBounded_iff_le.mp (mem_PPoly.mp hL)
  refine ⟨C * 16 ^ e + 2, e, fun t k_rs M kbar hk z => ?_⟩
  let pre : (ℕ × ℕ) × List Bool := ((3 ^ t, k_rs), List.ofFn z)
  have hmem : ∀ x : BitString kbar,
      (rsHadamardPadListCode t k_rs M kbar hk).encode x z = true ↔
        delimit (encPre pre) ++ (List.ofFn x).take kbar ∈ L := fun x => by
    rw [rsHadamardPadListCode_encode_eq_word, List.take_of_length_le (by simp)]
    simpa only [fEnc, pre, encProd_apply, encBits_apply] using hLf (pre, List.ofFn x)
  have hlen : (delimit (encPre pre)).length + kbar + 1 ≤
      16 * (3 ^ t + k_rs + kbar + 1) := by
    simp only [length_delimit, encPre, length_encProd, encUnary_apply, encBits_apply,
      List.length_replicate, List.length_ofFn, pre]
    omega
  have hpow : ((delimit (encPre pre)).length + kbar + 1) ^ e ≤
      16 ^ e * (3 ^ t + k_rs + kbar + 1) ^ e := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hlen e
  have h1 : 1 ≤ (3 ^ t + k_rs + kbar + 1) ^ e := Nat.one_le_pow _ _ (by omega)
  calc complexity interpretation
        (single fun x : BitString kbar => (rsHadamardPadListCode t k_rs M kbar hk).encode x z)
      ≤ complexity interpretation (single (L.slice ((delimit (encPre pre)).length + kbar))) + 2 :=
        complexity_le_of_append_take L (delimit (encPre pre)) le_rfl hmem
    _ ≤ C * ((delimit (encPre pre)).length + kbar + 1) ^ e + 2 :=
        Nat.add_le_add_right (hCe _) 2
    _ ≤ C * (16 ^ e * (3 ^ t + k_rs + kbar + 1) ^ e) + 2 * (3 ^ t + k_rs + kbar + 1) ^ e :=
        Nat.add_le_add (Nat.mul_le_mul_left C hpow) (by omega)
    _ = (C * 16 ^ e + 2) * (3 ^ t + k_rs + kbar + 1) ^ e := by ring

/-- Shared elementary parameter bounds for `rsHadamardPadListCode` circuit-size reductions. -/
private lemma rsHadamard_param_bounds {t k_rs M kbar : ℕ} (hk : kbar ≤ k_rs * (2 * 3 ^ t)) :
    let N := 2 ^ (4 * 3 ^ t) + k_rs + M ^ 3 + 1
    3 ^ t ≤ 2 ^ (4 * 3 ^ t) ∧ 2 ^ (2 * 3 ^ t) ≤ 2 ^ (4 * 3 ^ t) ∧ M ≤ M ^ 3 + 1 ∧
      kbar ≤ 2 * N ^ 2 := by
  intro N
  have h3t : 3 ^ t ≤ 2 ^ (4 * 3 ^ t) :=
    (Nat.lt_two_pow_self (n := 3 ^ t)).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hQ : 2 ^ (2 * 3 ^ t) ≤ 2 ^ (4 * 3 ^ t) := Nat.pow_le_pow_right two_pos (by omega)
  have hM3 : M ≤ M ^ 3 + 1 :=
    (Nat.eq_zero_or_pos M).elim (fun h => by omega) fun _ =>
      (Nat.le_self_pow (by decide) M).trans (Nat.le_succ _)
  have hkN : k_rs ≤ N :=
    ((Nat.le_add_left k_rs _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have h3N : 3 ^ t ≤ N :=
    h3t.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  have hkbar : kbar ≤ 2 * N ^ 2 := hk.trans <| by
    calc k_rs * (2 * 3 ^ t) = 2 * (k_rs * 3 ^ t) := by ring
      _ ≤ 2 * (N * N) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hkN h3N)
      _ = 2 * N ^ 2 := by rw [sq]
  exact ⟨h3t, hQ, hM3, hkbar⟩

/-- Valid parameter prefix for single-bit queries to `rsHadamardDecodeWord`, carrying the
`(3 ^ t, 2 ^ (2 * 3 ^ t))` invariant required by `computableInPolyTime_rsHadamardDecodeWord`. -/
private abbrev DecodeBitPrefix :=
  { q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) // ∃ t, q.1.1.1.1 = 3 ^ t ∧ q.1.1.1.2 = 2 ^ (2 * 3 ^ t) }

/-- Uniform polynomial De Morgan circuit-size upper bound for a single output bit `(ℓ, b)` of
`rsHadamardPadListCode.decode`, compiled from `rsHadamardDecodeWord` via
`PPoly.exists_of_polyTime` and `complexity_le_of_append_take`. -/
theorem exists_complexity_rsHadamardPadDecode_bit_le :
    ∃ C e : ℕ, ∀ (t k_rs M kbar : ℕ) (hk : kbar ≤ k_rs * (2 * 3 ^ t))
      (ℓ : Fin (4 * M ^ 3)) (b : Fin kbar),
      complexity interpretation
        (single fun w : BitString (2 ^ (2 * (2 * 3 ^ t))) =>
          (rsHadamardPadListCode t k_rs M kbar hk).decode
            (fun j => w (BitString.equivFin _ j)) ℓ b) ≤
        C * (2 ^ (4 * 3 ^ t) + k_rs + M ^ 3 + 1) ^ e := by
  let encBase : ((((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) ↪ List Bool :=
    encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary)
      (encProd encUnary encUnary)
  let encPre : DecodeBitPrefix ↪ List Bool := (Function.Embedding.subtype _).trans encBase
  let fDec : DecodeBitPrefix × List Bool → Bool := fun p =>
    (rsHadamardDecodeWord p.1.val.1.1.1.1 p.1.val.1.1.1.2 p.1.val.1.1.2 p.1.val.1.2 p.2
      p.1.val.2.1).getD p.1.val.2.2 false
  have hval : ComputableInPolyTime (fun p : DecodeBitPrefix × List Bool => p.1.val)
      (encProd encPre encBits) encBase :=
    (ComputableInPolyTime.of_eq (f := Subtype.val) fun _ => rfl).comp
      (ComputableInPolyTime.fst encPre encBits)
  have hfDec : ComputableInPolyTime fDec (encProd encPre encBits) encBool :=
    ComputableInPolyTime.bitsGetDWithInput
      (computableInPolyTime_rsHadamardDecodeWord (by polytime) (by polytime) (by polytime)
        (by polytime) (by polytime) (by polytime) fun p => p.1.property) (by polytime) false
  obtain ⟨L, hL, hLf⟩ := PPoly.exists_of_polyTime hfDec
  obtain ⟨C, e, hCe⟩ := polynomiallyBounded_iff_le.mp (mem_PPoly.mp hL)
  refine ⟨C * 128 ^ e + 2, 2 * e, fun t k_rs M kbar hk ℓ b => ?_⟩
  set N := 2 ^ (4 * 3 ^ t) + k_rs + M ^ 3 + 1 with hN_def
  let pre : DecodeBitPrefix :=
    ⟨((((3 ^ t, 2 ^ (2 * 3 ^ t)), k_rs), M), (ℓ.val, b.val)), ⟨t, rfl, rfl⟩⟩
  have hmem : ∀ w : BitString (2 ^ (2 * (2 * 3 ^ t))),
      (rsHadamardPadListCode t k_rs M kbar hk).decode (fun j => w (BitString.equivFin _ j)) ℓ b =
          true ↔ delimit (encPre pre) ++ (List.ofFn w).take (2 ^ (2 * (2 * 3 ^ t))) ∈ L :=
    fun w => by
      have hdec := list_ofFn_rsHadamardDecode_eq_decodeWord t k_rs M (List.ofFn w) ℓ
      rw [show (fun z => (List.ofFn w).getD (BitString.equivFin (2 * (2 * 3 ^ t)) z).val false) =
          fun z => w (BitString.equivFin (2 * (2 * 3 ^ t)) z) from
          funext fun z => by simp [List.getD_eq_getElem?_getD]] at hdec
      rw [List.take_of_length_le (by simp), ← encBits_apply (List.ofFn w),
        ← encProd_apply (pre, List.ofFn w), ← hLf (pre, List.ofFn w)]
      simp only [fDec, pre, ← hdec]
      rw [List.getD_eq_getElem _ _ (by simp [lt_of_lt_of_le b.isLt hk]), List.getElem_ofFn]
      rfl
  have hlen : (delimit (encPre pre)).length + 2 ^ (2 * (2 * 3 ^ t)) + 1 ≤ 128 * N ^ 2 := by
    obtain ⟨h3t, hQ, hM3, hkbar⟩ := rsHadamard_param_bounds (M := M) hk
    have hNsq : N ≤ N ^ 2 := Nat.le_self_pow (by decide) N
    have h4 : 2 * (2 * 3 ^ t) = 4 * 3 ^ t := by ring
    simp only [length_delimit, encPre, encBase, Function.Embedding.trans_apply,
      Function.Embedding.subtype_apply, length_encProd, encUnary_apply, List.length_replicate,
      pre, h4]
    have : 2 ^ (4 * 3 ^ t) + k_rs + M ^ 3 + 1 = N := hN_def.symm
    change kbar ≤ 2 * N ^ 2 at hkbar
    have := b.isLt
    have := ℓ.isLt
    omega
  have hpow : ((delimit (encPre pre)).length + 2 ^ (2 * (2 * 3 ^ t)) + 1) ^ e ≤
      128 ^ e * N ^ (2 * e) := by
    rw [show 128 ^ e * N ^ (2 * e) = (128 * N ^ 2) ^ e by rw [Nat.mul_pow, pow_mul]]
    exact Nat.pow_le_pow_left hlen e
  have h1 : 1 ≤ N ^ (2 * e) := Nat.one_le_pow _ _ (Nat.le_add_left 1 _)
  calc complexity interpretation (single fun w =>
          (rsHadamardPadListCode t k_rs M kbar hk).decode (fun j => w (BitString.equivFin _ j)) ℓ b)
      ≤ C * ((delimit (encPre pre)).length + 2 ^ (2 * (2 * 3 ^ t)) + 1) ^ e + 2 :=
        (complexity_le_of_append_take L (delimit (encPre pre)) le_rfl hmem).trans
          (Nat.add_le_add_right (hCe _) 2)
    _ ≤ C * (128 ^ e * N ^ (2 * e)) + 2 * N ^ (2 * e) :=
        Nat.add_le_add (Nat.mul_le_mul_left C hpow) (by omega)
    _ = (C * 128 ^ e + 2) * N ^ (2 * e) := by ring

/-- Uniform polynomial De Morgan circuit-size upper bound for the full multi-output list decoder
`listDecodeCircuitFn` of `rsHadamardPadListCode`. -/
theorem exists_complexity_listDecodeCircuitFn_rsHadamardPad_le :
    ∃ C e : ℕ, ∀ (t k_rs M kbar : ℕ) (hk : kbar ≤ k_rs * (2 * 3 ^ t)),
      complexity interpretation (listDecodeCircuitFn (rsHadamardPadListCode t k_rs M kbar hk)) ≤
        C * (2 ^ (4 * 3 ^ t) + k_rs + M ^ 3 + 1) ^ e := by
  obtain ⟨C, e, hbit⟩ := exists_complexity_rsHadamardPadDecode_bit_le
  refine ⟨8 * C, e + 3, fun t k_rs M kbar hk => ?_⟩
  set N := 2 ^ (4 * 3 ^ t) + k_rs + M ^ 3 + 1
  have hpi : complexity interpretation
      (listDecodeCircuitFn (rsHadamardPadListCode t k_rs M kbar hk)) ≤
      (4 * M ^ 3 * kbar) * (C * N ^ e) := by
    refine (complexity_pi_le (fun idx w =>
      listDecodeCircuitFn (rsHadamardPadListCode t k_rs M kbar hk) w idx)).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (C * N ^ e) fun idx _ => ?_).trans_eq (by simp)
    set lb := finProdFinEquiv.symm idx
    have heq : (fun w => listDecodeCircuitFn (rsHadamardPadListCode t k_rs M kbar hk) w idx) =
        fun w => (rsHadamardPadListCode t k_rs M kbar hk).decode
          (fun j => w (BitString.equivFin _ j)) lb.1 lb.2 := funext fun w => by
      have hid : idx = finProdFinEquiv lb := (Equiv.apply_symm_apply _ _).symm
      rw [hid, ← block_apply (listDecodeCircuitFn (rsHadamardPadListCode t k_rs M kbar hk) w),
        block_listDecodeCircuitFn]
    rw [heq]
    exact hbit t k_rs M kbar hk lb.1 lb.2
  have hkbar_le : kbar ≤ 2 * N ^ 2 := (rsHadamard_param_bounds (M := M) hk).2.2.2
  have hM3N : M ^ 3 ≤ N := (Nat.le_add_left (M ^ 3) _).trans (Nat.le_add_right _ _)
  have hcnt : 4 * M ^ 3 * kbar ≤ 8 * N ^ 3 := by
    have hmul : M ^ 3 * kbar ≤ N * (2 * N ^ 2) := Nat.mul_le_mul hM3N hkbar_le
    nlinarith
  calc complexity interpretation (listDecodeCircuitFn (rsHadamardPadListCode t k_rs M kbar hk))
      ≤ (4 * M ^ 3 * kbar) * (C * N ^ e) := hpi
    _ ≤ (8 * N ^ 3) * (C * N ^ e) := Nat.mul_le_mul_right _ hcnt
    _ = 8 * C * N ^ (e + 3) := by
        rw [pow_add]
        ring

/-- **Umans Lemma 13 instantiated with `rsHadamardPadListCode`** [Umans2003, Lemma 13, p. 13]:
there exist universal constants `C, e : ℕ` such that for any `1 / M`-`q`-ary PRG `G` for list size
`4 * M ^ 3` and circuit size `w`, encoding with `rsHadamardPadListCode t k_rs M kbar hk` yields a
binary PRG fooling every size-`w'` De Morgan circuit within `2 * (1 / M) * m`, whenever
`2 ^ (4 * 3 ^ t) * w' + (m + 1) * C * (2 ^ (4 * 3 ^ t) + k_rs + M ^ 3 + 1) ^ e ≤ w`. -/
theorem exists_qaryToBinary_rsHadamard_advantage_le :
    ∃ C e : ℕ, ∀ {Seed : Type*} [Fintype Seed] [Nonempty Seed]
      {m kbar t k_rs M w w' : ℕ}
      (G : Seed → Fin m → BitString kbar),
      2 ≤ M → (hk : kbar ≤ k_rs * (2 * 3 ^ t)) →
      16 * max 1 (k_rs - 1) * M ^ 4 ≤ 2 ^ (2 * 3 ^ t) →
      IsQaryPRG G (1 / (M : ℝ)) (4 * M ^ 3) w →
      2 ^ (4 * 3 ^ t) * w' + (m + 1) * C * (2 ^ (4 * 3 ^ t) + k_rs + M ^ 3 + 1) ^ e ≤ w →
      ∀ test : BooleanFunction m, complexity interpretation (single test) ≤ w' →
        (qaryToBinary G (rsHadamardPadListCode t k_rs M kbar hk)).advantage
          (fun z => PMF.pure (test z)) ≤ 2 * (1 / (M : ℝ)) * m := by
  obtain ⟨Ce, ee, hEnc⟩ := exists_complexity_rsHadamardPadEncode_le
  obtain ⟨Cd, ed, hDec⟩ := exists_complexity_listDecodeCircuitFn_rsHadamardPad_le
  refine ⟨max (Ce * 5 ^ ee + 3) (Cd + 2) + 1, max (2 * ee + 1) ed, ?_⟩
  intro Seed _ _ m kbar t k_rs M w w' G hM hk hQ hG hw test htest
  set N := 2 ^ (4 * 3 ^ t) + k_rs + M ^ 3 + 1
  set C0 := max (Ce * 5 ^ ee + 3) (Cd + 2) + 1
  set e0 := max (2 * ee + 1) ed
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  obtain ⟨h3t, -, -, hkbar⟩ := rsHadamard_param_bounds (M := M) hk
  have h2N : 2 ^ (4 * 3 ^ t) ≤ N :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hkN : k_rs ≤ N :=
    ((Nat.le_add_left k_rs _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hsum : 3 ^ t + k_rs + kbar + 1 ≤ 5 * N ^ 2 := by
    have h3N : 3 ^ t ≤ N := h3t.trans h2N
    have hNsq : N ≤ N ^ 2 := Nat.le_self_pow (by decide) N
    change kbar ≤ 2 * N ^ 2 at hkbar
    omega
  have hEnc' : ∀ z, complexity interpretation
      (single fun x => (rsHadamardPadListCode t k_rs M kbar hk).encode x z) ≤
      Ce * 5 ^ ee * N ^ (2 * ee) := fun z =>
    (hEnc t k_rs M kbar hk z).trans (by
      rw [mul_assoc, show 5 ^ ee * N ^ (2 * ee) = (5 * N ^ 2) ^ ee by rw [Nat.mul_pow, pow_mul]]
      exact Nat.mul_le_mul_left Ce (Nat.pow_le_pow_left hsum ee))
  have hDec' : complexity interpretation
      (listDecodeCircuitFn (rsHadamardPadListCode t k_rs M kbar hk)) ≤ Cd * N ^ ed :=
    hDec t k_rs M kbar hk
  have hw_need : 2 ^ (2 * (2 * 3 ^ t)) * (w' + m * max 1 (Ce * 5 ^ ee * N ^ (2 * ee)) + 2) +
      Cd * N ^ ed ≤ w := by
    have h4 : 2 * (2 * 3 ^ t) = 4 * 3 ^ t := by ring
    have h1N : 1 ≤ N ^ (2 * ee) := Nat.one_le_pow _ _ hN1
    have hmax : max 1 (Ce * 5 ^ ee * N ^ (2 * ee)) ≤ (Ce * 5 ^ ee + 1) * N ^ (2 * ee) :=
      max_le (Nat.one_le_iff_ne_zero.mpr (by positivity))
        (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have hNe1 : N * N ^ (2 * ee) ≤ N ^ e0 := by
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right hN1 (le_max_left _ _)
    have hCe_le : Ce * 5 ^ ee + 1 ≤ C0 :=
      (Nat.add_le_add_left (by decide : 1 ≤ 3) _).trans ((le_max_left _ _).trans (Nat.le_succ _))
    have hterm1 : 2 ^ (4 * 3 ^ t) * (m * max 1 (Ce * 5 ^ ee * N ^ (2 * ee))) ≤
        m * C0 * N ^ e0 := calc
      2 ^ (4 * 3 ^ t) * (m * max 1 (Ce * 5 ^ ee * N ^ (2 * ee)))
        ≤ N * (m * ((Ce * 5 ^ ee + 1) * N ^ (2 * ee))) :=
          Nat.mul_le_mul h2N (Nat.mul_le_mul_left m hmax)
      _ = m * (Ce * 5 ^ ee + 1) * (N * N ^ (2 * ee)) := by ring
      _ ≤ m * C0 * N ^ e0 := Nat.mul_le_mul (Nat.mul_le_mul_left m hCe_le) hNe1
    have hterm2 : 2 ^ (4 * 3 ^ t) * 2 + Cd * N ^ ed ≤ C0 * N ^ e0 := by
      have he0_ne : e0 ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _))
      have hN_e0 : N ≤ N ^ e0 := Nat.le_self_pow he0_ne N
      have hCd : Cd * N ^ ed ≤ Cd * N ^ e0 :=
        Nat.mul_le_mul_left Cd (Nat.pow_le_pow_right hN1 (le_max_right _ _))
      have h2Cd : 2 + Cd ≤ C0 :=
        (le_of_eq (Nat.add_comm 2 Cd)).trans ((le_max_right _ _).trans (Nat.le_succ _))
      nlinarith
    rw [h4, Nat.mul_add, Nat.mul_add]
    have hdist : (m + 1) * C0 * N ^ e0 = m * C0 * N ^ e0 + C0 * N ^ e0 := by ring
    omega
  exact qaryToBinary_advantage_le hG (listDecodes_rsHadamardPadListCode hM hk hQ) hEnc' hDec'
    hw_need test htest

/-- Flat bit-string seed `Generator.Secure` form of
`exists_qaryToBinary_rsHadamard_advantage_le`. -/
theorem exists_qaryToBinaryBits_rsHadamard_secure :
    ∃ C e : ℕ, ∀ {tSeed m kbar t k_rs M w w' : ℕ}
      (G : BitString tSeed → Fin m → BitString kbar),
      2 ≤ M → (hk : kbar ≤ k_rs * (2 * 3 ^ t)) →
      16 * max 1 (k_rs - 1) * M ^ 4 ≤ 2 ^ (2 * 3 ^ t) →
      IsQaryPRG G (1 / (M : ℝ)) (4 * M ^ 3) w →
      2 ^ (4 * 3 ^ t) * w' + (m + 1) * C * (2 ^ (4 * 3 ^ t) + k_rs + M ^ 3 + 1) ^ e ≤ w →
      (qaryToBinaryBits G (rsHadamardPadListCode t k_rs M kbar hk)).Secure (IsCircuitTest w')
        ⟨2 * (1 / (M : ℝ)) * m, by positivity⟩ := by
  obtain ⟨C, e, hmain⟩ := exists_qaryToBinary_rsHadamard_advantage_le
  refine ⟨C, e, fun G hM hk hQ hG hw adversary hadv => ?_⟩
  obtain ⟨test, htest, rfl⟩ := hadv
  rw [advantage_qaryToBinaryBits_eq]
  exact hmain G hM hk hQ hG hw test htest

end RSHadamard

/-! ### 4. Concrete non-vacuity and boundary witnesses -/

section Witnesses

-- Non-vacuity witness for `qaryToBinary_advantage_le` with strictly non-trivial advantage bound
-- `2 * ρ * m = 3 / 4 < 1`, strictly positive decoding radius `1 / 2 - ρ = 1 / 8 > 0`, and
-- non-degenerate test circuit size `w' = 1`: `m = 1`, `kbar = 3`, `s = 3`, `L = 1`, `ρ = 3 / 8`
-- via the 3-bit Hadamard code of blocklength `8` (decoded by 3-disjoint-pair majority vote).
private example :
    ∃ C : ListCode (BitString 3) (BitString 3) Bool 1,
      C.ListDecodes (1 / 2 - 3 / 8) ∧
      ∀ test : BooleanFunction 1, complexity interpretation (single test) ≤ 1 →
        (qaryToBinary (fun (y : BitString 3) (_ : Fin 1) => y) C).advantage
          (fun z => PMF.pure (test z)) ≤ 3 / 4 := by
  let G : BitString 3 → Fin 1 → BitString 3 := fun y _ => y
  let e : Fin 3 → BitString 3 := fun k i => decide (i = k)
  let maj3 (a b c : Bool) : Bool := (a && b) || (b && c) || (a && c)
  let pair (k r : Fin 3) : BitString 3 :=
    if r = 0 then fun _ => false else e ⟨(k.val + r.val) % 3, Nat.mod_lt _ (by decide)⟩
  let C : ListCode (BitString 3) (BitString 3) Bool 1 :=
    { encode := fun x j => x ⬝ᵥ j
      decode := fun w _ k => maj3 (w (pair k 0) ^^ w (pair k 0 + e k))
        (w (pair k 1) ^^ w (pair k 1 + e k)) (w (pair k 2) ^^ w (pair k 2 + e k)) }
  let encSz (j : BitString 3) := complexity interpretation (single fun x => C.encode x j)
  obtain ⟨cEnc, hEnc⟩ : ∃ c, ∀ j, encSz j ≤ c := ⟨_, fun j => Finset.le_sup (Finset.mem_univ j)⟩
  obtain ⟨cDec, hDec⟩ : ∃ c, complexity interpretation (listDecodeCircuitFn C) ≤ c := ⟨_, le_rfl⟩
  have hG : IsQaryPRG G (3 / 8) 1 (2 ^ 3 * (1 + 1 * max 1 cEnc + 2) + cDec) :=
    (isQaryPRG_iff _ _ _ _).mpr fun i g _ => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have hfilt : (Finset.univ.filter fun y : BitString 3 =>
          ∃ ℓ : Fin 1, block (g (qaryPrefix G 0 y)) ℓ = G y 0) = {block (g Fin.elim0) 0} := by
        ext y
        have hq : qaryPrefix G 0 y = Fin.elim0 := funext fun p => p.elim0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hq, G]
        exact ⟨fun ⟨ℓ, hℓ⟩ => (Subsingleton.elim ℓ 0 ▸ hℓ).symm, fun h => ⟨0, h.symm⟩⟩
      rw [qaryPredictProb_eq, hfilt, Finset.card_singleton, BitString.card]
      norm_num
  have hC : C.ListDecodes (1 / 2 - 3 / 8) := fun x w hdist => by
    have h1 : (Finset.univ.filter fun j => C.encode x j ≠ w j).card ≤ 1 := by
      norm_num [BitString.card] at hdist
      simpa [hammingDist] using (by exact_mod_cast hdist : hammingDist (C.encode x) w ≤ 1)
    have hpair (k r : Fin 3) : (C.encode x (pair k r) ^^ C.encode x (pair k r + e k)) = x k := by
      have hdot : x ⬝ᵥ e k = x k := by
        fin_cases k <;> simp [dotProduct, e, Fin.sum_univ_three, Bool.mul_eq_and, Bool.add_eq_xor]
      change (x ⬝ᵥ pair k r ^^ x ⬝ᵥ (pair k r + e k)) = x k
      rw [dotProduct_add, Bool.add_eq_xor, hdot, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    have htag (k r : Fin 3) {u : BitString 3} (hu : u = pair k r ∨ u = pair k r + e k) :
        (u ⟨(k.val + 1) % 3, Nat.mod_lt _ (by decide)⟩,
          u ⟨(k.val + 2) % 3, Nat.mod_lt _ (by decide)⟩) = (decide (r = 1), decide (r = 2)) := by
      rcases hu with rfl | rfl <;> fin_cases k <;> fin_cases r <;>
        simp [pair, e, Bool.zero_eq_false]
    have hgood (k r₁ r₂ : Fin 3) (h : r₁ ≠ r₂) :
        (w (pair k r₁) ^^ w (pair k r₁ + e k)) = x k ∨
          (w (pair k r₂) ^^ w (pair k r₂ + e k)) = x k := by
      have hbad (r : Fin 3) (hb : (w (pair k r) ^^ w (pair k r + e k)) ≠ x k) :
          ∃ u, (u = pair k r ∨ u = pair k r + e k) ∧ C.encode x u ≠ w u := by
        by_contra h'
        push Not at h'
        exact hb (by rw [← h' _ (Or.inl rfl), ← h' _ (Or.inr rfl), hpair])
      by_contra hc
      push Not at hc
      obtain ⟨u₁, hu₁, hne₁⟩ := hbad r₁ hc.1
      obtain ⟨u₂, hu₂, hne₂⟩ := hbad r₂ hc.2
      have heq := Finset.card_le_one.mp h1 u₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne₁⟩)
        u₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne₂⟩)
      have hts := (htag k r₁ hu₁).symm.trans (htag k r₂ (heq ▸ hu₂))
      fin_cases r₁ <;> fin_cases r₂ <;> simp_all
    have hmaj (a b c t : Bool) : (a = t ∨ b = t) → (a = t ∨ c = t) → (b = t ∨ c = t) →
        maj3 a b c = t := by cases a <;> cases b <;> cases c <;> cases t <;> simp_all [maj3]
    exact ⟨0, funext fun k => hmaj _ _ _ (x k) (hgood k 0 1 (by decide))
      (hgood k 0 2 (by decide)) (hgood k 1 2 (by decide))⟩
  exact ⟨C, hC, fun test htest =>
    (qaryToBinary_advantage_le hG hC hEnc hDec le_rfl test htest).trans_eq (by norm_num)⟩

-- Non-vacuity witness for `rsHadamardPadListCode` parameters (`t = 2`, `k_rs = 1`, `M = 3`,
-- `kbar = 4 ≤ 18`), confirming `listDecodes_rsHadamardPadListCode` holds at strictly positive
-- radius `1 / 2 - 1 / 3 = 1 / 6 > 0`.
private example :
    (rsHadamardPadListCode 2 1 3 4 (by norm_num)).ListDecodes (1 / 2 - 1 / (3 : ℝ)) :=
  listDecodes_rsHadamardPadListCode (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end Cslib.Crypto.PRG.Umans
