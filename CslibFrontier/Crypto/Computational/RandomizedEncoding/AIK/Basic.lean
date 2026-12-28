/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Protocols.MPC.PSM
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.Data.BitString.EssentialVars
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Sign.CharTwo
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel

/-!
# Perfectly Private Boolean Randomized Encodings and AIK Locality Reduction

Defines perfectly private Boolean randomized encodings (`BitRandomizedEncoding`) with uniform
bit-string randomness, explicit constant-locality (`NC^0`, via `Cslib.BitString.essVars`),
input/randomness split locality (`HasSplitLocality`), algebraic degree over `ZMod 2`
(`HasF2Degree`) and over `ℤ` (`HasZDegree`), and uniform word-level polynomial-time / strict-PPT
interfaces (`EncodeInput`, `DecodeInput`, `SimInput`, `BitRandomizedEncodingFamily`,
`BitRandomizedEncodingFamily.IsUniformPPT`).

For downstream functional-encryption lifting (Jain-Lin-Sahai STOC 2021),
`HasSplitLocality.totalDegree_comp_rand_le` proves that substituting any degree-`d` integer
multilinear map `G : BitString s → BitString E.randLen` (such as an `NC^0` PRG) for the randomness
of an encoding with split locality `(cX, cR)` produces output bits of integer multilinear degree at
most `cX + cR * d` (in particular, `3 * d + 1` for `(cX, cR) = (1, 3)`).

Section 3 formalizes the Applebaum-Ishai-Kushilevitz (FOCS 2004 / SICOMP 2006) XOR-splitting
locality-reduction gadget (`xorSplitEncode`, `xorSplitDecode`, `xorSplitSim`), reusing
`kilianBoundary`, `kilianStep`, `kilianStep_prod`, and `kilianFiberEquiv` from
`CslibFrontier.Crypto.Protocols.MPC.PSM` directly over `Multiplicative (ZMod 2)`.

## Main definitions

* `Cslib.Crypto.RandomizedEncoding.AIK.BitRandomizedEncoding`: perfectly private Boolean randomized
  encoding with deterministic `encode`, `decode`, and probabilistic simulator `sim`.
* `Cslib.Crypto.RandomizedEncoding.AIK.BitRandomizedEncoding.HasLocality`,
  `HasSplitLocality`, `HasF2Degree`, `HasZDegree`: constant-locality (`NC^0`) and algebraic-degree
  properties over `ZMod 2` and `ℤ`.
* `Cslib.Crypto.RandomizedEncoding.AIK.xorSplitEncode`, `xorSplitDecode`, `xorSplitSim`:
  AIK XOR-splitting locality-reduction gadget built directly on `kilianStep` from `PSM.lean`.
* `Cslib.Crypto.RandomizedEncoding.AIK.EncodeInput`, `DecodeInput`, `SimInput`,
  `encEncodeInput`, `encDecodeInput`, `encSimInput`, `BitRandomizedEncodingFamily`,
  `BitRandomizedEncodingFamily.comap`, `BitRandomizedEncodingFamily.IsUniformPPT`: uniform
  word-level encoding records and strict-PPT efficiency predicates.

## Main results

* `Cslib.Crypto.RandomizedEncoding.AIK.BitRandomizedEncoding.toPSMScheme_isCorrect`,
  `BitRandomizedEncoding.toPSMScheme_isPerfectlyPrivate`: interoperability with
  `Cslib.Crypto.Protocols.MPC.PSMScheme`.
* `Cslib.Crypto.RandomizedEncoding.AIK.BitRandomizedEncoding.HasSplitLocality.hasLocality`,
  `HasSplitLocality.totalDegree_comp_rand_le`, `HasSplitLocality.hasZDegree`: locality and composed
  integer-polynomial degree bounds under PRG coin substitution.
* `Cslib.Crypto.RandomizedEncoding.AIK.totalDegree_bitVal_zmod2_prod3_xor_le`: every masked cubic
  monomial `(a && b && c) ^^ w` has `𝔽₂`-degree at most `3`.
* `Cslib.Crypto.RandomizedEncoding.AIK.xorSplitDecode_encode`, `xorSplitDist_eq_sim`: exact
  decoding and perfect zero-distance simulation for AIK XOR-splitting.
* `Cslib.Crypto.RandomizedEncoding.AIK.BitRandomizedEncodingFamily.IsUniformPPT.comp`,
  `BitRandomizedEncodingFamily.IsUniformPPT.encode_ppt`: pullback and uniform strict-PPT randomized
  encoding certificates.

## References

* B. Applebaum, Y. Ishai, E. Kushilevitz, *Cryptography in NC^0*, FOCS 2004 / SIAM J. Comput.,
  2006.
* [U. Feige, J. Kilian, M. Naor, *A minimal model for secure computation*][FeigeKilianNaor1994].
* [Y. Ishai, E. Kushilevitz, *Private simultaneous messages protocols with
  applications*][IshaiKushilevitz1997].
* [Y. Ishai, E. Kushilevitz, *Perfect constant-round secure computation via perfect randomizing
  polynomials*][IshaiKushilevitz2002].
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014].
* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `27d0e748b046b616b11ac8f0578c8c6ac88333f4`):
  - Abdulrahman Diaa: `CslibFrontier/Crypto/Protocols/MPC/PSM.lean` (`kilianBoundary`,
    `kilianStep`, `kilianStep_prod`, `kilianFiberEquiv`, `PSMScheme`).
  - Bolton Bailey and Samuel Schlesinger:
    `CslibFrontier/Foundations/Data/BitString/List.lean` (`BitString.ofList`,
    `BitString.ofList_ofFn`).
  - Christian Reitwiessner and Samuel Schlesinger:
    `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Structure.lean`.
  - Samuel Schlesinger: `CslibFrontier/Foundations/Data/BitString/ZModTwo.lean`,
    `CslibFrontier/Foundations/Data/BitString/Parity.lean`,
    `CslibFrontier/Foundations/Data/BitString/EssentialVars.lean`,
    `CslibFrontier/Foundations/Data/BitString/Sign/CharTwo.lean`,
    `CslibFrontier/Foundations/BooleanAnalysis/Degree.lean`,
    `CslibFrontier/Foundations/BooleanAnalysis/Symmetrization.lean`, and
    `CslibFrontier/Computability/Probabilistic/PPT.lean`.
-/

public section

namespace Cslib.Crypto.RandomizedEncoding.AIK

open Cslib Cslib.BitString Cslib.Probability Cslib.Crypto.Protocols.MPC
open Turing.MultiTapeTM

/-! ### 1. Perfectly Private Boolean Randomized Encodings -/

/-- A randomized encoding of a Boolean function on `n`-bit inputs using `randLen` uniform random
bits and producing `outLen` encoded output bits, together with an explicit probabilistic simulator
`sim`. -/
structure BitRandomizedEncoding (n : ℕ) where
  /-- Number of uniform random bits consumed by the encoder. -/
  randLen : ℕ
  /-- Number of output bits produced by the encoder. -/
  outLen : ℕ
  /-- Deterministic encoding map `(x, r) ↦ E(x; r)`. -/
  encode : BitString n → BitString randLen → BitString outLen
  /-- Deterministic decoder recovering the Boolean output from an encoding. -/
  decode : BitString outLen → Bool
  /-- Probabilistic simulator sampling an encoding given only the output bit `b`. -/
  sim : Bool → ProbComp (BitString outLen)

namespace BitRandomizedEncoding

variable {n : ℕ}

/-- Randomized encoding computation on input `x` drawing uniform `BitString E.randLen`. -/
@[expose] noncomputable def encComp (E : BitRandomizedEncoding n) (x : BitString n) :
    ProbComp (BitString E.outLen) :=
  E.encode x <$> ProbComp.uniform (BitString E.randLen)

/-- Output distribution of `E.encode x` over uniform randomness `BitString E.randLen`. -/
@[expose] noncomputable def encDist (E : BitRandomizedEncoding n) (x : BitString n) :
    PMF (BitString E.outLen) :=
  (PMF.uniformOfFintype (BitString E.randLen)).map (E.encode x)

/-- Output distribution of the simulator `E.sim b`. -/
@[expose] noncomputable def simDist (E : BitRandomizedEncoding n) (b : Bool) :
    PMF (BitString E.outLen) :=
  ProbComp.eval (E.sim b)

/-- Evaluating `E.encComp x` yields `E.encDist x`. -/
@[simp, scoped grind =]
theorem eval_encComp (E : BitRandomizedEncoding n) (x : BitString n) :
    ProbComp.eval (E.encComp x) = E.encDist x := by
  simp [encComp, encDist, ProbComp.eval_map, ProbComp.eval_uniform]

/-- The `j`-th output bit of `E` viewed as a Boolean function on `Fin n ⊕ Fin E.randLen`. -/
@[expose] def outputBit (E : BitRandomizedEncoding n) (j : Fin E.outLen) :
    (Fin n ⊕ Fin E.randLen → Bool) → Bool :=
  fun xr => E.encode (xr ∘ Sum.inl) (xr ∘ Sum.inr) j

/-- Unfolding `outputBit` on `Sum.elim x r`. -/
@[simp, scoped grind =]
theorem outputBit_sumElim (E : BitRandomizedEncoding n) (j : Fin E.outLen)
    (x : BitString n) (r : BitString E.randLen) :
    E.outputBit j (Sum.elim x r) = E.encode x r j :=
  rfl

/-- Exact correctness of `E` for `f`: `decode (encode x r) = f x` for every input `x` and
randomness `r`. -/
@[expose] def IsCorrect (E : BitRandomizedEncoding n) (f : BitString n → Bool) : Prop :=
  ∀ x r, E.decode (E.encode x r) = f x

/-- Perfect information-theoretic simulation privacy of `E` for `f`: on every input `x`,
`E.encDist x` has exact zero-distance `PMF` equality with `E.simDist (f x)`. -/
@[expose] def IsPerfectlyPrivate (E : BitRandomizedEncoding n) (f : BitString n → Bool) : Prop :=
  ∀ x, E.encDist x = E.simDist (f x)

/-- View a `BitRandomizedEncoding` as a 1-party `PSMScheme` (matching `PSM.lean`). -/
@[expose] noncomputable def toPSMScheme (E : BitRandomizedEncoding n) :
    PSMScheme Unit (fun _ => BitString n) (fun _ => BitString E.outLen)
      (BitString E.randLen) Bool where
  randDist := PMF.uniformOfFintype (BitString E.randLen)
  enc _ x r := E.encode x r
  dec m := E.decode (m ())

/-- Correctness of `E` implies exact correctness of its 1-party `PSMScheme`. -/
theorem toPSMScheme_isCorrect {E : BitRandomizedEncoding n} {f : BitString n → Bool}
    (hc : E.IsCorrect f) :
    E.toPSMScheme.IsCorrect (fun x : Unit → BitString n => f (x ())) :=
  E.toPSMScheme.isCorrect_of_forall _ fun x r => hc (x ()) r

/-- Perfect privacy of `E` implies perfect PSM privacy of its 1-party `PSMScheme`. -/
theorem toPSMScheme_isPerfectlyPrivate {E : BitRandomizedEncoding n} {f : BitString n → Bool}
    (hp : E.IsPerfectlyPrivate f) :
    E.toPSMScheme.IsPerfectlyPrivate (fun x : Unit → BitString n => f (x ())) := by
  refine ⟨fun b => (E.simDist b).map (fun y _ => y), fun x => ?_⟩
  dsimp only
  rw [← hp (x ())]
  simp only [PSMScheme.msgDist, toPSMScheme, encDist, PMF.map_comp]
  rfl

/-! ### 2. Constant Locality (`NC^0`), `𝔽₂`-Degree, and `ℤ`-Degree -/

/-- Every output bit of `E` has at most `c` essential variables (`NC^0_c`). -/
@[expose] def HasLocality (E : BitRandomizedEncoding n) (c : ℕ) : Prop :=
  ∀ j : Fin E.outLen, (essVars (E.outputBit j)).card ≤ c

/-- Every output bit of `E` depends on at most `cX` input coordinates and at most `cR` randomness
coordinates. -/
@[expose] def HasSplitLocality (E : BitRandomizedEncoding n) (cX cR : ℕ) : Prop :=
  ∀ j : Fin E.outLen,
    ∃ (SX : Finset (Fin n)) (SR : Finset (Fin E.randLen)),
      SX.card ≤ cX ∧ SR.card ≤ cR ∧
      ∀ (x x' : BitString n) (r r' : BitString E.randLen),
        (∀ i ∈ SX, x i = x' i) → (∀ k ∈ SR, r k = r' k) →
          E.encode x r j = E.encode x' r' j

/-- Every output bit of `E`, read as `0`/`1` in `ZMod 2`, has `𝔽₂`-degree at most `d`. -/
@[expose] def HasF2Degree (E : BitRandomizedEncoding n) (d : ℕ) : Prop :=
  ∀ j : Fin E.outLen, totalDegree (fun xr => bitVal (ZMod 2) (E.outputBit j xr)) ≤ d

/-- Every output bit of `E`, read as `0`/`1` in `ℤ`, has integer multilinear degree at most `d`. -/
@[expose] def HasZDegree (E : BitRandomizedEncoding n) (d : ℕ) : Prop :=
  ∀ j : Fin E.outLen, totalDegree (fun xr => bitVal ℤ (E.outputBit j xr)) ≤ d

end BitRandomizedEncoding

private theorem essVars_subset_of_dependsOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → Bool} {S : Finset ι}
    (hdep : ∀ u v : ι → Bool, (∀ i ∈ S, u i = v i) → g u = g v) :
    essVars g ⊆ S := by
  intro j hj
  by_contra hjS
  obtain ⟨x, hx⟩ := (mem_essVars_iff g j).1 hj
  exact hx (hdep x (Function.update x j (!x j)) fun i hi => by
    simp [show i ≠ j from fun h => hjS (h ▸ hi)])

/-- Split locality `(cX, cR)` implies total locality `cX + cR`. -/
theorem BitRandomizedEncoding.HasSplitLocality.hasLocality {n cX cR : ℕ}
    {E : BitRandomizedEncoding n} (h : E.HasSplitLocality cX cR) :
    E.HasLocality (cX + cR) := by
  intro j
  obtain ⟨SX, SR, hSX, hSR, hdep⟩ := h j
  let S : Finset (Fin n ⊕ Fin E.randLen) := SX.disjSum SR
  have hsub : essVars (E.outputBit j) ⊆ S :=
    essVars_subset_of_dependsOn fun u v huv =>
      hdep (u ∘ Sum.inl) (v ∘ Sum.inl) (u ∘ Sum.inr) (v ∘ Sum.inr)
        (fun i hi => huv (.inl i) (Finset.mem_disjSum.2 (Or.inl ⟨i, hi, rfl⟩)))
        (fun k hk => huv (.inr k) (Finset.mem_disjSum.2 (Or.inr ⟨k, hk, rfl⟩)))
  calc (essVars (E.outputBit j)).card ≤ S.card := Finset.card_le_card hsub
    _ = SX.card + SR.card := Finset.card_disjSum SX SR
    _ ≤ cX + cR := Nat.add_le_add hSX hSR

/-- **PRG-substitution degree bound**: if `E` has split locality `(cX, cR)` and
`G : BitString s → BitString E.randLen` has `R`-multilinear degree at most `d` on every output bit,
then every output bit of `(x, u) ↦ E.encode x (G u)` has `R`-multilinear degree at most
`cX + cR * d`. -/
theorem BitRandomizedEncoding.HasSplitLocality.totalDegree_comp_rand_le {n s cX cR d : ℕ}
    {R : Type*} [CommRing R] {E : BitRandomizedEncoding n}
    (h : E.HasSplitLocality cX cR) {G : BitString s → BitString E.randLen}
    (hG : ∀ k, totalDegree (fun u => bitVal R (G u k)) ≤ d) (j : Fin E.outLen) :
    totalDegree (fun xu : Fin n ⊕ Fin s → Bool =>
      bitVal R (E.encode (xu ∘ Sum.inl) (G (xu ∘ Sum.inr)) j)) ≤ cX + cR * d := by
  obtain ⟨SX, SR, hSX, hSR, hdep⟩ := h j
  rw [totalDegree_le_iff_mem_lowDegree]
  let indX (a : SX → Bool) (xu : Fin n ⊕ Fin s → Bool) : R :=
    ∏ i : SX, if a i then bitVal R (xu (.inl i.val)) else 1 - bitVal R (xu (.inl i.val))
  let res (a : SX → Bool) (b : SR → Bool) : R :=
    bitVal R (E.encode (fun i => if hi : i ∈ SX then a ⟨i, hi⟩ else false)
      (fun k => if hk : k ∈ SR then b ⟨k, hk⟩ else false) j)
  let φ (xu : Fin n ⊕ Fin s → Bool) (k : SR) : Bool := G (xu ∘ Sum.inr) k.val
  have hφ : ∀ k : SR, (fun xu => bitVal R (φ xu k)) ∈ lowDegree R (Fin n ⊕ Fin s) d := fun k =>
    comp_mem_lowDegree (φ := fun xu : Fin n ⊕ Fin s → Bool => xu ∘ Sum.inr)
      (fun t => bitVal_mem_lowDegree (Sum.inr t)) (totalDegree_le_iff_mem_lowDegree.1 (hG k.val))
  have hexpand : (fun xu : Fin n ⊕ Fin s → Bool =>
      bitVal R (E.encode (xu ∘ Sum.inl) (G (xu ∘ Sum.inr)) j)) =
      ∑ a : SX → Bool, indX a * fun xu => res a (φ xu) := funext fun xu => by
    simp only [Finset.sum_apply, Pi.mul_apply]
    rw [Finset.sum_eq_single (fun i : SX => xu (.inl i.val)) (fun a _ ha => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
      have h0 : indX a xu = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (by cases ha' : a i <;> cases hx' : xu (.inl i.val) <;> simp_all [bitVal])
      simp [h0]) (by simp)]
    have h1 : indX (fun i : SX => xu (.inl i.val)) xu = 1 := by
      simp only [indX]
      exact Finset.prod_eq_one fun i _ => by
        by_cases hxi : xu (Sum.inl i.val) <;> simp [hxi, bitVal]
    rw [h1, one_mul]
    exact congrArg (bitVal R) (hdep (xu ∘ Sum.inl) _ (G (xu ∘ Sum.inr)) _
      (fun i hi => by simp [hi]) (fun k hk => by simp [hk, φ]))
  rw [hexpand]
  refine Submodule.sum_mem _ fun a _ => lowDegree_mono
    (Nat.add_le_add hSX (Nat.mul_le_mul_right d hSR)) ?_
  have hind : indX a ∈ lowDegree R (Fin n ⊕ Fin s) SX.card := by
    simpa [indX, Finset.prod_fn] using prod_mem_lowDegree (R := R) (ι := Fin n ⊕ Fin s)
      (Finset.univ : Finset SX) (a := 1)
      (f := fun i xu =>
        if a i then bitVal R (xu (Sum.inl i.val)) else 1 - bitVal R (xu (Sum.inl i.val)))
      fun i _ => by
        cases a i
        · exact one_sub_mem_lowDegree (bitVal_mem_lowDegree (Sum.inl i.val))
        · exact bitVal_mem_lowDegree (Sum.inl i.val)
  have hres : (fun xu => res a (φ xu)) ∈ lowDegree R (Fin n ⊕ Fin s) (SR.card * d) := by
    simpa [Fintype.card_coe] using comp_mem_lowDegree_mul hφ (mem_lowDegree_self (res a))
  exact mul_mem_lowDegree hind hres

/-- Split locality `(cX, cR)` implies `ℤ`-degree at most `cX + cR`. -/
theorem BitRandomizedEncoding.HasSplitLocality.hasZDegree {n cX cR : ℕ}
    {E : BitRandomizedEncoding n} (h : E.HasSplitLocality cX cR) :
    E.HasZDegree (cX + cR) := fun j => by
  simpa only [mul_one, id_eq, BitRandomizedEncoding.outputBit] using
    h.totalDegree_comp_rand_le (R := ℤ) (G := id) (d := 1)
      (fun k => totalDegree_le_iff_mem_lowDegree.2 (bitVal_mem_lowDegree k)) j

/-- Over `ZMod 2`, XORing two Boolean functions does not exceed the max of their `𝔽₂`-degrees. -/
theorem totalDegree_bitVal_zmod2_xor_le {ι : Type*} [Finite ι] {f g : (ι → Bool) → Bool}
    {df dg : ℕ}
    (hf : totalDegree (fun x => bitVal (ZMod 2) (f x)) ≤ df)
    (hg : totalDegree (fun x => bitVal (ZMod 2) (g x)) ≤ dg) :
    totalDegree (fun x => bitVal (ZMod 2) (xor (f x) (g x))) ≤ max df dg := by
  rw [totalDegree_le_iff_mem_lowDegree] at hf hg ⊢
  have hsum : (fun x => bitVal (ZMod 2) (xor (f x) (g x))) =
      (fun x => bitVal (ZMod 2) (f x)) + (fun x => bitVal (ZMod 2) (g x)) :=
    funext fun x => bitVal_xor_of_char_two (f x) (g x)
  rw [hsum]
  exact Submodule.add_mem _ (lowDegree_mono (le_max_left _ _) hf)
    (lowDegree_mono (le_max_right _ _) hg)

private theorem totalDegree_bitVal_and_le {ι R : Type*} [Finite ι] [CommRing R]
    {f g : (ι → Bool) → Bool} {df dg : ℕ}
    (hf : totalDegree (fun x => bitVal R (f x)) ≤ df)
    (hg : totalDegree (fun x => bitVal R (g x)) ≤ dg) :
    totalDegree (fun x => bitVal R (f x && g x)) ≤ df + dg := by
  rw [totalDegree_le_iff_mem_lowDegree] at hf hg ⊢
  have hmul : (fun x => bitVal R (f x && g x)) =
      (fun x => bitVal R (f x)) * (fun x => bitVal R (g x)) := funext fun x => by
    by_cases hfx : f x <;> by_cases hgx : g x <;> simp [hfx, hgx, bitVal]
  rw [hmul]
  exact mul_mem_lowDegree hf hg

/-- Over `ZMod 2`, any masked cubic term `(a && b && c) ^^ w` built from degree-`≤ 1` Boolean
functions has `𝔽₂`-degree at most `3`. -/
theorem totalDegree_bitVal_zmod2_prod3_xor_le {ι : Type*} [Finite ι]
    {a b c w : (ι → Bool) → Bool}
    (ha : totalDegree (fun x => bitVal (ZMod 2) (a x)) ≤ 1)
    (hb : totalDegree (fun x => bitVal (ZMod 2) (b x)) ≤ 1)
    (hc : totalDegree (fun x => bitVal (ZMod 2) (c x)) ≤ 1)
    (hw : totalDegree (fun x => bitVal (ZMod 2) (w x)) ≤ 1) :
    totalDegree (fun x => bitVal (ZMod 2) (xor ((a x && b x) && c x) (w x))) ≤ 3 :=
  (totalDegree_bitVal_zmod2_xor_le
    (totalDegree_bitVal_and_le (totalDegree_bitVal_and_le ha hb) hc) hw).trans (by omega)

/-! ### 3. AIK XOR-Splitting Locality Reduction (Reusing `PSM.lean` `kilianStep`) -/

private theorem ofAdd_bitEquiv_symm_xor (a b : Bool) :
    Multiplicative.ofAdd (bitEquiv.symm (xor a b)) =
      Multiplicative.ofAdd (bitEquiv.symm a) * Multiplicative.ofAdd (bitEquiv.symm b) := by
  cases a <;> cases b <;> decide

private theorem inv_ofAdd_bitEquiv_symm (a : Bool) :
    (Multiplicative.ofAdd (bitEquiv.symm a))⁻¹ = Multiplicative.ofAdd (bitEquiv.symm a) := by
  cases a <;> decide

private theorem ofAdd_bitEquiv_symm_parity {K : ℕ} (v : BitString K) :
    Multiplicative.ofAdd (bitEquiv.symm (parity K v)) =
      (List.ofFn (fun t => Multiplicative.ofAdd (bitEquiv.symm (v t)))).prod := by
  have h1 : bitEquiv.symm (parity K v) = (List.ofFn fun t => bitEquiv.symm (v t)).sum := by
    rw [parity, parityOn_eq_sum, map_sum, List.sum_ofFn]
  have hprod : ∀ l : List (ZMod 2),
      Multiplicative.ofAdd l.sum = (l.map Multiplicative.ofAdd).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simpa only [List.map_ofFn, Function.comp_def] using
    (congrArg Multiplicative.ofAdd h1).trans (hprod _)

/-- **AIK XOR-splitting encoder**: splits a parity `parity K T` of `K` terms using `K` mask bits
`w` and `K - 1` chain bits `z` into `(u, v)` where `u t = xor (T t) (w t)` and `v` is the
`PSM.lean` `kilianStep` chain on `w` blinded by `z` over `Multiplicative (ZMod 2)`. -/
@[expose] def xorSplitEncode {K : ℕ} (T : BitString K) (w : BitString K)
    (z : BitString (K - 1)) : BitString K × BitString K :=
  (fun t => xor (T t) (w t),
   fun t => bitEquiv (Multiplicative.toAdd
     (kilianStep (fun s => Multiplicative.ofAdd (bitEquiv.symm (w s)))
       (fun s => Multiplicative.ofAdd (bitEquiv.symm (z s))) t)))

/-- Explicit XOR formula for the second component of `xorSplitEncode` (at most 3 bits: `w t` and
up to two adjacent chain bits of `z`). -/
theorem xorSplitEncode_snd_eq {K : ℕ} (T : BitString K) (w : BitString K)
    (z : BitString (K - 1)) (t : Fin K) :
    (xorSplitEncode T w z).2 t =
      xor (xor (if h : 0 < t.val ∧ t.val < K then z ⟨t.val - 1, by omega⟩ else false) (w t))
        (if h : 0 < t.val + 1 ∧ t.val + 1 < K then z ⟨t.val, by omega⟩ else false) := by
  apply (bitEquiv.symm.toEquiv.trans Multiplicative.ofAdd).injective
  simp only [Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, xorSplitEncode,
    bitEquiv.symm_apply_apply, ofAdd_toAdd, kilianStep, ofAdd_bitEquiv_symm_xor, kilianBoundary]
  congr 1
  · congr 1
    split_ifs <;> simp [inv_ofAdd_bitEquiv_symm]
  · split_ifs <;> simp

/-- Decoder for `xorSplitEncode`: XOR the parities of `u` and `v`. -/
@[expose] def xorSplitDecode {K : ℕ} (uv : BitString K × BitString K) : Bool :=
  xor (parity K uv.1) (parity K uv.2)

private theorem parity_pointwise_xor {K : ℕ} (u v : BitString K) :
    parity K (fun t => xor (u t) (v t)) = xor (parity K u) (parity K v) := by
  rw [show (fun t => xor (u t) (v t)) = u + v from funext fun t => (Bool.add_eq_xor _ _).symm]
  exact parityOn_add _ u v

/-- Exact correctness of `xorSplitEncode` / `xorSplitDecode`, proved directly via `kilianStep_prod`
from `PSM.lean`. -/
@[simp, scoped grind =]
theorem xorSplitDecode_encode {K : ℕ} (T : BitString K) (w : BitString K)
    (z : BitString (K - 1)) :
    xorSplitDecode (xorSplitEncode T w z) = parity K T := by
  have hv : parity K (xorSplitEncode T w z).2 = parity K w := by
    apply (bitEquiv.symm.toEquiv.trans Multiplicative.ofAdd).injective
    simp only [Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [ofAdd_bitEquiv_symm_parity, ofAdd_bitEquiv_symm_parity]
    simpa [xorSplitEncode] using
      kilianStep_prod (fun s => Multiplicative.ofAdd (bitEquiv.symm (w s)))
        (fun s => Multiplicative.ofAdd (bitEquiv.symm (z s)))
  rw [xorSplitDecode, hv]
  change xor (parity K (fun t => xor (T t) (w t))) (parity K w) = parity K T
  rw [parity_pointwise_xor]
  cases parity K T <;> cases parity K w <;> rfl

private theorem xorSplitFiber_prod_eq {K : ℕ} (T u v : BitString K)
    (huv : xorSplitDecode (u, v) = parity K T) :
    (List.ofFn (fun t => Multiplicative.ofAdd (bitEquiv.symm (v t)))).prod =
      (List.ofFn (fun t => Multiplicative.ofAdd (bitEquiv.symm (xor (T t) (u t))))).prod := by
  rw [← ofAdd_bitEquiv_symm_parity, ← ofAdd_bitEquiv_symm_parity]
  congr 2
  rw [parity_pointwise_xor, ← huv, xorSplitDecode]
  cases parity K u <;> cases parity K v <;> rfl

private theorem xorSplitFiberEquiv_left_inv {K : ℕ} (T : BitString K)
    (wz : BitString K × BitString (K - 1)) :
    let w : BitString K := fun t => xor (T t) ((xorSplitEncode T wz.1 wz.2).1 t)
    (w, fun s => bitEquiv (Multiplicative.toAdd
      ((kilianFiberEquiv (fun t => Multiplicative.ofAdd (bitEquiv.symm (w t)))).symm
        ⟨fun t => Multiplicative.ofAdd (bitEquiv.symm ((xorSplitEncode T wz.1 wz.2).2 t)),
          xorSplitFiber_prod_eq T (xorSplitEncode T wz.1 wz.2).1 (xorSplitEncode T wz.1 wz.2).2
            (xorSplitDecode_encode T wz.1 wz.2)⟩ s))) = wz := by
  have hw : (fun t => xor (T t) ((xorSplitEncode T wz.1 wz.2).1 t)) = wz.1 := funext fun t => by
    simp only [xorSplitEncode]
    cases T t <;> cases wz.1 t <;> rfl
  refine Prod.ext hw (funext fun s => ?_)
  have hsymm : ∀ (a a' : Fin K → Multiplicative (ZMod 2)) (ha : a' = a)
      (r : Fin (K - 1) → Multiplicative (ZMod 2))
      (hprod : (List.ofFn (kilianStep a r)).prod = (List.ofFn a').prod),
      (kilianFiberEquiv a').symm ⟨kilianStep a r, hprod⟩ = r := by
    rintro _ a rfl r hprod
    exact (congrArg (kilianFiberEquiv a).symm (Subtype.ext (kilianFiberEquiv_apply a r).symm)).trans
      ((kilianFiberEquiv a).symm_apply_apply r)
  have harg : (fun t => Multiplicative.ofAdd (bitEquiv.symm ((xorSplitEncode T wz.1 wz.2).2 t))) =
      kilianStep (fun t => Multiplicative.ofAdd (bitEquiv.symm (wz.1 t)))
        (fun s => Multiplicative.ofAdd (bitEquiv.symm (wz.2 s))) :=
    funext fun t => by simp [xorSplitEncode]
  have ha : (fun t => Multiplicative.ofAdd
        (bitEquiv.symm (xor (T t) ((xorSplitEncode T wz.1 wz.2).1 t)))) =
      fun t => Multiplicative.ofAdd (bitEquiv.symm (wz.1 t)) :=
    congrArg (fun f t => Multiplicative.ofAdd (bitEquiv.symm (f t))) hw
  have hp : (List.ofFn (kilianStep (fun t => Multiplicative.ofAdd (bitEquiv.symm (wz.1 t)))
      (fun s => Multiplicative.ofAdd (bitEquiv.symm (wz.2 s))))).prod =
      (List.ofFn (fun t => Multiplicative.ofAdd
        (bitEquiv.symm (xor (T t) ((xorSplitEncode T wz.1 wz.2).1 t))))).prod := by
    rw [ha, kilianStep_prod]
  have heq : (⟨fun t => Multiplicative.ofAdd (bitEquiv.symm ((xorSplitEncode T wz.1 wz.2).2 t)),
      xorSplitFiber_prod_eq T (xorSplitEncode T wz.1 wz.2).1 (xorSplitEncode T wz.1 wz.2).2
        (xorSplitDecode_encode T wz.1 wz.2)⟩ :
      KilianFiber (Multiplicative (ZMod 2)) K _) = ⟨_, hp⟩ := Subtype.ext harg
  change bitEquiv (Multiplicative.toAdd ((kilianFiberEquiv _).symm _ s)) = wz.2 s
  rw [heq, hsymm _ _ ha _ hp]
  simp

/-- Exact fiber bijection for `xorSplitEncode`, built directly on `kilianFiberEquiv` from
`PSM.lean`: for any `T : BitString K`, `(w, z) ↦ xorSplitEncode T w z` maps bijectively onto
`{uv | xorSplitDecode uv = parity K T}`. -/
def xorSplitFiberEquiv {K : ℕ} (T : BitString K) :
    (BitString K × BitString (K - 1)) ≃
      {uv : BitString K × BitString K // xorSplitDecode uv = parity K T} where
  toFun wz := ⟨xorSplitEncode T wz.1 wz.2, xorSplitDecode_encode T wz.1 wz.2⟩
  invFun uv :=
    let w : BitString K := fun t => xor (T t) (uv.val.1 t)
    (w, fun s => bitEquiv (Multiplicative.toAdd
      ((kilianFiberEquiv (fun t => Multiplicative.ofAdd (bitEquiv.symm (w t)))).symm
        ⟨fun t => Multiplicative.ofAdd (bitEquiv.symm (uv.val.2 t)),
          xorSplitFiber_prod_eq T uv.val.1 uv.val.2 uv.property⟩ s)))
  left_inv wz := xorSplitFiberEquiv_left_inv T wz
  right_inv uv := Subtype.ext <| Prod.ext
    (funext fun t => by simp only [xorSplitEncode]; cases T t <;> cases uv.val.1 t <;> rfl)
    (funext fun t => by
      simp only [xorSplitEncode, bitEquiv.symm_apply_apply, ofAdd_toAdd]
      rw [← kilianFiberEquiv_apply, Equiv.apply_symm_apply]
      simp)

/-- Unfolding lemma for the underlying `(u, v)` value of `xorSplitFiberEquiv`. -/
@[simp]
theorem xorSplitFiberEquiv_val {K : ℕ} (T : BitString K) (wz : BitString K × BitString (K - 1)) :
    (xorSplitFiberEquiv T wz).val = xorSplitEncode T wz.1 wz.2 := by
  rfl

/-- Canonical `K`-term vector with total parity equal to `b` (for `K ≥ 1`: `b` at index `0`,
`false` elsewhere). -/
@[expose] def canonTerms (K : ℕ) (b : Bool) : BitString K :=
  fun t => if t.val = 0 then b else false

/-- For `1 ≤ K`, `parity K (canonTerms K b) = b`. -/
@[simp, scoped grind =]
theorem parity_canonTerms {K : ℕ} (hK : 1 ≤ K) (b : Bool) :
    parity K (canonTerms K b) = b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [parity, parityOn_eq_sum, Fin.sum_univ_succ]
  have hrest : ∑ _ : Fin k, (false : Bool) = 0 := Finset.sum_const_zero
  simp [canonTerms, hrest]

/-- Ideal simulator for `xorSplitEncode`: runs `xorSplitEncode` on `canonTerms K b` with uniform
randomness `(w, z)`. -/
@[expose] noncomputable def xorSplitSim (K : ℕ) (b : Bool) :
    ProbComp (BitString K × BitString K) :=
  (fun wz : BitString K × BitString (K - 1) => xorSplitEncode (canonTerms K b) wz.1 wz.2) <$>
    ProbComp.uniform (BitString K × BitString (K - 1))

/-- **Perfect simulation privacy of `xorSplitEncode`**: for `1 ≤ K` and any `T : BitString K`, the
distribution of `xorSplitEncode T w z` on uniform `(w, z)` equals `xorSplitSim K (parity K T)`. -/
theorem xorSplitDist_eq_sim {K : ℕ} (hK : 1 ≤ K) (T : BitString K) :
    (PMF.uniformOfFintype (BitString K × BitString (K - 1))).map
      (fun wz => xorSplitEncode T wz.1 wz.2) =
      ProbComp.eval (xorSplitSim K (parity K T)) := by
  rw [xorSplitSim, ProbComp.eval_map, ProbComp.eval_uniform]
  have hcanon : parity K (canonTerms K (parity K T)) = parity K T := parity_canonTerms hK _
  let e : (BitString K × BitString (K - 1)) ≃ (BitString K × BitString (K - 1)) :=
    (xorSplitFiberEquiv T).trans
      ((Equiv.subtypeEquivRight fun _ => by rw [hcanon]).trans
        (xorSplitFiberEquiv (canonTerms K (parity K T))).symm)
  relabel_uniform e with wz
  exact (congrArg Subtype.val ((xorSplitFiberEquiv (canonTerms K (parity K T))).apply_symm_apply
    ⟨xorSplitEncode T wz.1 wz.2, by rw [hcanon]; exact xorSplitDecode_encode T wz.1 wz.2⟩)).symm

/-! ### 4. Uniform Word-Level Records and Strict-PPT Interface -/

/-- Input record for uniform deterministic encoding: a scheme description `desc` paired with raw
input bits `input` and randomness bits `rand`. -/
structure EncodeInput (Desc : Type) where
  /-- Encoded scheme or circuit description. -/
  desc : Desc
  /-- Raw input bit string. -/
  input : List Bool
  /-- Raw randomness bit string. -/
  rand : List Bool

/-- Input record for uniform deterministic decoding: a scheme description `desc` paired with a raw
encoded bit string `encoding`. -/
structure DecodeInput (Desc : Type) where
  /-- Encoded scheme or circuit description. -/
  desc : Desc
  /-- Raw encoded bit string. -/
  encoding : List Bool

/-- Input record for uniform simulation: a scheme description `desc` paired with the target Boolean
output `output`. -/
structure SimInput (Desc : Type) where
  /-- Encoded scheme or circuit description. -/
  desc : Desc
  /-- Target Boolean output bit to simulate. -/
  output : Bool

/-- Injective bit-list encoding of `EncodeInput Desc`: `desc` followed by `input` and `rand`. -/
enc_structure encEncodeInput (Desc : Type) (encDesc : Desc ↪ List Bool) : EncodeInput Desc where
  desc : encDesc,
  input : encBits,
  rand : encBits

/-- Injective bit-list encoding of `DecodeInput Desc`: `desc` followed by `encoding`. -/
enc_structure encDecodeInput (Desc : Type) (encDesc : Desc ↪ List Bool) : DecodeInput Desc where
  desc : encDesc,
  encoding : encBits

/-- Injective bit-list encoding of `SimInput Desc`: `desc` followed by `output`. -/
enc_structure encSimInput (Desc : Type) (encDesc : Desc ↪ List Bool) : SimInput Desc where
  desc : encDesc,
  output : encBool

/-- A family of randomized encodings indexed by scheme/circuit descriptions `Desc`. -/
structure BitRandomizedEncodingFamily (Desc : Type) where
  /-- Input bit length for each description `d`. -/
  inputLen : Desc → ℕ
  /-- Concrete randomized encoding for description `d`. -/
  encoding : (d : Desc) → BitRandomizedEncoding (inputLen d)

/-- Pull back a `BitRandomizedEncodingFamily` along a description compiler `compile`. -/
@[expose] def BitRandomizedEncodingFamily.comap {Desc₁ Desc₂ : Type}
    (F : BitRandomizedEncodingFamily Desc₂) (compile : Desc₁ → Desc₂) :
    BitRandomizedEncodingFamily Desc₁ where
  inputLen d := F.inputLen (compile d)
  encoding d := F.encoding (compile d)

/-- Uniform polynomial-time / strict-PPT efficiency certificate for a family of randomized
encodings over `encDesc : Desc ↪ List Bool`. -/
structure BitRandomizedEncodingFamily.IsUniformPPT {Desc : Type} (encDesc : Desc ↪ List Bool)
    (F : BitRandomizedEncodingFamily Desc) : Prop where
  /-- Randomness length is computable in polynomial time in unary. -/
  randLen_poly : ComputableInPolyTime (fun d => (F.encoding d).randLen) encDesc encUnary
  /-- Output length is computable in polynomial time in unary. -/
  outLen_poly : ComputableInPolyTime (fun d => (F.encoding d).outLen) encDesc encUnary
  /-- Deterministic encoding `(d, x, r) ↦ E_d(x; r)` is computable in polynomial time. -/
  encode_poly : ComputableInPolyTime
    (fun inp : EncodeInput Desc =>
      List.ofFn ((F.encoding inp.desc).encode
        (BitString.ofList (F.inputLen inp.desc) inp.input)
        (BitString.ofList (F.encoding inp.desc).randLen inp.rand)))
    (encEncodeInput Desc encDesc) encBits
  /-- Deterministic decoding `(d, y) ↦ Dec_d(y)` is computable in polynomial time. -/
  decode_poly : ComputableInPolyTime
    (fun inp : DecodeInput Desc =>
      (F.encoding inp.desc).decode (BitString.ofList (F.encoding inp.desc).outLen inp.encoding))
    (encDecodeInput Desc encDesc) encBool
  /-- Ideal simulator `(d, b) ↦ Sim_d(b)` is uniform strict PPT. -/
  sim_ppt : IsPPTOn (encSimInput Desc encDesc) encBits
    (fun inp : SimInput Desc =>
      encBitString (F.encoding inp.desc).outLen <$> (F.encoding inp.desc).sim inp.output)

/-- Pulling back a uniformly efficient family along a polynomial-time compiler preserves
`IsUniformPPT`. -/
theorem BitRandomizedEncodingFamily.IsUniformPPT.comp {Desc₁ Desc₂ : Type}
    {encDesc₁ : Desc₁ ↪ List Bool} {encDesc₂ : Desc₂ ↪ List Bool}
    {F : BitRandomizedEncodingFamily Desc₂} (hF : F.IsUniformPPT encDesc₂)
    {compile : Desc₁ → Desc₂} (hcomp : ComputableInPolyTime compile encDesc₁ encDesc₂) :
    (F.comap compile).IsUniformPPT encDesc₁ where
  randLen_poly := hF.randLen_poly.comp hcomp
  outLen_poly := hF.outLen_poly.comp hcomp
  encode_poly :=
    (hF.encode_poly.comp (by polytime : ComputableInPolyTime
      (fun inp : EncodeInput Desc₁ => EncodeInput.mk (compile inp.desc) inp.input inp.rand)
      (encEncodeInput Desc₁ encDesc₁) (encEncodeInput Desc₂ encDesc₂))).of_enc_eq fun _ => rfl
  decode_poly :=
    (hF.decode_poly.comp (by polytime : ComputableInPolyTime
      (fun inp : DecodeInput Desc₁ => DecodeInput.mk (compile inp.desc) inp.encoding)
      (encDecodeInput Desc₁ encDesc₁) (encDecodeInput Desc₂ encDesc₂))).of_enc_eq fun _ => rfl
  sim_ppt :=
    (hF.sim_ppt.preprocess (by polytime : ComputableInPolyTime
      (fun inp : SimInput Desc₁ => SimInput.mk (compile inp.desc) inp.output)
      (encSimInput Desc₁ encDesc₁) (encSimInput Desc₂ encDesc₂))).congr fun _ => rfl

/-- Uniform strict-PPT randomized encoder derived from `IsUniformPPT`: samples uniform randomness
of length `randLen d` and runs `encode_poly`. -/
theorem BitRandomizedEncodingFamily.IsUniformPPT.encode_ppt {Desc : Type}
    {encDesc : Desc ↪ List Bool} {F : BitRandomizedEncodingFamily Desc}
    (h : F.IsUniformPPT encDesc) :
    IsPPTOn (encProd encDesc encBits) encBits
      (fun p : Desc × List Bool =>
        encBitString (F.encoding p.1).outLen <$>
          (F.encoding p.1).encComp (BitString.ofList (F.inputLen p.1) p.2)) := by
  have hrand : IsPPTOn (encProd encDesc encBits) encBits
      (fun p : Desc × List Bool =>
        encBitString (F.encoding p.1).randLen <$>
          ProbComp.uniform (BitString (F.encoding p.1).randLen)) :=
    (h.randLen_poly.comp (by polytime)).uniformBitString
  have hpack : ComputableInPolyTime
      (fun q : (Desc × List Bool) × List Bool => EncodeInput.mk q.1.1 q.1.2 q.2)
      (encProd (encProd encDesc encBits) encBits) (encEncodeInput Desc encDesc) := by
    polytime
  refine (hrand.keep_input.map (h.encode_poly.comp hpack)).congr fun p => ?_
  simp only [BitRandomizedEncoding.encComp, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
    encBitString_apply, BitString.ofList_ofFn]

end Cslib.Crypto.RandomizedEncoding.AIK
