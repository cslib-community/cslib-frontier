/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ElGamal.KDF
public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle
public import CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Computational
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.MinEntropy.LeftoverHash
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete `(t, q, ε)` security of key derivation

Instantiates `CslibFrontier.Crypto.Game.Concrete` across all three key-derivation layers of
`CslibFrontier.Crypto.Computational.KeyDerivation` without modifying existing files:

1. **Plain key derivation (`CslibFrontier.Crypto.Computational.KeyDerivation`)**:
   Concrete TM halting-time predicates `WithinKDFTimeUpTo` (scalar step budget up to an explicit
   encoded `(x, z)` length `maxLen n`) and `WithinKDFTime` (profile-indexed), concrete ensemble
   transfer (`indistinguishableWithin_realEnsemble_of_kdfWithinUpTo`), concrete side-information
   preprocessing (`indistinguishableWithin_comp_info_upTo`) with explicit deterministic TM
   overhead, and concrete-to-asymptotic recovery of `KeyDerivation.Secure`.
2. **Extractor / Leftover Hash Lemma KDF (`CslibFrontier.Probability.MinEntropy.LeftoverHash` and
   `CslibFrontier.Crypto.Computational.ElGamal.KDF`)**:
   Unconditional concrete `Game.IndistinguishableWithin` bounds for two-universal extraction from
   conditional `(k, ε)`-sources with side information
   (`indistinguishableWithin_extractorKDF`, `indistinguishableWithin_extractorKDF_of_logb_le`) and
   for `PrimeOrderGroupFamily.linearHashKDF` (`indistinguishableWithin_linearHashKDF`).
3. **Guessing and Random-Oracle KDF (`CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle`
   and `CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Computational`)**:
   * Concrete unconditional `Game.SuccWithin` bounds for Attack Game 8.3 (mass bound, uniform
     dictionary `1 / |S|`, Attack Game 11.3 `1 / |Y|`, prefix leakage `1 / 2 ^ m`).
   * Concrete `(q, ε)` query-bounded `Game.IndistinguishableWithin` bounds for random-oracle KDF
     (`indistinguishableWithin_roKDF_of_guessWithin` yielding sharp `q * ε_guess`, plus direct
     instantiations for uniform dictionary, Attack Game 11.3, and prefix leakage).
   * Computational lazy-simulation `(t, q, ε)` reduction (Theorem 8.10) with explicit concrete
     halting-time predicates `WithinGuessTimeUpTo` and `WithinGuessTime`, schedule extraction for
     `lazyROToGuess`, explicit bound `Q n * ε_guess n t_red + Q n / 2 ^ width n + (Q n + 1) * εT n`,
     and concrete-to-asymptotic recovery of `SecretGuessHard`, `negligible_roAdvantage`, and
     `negligible_roAdvantage_bitString`.

## Main definitions

* `Cslib.Crypto.KeyDerivation.WithinKDFTimeUpTo`, `Cslib.Crypto.KeyDerivation.WithinKDFTime`:
  concrete TM halting-time resource predicates for `KeyDerivation.Distinguisher`.
* `Cslib.Crypto.KeyDerivation.kdfCompInfoTimeBound`: explicit TM preprocessing step overhead for
  side-information postcomposition.
* `Cslib.Crypto.KeyDerivation.extractorSample`: joint `(side, input, seed)` law for a seeded
  two-universal extractor with public side information.
* `Cslib.Crypto.KeyDerivation.WithinROQueries`: concrete query-count resource predicate for
  random-oracle KDF distinguishers.
* `Cslib.Crypto.KeyDerivation.WithinGuessTimeUpTo`, `Cslib.Crypto.KeyDerivation.WithinGuessTime`:
  concrete TM halting-time resource predicates for `GuessFamilyAdversary`.

## Main results

* `Cslib.Crypto.KeyDerivation.indistinguishableWithin_realEnsemble_of_kdfWithinUpTo`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_comp_info_upTo`,
  `Cslib.Crypto.KeyDerivation.secure_of_indistinguishableWithin_upTo`,
  `Cslib.Crypto.KeyDerivation.secure_of_indistinguishableWithin`: plain KDF concrete bounds and
  asymptotic recovery.
* `Cslib.Crypto.KeyDerivation.indistinguishableWithin_extractorKDF`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_extractorKDF_of_logb_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_linearHashKDF`: unconditional
  Leftover Hash Lemma extractor KDF concrete bounds.
* `Cslib.Crypto.KeyDerivation.succWithin_guessOutput_of_mass_le`,
  `Cslib.Crypto.KeyDerivation.succWithin_guessOutput_uniform_const`,
  `Cslib.Crypto.KeyDerivation.succWithin_guessOutput_prod_fst`,
  `Cslib.Crypto.KeyDerivation.succWithin_guessOutput_bitString_take`: concrete guessing bounds.
* `Cslib.Crypto.KeyDerivation.indistinguishableWithin_roKDF_of_guessWithin`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_roKDF_uniform_const`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_roKDF_prod_fst`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_roKDF_bitString_take`: concrete `(q, ε)`
  query-bounded random-oracle KDF bounds.
* `Cslib.Crypto.KeyDerivation.exists_withinGuessTimeUpTo_lazyROToGuess`,
  `Cslib.Crypto.KeyDerivation.roAdvantage_le_of_guessSuccWithin_upTo`,
  `Cslib.Crypto.KeyDerivation.secretGuessHard_of_succWithin_upTo`,
  `Cslib.Crypto.KeyDerivation.secretGuessHard_of_succWithin`,
  `Cslib.Crypto.KeyDerivation.negligible_roAdvantage_of_guessSuccWithin_upTo`,
  `Cslib.Crypto.KeyDerivation.negligible_roAdvantage_bitString_of_guessSuccWithin_upTo`:
  computational `(t, q, ε)` Theorem 8.10 bounds and concrete-to-asymptotic recovery.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.10.1 (Attack Game 8.3, pp. 325–326), Section 8.10.2 (Theorem 8.10, pp. 331–332),
  Section 8.10.4 (Theorem 8.11, p. 334), and Section 11.5.2 (Attack Game 11.3 and Definition 11.5,
  pp. 448–449).
* [S. Vadhan, *Pseudorandomness*][Vadhan2012], Chapter 6.
-/

public section

namespace Cslib.Crypto.KeyDerivation

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Cslib.Probability.PMF (uniformOfFintype)
open scoped NNReal

/-! ### Section 1: Plain key derivation — concrete halting-time bounds and preprocessing -/

section PlainKDF

variable {S X Z : Type}

/-- Concrete scalar halting-time predicate for a `KeyDerivation.Distinguisher X Z`: at parameter
`n`, one uniform halting fair-coin machine runs in at most `t` steps on every encoded `(x, z)` pair
of length `≤ maxLen n`. -/
@[expose] def WithinKDFTimeUpTo (encX : X ↪ List Bool) (encZ : Z ↪ List Bool)
    (maxLen : ℕ → ℕ) (n t : ℕ) (D : Distinguisher X Z) : Prop :=
  ∃ T : ℕ → ℕ → ℕ,
    (∀ m ≤ maxLen n, T n m ≤ t) ∧
    ComputesInTimeOn (encProd encUnary (encProd encX encZ)) encBool
      (fun (n', xz) => T n' (encProd encX encZ xz).length)
      (fun (n', x, z) => D n' x z)

/-- Concrete profile-indexed halting-time predicate for a `KeyDerivation.Distinguisher X Z`: one
uniform halting fair-coin machine realizes `D` in `T L` steps on every encoded `(1ⁿ, x, z)` input
of total length `L`. -/
@[expose] def WithinKDFTime (encX : X ↪ List Bool) (encZ : Z ↪ List Bool)
    (_n : ℕ) (T : ℕ → ℕ) (D : Distinguisher X Z) : Prop :=
  ComputesInTimeOn (encProd encUnary (encProd encX encZ)) encBool
    (fun p => T (encProd encUnary (encProd encX encZ) p).length)
    (fun (n', x, z) => D n' x z)

/-- Explicit polynomial TM step overhead for preprocessing side information by a polynomial-time
map `f : X → X'`: adds `2 * c * (2 * n + maxLen + 2) ^ d + 4` to the adversary step budget `t`. -/
@[expose] def kdfCompInfoTimeBound (c d n maxLen t : ℕ) : ℕ :=
  2 * (c * (2 * n + maxLen + 2) ^ d) + t + 4

/-- Zero-overhead concrete transfer from typed `realGame`/`idealGame` security to word-level
`realEnsemble`/`idealEnsemble` distinguishing security (`Game.WithinTimeUpTo encBool maxLen`). -/
theorem indistinguishableWithin_realEnsemble_of_kdfWithinUpTo
    {encX : X ↪ List Bool} {encZ : Z ↪ List Bool}
    {sample : ℕ → PMF S} {info : S → X} {derive : S → Z} {key : ℕ → PMF Z}
    {maxLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hKDF : Game.IndistinguishableWithin (realGame sample info derive) (idealGame sample info key)
      (WithinKDFTimeUpTo encX encZ maxLen) ε) :
    Game.IndistinguishableWithin
      (fun W n => distinguishingGame (realEnsemble encX encZ sample info derive n) (W n))
      (fun W n => distinguishingGame (idealEnsemble encX encZ sample info key n) (W n))
      (Game.WithinTimeUpTo encBool maxLen) ε := by
  intro n t W ⟨T, hTle, hT⟩
  have hD : WithinKDFTimeUpTo encX encZ maxLen n t (fun n x z => W n (encProd encX encZ (x, z))) :=
    ⟨T, hTle, by
      obtain ⟨k, State, hfin, m, hm⟩ := hT.on
      exact ⟨k, State, hfin, m, fun p => hm (p.1, encProd encX encZ p.2)⟩⟩
  simpa only [distinguishingGame_realEnsemble, distinguishingGame_idealEnsemble] using
    hKDF n t _ hD

private lemma exists_poly_pair_len_bound {X X' Z : Type}
    {encX : X ↪ List Bool} {encX' : X' ↪ List Bool} {encZ : Z ↪ List Bool}
    {f : X → X'} (hf : ComputableInPolyTime f encX encX') :
    ∃ outLen : ℕ → ℕ, PolynomiallyBounded outLen ∧ Monotone outLen ∧
      ∀ p : X × Z, (encProd encX' encZ (f p.1, p.2)).length ≤
        outLen (encProd encX encZ p).length := by
  obtain ⟨tf', sf', htf'Pb, hsf'Pb, hcomp'⟩ := hf.exists_bounds
  obtain ⟨c₀, k₀, State₀, _, tm₀, htidy₀⟩ :=
    ComputableInTimeAndSpace.exists_computableTidilyInTimeAndSpace hcomp'
  have hlenPb : PolynomiallyBounded (fun m => 2 * tf' m + 3 * sf' m + c₀) :=
    (((PolynomiallyBounded.const 2).mul htf'Pb).add ((PolynomiallyBounded.const 3).mul hsf'Pb)).add
      (.const c₀)
  obtain ⟨cf, df, hfle⟩ := polynomiallyBounded_iff_le.mp hlenPb
  let outLen : ℕ → ℕ := fun m => 2 * (cf * (m + 1) ^ df) + 1 + m
  refine ⟨outLen, (((PolynomiallyBounded.const 2).mul
      ((PolynomiallyBounded.const cf).mul ((PolynomiallyBounded.id.add (.const 1)).pow df))).add
      (.const 1)).add .id, fun a b hab => ?_, fun p => ?_⟩
  · have hpow := Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) df)
    dsimp only [outLen]
    omega
  · have hfx : (encX' (f p.1)).length ≤ cf * ((encX p.1).length + 1) ^ df :=
      (htidy₀ p.1).length_output_le.trans (hfle (encX p.1).length)
    have h1 : (encX p.1).length ≤ (encProd encX encZ p).length := by rw [length_encProd]; omega
    have h2 : (encZ p.2).length ≤ (encProd encX encZ p).length := by rw [length_encProd]; omega
    have hpow := Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) df)
    rw [length_encProd]
    dsimp only [outLen]
    omega

/-- **Concrete side-information preprocessing**: if `(sample, info, derive)` is concretely
`(WithinKDFTimeUpTo encX encZ maxLen, ε)`-secure and `f : X → X'` is computable in polynomial
time, then there exist deterministic overhead parameters `(c, d)` and a polynomially bounded
encoded-pair length map `outLen` (depending only on `f`) such that `(sample, f ∘ info, derive)` is
concretely `Game.IndistinguishableWithin` at error
`ε n (kdfCompInfoTimeBound c d n (maxLen n) t)`. -/
theorem indistinguishableWithin_comp_info_upTo {X' : Type}
    {encX : X ↪ List Bool} {encX' : X' ↪ List Bool} {encZ : Z ↪ List Bool}
    {sample : ℕ → PMF S} {info : S → X} {derive : S → Z} {key : ℕ → PMF Z}
    {maxLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hKDF : Game.IndistinguishableWithin (realGame sample info derive) (idealGame sample info key)
      (WithinKDFTimeUpTo encX encZ maxLen) ε)
    {f : X → X'} (hf : ComputableInPolyTime f encX encX') :
    ∃ (c d : ℕ) (outLen : ℕ → ℕ), PolynomiallyBounded outLen ∧
      Game.IndistinguishableWithin (realGame sample (f ∘ info) derive)
        (idealGame sample (f ∘ info) key)
        (WithinKDFTimeUpTo encX' encZ (fun n => outLen (maxLen n)))
        (fun n t => ε n (kdfCompInfoTimeBound c d n (maxLen n) t)) := by
  let prep : ℕ × X × Z → ℕ × X' × Z := fun p => (p.1, f p.2.1, p.2.2)
  have hprep : ComputableInPolyTime prep (encProd encUnary (encProd encX encZ))
      (encProd encUnary (encProd encX' encZ)) := by unfold prep; fun_prop
  obtain ⟨tf, sf, htfPb, _, hcomp⟩ := hprep.exists_bounds
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp htfPb
  obtain ⟨outLen, houtPb, houtMono, hlenOut⟩ := exists_poly_pair_len_bound (encZ := encZ) hf
  refine ⟨c, d, outLen, houtPb, fun n t D' ⟨T', hT'le, hT'⟩ => ?_⟩
  have hD : WithinKDFTimeUpTo encX encZ maxLen n (kdfCompInfoTimeBound c d n (maxLen n) t)
      (fun n x z => D' n (f x) z) := by
    let T : ℕ → ℕ → ℕ := fun n' m' =>
      2 * (c * (2 * n' + m' + 2) ^ d) +
        (Finset.range (outLen m' + 1)).sup (fun k => T' n' k) + 4
    refine ⟨T, fun m hm => ?_, ?_⟩
    · have hsup : (Finset.range (outLen m + 1)).sup (fun k => T' n k) ≤ t :=
        Finset.sup_le fun k hk => hT'le k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans
          (houtMono hm))
      have htf : c * (2 * n + m + 2) ^ d ≤ c * (2 * n + maxLen n + 2) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
      dsimp only [T, kdfCompInfoTimeBound]
      omega
    · refine (hT'.preprocess hcomp).mono fun p => ?_
      have hL : (encProd encUnary (encProd encX encZ) p).length + 1 =
          2 * p.1 + (encProd encX encZ p.2).length + 2 := by
        rw [length_encProd, encUnary_apply, List.length_replicate]
        omega
      have htfp : tf (encProd encUnary (encProd encX encZ) p).length ≤
          c * (2 * p.1 + (encProd encX encZ p.2).length + 2) ^ d := by
        rw [← hL]; exact hle _
      have hsup : T' p.1 (encProd encX' encZ (f p.2.1, p.2.2)).length ≤
          (Finset.range (outLen (encProd encX encZ p.2).length + 1)).sup (fun k => T' p.1 k) :=
        Finset.le_sup (f := fun k => T' p.1 k)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hlenOut p.2)))
      dsimp only [T, prep]
      omega
  exact hKDF n (kdfCompInfoTimeBound c d n (maxLen n) t) (fun n x z => D' n (f x) z) hD

/-- **Concrete-to-asymptotic recovery (`WithinKDFTimeUpTo`)**: concrete scalar halting-time KDF
security along any polynomially bounded `maxLen` recovers asymptotic `KeyDerivation.Secure`. -/
theorem secure_of_indistinguishableWithin_upTo
    {encX : X ↪ List Bool} {encZ : Z ↪ List Bool}
    {sample : ℕ → PMF S} {info : S → X} {derive : S → Z} {key : ℕ → PMF Z}
    {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen) {ε : ℕ → ℕ → ℝ≥0}
    (hKDF : Game.IndistinguishableWithin (realGame sample info derive) (idealGame sample info key)
      (WithinKDFTimeUpTo encX encZ maxLen) ε)
    (hneg : ∀ t : ℕ → ℕ, PolynomiallyBounded t → Negligible fun n => ε n (t n)) :
    Secure encX encZ sample info derive key := by
  intro D hD
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hD
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  let T : ℕ → ℕ → ℕ := fun n m => c * (2 * n + m + 2) ^ d
  let B : ℕ → ℕ := fun n => c * (2 * n + maxLen n + 2) ^ d
  have hB : PolynomiallyBounded B :=
    (PolynomiallyBounded.const c).mul
      (((((PolynomiallyBounded.const 2).mul .id).add hmax).add (.const 2)).pow d)
  have hcompT : ComputesInTimeOn (encProd encUnary (encProd encX encZ)) encBool
      (fun p => T p.1 (encProd encX encZ p.2).length) (fun p => D p.1 p.2.1 p.2.2) := by
    refine hcomp.mono fun p => (hle p).trans ?_
    have hlen : (encProd encUnary (encProd encX encZ) p).length + 1 =
        2 * p.1 + (encProd encX encZ p.2).length + 2 := by
      rw [length_encProd, encUnary_apply, List.length_replicate]
      omega
    simp only [T, hlen, le_rfl]
  refine negligible_of_le (hneg B hB) fun n => hKDF n (B n) D ⟨T, fun m hm => ?_, hcompT⟩
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)

/-- **Concrete-to-asymptotic recovery (`WithinKDFTime`)**: concrete profile-indexed halting-time
KDF security recovers asymptotic `KeyDerivation.Secure`. -/
theorem secure_of_indistinguishableWithin
    {encX : X ↪ List Bool} {encZ : Z ↪ List Bool}
    {sample : ℕ → PMF S} {info : S → X} {derive : S → Z} {key : ℕ → PMF Z}
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hKDF : Game.IndistinguishableWithin (realGame sample info derive) (idealGame sample info key)
      (WithinKDFTime encX encZ) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T) :
    Secure encX encZ sample info derive key := by
  intro D hD
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hD
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  let T : ℕ → ℕ := fun L => c * (L + 1) ^ d
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)
  exact negligible_of_le (hneg T hT) fun n => hKDF n T D (hcomp.mono fun p => hle p)

end PlainKDF

/-! ### Section 2: Concrete extractor / Leftover Hash Lemma KDF (`Game.IndistinguishableWithin`) -/

section ExtractorKDF

/-- Joint `(side, input, seed)` secret distribution for a seeded two-universal extractor with
public side information: sample `info ← side`, conditional secret `x ← source info`, and an
independent public seed `s ← seed`. -/
@[expose] noncomputable def extractorSample {Side Input Seed : Type}
    (side : PMF Side) (source : Side → PMF Input) (seed : PMF Seed) :
    PMF ((Side × Input) × Seed) :=
  side.bind fun info => (source info).bind fun x => seed.map fun s => ((info, x), s)

private lemma realOutput_extractorSample_eq {Side Input Seed Output : Type}
    (side : PMF Side) (source : Side → PMF Input) (seed : PMF Seed)
    (hash : Seed → Input → Output) (D : Side × Seed → Output → PMF Bool) :
    realOutput (extractorSample side source seed) (fun p => (p.1.1, p.2))
        (fun p => hash p.2 p.1.2) D =
      (side.bind fun info => (seededHash seed (source info) hash).map (info, ·)).bind
        (fun q => D (q.1, q.2.1) q.2.2) := by
  simp only [realOutput, extractorSample, seededHash_eq_bind, pmf_norm]

private lemma idealOutput_extractorSample_eq {Side Input Seed Output : Type}
    [Fintype Output] [Nonempty Output]
    (side : PMF Side) (source : Side → PMF Input) (seed : PMF Seed)
    (D : Side × Seed → Output → PMF Bool) :
    idealOutput (extractorSample side source seed) (fun p => (p.1.1, p.2))
        (uniformOfFintype Output) D =
      (side.bind fun info =>
          (seed.bind fun s => (uniformOfFintype Output).map (s, ·)).map (info, ·)).bind
        (fun q => D (q.1, q.2.1) q.2.2) := by
  simp only [idealOutput, extractorSample, pmf_norm, PMF.bind_const]

/-- **Concrete Leftover Hash Lemma KDF bound for `(k, δ)`-sources with side information**
([BonehShoup2023], §8.10.4; [Vadhan2012], Ch. 6): hashing a conditional `(k n, δ n)`-source with an
independent two-universal family `hash` yields unconditional concrete `Game.IndistinguishableWithin`
security with error `δ n + Real.toNNReal (Real.sqrt (Fintype.card Output * 2 ^ (-k n)) / 2)`
against all (even computationally unbounded) distinguishers. -/
theorem indistinguishableWithin_extractorKDF
    {Side Input Seed Output : Type}
    [Finite Side] [Fintype Input] [Finite Seed] [Fintype Output] [Nonempty Output]
    (side : ℕ → PMF Side) (source : ℕ → Side → PMF Input) (seed : ℕ → PMF Seed)
    (hash : Seed → Input → Output) (hhash : ∀ n, IsTwoUniversal (seed n) hash)
    (k : ℕ → ℝ) (δ : ℕ → ℝ≥0)
    (hsource : ∀ n, ∀ info ∈ (side n).support, PMF.IsSource (source n info) (k n) (δ n)) :
    Game.IndistinguishableWithin
      (realGame (fun n => extractorSample (side n) (source n) (seed n))
        (fun ((info, _), s) => (info, s)) (fun ((_, x), s) => hash s x))
      (idealGame (fun n => extractorSample (side n) (source n) (seed n))
        (fun ((info, _), s) => (info, s)) (fun _ => uniformOfFintype Output))
      (fun (_ : ℕ) (_ : Unit) (_ : Distinguisher (Side × Seed) Output) => True)
      (fun n _ =>
        δ n + Real.toNNReal (Real.sqrt ((Fintype.card Output : ℝ) * 2 ^ (-k n)) / 2)) := by
  have := Fintype.ofFinite Side
  have := Fintype.ofFinite Seed
  intro n _ D _
  rw [realGame, idealGame, realOutput_extractorSample_eq, idealOutput_extractorSample_eq,
    Game.advantage_eq_nndist, ← NNReal.coe_le_coe]
  have hbind := Probability.PMF.dist_bind_le
    ((side n).bind fun info => (seededHash (seed n) (source n info) hash).map (info, ·))
    ((side n).bind fun info =>
      ((seed n).bind fun s => (uniformOfFintype Output).map (s, ·)).map (info, ·))
    (fun q => ProbComp.eval (D n (q.1, q.2.1) q.2.2))
  have hlhl := (hhash n).leftover_hash_conditional_of_isSource (side n) (hsource n)
  have hnn : 0 ≤ Real.sqrt ((Fintype.card Output : ℝ) * 2 ^ (-k n)) / 2 := by positivity
  have hcoe : ((δ n + Real.toNNReal (Real.sqrt ((Fintype.card Output : ℝ) * 2 ^ (-k n)) / 2) :
      ℝ≥0) : ℝ) = (δ n : ℝ) + Real.sqrt ((Fintype.card Output : ℝ) * 2 ^ (-k n)) / 2 := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ hnn]
  exact (hbind.trans hlhl).trans_eq hcoe.symm

/-- **Entropy-loss form of concrete Leftover Hash Lemma KDF**: when every conditional source is a
`(k n, δ n)`-source with `log₂ |Output| + 2 log₂ (η n)⁻¹ ≤ k n`, the unconditional concrete KDF
advantage is at most `δ n + η n / 2`. -/
theorem indistinguishableWithin_extractorKDF_of_logb_le
    {Side Input Seed Output : Type}
    [Finite Side] [Fintype Input] [Finite Seed] [Fintype Output] [Nonempty Output]
    (side : ℕ → PMF Side) (source : ℕ → Side → PMF Input) (seed : ℕ → PMF Seed)
    (hash : Seed → Input → Output) (hhash : ∀ n, IsTwoUniversal (seed n) hash)
    (k : ℕ → ℝ) (δ η : ℕ → ℝ≥0) (hη : ∀ n, 0 < (η n : ℝ))
    (hsource : ∀ n, ∀ info ∈ (side n).support, PMF.IsSource (source n info) (k n) (δ n))
    (hk : ∀ n, Real.logb 2 (Fintype.card Output) + 2 * Real.logb 2 (η n : ℝ)⁻¹ ≤ k n) :
    Game.IndistinguishableWithin
      (realGame (fun n => extractorSample (side n) (source n) (seed n))
        (fun ((info, _), s) => (info, s)) (fun ((_, x), s) => hash s x))
      (idealGame (fun n => extractorSample (side n) (source n) (seed n))
        (fun ((info, _), s) => (info, s)) (fun _ => uniformOfFintype Output))
      (fun (_ : ℕ) (_ : Unit) (_ : Distinguisher (Side × Seed) Output) => True)
      (fun n _ => δ n + η n / 2) := by
  refine (indistinguishableWithin_extractorKDF side source seed hash hhash k δ hsource).mono
    fun n _ => ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  have hcard : (0 : ℝ) < Fintype.card Output := by exact_mod_cast Fintype.card_pos
  have hpow : (2 : ℝ) ^ (Real.logb 2 (Fintype.card Output) + 2 * Real.logb 2 (η n : ℝ)⁻¹) =
      Fintype.card Output * (η n : ℝ)⁻¹ * (η n : ℝ)⁻¹ := by
    rw [two_mul, Real.rpow_add two_pos, Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) hcard,
      Real.rpow_logb two_pos (by norm_num) (inv_pos.mpr (hη n)), mul_assoc]
  have hmass : (Fintype.card Output : ℝ) * 2 ^ (-k n) ≤ (η n : ℝ) ^ 2 := by
    calc (Fintype.card Output : ℝ) * 2 ^ (-k n)
        ≤ Fintype.card Output *
            2 ^ (-(Real.logb 2 (Fintype.card Output) + 2 * Real.logb 2 (η n : ℝ)⁻¹)) := by
          gcongr
          · norm_num
          · exact hk n
      _ = (η n : ℝ) ^ 2 := by
          rw [Real.rpow_neg zero_le_two, hpow]
          have hne : (η n : ℝ) ≠ 0 := (hη n).ne'
          field_simp
  have hsqrt : Real.sqrt ((Fintype.card Output : ℝ) * 2 ^ (-k n)) ≤ (η n : ℝ) :=
    (Real.sqrt_le_sqrt hmass).trans_eq (Real.sqrt_sq (hη n).le)
  have hnn : 0 ≤ Real.sqrt ((Fintype.card Output : ℝ) * 2 ^ (-k n)) / 2 := by positivity
  rw [Real.coe_toNNReal _ hnn]
  linarith

end ExtractorKDF

/-! ### Section 3: Concrete guessing and query-bounded random-oracle KDF -/

section RandomOracleConcrete

/-- Concrete unconditional guessing bound from a pointwise secret-mass bound `mass n` over finite
side information `X n`. -/
theorem succWithin_guessOutput_of_mass_le {S X : ℕ → Type}
    [∀ n, DecidableEq (S n)] [∀ n, Fintype (X n)]
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n) {mass : ℕ → ℝ≥0}
    (hmass : ∀ n s, sample n s ≤ mass n) :
    Game.SuccWithin (fun (A : GuessFamilyAdversary X S) n => guessOutput (sample n) (info n) (A n))
      (fun (_ : ℕ) (_ : Unit) (_ : GuessFamilyAdversary X S) => True)
      (fun n _ => Fintype.card (X n) * mass n) :=
  fun n _ A _ => guessAdvantage_le_card_mul_of_mass_le (sample n) (info n) (hmass n) (A n)

/-- **Concrete §8.10.1 first example**: uniform secret over `S n` with constant side information
`x₀ n` has exact concrete guessing bound `(Fintype.card (S n) : ℝ≥0)⁻¹`. -/
theorem succWithin_guessOutput_uniform_const {S X : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Nonempty (S n)]
    (x₀ : ∀ n, X n) :
    Game.SuccWithin
      (fun (A : GuessFamilyAdversary X S) n =>
        guessOutput (uniformOfFintype (S n)) (fun _ => x₀ n) (A n))
      (fun (_ : ℕ) (_ : Unit) (_ : GuessFamilyAdversary X S) => True)
      (fun n _ => (Fintype.card (S n) : ℝ≥0)⁻¹) :=
  fun n _ A _ => (guessAdvantage_uniformOfFintype_const (x₀ n) (A n)).le

/-- **Concrete Attack Game 11.3 guessing bound**: independent uniform `Y n` component paired with
leaked `x ← p n` has unconditional concrete guessing bound `(Fintype.card (Y n) : ℝ≥0)⁻¹`. -/
theorem succWithin_guessOutput_prod_fst {X Y : ℕ → Type}
    [∀ n, DecidableEq (X n)] [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)] [∀ n, Nonempty (Y n)]
    (p : ∀ n, PMF (X n)) :
    Game.SuccWithin
      (fun (A : GuessFamilyAdversary X (fun n => X n × Y n)) n =>
        guessOutput ((p n).bind fun x => (uniformOfFintype (Y n)).map (x, ·)) Prod.fst (A n))
      (fun (_ : ℕ) (_ : Unit) (_ : GuessFamilyAdversary X (fun n => X n × Y n)) => True)
      (fun n _ => (Fintype.card (Y n) : ℝ≥0)⁻¹) :=
  fun n _ A _ => guessAdvantage_bind_uniformOfFintype_fst_le (p n) (A n)

/-- **Concrete §8.10.1 third example**: leaking the first `k n` bits of a uniform
`BitString (k n + m n)` yields unconditional concrete guessing bound `1 / 2 ^ m n`. -/
theorem succWithin_guessOutput_bitString_take (k m : ℕ → ℕ) :
    Game.SuccWithin
      (fun (A : GuessFamilyAdversary (fun n => BitString (k n))
          (fun n => BitString (k n + m n))) n =>
        guessOutput (uniformOfFintype (BitString (k n + m n)))
          (Fin.take (k n) (Nat.le_add_right (k n) (m n))) (A n))
      (fun (_ : ℕ) (_ : Unit)
        (_ : GuessFamilyAdversary (fun n => BitString (k n))
          (fun n => BitString (k n + m n))) => True)
      (fun n _ => 1 / 2 ^ m n) :=
  fun n _ A _ => guessAdvantage_uniformOfFintype_take_le (k n) (m n) (A n)

/-- Concrete query-count predicate for a family of typed random-oracle KDF distinguishers:
at parameter `n`, `D n` issues at most `q` random-oracle queries on every path. -/
@[expose] def WithinROQueries {X S T : ℕ → Type} (n q : ℕ)
    (D : ∀ m, RODistinguisher (X m) (S m) (T m)) : Prop :=
  (D n).IsOracleQueryBounded q

/-- **Concrete `(q, ε)` query-bounded random-oracle KDF reduction** (step toward [BonehShoup2023],
Theorem 8.10, for information-theoretically unpredictable sources): unconditional guessing security
`ε_guess` implies concrete `Game.IndistinguishableWithin` against `WithinROQueries` with sharp
concrete bound `q * ε_guess n ()`. -/
theorem indistinguishableWithin_roKDF_of_guessWithin {S X T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Nonempty (S n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    (sample : ∀ n, PMF (S n)) (info : ∀ n, S n → X n) {ε_guess : ℕ → Unit → ℝ≥0}
    (hguess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary X S) n => guessOutput (sample n) (info n) (A n))
      (fun (_ : ℕ) (_ : Unit) (_ : GuessFamilyAdversary X S) => True) ε_guess) :
    Game.IndistinguishableWithin
      (fun (D : ∀ m, RODistinguisher (X m) (S m) (T m)) n => roRealOutput (sample n) (info n) (D n))
      (fun (D : ∀ m, RODistinguisher (X m) (S m) (T m)) n =>
        roIdealOutput (sample n) (info n) (D n))
      WithinROQueries (fun n q => q * ε_guess n ()) := by
  intro n q D hq
  refine (roAdvantage_le_mul_guessAdvantage (sample n) (info n) hq).trans ?_
  exact mul_le_mul_of_nonneg_left
    (hguess n () (fun m => roToGuess q (D m)) trivial) zero_le

/-- Concrete `(q, q / |S n|)` random-oracle KDF bound for a uniform secret with constant side
information. -/
theorem indistinguishableWithin_roKDF_uniform_const {S X T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Nonempty (S n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] (x₀ : ∀ n, X n) :
    Game.IndistinguishableWithin
      (fun (D : ∀ m, RODistinguisher (X m) (S m) (T m)) n =>
        roRealOutput (uniformOfFintype (S n)) (fun _ => x₀ n) (D n))
      (fun (D : ∀ m, RODistinguisher (X m) (S m) (T m)) n =>
        roIdealOutput (uniformOfFintype (S n)) (fun _ => x₀ n) (D n))
      WithinROQueries (fun n q => q * (Fintype.card (S n) : ℝ≥0)⁻¹) :=
  indistinguishableWithin_roKDF_of_guessWithin _ _ (succWithin_guessOutput_uniform_const x₀)

/-- Concrete `(q, q / |Y n|)` random-oracle KDF bound for Attack Game 11.3 (independent uniform
hidden component `Y n` alongside leaked `x ← p n`). -/
theorem indistinguishableWithin_roKDF_prod_fst {X Y T : ℕ → Type}
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] (p : ∀ n, PMF (X n)) :
    Game.IndistinguishableWithin
      (fun (D : ∀ m, RODistinguisher (X m) (X m × Y m) (T m)) n =>
        roRealOutput ((p n).bind fun x => (uniformOfFintype (Y n)).map (x, ·)) Prod.fst (D n))
      (fun (D : ∀ m, RODistinguisher (X m) (X m × Y m) (T m)) n =>
        roIdealOutput ((p n).bind fun x => (uniformOfFintype (Y n)).map (x, ·)) Prod.fst (D n))
      WithinROQueries (fun n q => q * (Fintype.card (Y n) : ℝ≥0)⁻¹) :=
  indistinguishableWithin_roKDF_of_guessWithin _ _ (succWithin_guessOutput_prod_fst p)

/-- Concrete `(q, q / 2 ^ m n)` random-oracle KDF bound when `k n` prefix bits of a uniform
`(k n + m n)`-bit secret are leaked. -/
theorem indistinguishableWithin_roKDF_bitString_take {T : ℕ → Type}
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] (k m : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun (D : ∀ r, RODistinguisher (BitString (k r)) (BitString (k r + m r)) (T r)) n =>
        roRealOutput (uniformOfFintype (BitString (k n + m n)))
          (Fin.take (k n) (Nat.le_add_right (k n) (m n))) (D n))
      (fun (D : ∀ r, RODistinguisher (BitString (k r)) (BitString (k r + m r)) (T r)) n =>
        roIdealOutput (uniformOfFintype (BitString (k n + m n)))
          (Fin.take (k n) (Nat.le_add_right (k n) (m n))) (D n))
      WithinROQueries (fun n q => q * (1 / 2 ^ m n)) :=
  indistinguishableWithin_roKDF_of_guessWithin _ _ (succWithin_guessOutput_bitString_take k m)

end RandomOracleConcrete

/-! ### Section 4: Computational `(t, q, ε)` random-oracle KDF (Theorem 8.10) -/

section ComputationalROConcrete

/-- Concrete scalar halting-time predicate for a `GuessFamilyAdversary X S`: at parameter `n`, one
uniform halting fair-coin machine reads `(1ⁿ, encX n x)` and writes `encS n s` in at most `t` steps
whenever `(encX n x).length ≤ maxLen n`. -/
@[expose] def WithinGuessTimeUpTo {X S : ℕ → Type}
    (encX : ∀ n, X n ↪ List Bool) (encS : ∀ n, S n ↪ List Bool)
    (maxLen : ℕ → ℕ) (n t : ℕ) (A : GuessFamilyAdversary X S) : Prop :=
  ∃ T : ℕ → ℕ → ℕ,
    (∀ m ≤ maxLen n, T n m ≤ t) ∧
    ComputesInTimeOn (encSigma encUnary encX) encBits
      (fun p => T p.1 (encX p.1 p.2).length) (fun p => encS p.1 <$> A p.1 p.2)

/-- Concrete profile-indexed halting-time predicate for a `GuessFamilyAdversary X S`: one uniform
halting fair-coin machine realizes `A` in `T L` steps on every encoded `(1ⁿ, encX n x)` input of
total length `L`. -/
@[expose] def WithinGuessTime {X S : ℕ → Type}
    (encX : ∀ n, X n ↪ List Bool) (encS : ∀ n, S n ↪ List Bool)
    (_n : ℕ) (T : ℕ → ℕ) (A : GuessFamilyAdversary X S) : Prop :=
  ComputesInTimeOn (encSigma encUnary encX) encBits
    (fun p => T (encSigma encUnary encX p).length) (fun p => encS p.1 <$> A p.1 p.2)

/-- Extract an explicit polynomially bounded halting schedule witnessing `WithinGuessTimeUpTo` for
the elementary lazy-simulation singleton guesser `lazyROToGuess`. -/
theorem exists_withinGuessTimeUpTo_lazyROToGuess {X S T : ℕ → Type}
    {encX : ∀ n, X n ↪ List Bool} {encS : ∀ n, S n ↪ List Bool}
    {width Q : ℕ → ℕ} {defaultS : ∀ n, S n}
    {decS : ∀ n, List Bool → Option (S n)} {encT : ∀ n, T n ↪ List Bool}
    {sampleT : ∀ n, ProbComp (T n)}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hdefault : ComputableInPolyTime (fun n => encS n (defaultS n)) encUnary encBits)
    (hdecS : ∀ n w s, decS n w = some s ↔ encS n s = w)
    (hisSome : ComputableInPolyTime (fun p : ℕ × List Bool => (decS p.1 p.2).isSome)
      (encProd encUnary encBits) encBool)
    (hsampleT : IsPPTOn encUnary encBits fun n => encT n <$> sampleT n)
    {D : WordRODistinguisher X} (hD : D.IsPPT encX) (maxLen : ℕ → ℕ) :
    ∃ T_red : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_red) ∧
      ∀ n, WithinGuessTimeUpTo encX encS maxLen n (T_red n (maxLen n))
        (lazyROToGuess width Q defaultS decS encT sampleT D) := by
  have hppt := isPPT_lazyROToGuess hwidth hQ hdefault hdecS hisSome hsampleT hD
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hppt
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  let T_red : ℕ → ℕ → ℕ := fun n m => c * (2 * n + m + 2) ^ d
  have hTpb : PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_red) := by
    refine PolyBounded.of_forall_le (c * 2 ^ d) d fun ⟨n, m⟩ => ?_
    dsimp only [Function.uncurry, T_red]
    calc c * (2 * n + m + 2) ^ d
        ≤ c * (2 * (n + m + 1)) ^ d :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
      _ = c * 2 ^ d * (n + m + 1) ^ d := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have hcompT : ComputesInTimeOn (encSigma encUnary encX) encBits
      (fun p => T_red p.1 (encX p.1 p.2).length)
      (fun p => encS p.1 <$> lazyROToGuess width Q defaultS decS encT sampleT D p.1 p.2) := by
    refine hcomp.mono fun p => (hle p).trans ?_
    have hlen : (encSigma encUnary encX p).length + 1 = 2 * p.1 + (encX p.1 p.2).length + 2 := by
      rw [length_encSigma, encUnary_apply, List.length_replicate]
      omega
    simp only [T_red, hlen, le_rfl]
  refine ⟨T_red, hTpb, fun n => ⟨T_red, fun m hm => ?_, hcompT⟩⟩
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)

/-- **Concrete `(t, q, ε)` computational Theorem 8.10 bound** ([BonehShoup2023], §8.10.2,
pp. 331–332): given concrete `Game.SuccWithin` guessing hardness against `WithinGuessTimeUpTo`,
every strict oracle-PPT `WordRODistinguisher` `D` with unary-computable query schedule `Q` admits
an explicit polynomially bounded halting schedule `T_red` for `lazyROToGuess` such that its
random-oracle KDF distinguishing advantage is at most
`Q n * ε_guess n (T_red n (maxLen n)) + Q n / 2 ^ width n + (Q n + 1) * εT n`. -/
theorem roAdvantage_le_of_guessSuccWithin_upTo {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {encX : ∀ n, X n ↪ List Bool} {encS : ∀ n, S n ↪ List Bool}
    {width Q : ℕ → ℕ} {defaultS : ∀ n, S n}
    {decS : ∀ n, List Bool → Option (S n)} {encT : ∀ n, T n ↪ List Bool}
    {sampleT : ∀ n, ProbComp (T n)} {sample : ∀ n, PMF (S n)} {info : ∀ n, S n → X n}
    {maxLen : ℕ → ℕ} {ε_guess : ℕ → ℕ → ℝ≥0} {εT : ℕ → ℝ≥0}
    (hguess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary X S) n => guessOutput (sample n) (info n) (A n))
      (WithinGuessTimeUpTo encX encS maxLen) ε_guess)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hdefault : ComputableInPolyTime (fun n => encS n (defaultS n)) encUnary encBits)
    (hdecS : ∀ n w s, decS n w = some s ↔ encS n s = w)
    (hisSome : ComputableInPolyTime (fun p : ℕ × List Bool => (decS p.1 p.2).isSome)
      (encProd encUnary encBits) encBool)
    (hsampleT : IsPPTOn encUnary encBits fun n => encT n <$> sampleT n)
    (hcloseT : ∀ n, CloseTo (uniformOfFintype (T n)) (ProbComp.eval (sampleT n)) (εT n))
    {D : WordRODistinguisher X} (hD : D.IsPPT encX)
    (hDQ : ∀ n, ∀ s ∈ (sample n).support, ∀ t ∈ (ProbComp.eval (sampleT n)).support,
      (D n (info n s) (encT n t)).IsQueryBounded (Q n)) :
    ∃ T_red : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_red) ∧
      ∀ n, roAdvantage (sample n) (info n) (toRODistinguisher decS encT D n) ≤
        Q n * ε_guess n (T_red n (maxLen n)) + Q n / 2 ^ width n + (Q n + 1 : ℕ) * εT n := by
  obtain ⟨T_red, hTpb, hTwithin⟩ := exists_withinGuessTimeUpTo_lazyROToGuess
    hwidth hQ hdefault hdecS hisSome hsampleT hD maxLen
  refine ⟨T_red, hTpb, fun n => ?_⟩
  refine (roAdvantage_toRODistinguisher_le_mul_guessAdvantage_add hdecS width Q defaultS encT
    sampleT sample info D n (hcloseT n) (hDQ n)).trans ?_
  have hg := hguess n (T_red n (maxLen n))
    (lazyROToGuess width Q defaultS decS encT sampleT D) (hTwithin n)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg zero_le) le_rfl) le_rfl

/-- Recover asymptotic `SecretGuessHard` from scalar concrete `WithinGuessTimeUpTo` hardness along
any polynomially bounded `maxLen`. -/
theorem secretGuessHard_of_succWithin_upTo {X S : ℕ → Type} [∀ n, DecidableEq (S n)]
    {encX : ∀ n, X n ↪ List Bool} {encS : ∀ n, S n ↪ List Bool}
    {sample : ∀ n, PMF (S n)} {info : ∀ n, S n → X n}
    {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen) {ε : ℕ → ℕ → ℝ≥0}
    (hguess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary X S) n => guessOutput (sample n) (info n) (A n))
      (WithinGuessTimeUpTo encX encS maxLen) ε)
    (hneg : ∀ t : ℕ → ℕ, PolynomiallyBounded t → Negligible fun n => ε n (t n)) :
    SecretGuessHard encX encS sample info := by
  intro A hA
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  let T : ℕ → ℕ → ℕ := fun n m => c * (2 * n + m + 2) ^ d
  let B : ℕ → ℕ := fun n => c * (2 * n + maxLen n + 2) ^ d
  have hB : PolynomiallyBounded B :=
    (PolynomiallyBounded.const c).mul
      (((((PolynomiallyBounded.const 2).mul .id).add hmax).add (.const 2)).pow d)
  have hcompT : ComputesInTimeOn (encSigma encUnary encX) encBits
      (fun p => T p.1 (encX p.1 p.2).length) (fun p => encS p.1 <$> A p.1 p.2) := by
    refine hcomp.mono fun p => (hle p).trans ?_
    have hlen : (encSigma encUnary encX p).length + 1 = 2 * p.1 + (encX p.1 p.2).length + 2 := by
      rw [length_encSigma, encUnary_apply, List.length_replicate]
      omega
    simp only [T, hlen, le_rfl]
  refine negligible_of_le (hneg B hB) fun n => hguess n (B n) A ⟨T, fun m hm => ?_, hcompT⟩
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)

/-- Recover asymptotic `SecretGuessHard` from profile-indexed concrete `WithinGuessTime` hardness.
-/
theorem secretGuessHard_of_succWithin {X S : ℕ → Type} [∀ n, DecidableEq (S n)]
    {encX : ∀ n, X n ↪ List Bool} {encS : ∀ n, S n ↪ List Bool}
    {sample : ∀ n, PMF (S n)} {info : ∀ n, S n → X n} {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hguess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary X S) n => guessOutput (sample n) (info n) (A n))
      (WithinGuessTime encX encS) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T) :
    SecretGuessHard encX encS sample info := by
  intro A hA
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  let T : ℕ → ℕ := fun L => c * (L + 1) ^ d
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)
  exact negligible_of_le (hneg T hT) fun n => hguess n T A (hcomp.mono fun p => hle p)

/-- **Asymptotic Theorem 8.10 from concrete guessing hardness (`WithinGuessTimeUpTo`)**: recovers
negligible random-oracle KDF distinguishing advantage directly from concrete `Game.SuccWithin`
guessing security. -/
theorem negligible_roAdvantage_of_guessSuccWithin_upTo {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {encX : ∀ n, X n ↪ List Bool} {encS : ∀ n, S n ↪ List Bool}
    {decS : ∀ n, List Bool → Option (S n)} {defaultS : ∀ n, S n}
    {encT : ∀ n, T n ↪ List Bool} {sampleT : ∀ n, ProbComp (T n)}
    {sample : ∀ n, PMF (S n)} {info : ∀ n, S n → X n}
    {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen) {ε : ℕ → ℕ → ℝ≥0}
    (hguess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary X S) n => guessOutput (sample n) (info n) (A n))
      (WithinGuessTimeUpTo encX encS maxLen) ε)
    (hneg : ∀ t : ℕ → ℕ, PolynomiallyBounded t → Negligible fun n => ε n (t n))
    (hdecS : ∀ n w s, decS n w = some s ↔ encS n s = w)
    (hisSome : ComputableInPolyTime (fun p : ℕ × List Bool => (decS p.1 p.2).isSome)
      (encProd encUnary encBits) encBool)
    (hdefault : ComputableInPolyTime (fun n => encS n (defaultS n)) encUnary encBits)
    (hsampleT : IsPPTOn encUnary encBits fun n => encT n <$> sampleT n)
    (hcloseT : StatisticallyIndistinguishable (fun n => uniformOfFintype (T n))
      (fun n => ProbComp.eval (sampleT n)))
    (hinfo : ∃ c d, ∀ n, ∀ s ∈ (sample n).support,
      (encX n (info n s)).length ≤ c * (n + 1) ^ d)
    {D : WordRODistinguisher X} (hD : D.IsPPT encX) :
    Negligible fun n => roAdvantage (sample n) (info n) (toRODistinguisher decS encT D n) :=
  (secretGuessHard_of_succWithin_upTo hmax hguess hneg).negligible_roAdvantage
    hdecS hisSome hdefault hsampleT hcloseT hinfo hD

/-- **Asymptotic Theorem 8.10 over fixed-width bit strings from concrete guessing hardness**. -/
theorem negligible_roAdvantage_bitString_of_guessSuccWithin_upTo {X : ℕ → Type}
    {encX : ∀ n, X n ↪ List Bool} {secLen outLen : ℕ → ℕ}
    {sample : ∀ n, PMF (BitString (secLen n))} {info : ∀ n, BitString (secLen n) → X n}
    {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen) {ε : ℕ → ℕ → ℝ≥0}
    (hguess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary X (fun n => BitString (secLen n))) n =>
        guessOutput (sample n) (info n) (A n))
      (WithinGuessTimeUpTo encX (fun n => encBitString (secLen n)) maxLen) ε)
    (hneg : ∀ t : ℕ → ℕ, PolynomiallyBounded t → Negligible fun n => ε n (t n))
    (hsec : ComputableInPolyTime secLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hinfo : ∃ c d, ∀ n, ∀ s ∈ (sample n).support,
      (encX n (info n s)).length ≤ c * (n + 1) ^ d)
    {D : WordRODistinguisher X} (hD : D.IsPPT encX) :
    Negligible fun n =>
      roAdvantage (sample n) (info n) (toBitStringRODistinguisher secLen outLen D n) :=
  (secretGuessHard_of_succWithin_upTo hmax hguess hneg).negligible_roAdvantage_bitString
    hsec hout hinfo hD

end ComputationalROConcrete

end Cslib.Crypto.KeyDerivation

/-! ### Section 5: Group-family Leftover Hash Lemma KDF (`PrimeOrderGroupFamily.linearHashKDF`) -/

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Crypto
open scoped NNReal

/-- **Unconditional concrete Leftover Hash Lemma KDF bound for `linearHashKDF`** ([BonehShoup2023],
Section 8.10.4, Theorem 8.11, p. 334, and Section 11.5.2, p. 449): over `F.withSeed` and
`F.seededSetup`, every (even computationally unbounded) distinguisher has advantage at most
`NNReal.sqrt ((2 : ℝ≥0) ^ (msgLen n) / (qMin n : ℝ≥0)) / 2`. -/
theorem indistinguishableWithin_linearHashKDF (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (keyLen bound : F.Desc → ℕ) (msgLen qMin : ℕ → ℕ)
    (hq0 : ∀ n, 0 < qMin n)
    (hkey : ∀ n, ∀ d ∈ (setup n).support, keyLen d = msgLen n)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq : ∀ n, ∀ d ∈ (setup n).support, qMin n ≤ F.order d) :
    Game.IndistinguishableWithin
      (fun D n =>
        F.withSeed.kdfRealGame (F.seededSetup setup (F.linearHashSeedLen msgLen bound))
          (F.linearHashKDF keyLen bound) D n)
      (fun D n =>
        F.withSeed.kdfIdealGame (F.seededSetup setup (F.linearHashSeedLen msgLen bound))
          msgLen D n)
      (fun (_ : ℕ) (_ : Unit) (_ : F.withSeed.KDFDistinguisher) => True)
      (fun n _ => NNReal.sqrt ((2 : ℝ≥0) ^ (msgLen n) / (qMin n : ℝ≥0)) / 2) :=
  fun n _ D _ =>
    F.advantage_kdfGame_linearHashKDF_le setup keyLen bound msgLen D n (qMin n)
      (hq0 n) (hkey n) (hbound n) (hq n)

end Cslib.Crypto.PrimeOrderGroupFamily
