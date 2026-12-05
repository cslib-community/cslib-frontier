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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete security of key derivation

Instantiates `CslibFrontier.Crypto.Game.Concrete` across the key-derivation layers of
`CslibFrontier.Crypto.Computational.KeyDerivation`:

1. **Plain key derivation (`CslibFrontier.Crypto.Computational.KeyDerivation`)**:
   Concrete TM halting-time predicate `WithinKDFTimeUpTo` (scalar step budget up to an explicit
   encoded `(x, z)` length `maxLen n`), concrete ensemble transfer
   (`indistinguishableWithin_realEnsemble_of_kdfWithinUpTo`), and concrete side-information
   preprocessing (`indistinguishableWithin_comp_info_upTo`) with explicit deterministic TM
   overhead and support-length fit via `ComputableInPolyTime.polyBounded_length`. Because
   `WithinKDFTimeUpTo` bounds halting steps without bounding installed code size, asymptotic
   uniform strict-PPT preprocessing uses `KeyDerivation.Secure.comp_info` directly.
2. **Extractor / Leftover Hash Lemma KDF (`CslibFrontier.Probability.MinEntropy.LeftoverHash` and
   `CslibFrontier.Crypto.Computational.ElGamal.KDF`)**:
   Unconditional concrete `Game.IndistinguishableWithin` bounds for two-universal extraction from
   conditional `(k, ε)`-sources with side information
   (`indistinguishableWithin_extractorKDF`, `indistinguishableWithin_extractorKDF_of_logb_le`) and
   for `PrimeOrderGroupFamily.linearHashKDF` (`indistinguishableWithin_linearHashKDF`).
3. **Guessing and Random-Oracle KDF (`CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle`
   and `CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Computational`)**:
   * Concrete unconditional `Game.SuccWithin` bounds for singleton guessing (mass bound, uniform
     dictionary `1 / |S|`, independent-seed product distribution `1 / |Y|`, prefix leakage
     `1 / 2 ^ m`).
   * Concrete `(q, ε)` query-bounded `Game.IndistinguishableWithin` bounds for random-oracle KDF
     (`indistinguishableWithin_roKDF_of_guessWithin` yielding sharp `q * ε_guess`, plus direct
     instantiations for uniform dictionary, independent-seed product sources, and prefix leakage).
   * Computational lazy-wrapper corollary (`roAdvantage_lazyWrapper_cor` and
     `exists_roQueryBound`): derives a query schedule `Q` covering the supported `(info s, encT t)`
     word lengths and combines `roAdvantage_toRODistinguisher_le_mul_guessAdvantage_add` with
     `isPPT_lazyROToGuess`, accounting explicitly for the fair-coin index sampling loss
     `Q n / 2 ^ width n` and digest sampler distance `(Q n + 1) * εT n`.

## Main definitions

* `Cslib.Crypto.KeyDerivation.WithinKDFTimeUpTo`: concrete TM halting-time resource predicate for
  `KeyDerivation.Distinguisher`.
* `Cslib.Crypto.KeyDerivation.kdfCompInfoTimeBound`: explicit TM preprocessing step overhead for
  side-information postcomposition.
* `Cslib.Crypto.KeyDerivation.extractorSample`: joint `(side, input, seed)` law for a seeded
  two-universal extractor with public side information.
* `Cslib.Crypto.KeyDerivation.WithinROQueries`: concrete query-count resource predicate for
  random-oracle KDF distinguishers.

## Main results

* `Cslib.Crypto.KeyDerivation.indistinguishableWithin_realEnsemble_of_kdfWithinUpTo`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_comp_info_upTo`: plain KDF concrete bounds
  and preprocessing with game-support length fit.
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
* `Cslib.Crypto.KeyDerivation.exists_roQueryBound`,
  `Cslib.Crypto.KeyDerivation.roAdvantage_lazyWrapper_cor`: corollary of the lazy-simulation
  singleton-guessing reduction with explicit input-support length fit and fair-coin sampling
  losses.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.10.1 (Attack Game 8.3, pp. 325–326), Section 8.10.2 (pp. 331–332),
  Section 8.10.4 (Theorem 8.11, p. 334), and Section 11.5.2 (Definition 11.5, pp. 448–449).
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

/-- Explicit polynomial TM step overhead for preprocessing side information by a polynomial-time
map `f : X → X'`: adds `2 * c * (2 * n + maxLen + 2) ^ d + 4` to the adversary step budget `t`. -/
@[expose] def kdfCompInfoTimeBound (c d n maxLen t : ℕ) : ℕ :=
  2 * (c * (2 * n + maxLen + 2) ^ d) + t + 4

/-- Zero-overhead concrete transfer from typed `realGame`/`idealGame` security to word-level
`realEnsemble`/`idealEnsemble` distinguishing security (`Game.WithinTimeUpTo encBool maxLen`),
when `maxLen` covers all encoded pairs in `realEnsemble` and `idealEnsemble`. -/
theorem indistinguishableWithin_realEnsemble_of_kdfWithinUpTo
    {encX : X ↪ List Bool} {encZ : Z ↪ List Bool}
    {sample : ℕ → PMF S} {info : S → X} {derive : S → Z} {key : ℕ → PMF Z}
    {maxLen : ℕ → ℕ}
    (_hmax : ∀ n, ∀ s ∈ (sample n).support,
      (encProd encX encZ (info s, derive s)).length ≤ maxLen n ∧
      ∀ z ∈ (key n).support, (encProd encX encZ (info s, z)).length ≤ maxLen n)
    {ε : ℕ → ℕ → ℝ≥0}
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
  obtain ⟨cf, df, hfle⟩ := hf.polyBounded_length.exists_le
  let outLen : ℕ → ℕ := fun m => 2 * (cf * (m + 1) ^ df) + 1 + m
  refine ⟨outLen, (((PolynomiallyBounded.const 2).mul
      ((PolynomiallyBounded.const cf).mul ((PolynomiallyBounded.id.add (.const 1)).pow df))).add
      (.const 1)).add .id, fun a b hab => ?_, fun p => ?_⟩
  · have hpow := Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) df)
    dsimp only [outLen]
    omega
  · have hfx : (encX' (f p.1)).length ≤ cf * ((encX p.1).length + 1) ^ df := hfle p.1
    have h1 : (encX p.1).length ≤ (encProd encX encZ p).length := by
      rw [length_encProd]
      omega
    have h2 : (encZ p.2).length ≤ (encProd encX encZ p).length := by
      rw [length_encProd]
      omega
    have hpow := Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) df)
    rw [length_encProd]
    dsimp only [outLen]
    omega

/-- **Concrete side-information preprocessing**: if `(sample, info, derive)` is concretely
`(WithinKDFTimeUpTo encX encZ maxLen, ε)`-secure with `maxLen` covering every encoded pair on the
supports of `realGame` and `idealGame`, and `f : X → X'` is computable in polynomial time, then
there exist deterministic overhead parameters `(c, d)` and a polynomially bounded encoded-pair
length map `outLen` (depending only on `f`) such that `outLen (maxLen n)` covers all preprocessed
game supports and `(sample, f ∘ info, derive)` is concretely `Game.IndistinguishableWithin` at
error `ε n (kdfCompInfoTimeBound c d n (maxLen n) t)`.
Note: `WithinKDFTimeUpTo` bounds halting steps without bounding installed code size; for asymptotic
uniform PPT preprocessing use `KeyDerivation.Secure.comp_info`. -/
theorem indistinguishableWithin_comp_info_upTo {X' : Type}
    {encX : X ↪ List Bool} {encX' : X' ↪ List Bool} {encZ : Z ↪ List Bool}
    {sample : ℕ → PMF S} {info : S → X} {derive : S → Z} {key : ℕ → PMF Z}
    {maxLen : ℕ → ℕ}
    (hmax : ∀ n, ∀ s ∈ (sample n).support,
      (encProd encX encZ (info s, derive s)).length ≤ maxLen n ∧
      ∀ z ∈ (key n).support, (encProd encX encZ (info s, z)).length ≤ maxLen n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hKDF : Game.IndistinguishableWithin (realGame sample info derive) (idealGame sample info key)
      (WithinKDFTimeUpTo encX encZ maxLen) ε)
    {f : X → X'} (hf : ComputableInPolyTime f encX encX') :
    ∃ (c d : ℕ) (outLen : ℕ → ℕ), PolynomiallyBounded outLen ∧
      (∀ n, ∀ s ∈ (sample n).support,
        (encProd encX' encZ ((f ∘ info) s, derive s)).length ≤ outLen (maxLen n) ∧
        ∀ z ∈ (key n).support,
          (encProd encX' encZ ((f ∘ info) s, z)).length ≤ outLen (maxLen n)) ∧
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
  refine ⟨c, d, outLen, houtPb, fun n s hs => ⟨?_, fun z hz => ?_⟩,
      fun n t D' ⟨T', hT'le, hT'⟩ => ?_⟩
  · exact (hlenOut (info s, derive s)).trans (houtMono (hmax n s hs).1)
  · exact (hlenOut (info s, z)).trans (houtMono ((hmax n s hs).2 z hz))
  · have hD : WithinKDFTimeUpTo encX encZ maxLen n (kdfCompInfoTimeBound c d n (maxLen n) t)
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

/-- **Concrete product-source guessing bound**: an independent uniform `Y n` component paired
with leaked `x ← p n` has unconditional concrete guessing bound `(Fintype.card (Y n) : ℝ≥0)⁻¹`.
This applies to the independent-seed product distribution without proving the computational
Attack Game 11.3 KDF security statement. -/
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

/-- Concrete `(q, q / |Y n|)` random-oracle KDF bound for an independent uniform hidden component
`Y n` alongside leaked `x ← p n` (applies to the product source distribution without proving the
computational Attack Game 11.3 KDF statement). -/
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

/-! ### Section 4: Lazy-wrapper random-oracle KDF corollary (`ComputationalROConcrete`) -/

section ComputationalROConcrete

/-- Derive a unary polynomial-time computable query schedule `Q : ℕ → ℕ` bounding `D n (info n s)
(encT n t)` across all supported secrets `s ∈ (sample n).support` and sampled digests
`t ∈ (ProbComp.eval (sampleT n)).support`, using explicit polynomial-time encoded-length caps
`maxX` and `maxT`. -/
theorem exists_roQueryBound {X S T : ℕ → Type}
    {encX : ∀ n, X n ↪ List Bool} {encT : ∀ n, T n ↪ List Bool}
    {sampleT : ∀ n, ProbComp (T n)} {sample : ∀ n, PMF (S n)} {info : ∀ n, S n → X n}
    {maxX maxT : ℕ → ℕ}
    (hmaxX : ComputableInPolyTime maxX encUnary encUnary)
    (hmaxT : ComputableInPolyTime maxT encUnary encUnary)
    (hinfo : ∀ n, ∀ s ∈ (sample n).support, (encX n (info n s)).length ≤ maxX n)
    (hT : ∀ n, ∀ t ∈ (ProbComp.eval (sampleT n)).support, (encT n t).length ≤ maxT n)
    {D : WordRODistinguisher X} (hD : D.IsPPT encX) :
    ∃ Q : ℕ → ℕ, ComputableInPolyTime Q encUnary encUnary ∧
      ∀ n, ∀ s ∈ (sample n).support, ∀ t ∈ (ProbComp.eval (sampleT n)).support,
        (D n (info n s) (encT n t)).IsQueryBounded (Q n) := by
  obtain ⟨cD, dD, hbounds⟩ := hD.query_bounds
  let Q : ℕ → ℕ := fun n => cD * (2 * n + 2 * maxX n + maxT n + 3) ^ dD
  refine ⟨Q, by dsimp only [Q]; fun_prop, fun n s hs t ht => ?_⟩
  refine (hbounds ⟨n, info n s, encT n t⟩).1.mono ?_
  have his := hinfo n s hs
  have hlt := hT n t ht
  have hlen : (encWordROInput encX ⟨n, info n s, encT n t⟩).length ≤
      2 * n + 2 * maxX n + maxT n + 2 := by
    simp only [encWordROInput_apply]
    enc_len
  exact Nat.mul_le_mul_left cD (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) dD)

/-- **Concrete lazy-wrapper random-oracle KDF corollary**: packages
`roAdvantage_toRODistinguisher_le_mul_guessAdvantage_add` and `isPPT_lazyROToGuess` for a
distinguisher `D : WordRODistinguisher X` with a certified query schedule `Q` covering all
supported `(info s, encT t)` inputs. Explicitly bounds the distinguishing advantage by `Q n` times
the singleton-guessing advantage of the certified wrapper `lazyROToGuess`, plus the fair-coin index
sampling loss `Q n / 2 ^ width n` and digest-sampler distance `(Q n + 1) * εT n`. This is a
corollary of the existing lazy-wrapper reduction (assuming a singleton guessing bound on
`lazyROToGuess`), rather than a concrete-resource form of [BonehShoup2023] Theorem 8.10. -/
theorem roAdvantage_lazyWrapper_cor {X S T : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    {encX : ∀ n, X n ↪ List Bool} {encS : ∀ n, S n ↪ List Bool}
    {width Q : ℕ → ℕ} {defaultS : ∀ n, S n}
    {decS : ∀ n, List Bool → Option (S n)} {encT : ∀ n, T n ↪ List Bool}
    {sampleT : ∀ n, ProbComp (T n)} {sample : ∀ n, PMF (S n)} {info : ∀ n, S n → X n}
    {εT : ℕ → ℝ≥0}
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
    (lazyROToGuess width Q defaultS decS encT sampleT D).IsPPT encX encS ∧
      ∀ n, roAdvantage (sample n) (info n) (toRODistinguisher decS encT D n) ≤
        Q n * guessAdvantage (sample n) (info n)
            (lazyROToGuess width Q defaultS decS encT sampleT D n) +
          Q n / 2 ^ width n + (Q n + 1 : ℕ) * εT n :=
  ⟨isPPT_lazyROToGuess hwidth hQ hdefault hdecS hisSome hsampleT hD, fun n =>
    roAdvantage_toRODistinguisher_le_mul_guessAdvantage_add hdecS width Q defaultS encT
      sampleT sample info D n (hcloseT n) (hDQ n)⟩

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
