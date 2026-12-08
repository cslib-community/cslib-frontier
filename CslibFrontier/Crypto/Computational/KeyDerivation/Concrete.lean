/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle
public import CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Computational
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.MinEntropy.LeftoverHash

/-!
# Concrete bounds and conditional transfer steps for key derivation

Instantiates `CslibFrontier.Crypto.Game.Concrete` for plain key derivation, Leftover Hash Lemma
extractors, and singleton guessing sources (`#4088`). Query-bounded random-oracle KDF
distinguishing predicates and reductions are omitted here so they stay solely in `#11218`'s
random-oracle concrete module without overlap.

1. **Plain key derivation conditional transfer steps (`Cslib.Crypto.KeyDerivation`)**:
   `indistinguishableWithin_realEnsemble_of_reduction` and
   `indistinguishableWithin_comp_info_of_reduction` are **conditional reduction step helpers**
   (`#5293`) parameterized over arbitrary caller-supplied resource predicates. Because
   `Game.IndistinguishableWithin` quantifies over a fresh distinguisher at each security parameter
   `n` and budget `r`, any computational instantiation of those `Within` predicates must bound
   encoded machine description size (control-state count, work-tape count, and transition-table
   size, not merely halting steps; `#5285`). For uniform strict-PPT asymptotic preprocessing, use
   `KeyDerivation.Secure.comp_info`.
2. **Extractor / Leftover Hash Lemma KDF (`CslibFrontier.Probability.MinEntropy.LeftoverHash`)**:
   Unconditional concrete `Game.IndistinguishableWithin` bounds for two-universal extraction from
   conditional `(k, δ)`-sources with side information (`indistinguishableWithin_extractorKDF`,
   `indistinguishableWithin_extractorKDF_of_logb_le`).
3. **Unconditional singleton guessing bounds**:
   Concrete `Game.SuccWithin` bounds for uniform dictionary (`1 / |S n|`), independent-seed product
   distributions (`1 / |Y n|`), and prefix leakage (`1 / 2 ^ m n`).

## Main definitions

* `Cslib.Crypto.KeyDerivation.extractorSample`: joint `(side, input, seed)` law for a seeded
  two-universal extractor with public side information.

## Main results

* `Cslib.Crypto.KeyDerivation.indistinguishableWithin_extractorKDF`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_extractorKDF_of_logb_le`: unconditional
  Leftover Hash Lemma extractor KDF concrete bounds.
* `Cslib.Crypto.KeyDerivation.succWithin_guessOutput_uniform_const`,
  `Cslib.Crypto.KeyDerivation.succWithin_guessOutput_prod_fst`,
  `Cslib.Crypto.KeyDerivation.succWithin_guessOutput_bitString_take`: unconditional singleton
  guessing concrete bounds.

## Conditional reduction steps

* `Cslib.Crypto.KeyDerivation.indistinguishableWithin_realEnsemble_of_reduction`,
  `Cslib.Crypto.KeyDerivation.indistinguishableWithin_comp_info_of_reduction`: Rule-2 conditional
  `Game.IndistinguishableWithin` transfer steps for plain KDF ensembles and side-information
  postcomposition (`#4088`, `#5285`, `#5293`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.10.1 (Attack Game 8.3, pp. 325–326) and Section 8.10.4 (Theorem 8.11, p. 334).
* [S. Vadhan, *Pseudorandomness*][Vadhan2012], Chapter 6.
-/

public section

namespace Cslib.Crypto.KeyDerivation

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Cslib.Probability.PMF
open scoped NNReal

/-! ### Section 1: Plain key derivation conditional transfer steps -/

section PlainKDF

variable {S X Z : Type}

/-- Conditional reduction step helper lifting typed `realGame`/`idealGame` concrete security to
word-level `realEnsemble`/`idealEnsemble` distinguishing security, **not** a standalone concrete
computational security endpoint (`#4088`, `#5293`): assumes `hMap` embeds each `WithinWord`-bounded
word distinguisher into `WithinKDF` via `encProd encX encZ`. Any computational instantiation of
`WithinWord` and `WithinKDF` must bound encoded machine description size (`#5285`). -/
theorem indistinguishableWithin_realEnsemble_of_reduction {WordRes KDFRes : Type*}
    {encX : X ↪ List Bool} {encZ : Z ↪ List Bool}
    {sample : ℕ → PMF S} {info : S → X} {derive : S → Z} {key : ℕ → PMF Z}
    {WithinWord : ℕ → WordRes → (ℕ → List Bool → ProbComp Bool) → Prop}
    {WithinKDF : ℕ → KDFRes → Distinguisher X Z → Prop}
    {mapRes : ℕ → WordRes → KDFRes} {ε : ℕ → KDFRes → ℝ≥0}
    (hKDF : Game.IndistinguishableWithin (realGame sample info derive) (idealGame sample info key)
      WithinKDF ε)
    (hMap : ∀ n r W, WithinWord n r W →
      WithinKDF n (mapRes n r) fun n' x z => W n' (encProd encX encZ (x, z))) :
    Game.IndistinguishableWithin
      (fun W n => distinguishingGame (realEnsemble encX encZ sample info derive n) (W n))
      (fun W n => distinguishingGame (idealEnsemble encX encZ sample info key n) (W n))
      WithinWord (fun n r => ε n (mapRes n r)) := by
  intro n r W hW
  simpa only [distinguishingGame_realEnsemble, distinguishingGame_idealEnsemble] using
    hKDF n (mapRes n r) _ (hMap n r W hW)

/-- Conditional reduction step helper for side-information postcomposition `f ∘ info`, **not** a
standalone concrete computational security endpoint (`#4088`, `#5293`): assumes `hMap` maps each
`WithinOut`-bounded distinguisher `D'` into `WithinIn` upon precomposing its side-information input
with `f`. Any computational instantiation of `WithinOut` and `WithinIn` must bound encoded machine
description size (`#5285`). -/
theorem indistinguishableWithin_comp_info_of_reduction {X' : Type} {OutRes InRes : Type*}
    {sample : ℕ → PMF S} {info : S → X} {derive : S → Z} {key : ℕ → PMF Z}
    {f : X → X'}
    {WithinOut : ℕ → OutRes → Distinguisher X' Z → Prop}
    {WithinIn : ℕ → InRes → Distinguisher X Z → Prop}
    {mapRes : ℕ → OutRes → InRes} {ε : ℕ → InRes → ℝ≥0}
    (hKDF : Game.IndistinguishableWithin (realGame sample info derive) (idealGame sample info key)
      WithinIn ε)
    (hMap : ∀ n r D', WithinOut n r D' → WithinIn n (mapRes n r) fun n' x z => D' n' (f x) z) :
    Game.IndistinguishableWithin (realGame sample (f ∘ info) derive)
      (idealGame sample (f ∘ info) key) WithinOut (fun n r => ε n (mapRes n r)) :=
  fun n r D' hD' => hKDF n (mapRes n r) (fun n' x z => D' n' (f x) z) (hMap n r D' hD')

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

private lemma advantage_extractorSample_le {Side Input Seed Output : Type}
    [Fintype Seed] [Fintype Output] [Nonempty Output]
    (side : PMF Side) (source : Side → PMF Input) (seed : PMF Seed)
    (hash : Seed → Input → Output) (D : Side × Seed → Output → ProbComp Bool) (b : ℝ≥0)
    (hpoint : ∀ info ∈ side.support,
      dist (seededHash seed (source info) hash)
        (seed.bind fun s => (uniformOfFintype Output).map (s, ·)) ≤ b) :
    Game.advantage
      (realOutput (extractorSample side source seed) (fun p => (p.1.1, p.2))
        (fun p => hash p.2 p.1.2) fun x z => ProbComp.eval (D x z))
      (idealOutput (extractorSample side source seed) (fun p => (p.1.1, p.2))
        (uniformOfFintype Output) fun x z => ProbComp.eval (D x z)) ≤ b := by
  have hreal :
      realOutput (extractorSample side source seed) (fun p => (p.1.1, p.2))
        (fun p => hash p.2 p.1.2) (fun x z => ProbComp.eval (D x z)) =
      side.bind fun info => (seededHash seed (source info) hash).bind fun q =>
        ProbComp.eval (D (info, q.1) q.2) := by
    simp only [realOutput, extractorSample, seededHash_eq_bind, pmf_norm]
  have hideal :
      idealOutput (extractorSample side source seed) (fun p => (p.1.1, p.2))
        (uniformOfFintype Output) (fun x z => ProbComp.eval (D x z)) =
      side.bind fun info =>
        (seed.bind fun s => (uniformOfFintype Output).map (s, ·)).bind fun q =>
          ProbComp.eval (D (info, q.1) q.2) := by
    simp only [idealOutput, extractorSample, pmf_norm, PMF.bind_const]
  rw [hreal, hideal]
  refine Game.advantage_bind_le_of_support side _ _ fun info hinfo => ?_
  rw [Game.advantage_eq_nnDist, ← NNReal.coe_le_coe, coe_nnDist]
  exact (Probability.PMF.dist_bind_le _ _ _).trans (hpoint info hinfo)

/-- **Concrete Leftover Hash Lemma KDF bound for `(k, δ)`-sources with side information**
([BonehShoup2023], §8.10.4; [Vadhan2012], Ch. 6): hashing a conditional `(k n, δ n)`-source with an
independent two-universal family `hash` yields unconditional concrete `Game.IndistinguishableWithin`
security with error `δ n + Real.toNNReal (Real.sqrt (Fintype.card Output * 2 ^ (-k n)) / 2)`
against all (even computationally unbounded) distinguishers. -/
theorem indistinguishableWithin_extractorKDF
    {Side Input Seed Output : Type}
    [Fintype Input] [Finite Seed] [Fintype Output] [Nonempty Output]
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
  have := Fintype.ofFinite Seed
  intro n _ D _
  refine advantage_extractorSample_le (side n) (source n) (seed n) hash (D n) _ fun info hinfo => ?_
  have hnn : 0 ≤ Real.sqrt ((Fintype.card Output : ℝ) * 2 ^ (-k n)) / 2 := by positivity
  rw [NNReal.coe_add, Real.coe_toNNReal _ hnn]
  exact (hhash n).leftover_hash_of_isSource (hsource n info hinfo)

/-- **Entropy-loss form of concrete Leftover Hash Lemma KDF**: when every conditional source is a
`(k n, δ n)`-source with `log₂ |Output| + 2 log₂ (η n)⁻¹ ≤ k n`, the unconditional concrete KDF
advantage is at most `δ n + η n / 2`, reusing `IsTwoUniversal.leftover_hash_of_isSource_of_logb_le`.
-/
theorem indistinguishableWithin_extractorKDF_of_logb_le
    {Side Input Seed Output : Type}
    [Fintype Input] [Finite Seed] [Fintype Output] [Nonempty Output]
    (side : ℕ → PMF Side) (source : ℕ → Side → PMF Input) (seed : ℕ → PMF Seed)
    (hash : Seed → Input → Output) (hhash : ∀ n, IsTwoUniversal (seed n) hash)
    (k : ℕ → ℝ) (δ η : ℕ → ℝ≥0) (hη : ∀ n, 0 < η n)
    (hsource : ∀ n, ∀ info ∈ (side n).support, PMF.IsSource (source n info) (k n) (δ n))
    (hk : ∀ n, Real.logb 2 (Fintype.card Output) + 2 * Real.logb 2 (η n : ℝ)⁻¹ ≤ k n) :
    Game.IndistinguishableWithin
      (realGame (fun n => extractorSample (side n) (source n) (seed n))
        (fun ((info, _), s) => (info, s)) (fun ((_, x), s) => hash s x))
      (idealGame (fun n => extractorSample (side n) (source n) (seed n))
        (fun ((info, _), s) => (info, s)) (fun _ => uniformOfFintype Output))
      (fun (_ : ℕ) (_ : Unit) (_ : Distinguisher (Side × Seed) Output) => True)
      (fun n _ => δ n + η n / 2) := by
  have := Fintype.ofFinite Seed
  intro n _ D _
  refine advantage_extractorSample_le (side n) (source n) (seed n) hash (D n) _ fun info hinfo => ?_
  push_cast
  exact (hhash n).leftover_hash_of_isSource_of_logb_le (hsource n info hinfo)
    (NNReal.coe_pos.mpr (hη n)) (hk n)

end ExtractorKDF

/-! ### Section 3: Unconditional singleton guessing bounds -/

section Guessing

/-- **Concrete §8.10.1 first example**: uniform secret over `S n` with constant side information
`x₀ n` has unconditional concrete guessing bound `(Fintype.card (S n) : ℝ≥0)⁻¹`. -/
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

end Guessing

end Cslib.Crypto.KeyDerivation
