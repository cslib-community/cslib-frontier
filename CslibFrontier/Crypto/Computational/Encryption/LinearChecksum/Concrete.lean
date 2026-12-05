/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.LinearChecksum
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete Ciphertext-Integrity Attacks on Linear-Checksum Stream Ciphers

Packages Boneh–Shoup Attack 3 on WEP (`LinearChecksum.lean`, [BonehShoup2023], Section 9.10) as
finite-budget `Game.SuccWithin` refutations for `prfChecksumCipher` over `Game.WithinQueries`
(`q ≥ 1`) and arbitrary resource predicates admitting `prfChecksumCIAdversary`.

## Main results

* `Cslib.Crypto.isQueryBounded_prfChecksumCIAdversary`: `prfChecksumCIAdversary` issues at most one
  oracle query.
* `Cslib.Crypto.succProbability_ciOneTimeGame_prfChecksumCipher_eq_one`,
  `Cslib.Crypto.succProbability_ciGame_prfChecksumCipher_eq_one`: exact success probability `1`
  against `prfChecksumCipher` for every linear checksum and `1 ≤ n`.
* `Cslib.Crypto.not_succWithin_ciOneTimeGame_prfChecksumCipher`,
  `Cslib.Crypto.not_succWithin_ciGame_prfChecksumCipher`: unconditional concrete `Game.SuccWithin`
  refutations over arbitrary `{Within}` admitting `prfChecksumCIAdversary` below `ε = 1`.
* `Cslib.Crypto.not_succWithin_ciOneTimeGame_withinQueries_prfChecksumCipher`,
  `Cslib.Crypto.not_succWithin_ciGame_withinQueries_prfChecksumCipher`: explicit `WithinQueries`
  refutations for any query budget `1 ≤ q`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 9.10, Attack 3 (printed pp. 390–391).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- `prfChecksumCIAdversary csLen L n aux` makes at most `1` encryption-oracle query. -/
theorem isQueryBounded_prfChecksumCIAdversary (csLen : ℕ → ℕ) (L : List Bool → List Bool)
    (n : ℕ) (aux : List Bool) :
    (prfChecksumCIAdversary csLen L n aux).IsQueryBounded 1 := by
  unfold prfChecksumCIAdversary SymmetricCipher.maulCIAdversary
  dsimp only [ProbOracleComp.IsQueryBounded]
  rw [show (1 : ℕ) = 1 + 0 from rfl]
  refine OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ 0
  rw [OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- `prfChecksumCIAdversary csLen L` satisfies `Game.WithinQueries n q` for every `1 ≤ q`. -/
theorem withinQueries_prfChecksumCIAdversary (csLen : ℕ → ℕ) (L : List Bool → List Bool)
    {n q : ℕ} (hq : 1 ≤ q) :
    Game.WithinQueries n q (prfChecksumCIAdversary csLen L) :=
  (isQueryBounded_prfChecksumCIAdversary csLen L n []).mono hq

/-- `prfChecksumCIAdversary` wins `ciOneTimeGame` against `prfChecksumCipher` with exact
probability `1` for every linear checksum and every `1 ≤ n`. -/
theorem succProbability_ciOneTimeGame_prfChecksumCipher_eq_one
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (checksum : List Bool → List Bool)
    (hcsPoly : ComputableInPolyTime checksum encBits encBits)
    (csLen : ℕ → ℕ) (hcsLenPoly : ComputableInPolyTime csLen encUnary encUnary)
    (hcsLen : ∀ m, (checksum m).length = csLen m.length)
    (L : List Bool → List Bool)
    (hlinear : ∀ m d, m.length = d.length →
      checksum (List.zipWith xor m d) = List.zipWith xor (checksum m) (L d))
    {n : ℕ} (hn : 1 ≤ n) :
    Game.succProbability (ProbComp.eval
      ((prfChecksumCipher family hpoly hlen checksum hcsPoly csLen hcsLenPoly hcsLen).ciOneTimeGame
        (prfChecksumCIAdversary csLen L) n)) = 1 := by
  rw [eval_ciOneTimeGame_prfChecksumCipher family hpoly hlen checksum hcsPoly csLen hcsLenPoly
    hcsLen L hlinear hn]
  simp [Game.succProbability]

/-- `prfChecksumCIAdversary` wins `ciGame` against `prfChecksumCipher` with exact probability `1`
for every linear checksum and every `1 ≤ n`. -/
theorem succProbability_ciGame_prfChecksumCipher_eq_one
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (checksum : List Bool → List Bool)
    (hcsPoly : ComputableInPolyTime checksum encBits encBits)
    (csLen : ℕ → ℕ) (hcsLenPoly : ComputableInPolyTime csLen encUnary encUnary)
    (hcsLen : ∀ m, (checksum m).length = csLen m.length)
    (L : List Bool → List Bool)
    (hlinear : ∀ m d, m.length = d.length →
      checksum (List.zipWith xor m d) = List.zipWith xor (checksum m) (L d))
    {n : ℕ} (hn : 1 ≤ n) :
    Game.succProbability (ProbComp.eval
      ((prfChecksumCipher family hpoly hlen checksum hcsPoly csLen hcsLenPoly hcsLen).ciGame
        (prfChecksumCIAdversary csLen L) n)) = 1 := by
  set E := prfChecksumCipher family hpoly hlen checksum hcsPoly csLen hcsLenPoly hcsLen
  have h1 := succProbability_ciOneTimeGame_prfChecksumCipher_eq_one family hpoly hlen checksum
    hcsPoly csLen hcsLenPoly hcsLen L hlinear hn
  have hle : ProbComp.eval (E.ciOneTimeGame (prfChecksumCIAdversary csLen L) n) =
      ProbComp.eval (E.ciGame (prfChecksumCIAdversary csLen L) n) := by
    simp only [SymmetricCipher.ciOneTimeGame, SymmetricCipher.ciGame, prfChecksumCIAdversary,
      SymmetricCipher.maulCIAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
    refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
    simp [SymmetricCipher.oneTimeCIEncryptionOracle, SymmetricCipher.ciEncryptionOracle,
      pmf_norm]
  rw [← hle]
  exact h1

/-- **Concrete `1CI` refutation for `prfChecksumCipher`** over any resource predicate `Within`
admitting `prfChecksumCIAdversary csLen L` at `(n, r)` (`1 ≤ n`) with concrete error `< 1`. -/
theorem not_succWithin_ciOneTimeGame_prfChecksumCipher {Resource : Type*}
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (checksum : List Bool → List Bool)
    (hcsPoly : ComputableInPolyTime checksum encBits encBits)
    (csLen : ℕ → ℕ) (hcsLenPoly : ComputableInPolyTime csLen encUnary encUnary)
    (hcsLen : ∀ m, (checksum m).length = csLen m.length)
    (L : List Bool → List Bool)
    (hlinear : ∀ m d, m.length = d.length →
      checksum (List.zipWith xor m d) = List.zipWith xor (checksum m) (L d))
    (Within : ℕ → Resource → CIAdversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource} (hn : 1 ≤ n)
    (hw : Within n r (prfChecksumCIAdversary csLen L)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun adversary m => ProbComp.eval
        ((prfChecksumCipher family hpoly hlen checksum hcsPoly csLen hcsLenPoly
          hcsLen).ciOneTimeGame adversary m))
      Within ε := by
  intro hsuc
  have h1 := succProbability_ciOneTimeGame_prfChecksumCipher_eq_one family hpoly hlen checksum
    hcsPoly csLen hcsLenPoly hcsLen L hlinear hn
  have hbound := hsuc n r (prfChecksumCIAdversary csLen L) hw
  rw [h1] at hbound
  exact not_lt_of_ge hbound hε

/-- **Concrete `CI` refutation for `prfChecksumCipher`** over any resource predicate `Within`
admitting `prfChecksumCIAdversary csLen L` at `(n, r)` (`1 ≤ n`) with concrete error `< 1`. -/
theorem not_succWithin_ciGame_prfChecksumCipher {Resource : Type*}
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (checksum : List Bool → List Bool)
    (hcsPoly : ComputableInPolyTime checksum encBits encBits)
    (csLen : ℕ → ℕ) (hcsLenPoly : ComputableInPolyTime csLen encUnary encUnary)
    (hcsLen : ∀ m, (checksum m).length = csLen m.length)
    (L : List Bool → List Bool)
    (hlinear : ∀ m d, m.length = d.length →
      checksum (List.zipWith xor m d) = List.zipWith xor (checksum m) (L d))
    (Within : ℕ → Resource → CIAdversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource} (hn : 1 ≤ n)
    (hw : Within n r (prfChecksumCIAdversary csLen L)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun adversary m => ProbComp.eval
        ((prfChecksumCipher family hpoly hlen checksum hcsPoly csLen hcsLenPoly hcsLen).ciGame
          adversary m))
      Within ε := by
  intro hsuc
  have h1 := succProbability_ciGame_prfChecksumCipher_eq_one family hpoly hlen checksum hcsPoly
    csLen hcsLenPoly hcsLen L hlinear hn
  have hbound := hsuc n r (prfChecksumCIAdversary csLen L) hw
  rw [h1] at hbound
  exact not_lt_of_ge hbound hε

/-- Query-bounded (`WithinQueries`, `1 ≤ q`) concrete `1CI` refutation for `prfChecksumCipher`. -/
theorem not_succWithin_ciOneTimeGame_withinQueries_prfChecksumCipher
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (checksum : List Bool → List Bool)
    (hcsPoly : ComputableInPolyTime checksum encBits encBits)
    (csLen : ℕ → ℕ) (hcsLenPoly : ComputableInPolyTime csLen encUnary encUnary)
    (hcsLen : ∀ m, (checksum m).length = csLen m.length)
    (L : List Bool → List Bool)
    (hlinear : ∀ m d, m.length = d.length →
      checksum (List.zipWith xor m d) = List.zipWith xor (checksum m) (L d))
    (ε : ℕ → ℕ → ℝ≥0) {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hε : ε n q < 1) :
    ¬ Game.SuccWithin
      (fun adversary m => ProbComp.eval
        ((prfChecksumCipher family hpoly hlen checksum hcsPoly csLen hcsLenPoly
          hcsLen).ciOneTimeGame adversary m))
      Game.WithinQueries ε :=
  not_succWithin_ciOneTimeGame_prfChecksumCipher family hpoly hlen checksum hcsPoly csLen
    hcsLenPoly hcsLen L hlinear Game.WithinQueries ε hn
    (withinQueries_prfChecksumCIAdversary csLen L hq) hε

/-- Query-bounded (`WithinQueries`, `1 ≤ q`) concrete `CI` refutation for `prfChecksumCipher`. -/
theorem not_succWithin_ciGame_withinQueries_prfChecksumCipher
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (checksum : List Bool → List Bool)
    (hcsPoly : ComputableInPolyTime checksum encBits encBits)
    (csLen : ℕ → ℕ) (hcsLenPoly : ComputableInPolyTime csLen encUnary encUnary)
    (hcsLen : ∀ m, (checksum m).length = csLen m.length)
    (L : List Bool → List Bool)
    (hlinear : ∀ m d, m.length = d.length →
      checksum (List.zipWith xor m d) = List.zipWith xor (checksum m) (L d))
    (ε : ℕ → ℕ → ℝ≥0) {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hε : ε n q < 1) :
    ¬ Game.SuccWithin
      (fun adversary m => ProbComp.eval
        ((prfChecksumCipher family hpoly hlen checksum hcsPoly csLen hcsLenPoly hcsLen).ciGame
          adversary m))
      Game.WithinQueries ε :=
  not_succWithin_ciGame_prfChecksumCipher family hpoly hlen checksum hcsPoly csLen hcsLenPoly
    hcsLen L hlinear Game.WithinQueries ε hn (withinQueries_prfChecksumCIAdversary csLen L hq) hε

end Cslib.Crypto
