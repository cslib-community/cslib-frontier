/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete adaptive CCA security and tightness separations for KEM–DEM hybrid encryption

This module lifts the KEM–DEM adaptive CCA reductions of
`CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA` ([BonehShoup2023], Exercise
12.5(a)) into the resource-indexed concrete framework (`Cslib.Crypto.Game.IndistinguishableWithin`)
and establishes explicit `= 1` separations when either the KEM leaks or the DEM is malleable:

* `Cslib.Crypto.Encryption.hybridCCA_indistinguishableWithin`: concrete composition over arbitrary
  resource predicates `(WithinHybrid, WithinKEM, WithinDEM)` with loss `2 * εKEM + εDEM`.
* `Cslib.Crypto.Encryption.WithinHybridQueries` and
  `Cslib.Crypto.Encryption.hybridCCA_withinQueries`: specialization to explicit Phase-1 and Phase-2
  query budgets `(q₁, q₂)`, giving `2 * εKEM n (q₁ + q₂) + εDEM n (q₁ + 1 + q₂)`.
* `Cslib.Crypto.Encryption.hybrid_indcca2On_of_concrete` and
  `Cslib.Crypto.Encryption.hybrid_indcca2On_of_withinQueries`: concrete-to-asymptotic recovery of
  `INDCCA2On`.
* `Cslib.Crypto.Encryption.xorSymmetricCipher`,
  `Cslib.Crypto.Encryption.not_hybridCCA_leakyKEM_indistinguishableWithin`,
  `Cslib.Crypto.Encryption.not_hybridCCA_malleableDEM_indistinguishableWithin`, and
  `Cslib.Crypto.Encryption.not_oneTimeINDCCA_xorSymmetricCipher_within`: exact `= 1` CCA breaks
  over arbitrary `{Within}` predicates.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Exercise 12.5(a), p. 513.
-/

@[expose] public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete KEM–DEM CCA composition over arbitrary resource predicates -/

/-- **Concrete KEM–DEM adaptive CCA composition** over arbitrary resource predicates
`(WithinHybrid, WithinKEM, WithinDEM)` and reduction budget maps `(mapKEM, mapDEM)`: concrete
`εKEM` security of `kemCCARealGame` vs `kemCCAIdealGame` and `εDEM` one-time CCA security of `E`
imply concrete `2 * εKEM n (mapKEM n r) + εDEM n (mapDEM n r)` adaptive CCA security of the
postprocessed KEM–DEM hybrid encryption scheme. -/
theorem hybridCCA_indistinguishableWithin {HybridRes KEMRes DEMRes : Type*} (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool} {keyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {decBound symBound : ℕ → List Bool → ℕ} {ctBound : ℕ → ℕ}
    {WithinHybrid : ℕ → HybridRes → WordCCA2Adversary → Prop}
    {WithinKEM : ℕ → KEMRes → OracleDistinguisher → Prop}
    {WithinDEM : ℕ → DEMRes → CCAAdversary → Prop}
    {εKEM : ℕ → KEMRes → ℝ≥0} {εDEM : ℕ → DEMRes → ℝ≥0}
    (mapKEM : ℕ → HybridRes → KEMRes) (mapDEM : ℕ → HybridRes → DEMRes)
    (hkem : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps B n))
      (fun B n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps B n))
      WithinKEM εKEM)
    (hdem : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (E.ccaOneTimeGame B false n))
      (fun B n => ProbComp.eval (E.ccaOneTimeGame B true n)) WithinDEM εDEM)
    (hwithinKEM : ∀ n r A, WithinHybrid n r A →
      WithinKEM n (mapKEM n r) (hybridToKEMCCAHiddenBit E ctSpace F decBound A))
    (hwithinDEM : ∀ n r A, WithinHybrid n r A →
      WithinDEM n (mapDEM n r) (hybridToOneTimeCCAAdversary E ctSpace keyGen
        (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
        (fun n sk ct => (decaps n sk ct).map (F n)) ctBound symBound A))
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (hdec : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ ct, (encSilentOption encBits (decaps n keys.2 ct)).length ≤ decBound n ct)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (hsym : ∀ n, ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ symBound n ct) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
        (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt) A false n))
      (fun A n => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
        (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt) A true n))
      WithinHybrid (fun n r => 2 * εKEM n (mapKEM n r) + εDEM n (mapDEM n r)) := by
  intro n r adversary hw
  have hmain := advantage_hybridCCA_le_two_mul E ctSpace keyLen F keyGen encaps decaps decBound
    adversary n (hlaw n) (hcorrect n) (hdec n)
  dsimp only at hmain
  rw [eval_hybridDEMGame E ctSpace keyGen
      (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
      (fun n sk ct => (decaps n sk ct).map (F n)) ctBound symBound adversary false n (hct n)
      (hsym n),
    eval_hybridDEMGame E ctSpace keyGen
      (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
      (fun n sk ct => (decaps n sk ct).map (F n)) ctBound symBound adversary true n (hct n)
      (hsym n)] at hmain
  have hk := hkem n (mapKEM n r) _ (hwithinKEM n r adversary hw)
  have hd := hdem n (mapDEM n r) _ (hwithinDEM n r adversary hw)
  exact hmain.trans (add_le_add (mul_le_mul_of_nonneg_left hk (by norm_num)) hd)

/-! ### Query-bounded specialization (`WithinHybridQueries`) -/

/-- Two-phase decryption-query budget predicate for `WordCCA2Adversary` at security parameter `n`:
Phase-1 `choose n pk` makes at most `r.1` queries for every `pk`, and Phase-2 `guess n state ct`
makes at most `r.2` queries for every `state` and `ct`. -/
def WithinHybridQueries (n : ℕ) (r : ℕ × ℕ) (A : WordCCA2Adversary) : Prop :=
  (∀ pk, (A.choose n pk).IsQueryBounded r.1) ∧ (∀ state ct, (A.guess n state ct).IsQueryBounded r.2)

/-- `hybridKEMCCAHandler` issues at most `1` external decapsulation query per simulated call. -/
theorem isQueryBounded_hybridKEMCCAHandler (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool)
    (decBound : ℕ → List Bool → ℕ) (n : ℕ) (key ctK : List Bool)
    (request : Unit × List Bool) :
    (hybridKEMCCAHandler E ctSpace F decBound n key ctK request).IsQueryBounded 1 := by
  unfold hybridKEMCCAHandler
  split_ifs <;> first
    | exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
    | exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query _)).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem isQueryBounded_hybridKEMCCAContinuation (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool)
    (decBound : ℕ → List Bool → ℕ) (adversary : WordCCA2Adversary) (bit : Bool)
    (n q₁ q₂ : ℕ) (pk key ctK : List Bool)
    (hchoose : (adversary.choose n pk).IsQueryBounded q₁)
    (hguess : ∀ state ct, (adversary.guess n state ct).IsQueryBounded q₂) :
    (hybridKEMCCAContinuation E ctSpace F decBound adversary bit n pk key ctK).IsQueryBounded
      (q₁ + q₂) := by
  unfold hybridKEMCCAContinuation
  refine (ProbOracleComp.IsQueryBounded.simulate
    (isQueryBounded_hybridKEMCCAHandler E ctSpace F decBound n key ctK) hchoose).bind
      fun choice => ?_
  split
  · rw [show q₂ = 0 + q₂ by omega]
    refine (ProbOracleComp.IsQueryBounded.sample _).bind fun ctD => ?_
    exact ProbOracleComp.IsQueryBounded.simulate (fun req => by
      split_ifs <;> first
        | exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
        | exact isQueryBounded_hybridKEMCCAHandler E ctSpace F decBound n key ctK req) (hguess _ _)
  · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)

/-- `hybridToKEMCCAHiddenBit` uses at most `q₁ + q₂` external KEM decapsulation queries when
`adversary` uses at most `q₁` Phase-1 and `q₂` Phase-2 queries. -/
theorem isQueryBounded_hybridToKEMCCAHiddenBit (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool)
    (decBound : ℕ → List Bool → ℕ) {adversary : WordCCA2Adversary} {n q₁ q₂ : ℕ}
    (hchoose : ∀ pk, (adversary.choose n pk).IsQueryBounded q₁)
    (hguess : ∀ state ct, (adversary.guess n state ct).IsQueryBounded q₂)
    (input : List Bool) :
    (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary n input).IsQueryBounded (q₁ + q₂) := by
  unfold hybridToKEMCCAHiddenBit hybridToKEMCCA
  rw [show q₁ + q₂ = 0 + ((q₁ + q₂) + 0) by omega]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun bit => ?_
  exact (isQueryBounded_hybridKEMCCAContinuation E ctSpace F decBound adversary bit n q₁ q₂ _ _ _
    (hchoose _) hguess).bind fun guess => OracleComp.IsCostBounded.pure (guess ^^ bit) 0

/-- `hybridDEMHandler` issues at most `1` external decryption query per simulated call. -/
theorem isQueryBounded_hybridDEMHandler (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (n : ℕ) (sk ctK : List Bool)
    (request : Unit × List Bool) :
    (hybridDEMHandler E ctSpace decaps decBound n sk ctK request).IsQueryBounded 1 := by
  unfold hybridDEMHandler
  split_ifs
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

/-- `hybridToOneTimeCCAAdversary` uses at most `q₁ + 1 + q₂` external oracle queries (`q₁` Phase-1
decryption queries, `1` challenge encryption query, and `q₂` Phase-2 decryption queries). -/
theorem isQueryBounded_hybridToOneTimeCCAAdversary (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    {adversary : WordCCA2Adversary} {n q₁ q₂ : ℕ}
    (hchoose : ∀ pk, (adversary.choose n pk).IsQueryBounded q₁)
    (hguess : ∀ state ct, (adversary.guess n state ct).IsQueryBounded q₂)
    (aux : List Bool) :
    (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps decaps ctBound decBound
      adversary n aux).IsQueryBounded (q₁ + 1 + q₂) := by
  unfold hybridToOneTimeCCAAdversary hybridDEMContinuation
  rw [show q₁ + 1 + q₂ = 0 + (0 + (q₁ + (1 + q₂))) by omega]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun keys =>
    (ProbOracleComp.IsQueryBounded.sample _).bind fun enc => ?_
  have h1 := ProbOracleComp.IsQueryBounded.simulate
    (isQueryBounded_hybridDEMHandler E ctSpace decaps decBound n keys.2 enc.2) (hchoose keys.1)
  refine h1.bind fun choice => ?_
  split
  · have henc : ProbOracleComp.IsQueryBounded (List.take (ctBound n) <$>
        (ProbOracleComp.query (false, encProd encBits encBits
          (ChoiceOut.msg₀ choice, ChoiceOut.msg₁ choice)) : WordOracleComp Bool (List Bool))) 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    exact henc.bind fun _ => ProbOracleComp.IsQueryBounded.simulate
      (isQueryBounded_hybridDEMHandler E ctSpace decaps decBound n keys.2 enc.2) (hguess _ _)
  · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)

/-- **Query-bounded KEM–DEM adaptive CCA composition:** concrete `Game.WithinQueries` KEM and DEM
bounds yield `2 * εKEM n (q₁ + q₂) + εDEM n (q₁ + 1 + q₂)` hybrid CCA security against
`WithinHybridQueries`. -/
theorem hybridCCA_withinQueries (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool} {keyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {decBound symBound : ℕ → List Bool → ℕ} {ctBound : ℕ → ℕ}
    {εKEM εDEM : ℕ → ℕ → ℝ≥0}
    (hkem : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps B n))
      (fun B n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps B n))
      Game.WithinQueries εKEM)
    (hdem : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (E.ccaOneTimeGame B false n))
      (fun B n => ProbComp.eval (E.ccaOneTimeGame B true n)) Game.WithinQueries εDEM)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (hdec : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ ct, (encSilentOption encBits (decaps n keys.2 ct)).length ≤ decBound n ct)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (hsym : ∀ n, ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ symBound n ct) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
        (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt) A false n))
      (fun A n => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
        (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt) A true n))
      WithinHybridQueries (fun n r => 2 * εKEM n (r.1 + r.2) + εDEM n (r.1 + 1 + r.2)) :=
  hybridCCA_indistinguishableWithin (WithinHybrid := WithinHybridQueries)
    (HybridRes := ℕ × ℕ) (KEMRes := ℕ) (DEMRes := ℕ) E
    (fun _ r => r.1 + r.2) (fun _ r => r.1 + 1 + r.2)
    hkem hdem
    (fun _ _ _ ⟨h1, h2⟩ => isQueryBounded_hybridToKEMCCAHiddenBit E ctSpace F decBound h1 h2 [])
    (fun _ _ _ ⟨h1, h2⟩ =>
      isQueryBounded_hybridToOneTimeCCAAdversary E ctSpace keyGen _ _ ctBound symBound h1 h2 [])
    hlaw hcorrect hdec hct hsym

/-! ### Concrete-to-asymptotic recovery of `INDCCA2On` -/

/-- **Concrete-to-asymptotic hybrid CCA bridge:** concrete KEM and DEM security bounds over
arbitrary `(WithinKEM, εKEM)` and `(WithinDEM, εDEM)` whose error surfaces are negligible along
every polynomial schedule recover asymptotic `INDCCA2On`. -/
theorem hybrid_indcca2On_of_concrete {KEMRes DEMRes : Type*} (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool} {keyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {WithinKEM : ℕ → KEMRes → OracleDistinguisher → Prop}
    {WithinDEM : ℕ → DEMRes → CCAAdversary → Prop}
    {εKEM : ℕ → KEMRes → ℝ≥0} {εDEM : ℕ → DEMRes → ℝ≥0}
    (PolyKEM : (ℕ → KEMRes) → Prop) (PolyDEM : (ℕ → DEMRes) → Prop)
    (hkem : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps B n))
      (fun B n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps B n))
      WithinKEM εKEM)
    (hdem : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (E.ccaOneTimeGame B false n))
      (fun B n => ProbComp.eval (E.ccaOneTimeGame B true n)) WithinDEM εDEM)
    (hschedKEM : ∀ B, IsOraclePPT encBool B →
      ∃ r : ℕ → KEMRes, PolyKEM r ∧ ∀ n, WithinKEM n (r n) B)
    (hnegKEM : ∀ r : ℕ → KEMRes, PolyKEM r → Negligible (fun n => εKEM n (r n)))
    (hschedDEM : ∀ B, IsOraclePPT encBool B →
      ∃ r : ℕ → DEMRes, PolyDEM r ∧ ∀ n, WithinDEM n (r n) B)
    (hnegDEM : ∀ r : ℕ → DEMRes, PolyDEM r → Negligible (fun n => εDEM n (r n)))
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1) :
    INDCCA2On (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits encBits keyGen
      (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
      (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt) :=
  hybrid_indcca2On E
    (hkem.indistinguishable PolyKEM hschedKEM hnegKEM)
    (hdem.indistinguishable PolyDEM hschedDEM hnegDEM)
    hctSpace hkeyGen hencaps hdecaps hF hlaw hcorrect

/-- **Query-bounded concrete-to-asymptotic hybrid CCA bridge:** `Game.WithinQueries` KEM and DEM
bounds whose errors are negligible along polynomial query schedules imply asymptotic `INDCCA2On`. -/
theorem hybrid_indcca2On_of_withinQueries (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool} {keyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {εKEM εDEM : ℕ → ℕ → ℝ≥0}
    (hkem : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps B n))
      (fun B n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps B n))
      Game.WithinQueries εKEM)
    (hdem : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (E.ccaOneTimeGame B false n))
      (fun B n => ProbComp.eval (E.ccaOneTimeGame B true n)) Game.WithinQueries εDEM)
    (hnegKEM : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => εKEM n (Q n)))
    (hnegDEM : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => εDEM n (Q n)))
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1) :
    INDCCA2On (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits encBits keyGen
      (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
      (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt) :=
  hybrid_indcca2On E
    (Game.Indistinguishable.of_queryBounded εKEM hkem hnegKEM)
    (Game.Indistinguishable.of_queryBounded εDEM hdem hnegDEM)
    hctSpace hkeyGen hencaps hdecaps hF hlaw hcorrect

/-! ### Exact `= 1` CCA breaks for leaky KEMs and malleable DEMs -/

/-- Exact `n`-bit one-time pad `SymmetricCipher` with ciphertext space `{ct | ct.length == n}`. -/
noncomputable def xorSymmetricCipher : SymmetricCipher where
  keyGen n := BitString.sampleList n
  encrypt n k msg := pure (BitString.listXor n [k, msg])
  decrypt n k ct := if ct.length == n then some (BitString.listXor n [k, ct]) else none
  ctSpace n ct := ct.length == n
  keyGen_ppt := ComputableInPolyTime.sampleList ComputableInPolyTime.id'
  encrypt_ppt := by
    change IsPPTOn _ _ (fun p : ℕ × List Bool × List Bool =>
      pure (BitString.listXor p.1 [p.2.1, p.2.2]) : _ → ProbComp (List Bool))
    ppt
  decrypt_polyTime := by
    change ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      if p.2.2.length == p.1 then some (BitString.listXor p.1 [p.2.1, p.2.2]) else none) _ _
    polytime
  decrypt_encrypt n k _ msg hm ct hct := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    simp [BitString.length_listXor, BitString.listXor_pair_self_left_of_length k hm]
  decrypt_eq_none_of_ctSpace_eq_false n k ct h := by simp_all

/-- Flip the head bit of a binary word (malleability transformation for XOR-based DEMs). -/
def flipHeadBit : List Bool → List Bool
  | [] => []
  | b :: rest => (!b) :: rest

@[simp]
private theorem length_flipHeadBit (w : List Bool) : (flipHeadBit w).length = w.length := by
  cases w <;> simp [flipHeadBit]

private theorem flipHeadBit_ne_self {w : List Bool} (hw : 1 ≤ w.length) :
    flipHeadBit w ≠ w := by
  cases w with
  | nil => simp at hw
  | cons b _ => simp [flipHeadBit]

private theorem getElem?_flipHeadBit (w : List Bool) (i : ℕ) :
    (flipHeadBit w)[i]? = match i with | 0 => w[0]?.map (!·) | j + 1 => w[j + 1]? := by
  cases w <;> cases i <;> rfl

private theorem getElem?_listXor_two {n i : ℕ} (hi : i < n) (k m : List Bool) :
    (BitString.listXor n [k, m])[i]? = some (k[i]?.getD false ^^ m[i]?.getD false) := by
  simp [BitString.listXor, hi]

private theorem listXor_flipHeadBit_right (n : ℕ) (hn : 1 ≤ n) (k m : List Bool)
    (hm : m.length = n) :
    BitString.listXor n [k, flipHeadBit (BitString.listXor n [k, m])] = flipHeadBit m := by
  cases m with
  | nil => simp only [List.length_nil] at hm; omega
  | cons mb mrest =>
    refine List.ext_getElem (by simp [BitString.length_listXor, hm]) fun i hi1 _ => ?_
    have hin : i < n := by simpa [BitString.length_listXor] using hi1
    have hi_len : i < (flipHeadBit (mb :: mrest)).length := by simpa [hm] using hin
    rw [← Option.some_inj, ← List.getElem?_eq_getElem hi1, ← List.getElem?_eq_getElem hi_len]
    cases i with
    | zero =>
      rw [getElem?_listXor_two hin, getElem?_flipHeadBit]
      dsimp only
      rw [getElem?_listXor_two hin]
      cases k[0]?.getD false <;> cases mb <;> rfl
    | succ j =>
      have hj_list : j + 1 < (mb :: mrest).length := by omega
      have hj : j < mrest.length := by simpa [List.length_cons] using hj_list
      rw [getElem?_listXor_two hin, getElem?_flipHeadBit]
      dsimp only
      rw [getElem?_listXor_two hin]
      simp only [Option.getD_some, List.getElem?_eq_getElem hj_list, List.getElem_cons_succ,
        flipHeadBit, List.getElem?_cons_succ, List.getElem?_eq_getElem hj]
      cases k[j + 1]?.getD false <;> cases mrest[j] <;> rfl

private theorem advantage_pure_false_pure_true :
    Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  simp

/-- **Leaky-KEM `0`-query CCA adversary:** reads the leaked symmetric key directly from the KEM
ciphertext component `undelimit ct` and decrypts `dropDelimited ct` under `xorSymmetricCipher`. -/
noncomputable def leakyKEMBreakAdversary : WordCCA2Adversary where
  choose n _ := pure ((List.replicate n false, List.replicate n true), [])
  guess n _ ct :=
    pure (xorSymmetricCipher.decrypt n (undelimit ct) (dropDelimited ct) ==
      some (List.replicate n true))

/-- `leakyKEMBreakAdversary` makes `0` queries in both phases. -/
theorem leakyKEMBreakAdversary_withinHybridQueries (n : ℕ) :
    WithinHybridQueries n (0, 0) leakyKEMBreakAdversary :=
  ⟨fun _ => (OracleComp.IsCostBounded.pure _ 0), fun _ _ => (OracleComp.IsCostBounded.pure _ 0)⟩

/-- For any leaky KEM whose encapsulation outputs `(k, k)`, `leakyKEMBreakAdversary` distinguishes
`false` from `true` in `cca2GameOn` with exact advantage `1` whenever `1 ≤ n`. -/
theorem advantage_hybridCCA_leakyKEM_eq_one {n : ℕ} (hn : 1 ≤ n)
    (ctSpace : ℕ → List Bool → Bool) (decaps : ℕ → List Bool → List Bool → Option (List Bool)) :
    let keyGen : ℕ → ProbComp (List Bool × List Bool) := fun _ => pure ([], [])
    let encaps : ℕ → List Bool → ProbComp (List Bool × List Bool) := fun n _ => do
      let k ← BitString.sampleList n
      return (k, k)
    Game.advantage
      (ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt encaps xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace decaps xorSymmetricCipher.decrypt)
        leakyKEMBreakAdversary false n))
      (ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt encaps xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace decaps xorSymmetricCipher.decrypt)
        leakyKEMBreakAdversary true n)) = 1 := by
  have hneq : List.replicate n false ≠ List.replicate n true := by
    intro h
    have h0 := congrArg List.head? h
    cases n with
    | zero => omega
    | succ m => simp [List.replicate_succ] at h0
  have hcmp : (some (List.replicate n false) == some (List.replicate n true)) = false := by
    cases n with
    | zero => omega
    | succ m => simp [List.replicate_succ]
  have hside (bit : Bool) :
      ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits
        (fun _ => pure ([], []))
        (hybridEncrypt (fun n _ => BitString.sampleList n >>= fun k => pure (k, k))
          xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace decaps xorSymmetricCipher.decrypt)
        leakyKEMBreakAdversary bit n) = PMF.pure bit := by
    have hchoose : ∀ pk, leakyKEMBreakAdversary.choose n pk =
        pure ((List.replicate n false, List.replicate n true), []) := fun _ => rfl
    have hguess : ∀ state ct, leakyKEMBreakAdversary.guess n state ct =
        pure (xorSymmetricCipher.decrypt n (undelimit ct) (dropDelimited ct) ==
          some (List.replicate n true)) := fun _ _ => rfl
    have henc : ∀ k m, xorSymmetricCipher.encrypt n k m =
        pure (BitString.listXor n [k, m]) := fun _ _ => rfl
    have hdec : ∀ k ct, xorSymmetricCipher.decrypt n k ct =
        if (ct.length == n) = true then some (BitString.listXor n [k, ct]) else none :=
      fun _ _ => rfl
    simp only [cca2GameOn, hybridEncrypt, hchoose, hguess, henc, hdec, OracleComp.interpret_pure,
      StateT.run_pure, ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.msgs, List.length_replicate,
      beq_self_eq_true, Bool.and_true, ↓reduceIte, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, pmf_norm, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, BitString.length_listXor, beq_self_eq_true,
        BitString.listXor_pair_self_left_of_length, List.length_replicate, hcmp, PMF.bind_const]
    · simp only [↓reduceIte, BitString.length_listXor, beq_self_eq_true,
        BitString.listXor_pair_self_left_of_length, List.length_replicate, PMF.bind_const]
  dsimp only
  rw [hside false, hside true, advantage_pure_false_pure_true]

/-- **Leaky-KEM concrete CCA refutation over arbitrary `{Within}`:** whenever `1 ≤ n`, `Within`
admits `leakyKEMBreakAdversary`, and `ε n r < 1`, concrete hybrid CCA security fails. -/
theorem not_hybridCCA_leakyKEM_indistinguishableWithin {Res : Type*}
    {Within : ℕ → Res → WordCCA2Adversary → Prop} {ε : ℕ → Res → ℝ≥0}
    (ctSpace : ℕ → List Bool → Bool) (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    {n : ℕ} {r : Res} (hn : 1 ≤ n) (hw : Within n r leakyKEMBreakAdversary) (hε : ε n r < 1) :
    let keyGen : ℕ → ProbComp (List Bool × List Bool) := fun _ => pure ([], [])
    let encaps : ℕ → List Bool → ProbComp (List Bool × List Bool) := fun n _ => do
      let k ← BitString.sampleList n
      return (k, k)
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt encaps xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace decaps xorSymmetricCipher.decrypt) A false m))
      (fun A m => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt encaps xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace decaps xorSymmetricCipher.decrypt) A true m))
      Within ε := by
  dsimp only
  intro hsec
  have hle := hsec n r leakyKEMBreakAdversary hw
  rw [advantage_hybridCCA_leakyKEM_eq_one hn ctSpace decaps] at hle
  exact absurd hle (not_le.mpr hε)

/-- **Malleable-DEM `1`-query CCA adversary:** flips the head bit of the DEM ciphertext component
`dropDelimited ct`, submits `(undelimit ct, flipHeadBit (dropDelimited ct))` to the Phase-2
decryption oracle (which differs from the challenge word), and tests the flipped first plaintext
bit. -/
noncomputable def malleableDEMBreakAdversary : WordCCA2Adversary where
  choose n _ := pure ((List.replicate n false, List.replicate n true), [])
  guess _ _ ct := do
    let reply ← ProbOracleComp.query
      ((), encProd encBits encBits (undelimit ct, flipHeadBit (dropDelimited ct)))
    return match reply with
      | _ :: b :: _ => !b
      | _ => false

/-- `malleableDEMBreakAdversary` makes `0` Phase-1 queries and `1` Phase-2 query. -/
theorem malleableDEMBreakAdversary_withinHybridQueries (n : ℕ) :
    WithinHybridQueries n (0, 1) malleableDEMBreakAdversary :=
  ⟨fun _ => OracleComp.IsCostBounded.pure _ 0, fun _ _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem malleableDEM_reply_eq {n : ℕ} (hn : 1 ≤ n)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (hctSpace : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, ctSpace n kc.2 = true)
    (bit : Bool) (keys : List Bool × List Bool)
    (hk : keys ∈ (ProbComp.eval (keyGen n)).support)
    (kc : List Bool × List Bool) (hkc : kc ∈ (ProbComp.eval (encaps n keys.1)).support) :
    let msg := if bit then List.replicate n true else List.replicate n false
    let ctD := BitString.listXor n [F n kc.1, msg]
    let ct := encProd encBits encBits (kc.2, ctD)
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase2Oracle encBits (hybridDecrypt ctSpace
          (fun m sk ct => (decaps m sk ct).map (F m)) xorSymmetricCipher.decrypt) n keys.2 ct))
      (malleableDEMBreakAdversary.guess n [] ct)).run ()) =
      PMF.pure (bit, ()) := by
  intro msg ctD ct
  let ct' := encProd encBits encBits (kc.2, flipHeadBit ctD)
  have hctD_len : ctD.length = n := by simp [ctD, BitString.length_listXor]
  have hne : ct' ≠ ct := fun h => flipHeadBit_ne_self (w := ctD) (hctD_len.symm ▸ hn)
    (by simpa [ct', ct] using congrArg dropDelimited h)
  have hpt := listXor_flipHeadBit_right n hn (F n kc.1) msg (by cases bit <;> simp [msg])
  have hdec : hybridDecrypt ctSpace (fun m sk ct => (decaps m sk ct).map (F m))
      xorSymmetricCipher.decrypt n keys.2 ct' = some (flipHeadBit msg) := by
    simp [hybridDecrypt, ct', ctD, hctSpace keys hk kc hkc, hcorrect keys hk kc hkc,
      xorSymmetricCipher, hctD_len, hpt]
  dsimp only [malleableDEMBreakAdversary]
  have hreq : ((), encProd encBits encBits (undelimit ct, flipHeadBit (dropDelimited ct))) =
      ((), ct') := by
    simp only [ct, ct', encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append]
  rw [OracleComp.interpret_bind, ProbOracleComp.interpret_query, hreq]
  simp only [OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
  simp only [StateT.run, cca2Phase2Oracle, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
    hdec, encSilentOption_some, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases bit <;> simp [msg, flipHeadBit, List.replicate_succ, encBits_apply]

/-- **Malleable-DEM exact `= 1` CCA break for any correct KEM:** whenever `keyGen` and `encaps`
are supported, `decaps` recovers `k` and `ctSpace` accepts `ctK`, pairing that KEM with
`xorSymmetricCipher` gives `malleableDEMBreakAdversary` exact distinguishing advantage `1` at any
`1 ≤ n` using a single Phase-2 decryption query. -/
theorem advantage_hybridCCA_malleableDEM_eq_one {n : ℕ} (hn : 1 ≤ n)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (hctSpace : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, ctSpace n kc.2 = true) :
    Game.advantage
      (ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun m pk => (fun kc => (F m kc.1, kc.2)) <$> encaps m pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace (fun m sk ct => (decaps m sk ct).map (F m))
          xorSymmetricCipher.decrypt)
        malleableDEMBreakAdversary false n))
      (ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun m pk => (fun kc => (F m kc.1, kc.2)) <$> encaps m pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace (fun m sk ct => (decaps m sk ct).map (F m))
          xorSymmetricCipher.decrypt)
        malleableDEMBreakAdversary true n)) = 1 := by
  have hside (bit : Bool) :
      ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun m pk => (fun kc => (F m kc.1, kc.2)) <$> encaps m pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace (fun m sk ct => (decaps m sk ct).map (F m))
          xorSymmetricCipher.decrypt)
        malleableDEMBreakAdversary bit n) = PMF.pure bit := by
    have hchoose : ∀ pk, malleableDEMBreakAdversary.choose n pk =
        pure ((List.replicate n false, List.replicate n true), []) := fun _ => rfl
    have henc : ∀ k m, xorSymmetricCipher.encrypt n k m =
        pure (BitString.listXor n [k, m]) := fun _ _ => rfl
    simp only [cca2GameOn, hybridEncrypt, hchoose, henc, OracleComp.interpret_pure, StateT.run_pure,
      ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.state, ChoiceOut.msgs, List.length_replicate,
      beq_self_eq_true, Bool.and_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map]
    have hk_eq : (ProbComp.eval (keyGen n)).bind (fun keys =>
        (ProbComp.eval (encaps n keys.1)).bind fun kc =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (cca2Phase2Oracle encBits (hybridDecrypt ctSpace
                (fun m sk ct => (decaps m sk ct).map (F m)) xorSymmetricCipher.decrypt) n keys.2
                (encProd encBits encBits (kc.2,
                  BitString.listXor n [F n kc.1,
                    if bit then List.replicate n true else List.replicate n false]))))
            (malleableDEMBreakAdversary.guess n [] (encProd encBits encBits (kc.2,
              BitString.listXor n [F n kc.1,
                if bit then List.replicate n true else List.replicate n false])))).run ())).map
                  Prod.fst) = PMF.pure bit := by
      rw [PMF.bind_congr_on_support _ _ _ fun keys hk =>
        PMF.bind_congr_on_support _ _ _ fun kc hkc =>
          congrArg (PMF.map Prod.fst)
            (malleableDEM_reply_eq hn ctSpace F keyGen encaps decaps hcorrect hctSpace bit keys hk
              kc hkc)]
      simp only [PMF.pure_map, PMF.bind_const]
    simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hk_eq
  rw [hside false, hside true, advantage_pure_false_pure_true]

/-- **Malleable-DEM concrete CCA refutation over arbitrary `{Within}`:** whenever `1 ≤ n`,
`Within` admits `malleableDEMBreakAdversary`, and `ε n r < 1`, concrete hybrid CCA security
fails for ANY correct KEM paired with `xorSymmetricCipher`. -/
theorem not_hybridCCA_malleableDEM_indistinguishableWithin {Res : Type*}
    {Within : ℕ → Res → WordCCA2Adversary → Prop} {ε : ℕ → Res → ℝ≥0}
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    {n : ℕ} {r : Res} (hn : 1 ≤ n) (hw : Within n r malleableDEMBreakAdversary) (hε : ε n r < 1)
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (hctSpace : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, ctSpace n kc.2 = true) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun m pk => (fun kc => (F m kc.1, kc.2)) <$> encaps m pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace (fun m sk ct => (decaps m sk ct).map (F m))
          xorSymmetricCipher.decrypt) A false m))
      (fun A m => ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun m pk => (fun kc => (F m kc.1, kc.2)) <$> encaps m pk)
          xorSymmetricCipher.encrypt)
        (hybridDecrypt ctSpace (fun m sk ct => (decaps m sk ct).map (F m))
          xorSymmetricCipher.decrypt) A true m))
      Within ε := by
  intro hsec
  have hle := hsec n r malleableDEMBreakAdversary hw
  rw [advantage_hybridCCA_malleableDEM_eq_one hn ctSpace F keyGen encaps decaps hcorrect hctSpace]
    at hle
  exact absurd hle (not_le.mpr hε)

/-- **One-time symmetric CCA malleability adversary (`1` encryption + `1` decryption query):**
breaks `xorSymmetricCipher.ccaOneTimeGame` with advantage `= 1` at any `1 ≤ n`. -/
def xorDEMCCABreakAdversary : CCAAdversary := fun n _ => do
  let ct ← ProbOracleComp.query
    (false, encProd encBits encBits (List.replicate n false, List.replicate n true))
  let pt ← ProbOracleComp.query (true, flipHeadBit ct)
  return match pt with
    | _ :: b :: _ => !b
    | _ => false

/-- `xorDEMCCABreakAdversary` makes `2` external queries (`1` encryption + `1` decryption). -/
theorem xorDEMCCABreakAdversary_withinQueries (n : ℕ) :
    Game.WithinQueries n 2 xorDEMCCABreakAdversary :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `xorDEMCCABreakAdversary` achieves exact advantage `1` in `xorSymmetricCipher.ccaOneTimeGame`
whenever `1 ≤ n`. -/
theorem advantage_ccaOneTimeGame_xorSymmetricCipher_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame xorDEMCCABreakAdversary false n))
      (ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame xorDEMCCABreakAdversary true n)) = 1 := by
  have hside (bit : Bool) :
      ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame xorDEMCCABreakAdversary bit n) =
        PMF.pure bit := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    let msg := if bit then List.replicate (m + 1) true else List.replicate (m + 1) false
    have hm : msg.length = m + 1 := by cases bit <;> simp [msg]
    have hne (k : List Bool) :
        flipHeadBit (BitString.listXor (m + 1) [k, msg]) ≠ BitString.listXor (m + 1) [k, msg] :=
      flipHeadBit_ne_self (by simp [BitString.length_listXor])
    have hcontains (k : List Bool) :
        ([BitString.listXor (m + 1)
            [k, if bit = true then List.replicate (m + 1) true
                else List.replicate (m + 1) false]].contains
          (flipHeadBit (BitString.listXor (m + 1)
            [k, if bit = true then List.replicate (m + 1) true
                else List.replicate (m + 1) false]))) = false := by
      simpa [msg] using hne k
    have hpt (k : List Bool) :
        BitString.listXor (m + 1)
          [k, flipHeadBit (BitString.listXor (m + 1)
            [k, if bit = true then List.replicate (m + 1) true
                else List.replicate (m + 1) false])] =
          flipHeadBit (if bit = true then List.replicate (m + 1) true
            else List.replicate (m + 1) false) := by
      simpa [msg] using listXor_flipHeadBit_right (m + 1) hn k msg hm
    have hkey : xorSymmetricCipher.keyGen (m + 1) = BitString.sampleList (m + 1) := rfl
    have henc : ∀ k pt, xorSymmetricCipher.encrypt (m + 1) k pt =
        pure (BitString.listXor (m + 1) [k, pt]) := fun _ _ => rfl
    have hdec : ∀ k ct, xorSymmetricCipher.decrypt (m + 1) k ct =
        if (ct.length == m + 1) = true then some (BitString.listXor (m + 1) [k, ct]) else none :=
      fun _ _ => rfl
    simp only [SymmetricCipher.ccaOneTimeGame, xorDEMCCABreakAdversary, OracleComp.interpret_bind,
      ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
    simp only [StateT.run, SymmetricCipher.oneTimeCCAOracle, hkey, henc, hdec, List.isEmpty_nil,
      encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
      List.length_replicate, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
      pure_bind, length_flipHeadBit, BitString.length_listXor, encSilentOption_some,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    refine (PMF.bind_congr_on_support _ _ _ fun k _ => ?_).trans (PMF.bind_const _ _)
    simp only [hcontains k, Bool.false_eq_true, ↓reduceIte, hpt k, ProbComp.eval_pure,
      PMF.pure_bind]
    cases bit <;> simp [flipHeadBit, List.replicate_succ]
  rw [hside false, hside true, advantage_pure_false_pure_true]

/-- **One-time symmetric CCA refutation over arbitrary `{Within}`** for `xorSymmetricCipher`. -/
theorem not_oneTimeINDCCA_xorSymmetricCipher_within {Res : Type*}
    {Within : ℕ → Res → CCAAdversary → Prop} {ε : ℕ → Res → ℝ≥0}
    {n : ℕ} {r : Res} (hn : 1 ≤ n) (hw : Within n r xorDEMCCABreakAdversary) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame B false m))
      (fun B m => ProbComp.eval (xorSymmetricCipher.ccaOneTimeGame B true m)) Within ε := by
  intro hsec
  have hle := hsec n r xorDEMCCABreakAdversary hw
  rw [advantage_ccaOneTimeGame_xorSymmetricCipher_eq_one hn] at hle
  exact absurd hle (not_le.mpr hε)

end Cslib.Crypto.Encryption
