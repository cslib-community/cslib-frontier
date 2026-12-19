/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight
public import CslibFrontier.Crypto.Protocols.McEliece.Goppa.FiniteCode
public import CslibFrontier.Crypto.Protocols.McEliece.QROMINDCCA
public import CslibFrontier.Crypto.Protocols.McEliece.WordEquivalence
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.Finset.Powerset

/-!
# Classic McEliece Niederreiter KEM: Zero-Failure `FO-notbot` QROM IND-CCA2 & Parameter Sanity

This module formalizes the **Classic McEliece Niederreiter KEM** built via the implicit-rejection
Fujisaki--Okamoto transform `FO-notbot` over deterministic syndrome encryption `e ↦ H' *ᵥ e`
(where `e : McElieceError n code.t` is a uniform fixed-weight-`t` binary error vector and
`H' = M * H * P` is a masked parity-check matrix):

1. **Deterministic Niederreiter `ExplicitCoinPKE` (`niederreiterPKE`, `niederreiterFOScheme`)**:
   instantiates `ExplicitCoinPKE` with singleton coin space `Unit` (since syndrome encryption
   `e ↦ syndrome pk e.val` is deterministic) and message space `McElieceError n code.t`, whose
   exact cardinality is `Nat.choose n code.t` (`card_mcElieceError`).
2. **Exact zero-failure correctness (`deltaCorrect_niederreiterPKE_zero`)**: every supported masked
   key pair `(M * H * P, (M, P))` and fixed-weight error `e` decrypts deterministically to `some e`
   via `niederreiterDecrypt_isSyndromeDecoder`, giving `ExplicitCoinPKE.DeltaCorrect 0`.
3. **Exact QROM IND-CCA2 bound (`niederreiter_foQrom_advantage_le_semiclassical`,
   `niederreiter_foQrom_advantage_le_keylessCpa`)**: applies
   `FujisakiOkamoto.QROM.advantage_foQrom_le_semiclassical` with `δ = 0`, yielding
   `Adv^{FO-QROM}(A) ≤ 4 * q / √(n.choose t) + 2 * √(q * foQromFindProb)` with zero
   decryption-failure penalty, and instantiates it directly on any binary irreducible Goppa code
   (`goppaNiederreiterFOScheme`, `goppaNiederreiter_foQrom_advantage_le_semiclassical`).
4. **Link to `McEliece.WordEquivalence` (`wordParams_niederreiter_owcpa_and_foQrom`)**: pairs the
   certified strict-PPT word-level OW-CPA equivalence (`WordMcElieceOWCPA ↔ WordNiederreiterOWCPA`)
   from `CslibFrontier.Crypto.Protocols.McEliece.WordEquivalence` with the per-parameter
   zero-failure FO-QROM IND-CCA2 bound on `niederreiterFOScheme (params.code κ)`.
5. **Classic McEliece parameter sanity (`ClassicMcElieceParams`, `mceliece348864`,
   `mceliece460896`, `mceliece6688128`)**: kernel-checked arithmetic invariants (`n ≤ 2^m`,
   `m * t < n`, `2 * t + 1 ≤ n`, byte alignment, rate `> 1/2`) for the three Classic McEliece
   Round 4 parameter sets (primary-source table locator not independently verified here).

## Scope and model notes

* **Intermediate concrete finite QROM bridge step** (tracking `#5293`): as in
  `CslibFrontier.Crypto.Protocols.McEliece.QROMINDCCA`, `niederreiterPKE` masks a fixed
  `FiniteCode` with `(M, P)` rather
  than sampling a fresh secret Goppa code per key, and `FOQromAdversary` is a query-bounded
  sequential unitary QROM algorithm with no quantum-circuit runtime certificate.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.NiederreiterPK`, `.NiederreiterSK`: masked parity-check public
  and secret key types.
* `Cslib.Crypto.Protocols.McEliece.niederreiterPKE`: deterministic explicit-coin Niederreiter PKE.
* `Cslib.Crypto.Protocols.McEliece.niederreiterFOScheme`: implicit-rejection `FO-notbot` KEM over
  `niederreiterPKE`.
* `Cslib.Crypto.Protocols.McEliece.goppaNiederreiterFOScheme`: `niederreiterFOScheme` instantiated
  directly from any binary irreducible Goppa code `(L, g)`.
* `Cslib.Crypto.Protocols.McEliece.ClassicMcElieceParams`, `.mceliece348864`, `.mceliece460896`,
  `.mceliece6688128`: verified Classic McEliece parameter records.

## Main results

* `Cslib.Crypto.Protocols.McEliece.card_mcElieceError`:
  `Fintype.card (McElieceError n t) = n.choose t`.
* `Cslib.Crypto.Protocols.McEliece.deltaCorrect_niederreiterPKE_zero`: exact `DeltaCorrect 0`.
* `Cslib.Crypto.Protocols.McEliece.niederreiter_foQrom_advantage_le_semiclassical`,
  `.niederreiter_foQrom_advantage_le_keylessCpa`: zero-failure FO-QROM IND-CCA2 bounds.
* `Cslib.Crypto.Protocols.McEliece.goppaNiederreiter_foQrom_advantage_le_semiclassical`:
  binary irreducible Goppa Niederreiter FO-QROM IND-CCA2 instantiation.
* `Cslib.Crypto.Protocols.McEliece.wordParams_niederreiter_owcpa_and_foQrom`: combined
  `WordEquivalence` OW-CPA equivalence and per-parameter FO-QROM IND-CCA2 bridge.

## References

* After [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], §§3.1–3.2.2.
* After [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019.
* [Y.-X. Li, R. H. Deng, X.-M. Wang, *On the Equivalence of McEliece's and Niederreiter's
  Public-Key Cryptosystems*][LiDengWang1994] (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.McEliece

open Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.FujisakiOkamoto.QROM Cslib.Probability
open Cslib.Crypto.Protocols.McEliece.Goppa
open scoped NNReal

/-! ### 1. Exact cardinality of fixed-weight binary error vectors -/

/-- Exact equivalence between fixed-weight-`t` binary vectors `McElieceError n t` and
`t`-element subsets of `Fin n`. -/
private def mcElieceErrorEquivPowersetCard (n t : ℕ) :
    McElieceError n t ≃ {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard t}
    where
  toFun e :=
    ⟨Finset.univ.filter (fun i : Fin n => e.val i ≠ 0),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, e.property⟩⟩
  invFun s :=
    ⟨fun i => if i ∈ s.val then 1 else 0, by
      have hfilt : Finset.univ.filter (fun i : Fin n =>
          (if i ∈ s.val then (1 : ZMod 2) else 0) ≠ 0) = s.val := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ s.val <;> simp [hi]
      rw [hammingNorm, hfilt]
      exact (Finset.mem_powersetCard.mp s.property).right⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : e.val i = 0
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      exact (ZMod.eq_one_of_ne_zero h).symm
  right_inv s := by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ s.val <;> simp [hi]

/-- The message space `McElieceError n t` has exact cardinality `n.choose t`. -/
@[simp]
theorem card_mcElieceError (n t : ℕ) : Fintype.card (McElieceError n t) = n.choose t := by
  rw [Fintype.card_congr (mcElieceErrorEquivPowersetCard n t), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### 2. Deterministic Niederreiter `ExplicitCoinPKE` and `FO-notbot` KEM -/

/-- Public key type for finite Niederreiter: masked parity-check matrix `H' : F₂^{r × n}`. -/
abbrev NiederreiterPK (r n : ℕ) : Type := Matrix (Fin r) (Fin n) (ZMod 2)

/-- Secret key type for finite Niederreiter: invertible syndrome scrambler and coordinate
permutation `(M, P) : GL(r, F₂) × Sₙ`. -/
abbrev NiederreiterSK (r n : ℕ) : Type := GL (Fin r) (ZMod 2) × Equiv.Perm (Fin n)

/-- Deterministic explicit-coin Niederreiter PKE over `code : FiniteCode k r n`.
Encryption maps a fixed-weight error vector `e : McElieceError n code.t` deterministically to its
syndrome `Cslib.Code.syndrome pk e.val`, and decryption verifies exact weight `code.t`. -/
@[expose] noncomputable def niederreiterPKE {k r n : ℕ} (code : FiniteCode k r n) :
    ExplicitCoinPKE (NiederreiterPK r n) (NiederreiterSK r n) (McElieceError n code.t)
      Unit (Fin r → ZMod 2) where
  keyGen :=
    letI : Nonempty (NiederreiterSK r n) := ⟨(1, 1)⟩
    do
      let sk ← ProbComp.uniform (NiederreiterSK r n)
      return (niederreiterPubKey sk.fst.val code.H sk.snd, sk)
  sampleCoins := pure ()
  encDet pk e _ := Cslib.Code.syndrome pk e.val
  dec sk s :=
    (niederreiterDecrypt sk.fst.val sk.snd code.synDecode s).bind fun e =>
      if h : hammingNorm e = code.t then some ⟨e, h⟩ else none

/-- Implicit-rejection `FO-notbot` KEM over `niederreiterPKE code ht` with uniform weight-`t`
messages `McElieceError n code.t` and uniform shared keys `K`. -/
@[expose] noncomputable def niederreiterFOScheme {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) (K : Type) [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (NiederreiterPK r n) (NiederreiterSK r n) (McElieceError n code.t)
      Unit (Fin r → ZMod 2) K where
  pke := niederreiterPKE code
  sampleMsg :=
    letI : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
    ProbComp.uniform (McElieceError n code.t)
  sampleKey := ProbComp.uniform K

/-- **Perfect (`δ = 0`) correctness of `niederreiterPKE`**: every supported masked parity-check key
pair `(M * H * P, (M, P))` and weight-`t` plaintext `e` decrypts deterministically to `some e`,
giving `ExplicitCoinPKE.DeltaCorrect 0`. -/
theorem deltaCorrect_niederreiterPKE_zero {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) :
    letI : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
    (niederreiterPKE code).DeltaCorrect 0 := by
  let : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
  refine ExplicitCoinPKE.deltaCorrect_zero_of_perfect (niederreiterPKE code)
    fun pk sk hsupp e _ _ => ?_
  dsimp only [niederreiterPKE] at hsupp ⊢
  supp_cases hsupp
  have hM : IsUnit sk.fst.val.det := (Matrix.isUnit_iff_isUnit_det sk.fst.val).mp sk.fst.isUnit
  have hdec := niederreiterDecrypt_isSyndromeDecoder (P := sk.snd) hM code.hsyn e.val e.property.le
  rw [hdec, Option.bind_some, dite_eq_left e.property]

/-- **Classic McEliece Niederreiter FO-QROM IND-CCA2 bound (zero decryption-failure penalty)**:
for any `code : FiniteCode k r n` (`code.t ≤ n`), any `q`-query quantum IND-CCA2 adversary `A`
with coherent `(G, H, Decaps_≠c*)` oracle access satisfies
`Adv^{FO-QROM}(A) ≤ 4 * q / √(n.choose code.t) + 2 * √(q * foQromFindProb)`. -/
theorem niederreiter_foQrom_advantage_le_semiclassical {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp Unit K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (NiederreiterPK r n) (McElieceError n code.t) (Fin r → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (niederreiterFOScheme code ht K) step A)
      (foQromIdealGame (niederreiterFOScheme code ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (n.choose code.t : ℝ) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb (niederreiterFOScheme code ht K) step A) := by
  let : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
  have hbound := advantage_foQrom_le_semiclassical (niederreiterFOScheme code ht K)
    (by simp only [niederreiterFOScheme, ProbComp.eval_uniform])
    (deltaCorrect_niederreiterPKE_zero code ht) step A
  simpa only [card_mcElieceError, Real.sqrt_zero, mul_zero, add_zero] using hbound

/-- **Classic McEliece Niederreiter FO-QROM IND-CCA2 bound via exact keyless IND-CPA game**
(`δ = 0`, zero discretization loss). -/
theorem niederreiter_foQrom_advantage_le_keylessCpa {k r n : ℕ} (code : FiniteCode k r n)
    (ht : code.t ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp Unit K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (NiederreiterPK r n) (McElieceError n code.t) (Fin r → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (niederreiterFOScheme code ht K) step A)
      (foQromIdealGame (niederreiterFOScheme code ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (n.choose code.t : ℝ) +
        2 * Real.sqrt ((A.queryBound : ℝ) * (
          (Game.advantage
            (foQromKeylessCpaGame (niederreiterFOScheme code ht K) step A true)
            (foQromKeylessCpaGame (niederreiterFOScheme code ht K) step A false) : ℝ) +
          4 * (A.queryBound : ℝ) / (n.choose code.t : ℝ))) := by
  let : Nonempty (McElieceError n code.t) := nonempty_mcElieceError ht
  have hfo := niederreiter_foQrom_advantage_le_semiclassical code ht step A
  have hcpa := foQromFindProb_le_keylessCpaGame_advantage (niederreiterFOScheme code ht K)
    (by simp only [niederreiterFOScheme, ProbComp.eval_uniform]) step A
  rw [card_mcElieceError] at hcpa
  refine hfo.trans ?_
  gcongr

/-! ### 3. Binary irreducible Goppa instantiation and `WordEquivalence` OW-CPA link -/

/-- Implicit-rejection `FO-notbot` Niederreiter KEM instantiated directly from a binary
irreducible Goppa code `(L, g)` over a finite characteristic-`2` field `F`. -/
@[expose] noncomputable def goppaNiederreiterFOScheme {F : Type*} [Field F] [Finite F]
    [CharP F 2] {n : ℕ} (P : GoppaParams F n) (hirr : Irreducible P.poly)
    (ht : P.poly.natDegree ≤ n) (K : Type) [Fintype K] [Nonempty K] :
    FujisakiOkamoto.Scheme (NiederreiterPK (goppaCodim P) n) (NiederreiterSK (goppaCodim P) n)
      (McElieceError n P.poly.natDegree) Unit (Fin (goppaCodim P) → ZMod 2) K :=
  niederreiterFOScheme (goppaFiniteCodeOfIrreducible P hirr) ht K

/-- **Binary irreducible Goppa Niederreiter FO-QROM IND-CCA2 bound (`δ = 0`)**: every binary
irreducible Goppa code `(L, g)` yields a zero-failure Niederreiter `FO-notbot` KEM satisfying
the tight semi-classical QROM IND-CCA2 bound. -/
theorem goppaNiederreiter_foQrom_advantage_le_semiclassical {F : Type*} [Field F] [Finite F]
    [CharP F 2] {n : ℕ} (P : GoppaParams F n) (hirr : Irreducible P.poly)
    (ht : P.poly.natDegree ≤ n) {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp Unit K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (NiederreiterPK (goppaCodim P) n) (McElieceError n P.poly.natDegree)
      (Fin (goppaCodim P) → ZMod 2) V W K) :
    (Game.advantage
      (foQromRealGame (goppaNiederreiterFOScheme P hirr ht K) step A)
      (foQromIdealGame (goppaNiederreiterFOScheme P hirr ht K) step A) : ℝ) ≤
      4 * (A.queryBound : ℝ) / Real.sqrt (n.choose P.poly.natDegree : ℝ) +
        2 * Real.sqrt ((A.queryBound : ℝ) *
          foQromFindProb (goppaNiederreiterFOScheme P hirr ht K) step A) :=
  niederreiter_foQrom_advantage_le_semiclassical (goppaFiniteCodeOfIrreducible P hirr) ht step A

/-- **Combined OW-CPA equivalence and per-parameter FO-QROM IND-CCA2 bridge**: for any
`params : WordCodeParams` whose code radius satisfies `(params.code κ).t ≤ params.blockLen κ`,
word-level McEliece and Niederreiter OW-CPA security are equivalent (`WordEquivalence`) and the
finite Niederreiter `FO-notbot` KEM at every parameter `κ` satisfies the zero-failure QROM
IND-CCA2 bound. -/
theorem wordParams_niederreiter_owcpa_and_foQrom (params : WordCodeParams) (κ : ℕ)
    (ht : (params.code κ).t ≤ params.blockLen κ)
    {K V W : Type} [Fintype K] [Nonempty K] [Fintype V] [Fintype W]
    (step : FOQromResp Unit K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary (NiederreiterPK (params.codim κ) (params.blockLen κ))
      (McElieceError (params.blockLen κ) (params.code κ).t)
      (Fin (params.codim κ) → ZMod 2) V W K) :
    (WordMcElieceOWCPA params ↔ WordNiederreiterOWCPA params) ∧
      (Game.advantage
        (foQromRealGame (niederreiterFOScheme (params.code κ) ht K) step A)
        (foQromIdealGame (niederreiterFOScheme (params.code κ) ht K) step A) : ℝ) ≤
        4 * (A.queryBound : ℝ) / Real.sqrt ((params.blockLen κ).choose (params.code κ).t : ℝ) +
          2 * Real.sqrt ((A.queryBound : ℝ) *
            foQromFindProb (niederreiterFOScheme (params.code κ) ht K) step A) :=
  ⟨wordMcElieceOWCPA_iff_wordNiederreiterOWCPA params,
    niederreiter_foQrom_advantage_le_semiclassical (params.code κ) ht step A⟩

/-! ### 4. Classic McEliece parameter sets and kernel-checked sanity invariants -/

/-- Parameter record for a binary irreducible Goppa Classic McEliece Niederreiter KEM instance
over `𝔽_{2^m}` with support size `n` and Goppa polynomial degree `t`. -/
structure ClassicMcElieceParams where
  /-- Extension degree `m` of the binary field `𝔽_{2^m}`. -/
  m : ℕ
  /-- Code block length `n`. -/
  n : ℕ
  /-- Irreducible Goppa polynomial degree / error weight `t`. -/
  t : ℕ
  /-- Positive field extension degree. -/
  m_pos : 0 < m
  /-- Positive error weight. -/
  t_pos : 0 < t
  /-- Evaluation support fits inside `𝔽_{2^m}`. -/
  n_le_pow : n ≤ 2 ^ m
  /-- Co-dimension `m * t` is strictly smaller than block length `n`, giving positive dimension. -/
  mt_lt_n : m * t < n
  /-- Binary Goppa distance lower bound `2 * t + 1` fits inside `n`. -/
  dist_le_n : 2 * t + 1 ≤ n

namespace ClassicMcElieceParams

/-- Maximum Goppa co-dimension `r = m * t`. -/
@[expose] def codim (P : ClassicMcElieceParams) : ℕ := P.m * P.t

/-- Guaranteed minimum Goppa code dimension `k = n - m * t`. -/
@[expose] def dim (P : ClassicMcElieceParams) : ℕ := P.n - P.codim

/-- Binary Goppa distance doubling lower bound `2 * t + 1`. -/
@[expose] def minDistLower (P : ClassicMcElieceParams) : ℕ := 2 * P.t + 1

@[simp, scoped grind =]
theorem dim_add_codim (P : ClassicMcElieceParams) : P.dim + P.codim = P.n :=
  Nat.sub_add_cancel P.mt_lt_n.le

/-- Every Classic McEliece parameter record has positive information dimension `0 < P.dim`. -/
theorem dim_pos (P : ClassicMcElieceParams) : 0 < P.dim := by
  have h := P.mt_lt_n
  unfold dim codim
  omega

scoped grind_pattern dim_pos => P.dim

/-- Error weight `t` fits strictly inside block length `n`. -/
theorem t_lt_n (P : ClassicMcElieceParams) : P.t < P.n := by
  have h := P.dist_le_n
  omega

scoped grind_pattern t_lt_n => P.t

end ClassicMcElieceParams

/-- Classic McEliece parameter set `mceliece348864` (`m = 12, n = 3488, t = 64, k = 2720`). -/
@[expose] def mceliece348864 : ClassicMcElieceParams where
  m := 12
  n := 3488
  t := 64
  m_pos := by decide
  t_pos := by decide
  n_le_pow := by decide
  mt_lt_n := by decide
  dist_le_n := by decide

/-- Classic McEliece parameter set `mceliece460896` (`m = 13, n = 4608, t = 96, k = 3360`). -/
@[expose] def mceliece460896 : ClassicMcElieceParams where
  m := 13
  n := 4608
  t := 96
  m_pos := by decide
  t_pos := by decide
  n_le_pow := by decide
  mt_lt_n := by decide
  dist_le_n := by decide

/-- Classic McEliece parameter set `mceliece6688128` (`m = 13, n = 6688, t = 128, k = 5024`). -/
@[expose] def mceliece6688128 : ClassicMcElieceParams where
  m := 13
  n := 6688
  t := 128
  m_pos := by decide
  t_pos := by decide
  n_le_pow := by decide
  mt_lt_n := by decide
  dist_le_n := by decide

private theorem irreducibleGoppa3Params_deg_le :
    irreducibleGoppa3Params.poly.natDegree ≤ 3 := by
  change (Polynomial.X : Polynomial (BinaryField 2)).natDegree ≤ 3
  rw [Polynomial.natDegree_X]
  decide

/-- Inline `q = 1` non-vacuity check instantiating
`goppaNiederreiter_foQrom_advantage_le_semiclassical` on the concrete binary irreducible Goppa
code `irreducibleGoppa3Params` (`n = 3, t = 1`). -/
private example :
    let step : FOQromResp Unit Bool → (EuclideanSpace ℂ Unit ≃ₗᵢ[ℂ] EuclideanSpace ℂ Unit) :=
      fun _ => LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Unit)
    let A : FOQromAdversary (NiederreiterPK (goppaCodim irreducibleGoppa3Params) 3)
        (McElieceError 3 irreducibleGoppa3Params.poly.natDegree)
        (Fin (goppaCodim irreducibleGoppa3Params) → ZMod 2) Unit Unit Bool :=
      { alg := fun _ =>
          { queries := 1
            init := ket (FOQromQuery.hashG
              (Classical.choice (nonempty_mcElieceError irreducibleGoppa3Params_deg_le)), (), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun _ => ∅
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    (Game.advantage
      (foQromRealGame
        (goppaNiederreiterFOScheme irreducibleGoppa3Params irreducible_irreducibleGoppa3Params
          irreducibleGoppa3Params_deg_le Bool) step A)
      (foQromIdealGame
        (goppaNiederreiterFOScheme irreducibleGoppa3Params irreducible_irreducibleGoppa3Params
          irreducibleGoppa3Params_deg_le Bool) step A) : ℝ) ≤
      4 * (1 : ℝ) / Real.sqrt ((3 : ℕ).choose irreducibleGoppa3Params.poly.natDegree : ℝ) +
        2 * Real.sqrt ((1 : ℝ) *
          foQromFindProb
            (goppaNiederreiterFOScheme irreducibleGoppa3Params irreducible_irreducibleGoppa3Params
              irreducibleGoppa3Params_deg_le Bool) step A) := by
  intro step A
  simpa only [A, Nat.cast_one] using
    goppaNiederreiter_foQrom_advantage_le_semiclassical irreducibleGoppa3Params
      irreducible_irreducibleGoppa3Params irreducibleGoppa3Params_deg_le step A

end Cslib.Crypto.Protocols.McEliece
