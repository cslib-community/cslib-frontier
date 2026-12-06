/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MuSig
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for MuSig1 and MuSig2 Key-Aggregation Schnorr Multi-Signatures

Concrete executable checks (`decide` and `decide +kernel`) over `ZMod 7` and `ZMod 11`,
permutation invariance and second-distinct-key optimization checks (including constant and empty
public-key vectors), exact `PMF` uniformity point-mass evaluations, and negative boundary witnesses
(naive rogue-key defeat under key aggregation, corrupted partial signature, wrong binding scalar,
and `ν = 0` nonce collapse).
-/

public section

namespace CslibFrontierTests.Crypto.MuSig

open Cslib.Crypto.Protocols.MuSig Cslib.Crypto.Protocols.AdaptorSig
open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Hoisted fixtures over `ZMod 7` and `ZMod 11` -/

/-- Signature challenge hash over `ZMod 7`. -/
@[expose] def hSig7 (pk R m : ZMod 7) : ZMod 7 :=
  pk + 2 * R + m + 1

/-- Permutation-invariant key-aggregation hash over `ZMod 7`. -/
@[expose] def hAgg7 {n : ℕ} (pks : Fin n → ZMod 7) (k : ZMod 7) : ZMod 7 :=
  (∑ i : Fin n, pks i * pks i) + k + 1

/-- MuSig2 nonce-binding hash over `ZMod 7`. -/
@[expose] def hNon7 {ν : ℕ} (pk : ZMod 7) (rAgg : Fin ν → ZMod 7) (m : ZMod 7) : ZMod 7 :=
  pk + (∑ j : Fin ν, ((j : ℕ) + 1 : ZMod 7) * rAgg j) + m + 3

/-- Three honest secret keys over `ZMod 7`. -/
@[expose] def sks7 : Fin 3 → ZMod 7 := ![3, 5, 2]

/-- Public keys corresponding to `sks7` with generator `g = 1`. -/
@[expose] def pks7 : Fin 3 → ZMod 7 := ![3, 5, 2]

/-- Repeated-first-key list with two distinct non-first keys for testing BIP-327 first-match
selection (`5` before `2`). -/
@[expose] def pks7Opt : Fin 4 → ZMod 7 := ![3, 3, 5, 2]

/-- Four honest secret keys corresponding to `pks7Opt` with generator `g = 1`. -/
@[expose] def sks7Opt : Fin 4 → ZMod 7 := ![3, 3, 5, 2]

/-- Single-nonce vector for MuSig1 (`n = 4`) over `ZMod 7`. -/
@[expose] def r1ZMod7Opt : Fin 4 → ZMod 7 := ![4, 1, 6, 3]

/-- Two-nonce matrix for MuSig2 (`n = 4, ν = 2`) over `ZMod 7`. -/
@[expose] def r2ZMod7Opt : Fin 4 → Fin 2 → ZMod 7 :=
  ![![4, 2], ![1, 5], ![6, 3], ![2, 4]]

/-- Single-nonce vector for MuSig1 (`n = 3`) over `ZMod 7`. -/
@[expose] def r1ZMod7 : Fin 3 → ZMod 7 := ![4, 1, 6]

/-- Two-nonce matrix for MuSig2 (`n = 3, ν = 2`) over `ZMod 7`. -/
@[expose] def r2ZMod7 : Fin 3 → Fin 2 → ZMod 7 :=
  ![![4, 2], ![1, 5], ![6, 3]]

/-- Public commitments corresponding to `r2ZMod7` with generator `g = 1`. -/
@[expose] def rPub2ZMod7 : Fin 3 → Fin 2 → ZMod 7 :=
  ![![4, 2], ![1, 5], ![6, 3]]

/-- Signature challenge hash over `ZMod 11`. -/
@[expose] def hSig11 (pk R m : ZMod 11) : ZMod 11 :=
  3 * pk + R + 2 * m + 1

/-- Key-aggregation hash over `ZMod 11`. -/
@[expose] def hAgg11 {n : ℕ} (pks : Fin n → ZMod 11) (k : ZMod 11) : ZMod 11 :=
  (∑ i : Fin n, pks i) + 2 * k + 1

/-- MuSig2 nonce-binding hash over `ZMod 11`. -/
@[expose] def hNon11 {ν : ℕ} (pk : ZMod 11) (rAgg : Fin ν → ZMod 11) (m : ZMod 11) : ZMod 11 :=
  pk + (∑ j : Fin ν, rAgg j) + m + 2

/-- Three honest secret keys over `ZMod 11` with non-`1` generator `g = 2`. -/
@[expose] def sks11 : Fin 3 → ZMod 11 := ![2, 7, 4]

/-- Public keys `sks11 i • 2` over `ZMod 11`. -/
@[expose] def pks11 : Fin 3 → ZMod 11 := ![4, 3, 8]

/-- Four-nonce matrix for MuSig2 (`n = 3, ν = 4`) over `ZMod 11`. -/
@[expose] def r4ZMod11 : Fin 3 → Fin 4 → ZMod 11 :=
  ![![1, 3, 5, 7], ![2, 4, 6, 8], ![9, 10, 1, 2]]

/-- Public commitments `r4ZMod11 i j • 2` over `ZMod 11`. -/
@[expose] def rPub4ZMod11 : Fin 3 → Fin 4 → ZMod 11 :=
  fun i j => r4ZMod11 i j • (2 : ZMod 11)

/-! ### Rogue-key attack, MuSig1 completeness, order invariance, and optimization -/

/-- Exhaustive naive rogue-key attack over `ZMod 7`: both the `2`-signer pair `![3, 2]` and the
`3`-signer rogue update forge valid standard Schnorr signatures for every `(r, m)`. -/
theorem zmod7_naive_rogue_key_forgery :
    naiveRoguePks (1 : ZMod 7) ![3, 0] 1 (5 : ZMod 7) = ![3, 2] ∧
    naiveAggPk (![3, 2] : Fin 2 → ZMod 7) = (5 : ZMod 7) • (1 : ZMod 7) ∧
    (∀ r m : ZMod 7,
      verify (1 : ZMod 7) hSig7 (naiveAggPk ![3, 2]) m (schnorrSign (1 : ZMod 7) hSig7 5 m r)) ∧
    (∀ r m : ZMod 7,
      verify (1 : ZMod 7) hSig7 (naiveAggPk (naiveRoguePks 1 ![3, 6, 0] 1 (4 : ZMod 7))) m
        (schnorrSign (1 : ZMod 7) hSig7 4 m r)) := by
  decide +kernel

/-- MuSig1 (`n = 3`) completeness across all messages `m : ZMod 7`, first-match, constant, and
empty boundary checks for `secondDistinctKey?`, and end-to-end MuSig1 and MuSig2 signing and
verification using the optimized key-aggregation coefficient `aggCoeffOpt hAgg7` across both
`aggPk` and partial/aggregate signing and verification. -/
theorem zmod7_musig1_completeness_and_opt :
    (∀ m : ZMod 7,
      verify (1 : ZMod 7) hSig7 (aggPk hAgg7 pks7) m
        (musig1Aggregate (∑ i : Fin 3, r1ZMod7 i • 1)
          (fun i => musig1PartialSig hAgg7 hSig7 pks7 (∑ i : Fin 3, r1ZMod7 i • 1) m i
            (r1ZMod7 i) (sks7 i)))) ∧
    secondDistinctKey? pks7Opt = some 5 ∧
    secondDistinctKey? (![3, 3, 3] : Fin 3 → ZMod 7) = none ∧
    secondDistinctKey? (Fin.elim0 : Fin 0 → ZMod 7) = none ∧
    aggCoeffOpt hAgg7 pks7Opt 5 = 1 ∧
    aggCoeffOpt hAgg7 pks7Opt 2 = hAgg7 pks7Opt 2 ∧
    aggCoeffOpt hAgg7 pks7Opt 3 = hAgg7 pks7Opt 3 ∧
    verify (1 : ZMod 7) hSig7 (aggPk (aggCoeffOpt hAgg7) pks7Opt) 4
      (musig1Aggregate (∑ i : Fin 4, r1ZMod7Opt i • 1)
        (fun i => musig1PartialSig (aggCoeffOpt hAgg7) hSig7 pks7Opt
          (∑ i : Fin 4, r1ZMod7Opt i • 1) 4 i (r1ZMod7Opt i) (sks7Opt i))) ∧
    (∀ i : Fin 4,
      musig2VerifyPartial (1 : ZMod 7) (aggCoeffOpt hAgg7) hNon7 hSig7 pks7Opt r2ZMod7Opt 4 i
        (musig2PartialSig (aggCoeffOpt hAgg7) hNon7 hSig7 pks7Opt r2ZMod7Opt 4 i
          (r2ZMod7Opt i) (sks7Opt i))) ∧
    verify (1 : ZMod 7) hSig7 (aggPk (aggCoeffOpt hAgg7) pks7Opt) 4
      (musig2Aggregate (aggCoeffOpt hAgg7) hNon7 pks7Opt r2ZMod7Opt 4
        (fun i => musig2PartialSig (aggCoeffOpt hAgg7) hNon7 hSig7 pks7Opt r2ZMod7Opt 4 i
          (r2ZMod7Opt i) (sks7Opt i))) := by
  decide +kernel

/-- Permutation invariance (`aggPk_comp_equiv`) instantiated on `pks7` under `Equiv.swap 0 2`. -/
theorem zmod7_aggPk_perm_invariant :
    aggPk hAgg7 (pks7 ∘ Equiv.swap (0 : Fin 3) 2) = aggPk hAgg7 pks7 := by
  refine aggPk_comp_equiv hAgg7 pks7 (Equiv.swap (0 : Fin 3) 2) fun pk => ?_
  simp only [hAgg7]
  rw [Fintype.sum_equiv (Equiv.swap (0 : Fin 3) 2)
    (fun i => (pks7 ∘ Equiv.swap (0 : Fin 3) 2) i * (pks7 ∘ Equiv.swap (0 : Fin 3) 2) i)
    (fun j => pks7 j * pks7 j) (fun _ => rfl)]

/-! ### MuSig2 partial/aggregate completeness and `PMF` uniformity -/

/-- Exhaustive MuSig2 (`n = 3, ν = 2`) partial and aggregate completeness over `ZMod 7` for all
messages `m`. -/
theorem zmod7_musig2_completeness :
    ∀ m : ZMod 7,
      (∀ i : Fin 3,
        musig2VerifyPartial (1 : ZMod 7) hAgg7 hNon7 hSig7 pks7 rPub2ZMod7 m i
          (musig2PartialSig hAgg7 hNon7 hSig7 pks7 rPub2ZMod7 m i (r2ZMod7 i) (sks7 i))) ∧
      verify (1 : ZMod 7) hSig7 (aggPk hAgg7 pks7) m
        (musig2Aggregate hAgg7 hNon7 pks7 rPub2ZMod7 m
          (fun i => musig2PartialSig hAgg7 hNon7 hSig7 pks7 rPub2ZMod7 m i
            (r2ZMod7 i) (sks7 i))) := by
  decide +kernel

/-- MuSig2 (`n = 3, ν = 4`) partial and aggregate verification over `ZMod 11` with non-`1`
generator `g = 2`, checked executably by `decide +kernel`. -/
theorem zmod11_musig2_completeness :
    (∀ i : Fin 3,
      musig2VerifyPartial (2 : ZMod 11) hAgg11 hNon11 hSig11 pks11 rPub4ZMod11 6 i
        (musig2PartialSig hAgg11 hNon11 hSig11 pks11 rPub4ZMod11 6 i
          (r4ZMod11 i) (sks11 i))) ∧
    verify (2 : ZMod 11) hSig11 (aggPk hAgg11 pks11) 6
      (musig2Aggregate hAgg11 hNon11 pks11 rPub4ZMod11 6
        (fun i => musig2PartialSig hAgg11 hNon11 hSig11 pks11 rPub4ZMod11 6 i
          (r4ZMod11 i) (sks11 i))) := by
  decide +kernel

/-- Exact `PMF` uniformity over `ZMod 7` (`ν = 2`, fixed `b = 5`) and `ZMod 11` (`ν = 4`,
`g = 2 ≠ 0`): one honest signer yields point mass `7⁻¹` for the aggregate effective nonce scalar
and `11⁻¹` for the aggregate public nonce element. -/
theorem musig2_pmf_uniformity_witnesses :
    ((PMF.uniformOfFintype (ZMod 7)).map fun r0 =>
        ∑ i : Fin 3,
          musig2EffNonce (Function.update r2ZMod7 1 (Function.update (r2ZMod7 1) 0 r0) i) 5) 4 =
      (7 : ℝ≥0∞)⁻¹ ∧
    ((PMF.uniformOfFintype (ZMod 11)).map fun r0 =>
        musig2AggNonce
          (Function.update rPub4ZMod11 2
            (Function.update (rPub4ZMod11 2) 1 (r0 • (2 : ZMod 11)))) 1) 9 =
      (11 : ℝ≥0∞)⁻¹ := by
  have h1 := map_musig2EffNonce_uniform (by decide : 0 < 2) (1 : Fin 3) r2ZMod7 5
  have h0eq : (⟨0, (by decide : 0 < 2)⟩ : Fin 2) = 0 := rfl
  rw [h0eq] at h1
  have hcard11 : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  have hg2 : (2 : ZMod 11) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h2 := map_musig2AggNonce_uniform hcard11 (2 : ZMod 11) hg2 (2 : Fin 3) rPub4ZMod11 1
  constructor
  · rw [h1, PMF.uniformOfFintype_apply, ZMod.card]
    norm_num
  · rw [h2, PMF.uniformOfFintype_apply, ZMod.card]
    norm_num

/-! ### Negative and boundary witnesses -/

/-- Negative boundaries over `ZMod 7`: (1) under key aggregation `hAgg7`, the naive rogue key
pair `![3, 2]` does NOT yield `5 • 1` and its forged signature fails; (2) corrupting signer `1`'s
MuSig2 partial signature breaks both partial verification and aggregate verification; (3) a
wrong binding scalar `b' ≠ b` fails verification; and (4) `ν = 0` collapses `R = 0`. -/
theorem musig_negative_boundaries :
    aggPk hAgg7 ![3, 2] ≠ 5 • (1 : ZMod 7) ∧
    ¬ verify (1 : ZMod 7) hSig7 (aggPk hAgg7 ![3, 2]) 4
        (schnorrSign (1 : ZMod 7) hSig7 5 4 2) ∧
    ¬ musig2VerifyPartial (1 : ZMod 7) hAgg7 hNon7 hSig7 pks7 rPub2ZMod7 4 1
        (musig2PartialSig hAgg7 hNon7 hSig7 pks7 rPub2ZMod7 4 1 (r2ZMod7 1) (sks7 1) + 1) ∧
    ¬ verify (1 : ZMod 7) hSig7 (aggPk hAgg7 pks7) 4
        (musig2Aggregate hAgg7 hNon7 pks7 rPub2ZMod7 4
          (Function.update
            (fun i => musig2PartialSig hAgg7 hNon7 hSig7 pks7 rPub2ZMod7 4 i
              (r2ZMod7 i) (sks7 i))
            1
            (musig2PartialSig hAgg7 hNon7 hSig7 pks7 rPub2ZMod7 4 1
              (r2ZMod7 1) (sks7 1) + 1))) ∧
    ¬ verify (1 : ZMod 7) hSig7 (aggPk hAgg7 pks7) 4
        ⟨musig2EffAggNonce (musig2AggNonce rPub2ZMod7)
            (hNon7 (aggPk hAgg7 pks7) (musig2AggNonce rPub2ZMod7) 4 + 1),
          (musig2Aggregate hAgg7 hNon7 pks7 rPub2ZMod7 4
            (fun i => musig2PartialSig hAgg7 hNon7 hSig7 pks7 rPub2ZMod7 4 i
              (r2ZMod7 i) (sks7 i))).s⟩ ∧
    musig2EffAggNonce (fun j : Fin 0 => Fin.elim0 (α := ZMod 7) j) (3 : ZMod 7) = (0 : ZMod 7) := by
  decide

end CslibFrontierTests.Crypto.MuSig
