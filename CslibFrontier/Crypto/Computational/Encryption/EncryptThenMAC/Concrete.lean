/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Concrete Resource Transfers and Bounds for Encrypt-then-MAC

This module establishes finite concrete `(t, q)` and `q`-query security inequalities and
caller-supplied reduction transfers for Encrypt-then-MAC (`encryptThenMAC E M hctLen`) and its
PRF-based instantiation (`prfEncryptThenMAC`), reusing
`CslibFrontier/Crypto/Computational/Encryption/EncryptThenMAC.lean`,
`CslibFrontier/Crypto/Computational/Encryption/Authenticated.lean`,
`CslibFrontier/Crypto/Computational/MAC.lean`, and `CslibFrontier/Crypto/Game/Concrete.lean`.

## Resource and model scope (`#5285`, `#11120`, `#11131`)

* **Unfolded concrete predicates:** Every concrete theorem directly uses
  `Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin`, without extra
  security-notion wrapper abbreviations or transition-only per-parameter asymptotic headlines.
* **Time-unbounded `Game.WithinQueries` caveat:** The `*Queries` theorems (`#1–#10`) take
  premises over **time-unbounded** query-bounded (`Game.WithinQueries`) adversaries. Against such
  adversaries, PRF, IND-CPA, and SUF-CMA premises cannot hold with small error `ε` for standard
  computational primitives: e.g., for a length-preserving PRF with `n`-bit keys, an unbounded
  `2`-query adversary recovers a key by brute force with advantage `≥ 1 - 2⁻ⁿ`, and `prfCipher` /
  `prfMAC` are likewise broken.
* **Transition-only `Game.WithinTimeAndQueries` caveat (`#5285`):** `Game.WithinTimeAndQueries`
  bounds transition steps `t` and queries `q` at parameter `n` without bounding Turing-machine
  description (finite-control) size. Consequently, all conditional `(t, q)` transfers against
  computational primitives remain conditional over transition-only schedules until shared
  description budgets (`#5285`) are available; only information-theoretic or zero-query (`q = 0`)
  instances have unconditional small-error concrete security under this model.
* **Direct finite inequalities:** `advantage_ccaGame_encryptThenMAC_le`,
  `advantage_ccaGame_encryptThenMAC_le_of_withinTimeAndQueries`,
  `advantage_ccaGame_prfEncryptThenMAC_le`, and
  `advantage_ccaGame_prfEncryptThenMAC_le_of_withinTimeAndQueries` state unconditional finite
  inequalities relating target CCA games to the constructed reducers (`etmToCPAAdversary`,
  `etmToMACForger`, `ccaToCPAAdversary`, `ccaToCIHiddenBitAdversary`, `cpaToPrfDistinguisher`,
  `macToPrfDistinguisher`, and `MACScheme.reindexForger`).

## Main results

* `Cslib.Crypto.isQueryBounded_cpaToPrfDistinguisher`,
  `Cslib.Crypto.advantage_ccaGame_le_two_mul_exact`,
  `Cslib.Crypto.advantage_ccaGame_encryptThenMAC_le`,
  `Cslib.Crypto.advantage_ccaGame_encryptThenMAC_le_of_withinTimeAndQueries`,
  `Cslib.Crypto.advantage_ccaGame_prfEncryptThenMAC_le`,
  `Cslib.Crypto.advantage_ccaGame_prfEncryptThenMAC_le_of_withinTimeAndQueries`: query
  preservation and unconditional finite advantage inequalities against constructed reducers.
* `Cslib.Crypto.intctxtWithin_encryptThenMAC_of_reduction_le`,
  `Cslib.Crypto.oneTimeINTCTXTWithin_encryptThenMAC_of_reduction_le`,
  `Cslib.Crypto.indcpaWithin_encryptThenMAC_of_reduction_le`,
  `Cslib.Crypto.oneTimeINDCPAWithin_encryptThenMAC_of_reduction_le`,
  `Cslib.Crypto.indccaWithin_of_aeWithin_of_reduction_le`,
  `Cslib.Crypto.indccaWithin_encryptThenMAC_of_reduction_le`,
  `Cslib.Crypto.indcpaWithin_prfCipher_of_reduction_le`,
  `Cslib.Crypto.sufcmaWithin_prfMAC_of_reduction_le`,
  `Cslib.Crypto.sufcmaWithin_reindex_of_reduction_le`,
  `Cslib.Crypto.indccaWithin_prfEncryptThenMAC_of_reduction_le`: conditional concrete reduction step
  helpers over caller-supplied `(Within, mapRes)`.
* `Cslib.Crypto.intctxtQueries_encryptThenMAC`,
  `Cslib.Crypto.oneTimeINTCTXTQueries_encryptThenMAC`,
  `Cslib.Crypto.indcpaQueries_encryptThenMAC`,
  `Cslib.Crypto.oneTimeINDCPAQueries_encryptThenMAC`, `Cslib.Crypto.indccaQueries_of_aeQueries`,
  `Cslib.Crypto.indccaQueries_encryptThenMAC`, `Cslib.Crypto.indcpaQueries_prfCipher`,
  `Cslib.Crypto.sufcmaQueries_prfMAC`, `Cslib.Crypto.sufcmaQueries_reindex`,
  `Cslib.Crypto.indccaQueries_prfEncryptThenMAC`: time-unbounded `q`-query transfers (`#1–#10`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 5.3–5.4, 6.1–6.2, 7.6, and Chapter 9, Sections 9.1–9.4.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Query-Count Preservation and Unconditional Finite Advantage Bounds -/

/-- Query-count preservation for `cpaToPrfDistinguisher`: each encryption query of `adversary n []`
triggers at most one PRF query ([BonehShoup2023], Theorem 5.2). -/
theorem isQueryBounded_cpaToPrfDistinguisher {adversary : OracleDistinguisher}
    {bit : Bool} {n Q : ℕ} (hq : (adversary n []).IsQueryBounded Q) :
    (cpaToPrfDistinguisher adversary bit n []).IsQueryBounded Q := by
  unfold cpaToPrfDistinguisher ProbOracleComp.IsQueryBounded
  rw [OracleComp.isCostBounded_map_iff]
  refine OracleComp.IsCostBounded.run_interpret (fun q _ => ?_) hq ()
  rcases q with m | req
  · simp [OracleComp.sumHandler, OracleComp.isCostBounded_map_iff,
      ProbOracleComp.IsQueryBounded.sample]
  · dsimp only [OracleComp.sumHandler, Sum.elim_inr, cpaToPrfHandler, StateT.run]
    by_cases hvalid : (undelimit req.2).length = n ∧ (dropDelimited req.2).length = n
    · simp only [hvalid, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      simpa only [zero_add] using
        (ProbOracleComp.IsQueryBounded.sample (BitString.sampleList n)).bind fun r =>
          (OracleComp.isCostBounded_map_iff _ _ _).mpr
            ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    · simp only [beq_iff_eq, Bool.and_eq_true, hvalid, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure ([], ()) 1

/-- Unconditional AE $\Rightarrow$ CCA concrete inequality handling the `qd = 0` boundary cleanly
alongside `SymmetricCipher.advantage_ccaGame_le_two_mul` ([BonehShoup2023], Theorem 9.1). -/
theorem advantage_ccaGame_le_two_mul_exact (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : CCAAdversary) (n qd : ℕ)
    (hqd : SymmetricCipher.IsDecryptionQueryBounded (adversary n []) qd)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    Game.advantage (ProbComp.eval (E.ccaGame adversary false n))
      (ProbComp.eval (E.ccaGame adversary true n)) ≤
      Game.advantage
        (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) false n))
        (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) true n)) +
      4 * (qd : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval
            (E.ciGame (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => qd) adversary)
              n)) := by
  rcases Nat.eq_zero_or_pos qd with rfl | hpos
  · have hrej (b : Bool) : Game.advantage (ProbComp.eval (E.ccaGame adversary b n))
        (ProbComp.eval (E.ccaRejectGame adversary b n)) ≤ 0 := by
      have hsum : (Game.advantage (ProbComp.eval (E.ccaGame adversary b n))
          (ProbComp.eval (E.ccaRejectGame adversary b n)) : ℝ) ≤ 0 := by
        simpa using E.advantage_ccaGame_ccaRejectGame_le_sum ctBound (fun _ => 0) adversary b n
          hqd hctBound
      exact_mod_cast hsum
    have htrue : Game.advantage (ProbComp.eval (E.ccaRejectGame adversary true n))
        (ProbComp.eval (E.ccaGame adversary true n)) ≤ 0 := by
      rw [Game.advantage_comm]
      exact hrej true
    have htr := (Game.advantage_triangle (ProbComp.eval (E.ccaGame adversary false n))
      (ProbComp.eval (E.ccaRejectGame adversary false n))
      (ProbComp.eval (E.ccaGame adversary true n))).trans
      (add_le_add (hrej false) ((Game.advantage_triangle
        (ProbComp.eval (E.ccaRejectGame adversary false n))
        (ProbComp.eval (E.ccaRejectGame adversary true n))
        (ProbComp.eval (E.ccaGame adversary true n))).trans
        (add_le_add le_rfl htrue)))
    rw [← E.eval_cpaGame_ccaToCPAAdversary ctBound adversary false n hctBound,
      ← E.eval_cpaGame_ccaToCPAAdversary ctBound adversary true n hctBound] at htr
    simpa only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add] using htr
  · refine NNReal.coe_le_coe.mp ?_
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
    have h93 := SymmetricCipher.advantage_ccaGame_le_two_mul E ctBound (fun _ => qd) adversary n
      hqd hctBound
    have hdyad : 2 * (dyadicSize (qd - 1) : ℝ) ≤ 4 * (qd : ℝ) := by
      have hd := dyadicSize_le (qd - 1)
      exact_mod_cast (show 2 * dyadicSize (qd - 1) ≤ 4 * qd by omega)
    have hci_nonneg : (0 : ℝ) ≤ Game.succProbability (ProbComp.eval
        (E.ciGame (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => qd) adversary) n)) :=
      NNReal.coe_nonneg _
    exact h93.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hdyad hci_nonneg))

/-- **Finite concrete IND-CCA bound for Encrypt-then-MAC** ([BonehShoup2023], Theorems 9.1–9.2):
every `q`-query CCA adversary against `encryptThenMAC E M hctLen` has distinguishing advantage at
most the CPA advantage of `etmToCPAAdversary M (ccaToCPAAdversary ctBound adv)` against `E` plus
`4 * q` times the SUF-CMA forgery probability of
`etmToMACForger E M tagBound (ccaToCIHiddenBitAdversary ctBound (fun _ => q) adv)` against `M`. -/
theorem advantage_ccaGame_encryptThenMAC_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (ctBound tagBound : ℕ → ℕ)
    (adv : CCAAdversary) (n q : ℕ)
    (hctBound : (encryptThenMAC E M hctLen).CiphertextLengthLE n (ctBound n))
    (htagBound : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (hq : (adv n []).IsQueryBounded q) :
    Game.advantage (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv false n))
      (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv true n)) ≤
      Game.advantage
        (ProbComp.eval
          (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound adv))
            false n))
        (ProbComp.eval
          (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound adv))
            true n)) +
      4 * (q : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval
            (M.sufCmaGame
              (etmToMACForger E M tagBound
                (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => q) adv)) n)) := by
  have hdec := SymmetricCipher.isDecryptionQueryBounded_of_isQueryBounded hq
  have hae := advantage_ccaGame_le_two_mul_exact (encryptThenMAC E M hctLen) ctBound adv n q
    hdec hctBound
  rw [advantage_cpaGame_encryptThenMAC_eq E M hctLen _ n,
    succProbability_ciGame_encryptThenMAC_eq E M hctLen tagBound _ n htagBound] at hae
  exact hae

/-- Concrete `(t, q)` transition-only specialization of `advantage_ccaGame_encryptThenMAC_le` under
`Game.WithinTimeAndQueries encBool n (t, q) adv`, extracting both the `q`-query bound and the
payload-length bound `request.2.length ≤ t` on `adv n []` (transition steps `t` only, without
adversary description-size bounds, `#5285`). -/
theorem advantage_ccaGame_encryptThenMAC_le_of_withinTimeAndQueries (E : SymmetricCipher)
    (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (ctBound tagBound : ℕ → ℕ) (adv : CCAAdversary) (n t q : ℕ)
    (hctBound : (encryptThenMAC E M hctLen).CiphertextLengthLE n (ctBound n))
    (htagBound : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (hwithin : Game.WithinTimeAndQueries encBool n (t, q) adv) :
    (adv n []).QueriesSatisfy (fun request => request.2.length ≤ t) ∧
    Game.advantage (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv false n))
      (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv true n)) ≤
      Game.advantage
        (ProbComp.eval
          (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound adv))
            false n))
        (ProbComp.eval
          (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound adv))
            true n)) +
      4 * (q : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval
            (M.sufCmaGame
              (etmToMACForger E M tagBound
                (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => q) adv)) n)) := by
  obtain ⟨T, hTn, hcomp⟩ := Game.withinOracleTime_iff.mp hwithin.1
  have hlen : (adv n []).QueriesSatisfy fun request => request.2.length ≤ t :=
    (hcomp.on.queriesSatisfy_length_le (n, [])).mono fun _ h => h.trans (by simpa using hTn)
  exact ⟨hlen, advantage_ccaGame_encryptThenMAC_le E M hctLen ctBound tagBound adv n q hctBound
    htagBound hwithin.2⟩

/-- End-to-end finite IND-CCA advantage bound for `prfEncryptThenMAC family hpoly hlen`
([BonehShoup2023], Theorems 5.2, 6.2, and 9.2): bounds the CCA advantage of any `q`-query
adversary by the actual PRF advantages of the constructed distinguishers at `n` and `2 * n` plus
`2 * q ^ 2 / 2 ^ n + 4 * q / 2 ^ (2 * n)`. -/
theorem advantage_ccaGame_prfEncryptThenMAC_le
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (ctBound tagBound : ℕ → ℕ) (adv : CCAAdversary) (n q : ℕ)
    (hctBound : (prfEncryptThenMAC family hpoly hlen).CiphertextLengthLE n (ctBound n))
    (htagBound : ∀ km ∈ (ProbComp.eval
        (((prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)).keyGen n)).support,
      ∀ c, c.length = 2 * n →
      ∀ tag ∈ (ProbComp.eval
        (((prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)).sign km c)).support,
        tag.length ≤ tagBound n)
    (hq : (adv n []).IsQueryBounded q) :
    let etm := prfEncryptThenMAC family hpoly hlen
    let mac := (prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)
    let cpaRed := etmToCPAAdversary mac (SymmetricCipher.ccaToCPAAdversary ctBound adv)
    let ciRed := SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => q) adv
    let forger := MACScheme.reindexForger (fun m => 2 * m)
      (etmToMACForger (prfCipher family hpoly hlen) mac tagBound ciRed)
    Game.advantage (ProbComp.eval (etm.ccaGame adv false n))
      (ProbComp.eval (etm.ccaGame adv true n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher cpaRed false) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher cpaRed false) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher cpaRed true) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher cpaRed true) n)) +
      2 * (q : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n +
      4 * (q : ℝ≥0) *
        (Game.advantage
          (ProbComp.eval (prfRealGame id family (macToPrfDistinguisher forger) (2 * n)))
          (ProbComp.eval (prfIdealGame id id (macToPrfDistinguisher forger) (2 * n))) +
          1 / (2 : ℝ≥0) ^ (2 * n)) := by
  dsimp only
  let M₀ := (prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)
  let forger₀ := etmToMACForger (prfCipher family hpoly hlen) M₀ tagBound
    (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => q) adv)
  let forger := MACScheme.reindexForger (fun m => 2 * m) forger₀
  have hbase := advantage_ccaGame_encryptThenMAC_le (prfCipher family hpoly hlen) M₀
    (prfCipher_ciphertext_length family hpoly hlen) ctBound tagBound adv n q hctBound htagBound hq
  have hcpa_q : (etmToCPAAdversary M₀ (SymmetricCipher.ccaToCPAAdversary ctBound adv) n
      []).IsQueryBounded q :=
    isQueryBounded_etmToCPAAdversary M₀ _ n []
      (SymmetricCipher.isQueryBounded_ccaToCPAAdversary ctBound adv n [] hq)
  have hcpa := advantage_cpaGame_prfCipher_le family hpoly hlen
    (etmToCPAAdversary M₀ (SymmetricCipher.ccaToCPAAdversary ctBound adv)) n q hcpa_q
  have hmac : Game.succProbability (ProbComp.eval (M₀.sufCmaGame forger₀ n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (macToPrfDistinguisher forger) (2 * n)))
        (ProbComp.eval (prfIdealGame id id (macToPrfDistinguisher forger) (2 * n))) +
      1 / (2 : ℝ≥0) ^ (2 * n) := by
    rw [MACScheme.sufCmaGame_reindex (prfMAC family hpoly) (by fun_prop)
      (strictMono_mul_left_of_pos two_pos)]
    exact succProbability_sufCmaGame_prfMAC_le hpoly hlen forger (2 * n)
  refine hbase.trans (NNReal.coe_le_coe.mp ?_)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_one]
  exact add_le_add hcpa (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hmac) (by positivity))

/-- Concrete `(t, q)` transition-only specialization of `advantage_ccaGame_prfEncryptThenMAC_le`
under `Game.WithinTimeAndQueries encBool n (t, q) adv` (transition steps `t` only, without
adversary description-size bounds, `#5285`). -/
theorem advantage_ccaGame_prfEncryptThenMAC_le_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (ctBound tagBound : ℕ → ℕ) (adv : CCAAdversary) (n t q : ℕ)
    (hctBound : (prfEncryptThenMAC family hpoly hlen).CiphertextLengthLE n (ctBound n))
    (htagBound : ∀ km ∈ (ProbComp.eval
        (((prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)).keyGen n)).support,
      ∀ c, c.length = 2 * n →
      ∀ tag ∈ (ProbComp.eval
        (((prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)).sign km c)).support,
        tag.length ≤ tagBound n)
    (hwithin : Game.WithinTimeAndQueries encBool n (t, q) adv) :
    let etm := prfEncryptThenMAC family hpoly hlen
    let mac := (prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)
    let cpaRed := etmToCPAAdversary mac (SymmetricCipher.ccaToCPAAdversary ctBound adv)
    let ciRed := SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => q) adv
    let forger := MACScheme.reindexForger (fun m => 2 * m)
      (etmToMACForger (prfCipher family hpoly hlen) mac tagBound ciRed)
    (adv n []).QueriesSatisfy (fun request => request.2.length ≤ t) ∧
    Game.advantage (ProbComp.eval (etm.ccaGame adv false n))
      (ProbComp.eval (etm.ccaGame adv true n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher cpaRed false) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher cpaRed false) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher cpaRed true) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher cpaRed true) n)) +
      2 * (q : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n +
      4 * (q : ℝ≥0) *
        (Game.advantage
          (ProbComp.eval (prfRealGame id family (macToPrfDistinguisher forger) (2 * n)))
          (ProbComp.eval (prfIdealGame id id (macToPrfDistinguisher forger) (2 * n))) +
          1 / (2 : ℝ≥0) ^ (2 * n)) := by
  obtain ⟨T, hTn, hcomp⟩ := Game.withinOracleTime_iff.mp hwithin.1
  have hlenQ : (adv n []).QueriesSatisfy fun request => request.2.length ≤ t :=
    (hcomp.on.queriesSatisfy_length_le (n, [])).mono fun _ h => h.trans (by simpa using hTn)
  exact ⟨hlenQ, advantage_ccaGame_prfEncryptThenMAC_le hpoly hlen ctBound tagBound adv n q hctBound
    htagBound hwithin.2⟩

/-! ### Conditional Concrete Reduction Step Helpers (`_of_reduction_le`) -/

/-- Conditional concrete reduction step helper for Encrypt-then-MAC ciphertext integrity
([BonehShoup2023], Theorem 9.2): transfers MAC `Game.SuccWithin` across any caller-supplied
`(WithinMAC, WithinCI, mapRes)` preserving `etmToMACForger E M tagBound`. Note that
transition-only `(WithinTimeAndQueries)` or time-unbounded (`WithinQueries`) computational
premises cannot hold with small error until shared description budgets (`#5285`) exist. -/
theorem intctxtWithin_encryptThenMAC_of_reduction_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (tagBound : ℕ → ℕ)
    (htagBound : ∀ n, ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    {ResMAC ResCI : Type*}
    {WithinMAC : ℕ → ResMAC → Forger → Prop}
    {WithinCI : ℕ → ResCI → CIAdversary → Prop}
    {ε_mac : ℕ → ResMAC → ℝ≥0}
    (hmac : Game.SuccWithin (fun adv n => ProbComp.eval (M.sufCmaGame adv n)) WithinMAC ε_mac)
    (mapRes : ℕ → ResCI → ResMAC)
    (hadm : ∀ n r adv, WithinCI n r adv →
      WithinMAC n (mapRes n r) (etmToMACForger E M tagBound adv)) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ciGame adv n))
      WithinCI (fun n r => ε_mac n (mapRes n r)) :=
  (Game.SuccWithin.of_reduction hmac (etmToMACForger E M tagBound) mapRes (fun _ _ => 1)
    (fun _ _ => 0) hadm fun n _ adv _ => by
      rw [succProbability_ciGame_encryptThenMAC_eq E M hctLen tagBound adv n (htagBound n),
        one_mul, add_zero]).mono fun _ _ => by simp

/-- Conditional concrete reduction step helper for one-time Encrypt-then-MAC ciphertext integrity
([BonehShoup2023], Theorem 9.2). -/
theorem oneTimeINTCTXTWithin_encryptThenMAC_of_reduction_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (tagBound : ℕ → ℕ)
    (htagBound : ∀ n, ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    {ResMAC ResCI : Type*}
    {WithinMAC : ℕ → ResMAC → Forger → Prop}
    {WithinCI : ℕ → ResCI → CIAdversary → Prop}
    {ε_mac : ℕ → ResMAC → ℝ≥0}
    (hmac : Game.SuccWithin (fun adv n => ProbComp.eval (M.sufOneTimeGame adv n))
      WithinMAC ε_mac)
    (mapRes : ℕ → ResCI → ResMAC)
    (hadm : ∀ n r adv, WithinCI n r adv →
      WithinMAC n (mapRes n r) (etmToOneTimeMACForger E M tagBound adv)) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ciOneTimeGame adv n))
      WithinCI (fun n r => ε_mac n (mapRes n r)) :=
  (Game.SuccWithin.of_reduction hmac (etmToOneTimeMACForger E M tagBound) mapRes (fun _ _ => 1)
    (fun _ _ => 0) hadm fun n _ adv _ => by
      rw [succProbability_ciOneTimeGame_encryptThenMAC_eq E M hctLen tagBound adv n (htagBound n),
        one_mul, add_zero]).mono fun _ _ => by simp

/-- Conditional concrete reduction step helper for Encrypt-then-MAC IND-CPA security
([BonehShoup2023], Theorem 9.2): transfers `E`'s CPA `Game.IndistinguishableWithin` bound across
any caller-supplied `(WithinSrc, WithinOut, mapRes)` preserving `etmToCPAAdversary M`. -/
theorem indcpaWithin_encryptThenMAC_of_reduction_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    {ResSrc ResTgt : Type*}
    {WithinSrc : ℕ → ResSrc → OracleDistinguisher → Prop}
    {WithinOut : ℕ → ResTgt → OracleDistinguisher → Prop}
    {ε_cpa : ℕ → ResSrc → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) WithinSrc ε_cpa)
    (mapRes : ℕ → ResTgt → ResSrc)
    (hadm : ∀ n r adv, WithinOut n r adv →
      WithinSrc n (mapRes n r) (etmToCPAAdversary M adv)) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv false n))
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv true n))
      WithinOut (fun n r => ε_cpa n (mapRes n r)) :=
  (Game.IndistinguishableWithin.of_reduction hcpa (etmToCPAAdversary M) mapRes (fun _ _ => 1)
    (fun _ _ => 0) hadm fun n _ adv _ => by
      rw [advantage_cpaGame_encryptThenMAC_eq E M hctLen adv n, one_mul, add_zero]).mono
    fun _ _ => by simp

/-- Conditional concrete reduction step helper for one-time Encrypt-then-MAC IND-CPA security
([BonehShoup2023], Theorem 9.2). -/
theorem oneTimeINDCPAWithin_encryptThenMAC_of_reduction_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    {ResSrc ResTgt : Type*}
    {WithinSrc : ℕ → ResSrc → OracleDistinguisher → Prop}
    {WithinOut : ℕ → ResTgt → OracleDistinguisher → Prop}
    {ε_cpa : ℕ → ResSrc → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv true n)) WithinSrc ε_cpa)
    (mapRes : ℕ → ResTgt → ResSrc)
    (hadm : ∀ n r adv, WithinOut n r adv →
      WithinSrc n (mapRes n r) (etmToOneTimeCPAAdversary M adv)) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaOneTimeGame adv true n))
      WithinOut (fun n r => ε_cpa n (mapRes n r)) :=
  (Game.IndistinguishableWithin.of_reduction hcpa (etmToOneTimeCPAAdversary M) mapRes
    (fun _ _ => 1) (fun _ _ => 0) hadm fun n _ adv _ => by
      rw [advantage_cpaOneTimeGame_encryptThenMAC_eq E M hctLen adv n, one_mul, add_zero]).mono
    fun _ _ => by simp

/-- Conditional concrete reduction step helper for AE $\Rightarrow$ CCA composition
([BonehShoup2023], Theorem 9.1): combines CPA `Game.IndistinguishableWithin` and CI
`Game.SuccWithin` bounds along caller-supplied resource maps preserving `ccaToCPAAdversary` and
`ccaToCIHiddenBitAdversary`. -/
theorem indccaWithin_of_aeWithin_of_reduction_le (E : SymmetricCipher)
    {ResCPA ResCI ResCCA : Type*}
    {WithinCPA : ℕ → ResCPA → OracleDistinguisher → Prop}
    {WithinCI : ℕ → ResCI → CIAdversary → Prop}
    {WithinCCA : ℕ → ResCCA → CCAAdversary → Prop}
    {ε_cpa : ℕ → ResCPA → ℝ≥0} {ε_ci : ℕ → ResCI → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) WithinCPA ε_cpa)
    (hci : Game.SuccWithin (fun adv n => ProbComp.eval (E.ciGame adv n)) WithinCI ε_ci)
    (ctBound : ℕ → ℕ) (hctBound : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (qd : ℕ → ResCCA → ℕ)
    (hqd : ∀ n r adv, WithinCCA n r adv →
      SymmetricCipher.IsDecryptionQueryBounded (adv n []) (qd n r))
    (mapCPA : ℕ → ResCCA → ResCPA) (mapCI : ℕ → ResCCA → ResCI)
    (hadmCPA : ∀ n r adv, WithinCCA n r adv →
      WithinCPA n (mapCPA n r) (SymmetricCipher.ccaToCPAAdversary ctBound adv))
    (hadmCI : ∀ n r adv, WithinCCA n r adv →
      WithinCI n (mapCI n r)
        (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => qd n r) adv)) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaGame adv true n)) WithinCCA
      (fun n r => ε_cpa n (mapCPA n r) + 4 * (qd n r : ℝ≥0) * ε_ci n (mapCI n r)) := by
  intro n r adv hadv
  have hae := advantage_ccaGame_le_two_mul_exact E ctBound adv n (qd n r) (hqd n r adv hadv)
    (hctBound n)
  exact hae.trans (add_le_add (hcpa n (mapCPA n r) _ (hadmCPA n r adv hadv))
    (mul_le_mul_of_nonneg_left (hci n (mapCI n r) _ (hadmCI n r adv hadv)) zero_le))

/-- Conditional concrete reduction step helper for Encrypt-then-MAC IND-CCA composition
([BonehShoup2023], Theorems 9.1–9.2). -/
theorem indccaWithin_encryptThenMAC_of_reduction_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    {ResCPA ResMAC ResCCA : Type*}
    {WithinCPA : ℕ → ResCPA → OracleDistinguisher → Prop}
    {WithinMAC : ℕ → ResMAC → Forger → Prop}
    {WithinCCA : ℕ → ResCCA → CCAAdversary → Prop}
    {ε_cpa : ℕ → ResCPA → ℝ≥0} {ε_mac : ℕ → ResMAC → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) WithinCPA ε_cpa)
    (hmac : Game.SuccWithin (fun adv n => ProbComp.eval (M.sufCmaGame adv n)) WithinMAC ε_mac)
    (ctBound tagBound : ℕ → ℕ)
    (hctBound : ∀ n, (encryptThenMAC E M hctLen).CiphertextLengthLE n (ctBound n))
    (htagBound : ∀ n, ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (qd : ℕ → ResCCA → ℕ)
    (hqd : ∀ n r adv, WithinCCA n r adv →
      SymmetricCipher.IsDecryptionQueryBounded (adv n []) (qd n r))
    (mapCPA : ℕ → ResCCA → ResCPA) (mapMAC : ℕ → ResCCA → ResMAC)
    (hadmCPA : ∀ n r adv, WithinCCA n r adv →
      WithinCPA n (mapCPA n r)
        (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound adv)))
    (hadmMAC : ∀ n r adv, WithinCCA n r adv →
      WithinMAC n (mapMAC n r)
        (etmToMACForger E M tagBound
          (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => qd n r) adv))) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv false n))
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv true n)) WithinCCA
      (fun n r => ε_cpa n (mapCPA n r) + 4 * (qd n r : ℝ≥0) * ε_mac n (mapMAC n r)) :=
  indccaWithin_of_aeWithin_of_reduction_le (encryptThenMAC E M hctLen)
    (WithinCPA := fun n (r : ResCCA) adv => WithinCPA n (mapCPA n r) (etmToCPAAdversary M adv))
    (WithinCI := fun n (r : ResCCA) adv =>
      WithinMAC n (mapMAC n r) (etmToMACForger E M tagBound adv))
    (ε_cpa := fun n r => ε_cpa n (mapCPA n r)) (ε_ci := fun n r => ε_mac n (mapMAC n r))
    (indcpaWithin_encryptThenMAC_of_reduction_le E M hctLen hcpa mapCPA fun _ _ _ h => h)
    (intctxtWithin_encryptThenMAC_of_reduction_le E M hctLen tagBound htagBound hmac mapMAC
      fun _ _ _ h => h)
    ctBound hctBound qd hqd (fun _ r => r) (fun _ r => r) hadmCPA hadmMAC

/-- Conditional concrete reduction step helper for `prfCipher` IND-CPA security
([BonehShoup2023], Theorem 5.2). -/
theorem indcpaWithin_prfCipher_of_reduction_le {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ResPRF ResCPA : Type*}
    {WithinPRF : ℕ → ResPRF → OracleDistinguisher → Prop}
    {WithinCPA : ℕ → ResCPA → OracleDistinguisher → Prop}
    {ε_prf : ℕ → ResPRF → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (prfRealGame id family adv n))
      (fun adv n => ProbComp.eval (prfIdealGame id id adv n)) WithinPRF ε_prf)
    (q : ℕ → ResCPA → ℕ)
    (hq : ∀ n r adv, WithinCPA n r adv → (adv n []).IsQueryBounded (q n r))
    (mapRes : ℕ → ResCPA → ResPRF)
    (hadm : ∀ n r adv (b : Bool), WithinCPA n r adv →
      WithinPRF n (mapRes n r) (cpaToPrfDistinguisher adv b)) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adv false n))
      (fun adv n => ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adv true n)) WithinCPA
      (fun n r => 2 * ε_prf n (mapRes n r) + 2 * (q n r : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n) := by
  intro n r adv hA
  have hle := advantage_cpaGame_prfCipher_le family hpoly hlen adv n (q n r) (hq n r adv hA)
  have h0 := hprf n (mapRes n r) _ (hadm n r adv false hA)
  have h1 := hprf n (mapRes n r) _ (hadm n r adv true hA)
  refine NNReal.coe_le_coe.mp ?_
  push_cast
  exact hle.trans (by
    linarith [NNReal.coe_le_coe.mpr h0, NNReal.coe_le_coe.mpr h1])

/-- Conditional concrete reduction step helper for `prfMAC` SUF-CMA security
([BonehShoup2023], Theorem 6.2). -/
theorem sufcmaWithin_prfMAC_of_reduction_le {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ResPRF ResMAC : Type*}
    {WithinPRF : ℕ → ResPRF → OracleDistinguisher → Prop}
    {WithinMAC : ℕ → ResMAC → Forger → Prop}
    {ε_prf : ℕ → ResPRF → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (prfRealGame id family adv n))
      (fun adv n => ProbComp.eval (prfIdealGame id id adv n)) WithinPRF ε_prf)
    (mapRes : ℕ → ResMAC → ResPRF)
    (hadm : ∀ n r adv, WithinMAC n r adv →
      WithinPRF n (mapRes n r) (macToPrfDistinguisher adv)) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval ((prfMAC family hpoly).sufCmaGame adv n)) WithinMAC
      (fun n r => ε_prf n (mapRes n r) + 1 / (2 : ℝ≥0) ^ n) := fun n r adv hA =>
  (succProbability_sufCmaGame_prfMAC_le hpoly hlen adv n).trans
    (add_le_add (hprf n (mapRes n r) _ (hadm n r adv hA)) le_rfl)

/-- Conditional concrete reduction step helper for SUF-CMA security under `MACScheme.reindex`. -/
theorem sufcmaWithin_reindex_of_reduction_le (M : MACScheme) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ)
    {ResSrc ResTgt : Type*}
    {WithinSrc : ℕ → ResSrc → Forger → Prop}
    {WithinTgt : ℕ → ResTgt → Forger → Prop}
    {ε_mac : ℕ → ResSrc → ℝ≥0}
    (hmac : Game.SuccWithin (fun adv n => ProbComp.eval (M.sufCmaGame adv n)) WithinSrc ε_mac)
    (mapRes : ℕ → ResTgt → ResSrc)
    (hadm : ∀ n r adv, WithinTgt n r adv →
      WithinSrc (ℓ n) (mapRes n r) (MACScheme.reindexForger ℓ adv)) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval ((M.reindex ℓ hℓ).sufCmaGame adv n))
      WithinTgt (fun n r => ε_mac (ℓ n) (mapRes n r)) := by
  intro n r adv hA
  dsimp only
  rw [M.sufCmaGame_reindex hℓ hmono]
  exact hmac (ℓ n) (mapRes n r) (MACScheme.reindexForger ℓ adv) (hadm n r adv hA)

/-- Conditional concrete reduction step helper for end-to-end `prfEncryptThenMAC` IND-CCA
security. -/
theorem indccaWithin_prfEncryptThenMAC_of_reduction_le
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ResPRF ResCCA : Type*}
    {WithinPRF : ℕ → ResPRF → OracleDistinguisher → Prop}
    {WithinCCA : ℕ → ResCCA → CCAAdversary → Prop}
    {ε_prf : ℕ → ResPRF → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (prfRealGame id family adv n))
      (fun adv n => ProbComp.eval (prfIdealGame id id adv n)) WithinPRF ε_prf)
    (ctBound tagBound : ℕ → ℕ)
    (hctBound : ∀ n, (prfEncryptThenMAC family hpoly hlen).CiphertextLengthLE n (ctBound n))
    (htagBound : ∀ n, ∀ km ∈ (ProbComp.eval
        (((prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)).keyGen n)).support,
      ∀ c, c.length = 2 * n →
      ∀ tag ∈ (ProbComp.eval
        (((prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)).sign km c)).support,
        tag.length ≤ tagBound n)
    (q : ℕ → ResCCA → ℕ)
    (hq : ∀ n r adv, WithinCCA n r adv → (adv n []).IsQueryBounded (q n r))
    (mapCPA mapMAC : ℕ → ResCCA → ResPRF)
    (hadmCPA : ∀ n r adv (b : Bool), WithinCCA n r adv →
      WithinPRF n (mapCPA n r)
        (cpaToPrfDistinguisher
          (etmToCPAAdversary ((prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop))
            (SymmetricCipher.ccaToCPAAdversary ctBound adv)) b))
    (hadmMAC : ∀ n r adv, WithinCCA n r adv →
      WithinPRF (2 * n) (mapMAC n r)
        (macToPrfDistinguisher
          (MACScheme.reindexForger (fun m => 2 * m)
            (etmToMACForger (prfCipher family hpoly hlen)
              ((prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)) tagBound
              (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => q n r) adv))))) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((prfEncryptThenMAC family hpoly hlen).ccaGame adv false n))
      (fun adv n => ProbComp.eval ((prfEncryptThenMAC family hpoly hlen).ccaGame adv true n))
      WithinCCA
      (fun n r => 2 * ε_prf n (mapCPA n r) + 2 * (q n r : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n +
        4 * (q n r : ℝ≥0) * (ε_prf (2 * n) (mapMAC n r) + 1 / (2 : ℝ≥0) ^ (2 * n))) := by
  intro n r adv hA
  have hle := advantage_ccaGame_prfEncryptThenMAC_le hpoly hlen ctBound tagBound adv n (q n r)
    (hctBound n) (htagBound n) (hq n r adv hA)
  have h0 := hprf n (mapCPA n r) _ (hadmCPA n r adv false hA)
  have h1 := hprf n (mapCPA n r) _ (hadmCPA n r adv true hA)
  have hm := hprf (2 * n) (mapMAC n r) _ (hadmMAC n r adv hA)
  refine hle.trans ?_
  dsimp only
  rw [two_mul (ε_prf n (mapCPA n r))]
  exact add_le_add (add_le_add (add_le_add h0 h1) le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) zero_le)

/-! ### Time-Unbounded Query-Bounded (`WithinQueries`) Conditional Transfers (`#1–#10`) -/

/-- Query-bounded ciphertext integrity transfer for `encryptThenMAC`: transfers a time-unbounded
`Game.WithinQueries` MAC bound `ε_mac n q` verbatim to `encryptThenMAC E M hctLen`. Because
`Game.WithinQueries` imposes no runtime bound, computational MAC premises only hold with small
error for information-theoretic or zero-query instantiations. -/
theorem intctxtQueries_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (tagBound : ℕ → ℕ)
    (htagBound : ∀ n, ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    {ε_mac : ℕ → ℕ → ℝ≥0}
    (hmac : Game.SuccWithin (fun adv n => ProbComp.eval (M.sufCmaGame adv n))
      Game.WithinQueries ε_mac) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ciGame adv n))
      Game.WithinQueries ε_mac :=
  intctxtWithin_encryptThenMAC_of_reduction_le E M hctLen tagBound htagBound hmac (fun _ q => q)
    fun _ _ _ hq => isQueryBounded_etmToMACForger E M tagBound _ _ _ hq

/-- Query-bounded one-time ciphertext integrity transfer for `encryptThenMAC` over time-unbounded
`Game.WithinQueries` adversaries (meaningful with small error for information-theoretic or `q = 0`
instantiations). -/
theorem oneTimeINTCTXTQueries_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (tagBound : ℕ → ℕ)
    (htagBound : ∀ n, ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    {ε_mac : ℕ → ℕ → ℝ≥0}
    (hmac : Game.SuccWithin (fun adv n => ProbComp.eval (M.sufOneTimeGame adv n))
      Game.WithinQueries ε_mac) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ciOneTimeGame adv n))
      Game.WithinQueries ε_mac :=
  oneTimeINTCTXTWithin_encryptThenMAC_of_reduction_le E M hctLen tagBound htagBound hmac
    (fun _ q => q)
    fun _ _ _ hq => isQueryBounded_etmToOneTimeMACForger E M tagBound _ _ _ hq

/-- Query-bounded IND-CPA transfer for `encryptThenMAC` over time-unbounded `Game.WithinQueries`
adversaries (meaningful with small error for information-theoretic or `q = 0` instantiations). -/
theorem indcpaQueries_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    {ε_cpa : ℕ → ℕ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) Game.WithinQueries ε_cpa) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv false n))
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv true n))
      Game.WithinQueries ε_cpa :=
  indcpaWithin_encryptThenMAC_of_reduction_le E M hctLen hcpa (fun _ q => q)
    fun _ _ _ hq => isQueryBounded_etmToCPAAdversary M _ _ _ hq

/-- Query-bounded one-time IND-CPA transfer for `encryptThenMAC` over time-unbounded
`Game.WithinQueries` adversaries (meaningful with small error for information-theoretic or `q = 0`
instantiations). -/
theorem oneTimeINDCPAQueries_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    {ε_cpa : ℕ → ℕ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv true n)) Game.WithinQueries ε_cpa) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaOneTimeGame adv true n))
      Game.WithinQueries ε_cpa :=
  oneTimeINDCPAWithin_encryptThenMAC_of_reduction_le E M hctLen hcpa (fun _ q => q)
    fun _ _ _ hq => isQueryBounded_etmToOneTimeCPAAdversary M _ _ _ hq

/-- Query-bounded AE $\Rightarrow$ CCA composition helper ([BonehShoup2023], Theorem 9.1):
transfers `q`-query IND-CPA and INT-CTXT bounds over time-unbounded `Game.WithinQueries`
adversaries to `ε_cpa n q + 4 * q * ε_ci n q` (computational premises require information-theoretic
or zero-query instantiations for small error). -/
theorem indccaQueries_of_aeQueries (E : SymmetricCipher)
    {ε_cpa ε_ci : ℕ → ℕ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) Game.WithinQueries ε_cpa)
    (hci : Game.SuccWithin (fun adv n => ProbComp.eval (E.ciGame adv n))
      Game.WithinQueries ε_ci) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaGame adv true n)) Game.WithinQueries
      (fun n q => ε_cpa n q + 4 * (q : ℝ≥0) * ε_ci n q) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  exact indccaWithin_of_aeWithin_of_reduction_le E hcpa hci ctBound hctBound (fun _ q => q)
    (fun _ _ _ hq => SymmetricCipher.isDecryptionQueryBounded_of_isQueryBounded hq)
    (fun _ q => q) (fun _ q => q)
    (fun _ _ _ hq => SymmetricCipher.isQueryBounded_ccaToCPAAdversary ctBound _ _ _ hq)
    (fun _ _ _ hq => SymmetricCipher.isQueryBounded_ccaToCIHiddenBitAdversary ctBound _ _ _ _ hq)

/-- Query-bounded IND-CCA transfer for `encryptThenMAC` ([BonehShoup2023], Theorem 9.2) over
time-unbounded `Game.WithinQueries` adversaries (computational premises require
information-theoretic or `q = 0` instantiations for small error). -/
theorem indccaQueries_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    {ε_cpa ε_mac : ℕ → ℕ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) Game.WithinQueries ε_cpa)
    (hmac : Game.SuccWithin (fun adv n => ProbComp.eval (M.sufCmaGame adv n))
      Game.WithinQueries ε_mac) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv false n))
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv true n))
      Game.WithinQueries (fun n q => ε_cpa n q + 4 * (q : ℝ≥0) * ε_mac n q) := by
  obtain ⟨tagBound, _, htagBound⟩ := M.exists_tag_length_bound_of_length_eq
  exact indccaQueries_of_aeQueries (encryptThenMAC E M hctLen)
    (indcpaQueries_encryptThenMAC E M hctLen hcpa)
    (intctxtQueries_encryptThenMAC E M hctLen tagBound htagBound hmac)

/-- Query-bounded IND-CPA transfer for `prfCipher` over time-unbounded `Game.WithinQueries`
adversaries: `ε_prf n q` gives `2 * ε_prf n q + 2 * q ^ 2 / 2 ^ n`. For a length-preserving
computational PRF with `n`-bit keys, an unbounded `2`-query adversary achieves `ε_prf ≥ 1 - 2⁻ⁿ`,
so only truly random or zero-query instantiations attain small error. -/
theorem indcpaQueries_prfCipher {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (prfRealGame id family adv n))
      (fun adv n => ProbComp.eval (prfIdealGame id id adv n)) Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adv false n))
      (fun adv n => ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adv true n))
      Game.WithinQueries (fun n q => 2 * ε_prf n q + 2 * (q : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n) :=
  indcpaWithin_prfCipher_of_reduction_le hpoly hlen hprf (fun _ q => q) (fun _ _ _ hq => hq)
    (fun _ q => q) fun _ _ _ _ hq => isQueryBounded_cpaToPrfDistinguisher hq

/-- Query-bounded SUF-CMA transfer for `prfMAC` over time-unbounded `Game.WithinQueries`
adversaries: `ε_prf n (q + 1)` gives `ε_prf n (q + 1) + 1 / 2 ^ n`. Against unbounded `2`-query
distinguishers, a length-preserving `n`-bit-key PRF has `ε_prf ≥ 1 - 2⁻ⁿ`, so only truly random or
zero-query instantiations attain small error. -/
theorem sufcmaQueries_prfMAC {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (prfRealGame id family adv n))
      (fun adv n => ProbComp.eval (prfIdealGame id id adv n)) Game.WithinQueries ε_prf) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval ((prfMAC family hpoly).sufCmaGame adv n)) Game.WithinQueries
      (fun n q => ε_prf n (q + 1) + 1 / (2 : ℝ≥0) ^ n) :=
  sufcmaWithin_prfMAC_of_reduction_le hpoly hlen hprf (fun _ q => q + 1)
    fun _ _ _ hq => isQueryBounded_macToPrfDistinguisher hq

/-- Reindexing a `MACScheme` along a strictly monotone polynomial-time schedule `ℓ` preserves
time-unbounded `Game.WithinQueries` SUF-CMA bounds as `fun n q => ε_mac (ℓ n) q`. -/
theorem sufcmaQueries_reindex (M : MACScheme) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ)
    {ε_mac : ℕ → ℕ → ℝ≥0}
    (hmac : Game.SuccWithin (fun adv n => ProbComp.eval (M.sufCmaGame adv n))
      Game.WithinQueries ε_mac) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval ((M.reindex ℓ hℓ).sufCmaGame adv n)) Game.WithinQueries
      (fun n q => ε_mac (ℓ n) q) :=
  sufcmaWithin_reindex_of_reduction_le M hℓ hmono hmac (fun _ q => q) fun n q adv hq => by
    change (MACScheme.reindexForger ℓ adv (ℓ n) []).IsQueryBounded q
    rw [MACScheme.reindexForger_apply_of_strictMono hmono]
    exact hq

/-- End-to-end query-bounded IND-CCA transfer for `prfEncryptThenMAC` over time-unbounded
`Game.WithinQueries` adversaries directly from a PRF bound `ε_prf` on `family` (for
length-preserving PRFs with `n`-bit keys, unbounded `2`-query distinguishers achieve
`ε_prf ≥ 1 - 2⁻ⁿ`, so small error requires an information-theoretic or zero-query PRF premise). -/
theorem indccaQueries_prfEncryptThenMAC {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (prfRealGame id family adv n))
      (fun adv n => ProbComp.eval (prfIdealGame id id adv n)) Game.WithinQueries ε_prf) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((prfEncryptThenMAC family hpoly hlen).ccaGame adv false n))
      (fun adv n => ProbComp.eval ((prfEncryptThenMAC family hpoly hlen).ccaGame adv true n))
      Game.WithinQueries
      (fun n q => (2 * ε_prf n q + 2 * (q : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n) +
        4 * (q : ℝ≥0) * (ε_prf (2 * n) (q + 1) + 1 / (2 : ℝ≥0) ^ (2 * n))) :=
  indccaQueries_encryptThenMAC (prfCipher family hpoly hlen)
    ((prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop))
    (prfCipher_ciphertext_length family hpoly hlen)
    (indcpaQueries_prfCipher hpoly hlen hprf)
    (sufcmaQueries_reindex (prfMAC family hpoly) (by fun_prop)
      (strictMono_mul_left_of_pos two_pos) (sufcmaQueries_prfMAC hpoly hlen hprf))

end Cslib.Crypto
