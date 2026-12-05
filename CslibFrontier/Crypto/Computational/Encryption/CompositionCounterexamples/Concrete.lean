/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CompositionCounterexamples
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible

/-!
# Concrete Composition Transfers and Counterexamples for Authenticated Encryption

Packages the Katz–Lindell Exercise 5.10 (`SymmetricCipher.tailFallback`) and Exercise 5.4
(`MACScheme.redundantTag`, `encryptThenMAC E M.redundantTag hctLen`) separations from
`CslibFrontier/Crypto/Computational/Encryption/CompositionCounterexamples.lean` into
resource-indexed `Game.IndistinguishableWithin` and `Game.SuccWithin` bounds, query-budget
lemmas, and explicit finite-budget refutations:

* `tailFallback`: zero-loss `Game.IndistinguishableWithin` equivalence for `cpaGame` and
  `cpaOneTimeGame` over arbitrary `{Within}`; `Game.SuccWithin` transfer for `encForgeGame`
  (`WithinQueries` factor `2` and concrete step helper); `1`-query `CI` / `1CI` attacks achieving
  exact success probability `1`; and concrete `2`-query `1CCA` / `CCA` advantage lower bounds
  bounded away from `1` by `E`'s `encForgeGame` success probabilities.
* `redundantTag`: `Game.SuccWithin` transfer for `eufCmaGame` and `eufOneTimeGame`
  (`WithinQueries` factor `2` and concrete step helpers) and `1`-query `1SUFCMA` / `SUFCMA`
  refutations at probability `1`.
* `encryptThenMAC E M.redundantTag hctLen`: `1`-query `1CI` / `CI` refutations (`= 1`) and
  `2`-query `1CCA` / `CCA` refutations (`= 1` for `1 ≤ n`).

## Main results

* `Cslib.Crypto.SymmetricCipher.indistinguishableWithin_cpaGame_tailFallback_iff`,
  `Cslib.Crypto.SymmetricCipher.succWithin_encForgeGame_tailFallback_withinQueries`,
  `Cslib.Crypto.SymmetricCipher.not_succWithin_ciGame_tailFallback`,
  `Cslib.Crypto.SymmetricCipher.not_indistinguishableWithin_ccaGame_tailFallback`.
* `Cslib.Crypto.MACScheme.succWithin_eufCmaGame_redundantTag_withinQueries`,
  `Cslib.Crypto.MACScheme.not_succWithin_sufCmaGame_redundantTag`.
* `Cslib.Crypto.not_succWithin_ciGame_encryptThenMAC_redundantTag`,
  `Cslib.Crypto.not_indistinguishableWithin_ccaGame_encryptThenMAC_redundantTag`.

## References

* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Exercises 5.4 and 5.10 (pp. 164–165).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

private theorem isQueryBounded_take_query {ι : Type} (k : ℕ) (q : ι × List Bool) :
    ((List.take k <$> (ProbOracleComp.query q : WordOracleComp ι (List Bool)))).IsQueryBounded
      1 := by
  dsimp only [ProbOracleComp.IsQueryBounded]
  rw [OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

namespace SymmetricCipher

/-- `E.tailFallback` has the exact same concrete `cpaGame` security as `E` under any resource
predicate `Within` and error surface `ε`. -/
theorem indistinguishableWithin_cpaGame_tailFallback_iff {Resource : Type*}
    (E : SymmetricCipher) (Within : ℕ → Resource → OracleDistinguisher → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (E.tailFallback.cpaGame adversary false n))
        (fun adversary n => ProbComp.eval (E.tailFallback.cpaGame adversary true n))
        Within ε ↔
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (E.cpaGame adversary false n))
        (fun adversary n => ProbComp.eval (E.cpaGame adversary true n))
        Within ε :=
  Iff.rfl

/-- `E.tailFallback` has the exact same concrete `cpaOneTimeGame` security as `E` under any
resource predicate `Within` and error surface `ε`. -/
theorem indistinguishableWithin_cpaOneTimeGame_tailFallback_iff {Resource : Type*}
    (E : SymmetricCipher) (Within : ℕ → Resource → OracleDistinguisher → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (E.tailFallback.cpaOneTimeGame adversary false n))
        (fun adversary n => ProbComp.eval (E.tailFallback.cpaOneTimeGame adversary true n))
        Within ε ↔
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (E.cpaOneTimeGame adversary false n))
        (fun adversary n => ProbComp.eval (E.cpaOneTimeGame adversary true n))
        Within ε :=
  Iff.rfl

/-- **Conditional concrete `EncForge` step helper for `E.tailFallback`** (`#5285`, `#11120`):
packages `succProbability_encForgeGame_tailFallback_le` into `Game.SuccWithin` over arbitrary
`Within` whenever `Within` is closed under `tailCIAdversary` along `mapRes`. -/
theorem succWithin_encForgeGame_tailFallback_of_reduction_le {Resource : Type*}
    (E : SymmetricCipher) (Within : ℕ → Resource → CIAdversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) (mapRes : ℕ → Resource → Resource)
    (hwithin : ∀ n r adversary, Within n r adversary →
      Within n (mapRes n r) (tailCIAdversary adversary))
    (hsrc : Game.SuccWithin (fun adversary n => ProbComp.eval (E.encForgeGame adversary n))
      Within ε) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (E.tailFallback.encForgeGame adversary n))
      Within (fun n r => ε n r + ε n (mapRes n r)) := by
  intro n r adversary hw
  exact (E.succProbability_encForgeGame_tailFallback_le adversary n).trans
    (add_le_add (hsrc n r adversary hw)
      (hsrc n (mapRes n r) (tailCIAdversary adversary) (hwithin n r adversary hw)))

/-- Query-bounded (`WithinQueries`) concrete `EncForge` preservation for `E.tailFallback`. -/
theorem succWithin_encForgeGame_tailFallback_withinQueries (E : SymmetricCipher)
    (ε : ℕ → ℕ → ℝ≥0)
    (h : Game.SuccWithin (fun adversary n => ProbComp.eval (E.encForgeGame adversary n))
      Game.WithinQueries ε) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (E.tailFallback.encForgeGame adversary n))
      Game.WithinQueries (fun n q => 2 * ε n q) := by
  have hs := succWithin_encForgeGame_tailFallback_of_reduction_le E Game.WithinQueries ε
    (fun _ q => q) (fun n q A hq => isQueryBounded_tailCIAdversary A n [] hq) h
  exact hs.mono fun n q => (two_mul (ε n q)).ge

/-- Concrete-to-asymptotic `EncForge` bridge for `E.tailFallback` from query-bounded concrete
security. -/
theorem encForge_tailFallback_of_succWithin (E : SymmetricCipher) (ε : ℕ → ℕ → ℝ≥0)
    (h : Game.SuccWithin (fun adversary n => ProbComp.eval (E.encForgeGame adversary n))
      Game.WithinQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => ε n (Q n))) :
    E.tailFallback.EncForge := by
  refine EncForge.of_negligible fun adversary hadv => ?_
  have hTail := succWithin_encForgeGame_tailFallback_withinQueries E ε h
  exact (Game.Indistinguishable.of_succProbability_queryBounded
    (fun n q => 2 * ε n q) hTail
    (fun Q hQ => (hneg Q hQ).const_mul 2) adversary hadv).congr
    fun n => by simp [Game.advantage_pure_false]

/-- `prependFalseBitCIAdversary bit ctBound` issues at most `1` encryption-oracle query. -/
theorem isQueryBounded_prependFalseBitCIAdversary (bit : Bool) (ctBound : ℕ → ℕ)
    (n : ℕ) (aux : List Bool) :
    (prependFalseBitCIAdversary bit ctBound n aux).IsQueryBounded 1 := by
  unfold prependFalseBitCIAdversary maulCIAdversary
  dsimp only [ProbOracleComp.IsQueryBounded]
  rw [show (1 : ℕ) = 1 + 0 from rfl]
  exact OracleComp.IsCostBounded.bind (isQueryBounded_take_query (ctBound n) _)
    fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Exact probability `1` win in `ciOneTimeGame` against `E.tailFallback`. -/
theorem succProbability_ciOneTimeGame_tailFallback_eq_one (E : SymmetricCipher)
    (bit : Bool) (ctBound : ℕ → ℕ) (n : ℕ) (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    Game.succProbability (ProbComp.eval
      (E.tailFallback.ciOneTimeGame (prependFalseBitCIAdversary bit ctBound) n)) = 1 := by
  rw [E.eval_ciOneTimeGame_tailFallback_prependFalseBitCIAdversary bit ctBound n hctBound]
  simp [Game.succProbability]

/-- Exact probability `1` win in `ciGame` against `E.tailFallback`. -/
theorem succProbability_ciGame_tailFallback_eq_one (E : SymmetricCipher)
    (bit : Bool) (ctBound : ℕ → ℕ) (n : ℕ) (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    Game.succProbability (ProbComp.eval
      (E.tailFallback.ciGame (prependFalseBitCIAdversary bit ctBound) n)) = 1 := by
  rw [E.eval_ciGame_tailFallback_prependFalseBitCIAdversary bit ctBound n hctBound]
  simp [Game.succProbability]

/-- **Concrete `1CI` refutation for `E.tailFallback`** over any resource predicate `Within`
admitting `prependFalseBitCIAdversary bit ctBound` below `ε = 1`. -/
theorem not_succWithin_ciOneTimeGame_tailFallback {Resource : Type*} (E : SymmetricCipher)
    (bit : Bool) (ctBound : ℕ → ℕ) (Within : ℕ → Resource → CIAdversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r : Resource}
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hw : Within n r (prependFalseBitCIAdversary bit ctBound)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary m => ProbComp.eval (E.tailFallback.ciOneTimeGame adversary m))
      Within ε := by
  intro hsuc
  have h1 := succProbability_ciOneTimeGame_tailFallback_eq_one E bit ctBound n hctBound
  have hb := hsuc n r (prependFalseBitCIAdversary bit ctBound) hw
  rw [h1] at hb
  exact not_lt_of_ge hb hε

/-- **Concrete `CI` refutation for `E.tailFallback`** over any resource predicate `Within`
admitting `prependFalseBitCIAdversary bit ctBound` below `ε = 1`. -/
theorem not_succWithin_ciGame_tailFallback {Resource : Type*} (E : SymmetricCipher)
    (bit : Bool) (ctBound : ℕ → ℕ) (Within : ℕ → Resource → CIAdversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r : Resource}
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hw : Within n r (prependFalseBitCIAdversary bit ctBound)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary m => ProbComp.eval (E.tailFallback.ciGame adversary m))
      Within ε := by
  intro hsuc
  have h1 := succProbability_ciGame_tailFallback_eq_one E bit ctBound n hctBound
  have hb := hsuc n r (prependFalseBitCIAdversary bit ctBound) hw
  rw [h1] at hb
  exact not_lt_of_ge hb hε

/-- `tailFallbackCCAAdversary ctBound` issues at most `2` CCA oracle queries. -/
theorem isQueryBounded_tailFallbackCCAAdversary (ctBound : ℕ → ℕ) (n : ℕ) (aux : List Bool) :
    (tailFallbackCCAAdversary ctBound n aux).IsQueryBounded 2 := by
  unfold tailFallbackCCAAdversary maulCCAAdversary
  dsimp only [ProbOracleComp.IsQueryBounded]
  rw [show (2 : ℕ) = 1 + (1 + 0) from rfl]
  exact OracleComp.IsCostBounded.bind (isQueryBounded_take_query (ctBound n) _) fun _ =>
    OracleComp.IsCostBounded.bind (isQueryBounded_take_query (n + 1) _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0

private theorem ccaOneTimeGame_tailFallback_eq_ccaGame (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) (bit : Bool) (n : ℕ) :
    ProbComp.eval (E.tailFallback.ccaOneTimeGame (tailFallbackCCAAdversary ctBound) bit n) =
      ProbComp.eval (E.tailFallback.ccaGame (tailFallbackCCAAdversary ctBound) bit n) := by
  simp only [ccaOneTimeGame, ccaGame, tailFallbackCCAAdversary, maulCCAAdversary,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure]
  refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
  simp [oneTimeCCAOracle, ccaOracle, pmf_norm]

private theorem eval_ccaOneTimeGame_tailFallback_eq_bind (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) (bit : Bool) (n : ℕ) (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.tailFallback.ccaOneTimeGame (tailFallbackCCAAdversary ctBound) bit n) =
      (ProbComp.eval (E.keyGen n)).bind fun k =>
        (ProbComp.eval (E.encrypt n k (List.replicate n bit))).bind fun ct => PMF.pure
          (List.take (n + 1) (encSilentOption encBits (E.tailFallback.decrypt n k (false :: ct))) ==
            encSilentOption encBits (some (List.replicate n true))) := by
  have hbit : (if bit then List.replicate n true else List.replicate n false) =
      List.replicate n bit := by cases bit <;> rfl
  simp only [ccaOneTimeGame, tailFallbackCCAAdversary, maulCCAAdversary, oneTimeCCAOracle,
    undelimit_encProd_encBits, dropDelimited_encProd_encBits, hbit, List.isEmpty_nil,
    List.length_replicate, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith,
    runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk =>
    PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
  have htake : List.take (ctBound n) ct = ct :=
    List.take_of_length_le (hctBound k hk _ List.length_replicate ct hct)
  simp [htake]

private theorem tailFallback_decrypt_false_cons_case (E : SymmetricCipher) {n : ℕ}
    (hn : 1 ≤ n) (bit : Bool) (k ct : List Bool)
    (hk : k ∈ (ProbComp.eval (E.keyGen n)).support)
    (hct : ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support) :
    (List.take (n + 1) (encSilentOption encBits (E.tailFallback.decrypt n k (false :: ct))) ==
        encSilentOption encBits (some (List.replicate n true))) = bit ∨
      ((E.decrypt n k (false :: ct)).isSome &&
        !([List.replicate n bit].contains ((E.decrypt n k (false :: ct)).getD []))) = true := by
  have hcheck :
      (List.take (n + 1) (encSilentOption encBits (some (List.replicate n bit))) ==
        encSilentOption encBits (some (List.replicate n true))) = bit := by
    rw [List.take_of_length_le (by simp [encSilentOption_some, encBits_apply])]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases bit <;> simp [encSilentOption_some, encBits_apply]
  have hdecCt := E.decrypt_encrypt n k hk (List.replicate n bit) List.length_replicate ct hct
  cases hdec : E.decrypt n k (false :: ct) with
  | none =>
    left
    have htf : E.tailFallback.decrypt n k (false :: ct) = some (List.replicate n bit) := by
      simp [tailFallback, hdec, hdecCt]
    simpa only [htf] using hcheck
  | some msg =>
    by_cases hmsg : msg = List.replicate n bit
    · left
      have htf : E.tailFallback.decrypt n k (false :: ct) = some (List.replicate n bit) := by
        simp [tailFallback, hdec, hmsg]
      simpa only [htf] using hcheck
    · right
      simp [hmsg]

private theorem eval_encForgeGame_prependFalseBit_eq (E : SymmetricCipher) (bit : Bool)
    (ctBound : ℕ → ℕ) (n : ℕ) (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.encForgeGame (prependFalseBitCIAdversary bit ctBound) n) =
      (ProbComp.eval (E.keyGen n)).bind fun k =>
        (ProbComp.eval (E.encrypt n k (List.replicate n bit))).bind fun ct => PMF.pure
          ((E.decrypt n k (false :: ct)).isSome &&
            !([List.replicate n bit].contains ((E.decrypt n k (false :: ct)).getD []))) := by
  simp only [encForgeGame, prependFalseBitCIAdversary, maulCIAdversary, encForgeOracle,
    List.length_replicate, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret_eq_runWith, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk =>
    PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
  rw [List.take_of_length_le (hctBound k hk _ List.length_replicate ct hct)]

private noncomputable def keyCtDist (E : SymmetricCipher) (n : ℕ) (bit : Bool) :
    PMF (List Bool × List Bool) :=
  (ProbComp.eval (E.keyGen n)).bind fun k =>
    (ProbComp.eval (E.encrypt n k (List.replicate n bit))).map fun ct => (k, ct)

private theorem succProbability_bind_bind_pure_eq_keyCtDist {α : Type}
    (μ : PMF α) (f : α → PMF α) (p : α → α → Bool) :
    (μ.bind fun k => (f k).bind fun ct => PMF.pure (p k ct)) =
      (μ.bind fun k => (f k).map fun ct => (k, ct)).bind fun x => PMF.pure (p x.1 x.2) := by
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- **Quantitative `1CCA` separation bound for `E.tailFallback`**: at every `n ≥ 1` where
`ctBound n` bounds ciphertext lengths, `tailFallbackCCAAdversary ctBound`'s `ccaOneTimeGame`
advantage plus `E`'s `encForgeGame` success probabilities on `prependFalseBitCIAdversary false`
and `prependFalseBitCIAdversary true` is at least `1`. -/
theorem one_le_encForge_add_ccaOneTimeAdvantage_tailFallback (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (1 : ℝ≥0) ≤
      Game.succProbability
        (ProbComp.eval (E.encForgeGame (prependFalseBitCIAdversary false ctBound) n)) +
      Game.advantage
        (ProbComp.eval (E.tailFallback.ccaOneTimeGame (tailFallbackCCAAdversary ctBound) false n))
        (ProbComp.eval (E.tailFallback.ccaOneTimeGame (tailFallbackCCAAdversary ctBound) true n)) +
      Game.succProbability
        (ProbComp.eval (E.encForgeGame (prependFalseBitCIAdversary true ctBound) n)) := by
  let pBad (b : Bool) (k ct : List Bool) : Bool :=
    (E.decrypt n k (false :: ct)).isSome &&
      !([List.replicate n b].contains ((E.decrypt n k (false :: ct)).getD []))
  let pWin (k ct : List Bool) : Bool :=
    List.take (n + 1) (encSilentOption encBits (E.tailFallback.decrypt n k (false :: ct))) ==
      encSilentOption encBits (some (List.replicate n true))
  have htrue : (1 : ℝ≥0) ≤
      Game.succProbability
        (ProbComp.eval (E.tailFallback.ccaOneTimeGame (tailFallbackCCAAdversary ctBound) true n)) +
      Game.succProbability
        (ProbComp.eval (E.encForgeGame (prependFalseBitCIAdversary true ctBound) n)) := by
    have h1 : (1 : ℝ≥0) =
        Game.succProbability ((E.keyCtDist n true).bind fun _ => PMF.pure true) := by
      simp [Game.succProbability]
    rw [h1, eval_ccaOneTimeGame_tailFallback_eq_bind E ctBound true n hctBound,
      eval_encForgeGame_prependFalseBit_eq E true ctBound n hctBound,
      succProbability_bind_bind_pure_eq_keyCtDist, succProbability_bind_bind_pure_eq_keyCtDist]
    refine Game.succProbability_bind_pure_le_add (E.keyCtDist n true) fun x hx _ => ?_
    simp only [keyCtDist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
    obtain ⟨k, hk, ct, hct, rfl⟩ := hx
    simpa [pWin, pBad] using tailFallback_decrypt_false_cons_case E hn true k ct hk hct
  have hfalse :
      Game.succProbability
        (ProbComp.eval (E.tailFallback.ccaOneTimeGame (tailFallbackCCAAdversary ctBound) false n)) ≤
      Game.succProbability
        (ProbComp.eval (E.encForgeGame (prependFalseBitCIAdversary false ctBound) n)) := by
    rw [eval_ccaOneTimeGame_tailFallback_eq_bind E ctBound false n hctBound,
      eval_encForgeGame_prependFalseBit_eq E false ctBound n hctBound]
    refine Game.succProbability_mono ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun k => ?_
    by_cases hk : k ∈ (ProbComp.eval (E.keyGen n)).support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun ct => ?_
      by_cases hct : ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n false))).support
      · refine mul_le_mul_of_nonneg_left ?_ zero_le
        by_cases hw : pWin k ct = true
        · rcases tailFallback_decrypt_false_cons_case E hn false k ct hk hct with hc | hb
          · exact absurd (hw.symm.trans hc) (by decide)
          · simp only [hb, PMF.pure_apply]; split_ifs <;> simp
        · dsimp only [pWin] at hw
          rw [Bool.eq_false_iff.mpr hw]
          simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
      · simp only [(ProbComp.eval (E.encrypt n k (List.replicate n false))).apply_eq_zero_iff ct
          |>.mpr hct, zero_mul, le_rfl]
    · simp only [(ProbComp.eval (E.keyGen n)).apply_eq_zero_iff k |>.mpr hk, zero_mul, le_rfl]
  have hadv := Game.succProbability_le_add_of_advantage_le
    (g₀ := ProbComp.eval (E.tailFallback.ccaOneTimeGame (tailFallbackCCAAdversary ctBound) true n))
    (g₁ := ProbComp.eval (E.tailFallback.ccaOneTimeGame (tailFallbackCCAAdversary ctBound) false n))
    (Game.advantage_comm _ _).le
  exact htrue.trans (by gcongr; exact hadv.trans (by gcongr))

/-- **Quantitative `CCA` separation bound for `E.tailFallback`** at every `n ≥ 1` where
`ctBound n` bounds ciphertext lengths. -/
theorem one_le_encForge_add_ccaAdvantage_tailFallback (E : SymmetricCipher)
    (ctBound : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (1 : ℝ≥0) ≤
      Game.succProbability
        (ProbComp.eval (E.encForgeGame (prependFalseBitCIAdversary false ctBound) n)) +
      Game.advantage
        (ProbComp.eval (E.tailFallback.ccaGame (tailFallbackCCAAdversary ctBound) false n))
        (ProbComp.eval (E.tailFallback.ccaGame (tailFallbackCCAAdversary ctBound) true n)) +
      Game.succProbability
        (ProbComp.eval (E.encForgeGame (prependFalseBitCIAdversary true ctBound) n)) := by
  rw [← ccaOneTimeGame_tailFallback_eq_ccaGame E ctBound false n,
    ← ccaOneTimeGame_tailFallback_eq_ccaGame E ctBound true n]
  exact one_le_encForge_add_ccaOneTimeAdvantage_tailFallback E ctBound hn hctBound

/-- **Concrete `1CCA` refutation for `E.tailFallback`** over any resource predicate `Within`
admitting `tailFallbackCCAAdversary ctBound` when `E`'s `encForgeGame` error plus `ε n r < 1`. -/
theorem not_indistinguishableWithin_ccaOneTimeGame_tailFallback {Resource : Type*}
    (E : SymmetricCipher) (ctBound : ℕ → ℕ) (Within : ℕ → Resource → CCAAdversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r : Resource} (hn : 1 ≤ n)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hw : Within n r (tailFallbackCCAAdversary ctBound))
    (hlt :
      Game.succProbability
        (ProbComp.eval (E.encForgeGame (prependFalseBitCIAdversary false ctBound) n)) +
      ε n r +
      Game.succProbability
        (ProbComp.eval (E.encForgeGame (prependFalseBitCIAdversary true ctBound) n)) < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval (E.tailFallback.ccaOneTimeGame adversary false m))
      (fun adversary m => ProbComp.eval (E.tailFallback.ccaOneTimeGame adversary true m))
      Within ε := by
  intro hind
  have hadv := hind n r (tailFallbackCCAAdversary ctBound) hw
  have h1 := one_le_encForge_add_ccaOneTimeAdvantage_tailFallback E ctBound hn hctBound
  exact not_lt_of_ge (h1.trans (by gcongr)) hlt

/-- **Concrete `CCA` refutation for `E.tailFallback`** over any resource predicate `Within`
admitting `tailFallbackCCAAdversary ctBound` when `E`'s `encForgeGame` error plus `ε n r < 1`. -/
theorem not_indistinguishableWithin_ccaGame_tailFallback {Resource : Type*}
    (E : SymmetricCipher) (ctBound : ℕ → ℕ) (Within : ℕ → Resource → CCAAdversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r : Resource} (hn : 1 ≤ n)
    (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hw : Within n r (tailFallbackCCAAdversary ctBound))
    (hlt :
      Game.succProbability
        (ProbComp.eval (E.encForgeGame (prependFalseBitCIAdversary false ctBound) n)) +
      ε n r +
      Game.succProbability
        (ProbComp.eval (E.encForgeGame (prependFalseBitCIAdversary true ctBound) n)) < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval (E.tailFallback.ccaGame adversary false m))
      (fun adversary m => ProbComp.eval (E.tailFallback.ccaGame adversary true m))
      Within ε := by
  intro hind
  have hadv := hind n r (tailFallbackCCAAdversary ctBound) hw
  have h1 := one_le_encForge_add_ccaAdvantage_tailFallback E ctBound hn hctBound
  exact not_lt_of_ge (h1.trans (by gcongr)) hlt

end SymmetricCipher

namespace MACScheme

/-- `tailTagForger adversary` preserves any per-input query-count bound `IsQueryBounded q`. -/
theorem isQueryBounded_tailTagForger (adversary : Forger) (n : ℕ) (aux : List Bool) {q : ℕ}
    (hq : (adversary n aux).IsQueryBounded q) :
    (tailTagForger adversary n aux).IsQueryBounded q := by
  simpa only [tailTagForger, OracleComp.isCostBounded_map_iff] using hq

/-- **Conditional concrete `EUFCMA` step helper for `M.redundantTag`** (`#5285`, `#11120`) over
arbitrary `Within` closed under `tailTagForger` along `mapRes`. -/
theorem succWithin_eufCmaGame_redundantTag_of_reduction_le {Resource : Type*} (M : MACScheme)
    (Within : ℕ → Resource → Forger → Prop) (ε : ℕ → Resource → ℝ≥0)
    (mapRes : ℕ → Resource → Resource)
    (hwithin : ∀ n r adversary, Within n r adversary →
      Within n (mapRes n r) (tailTagForger adversary))
    (hsrc : Game.SuccWithin (fun adversary n => ProbComp.eval (M.eufCmaGame adversary n))
      Within ε) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (M.redundantTag.eufCmaGame adversary n))
      Within (fun n r => ε n r + ε n (mapRes n r)) := by
  intro n r adversary hw
  exact (M.succProbability_eufCmaGame_redundantTag_le adversary n).trans
    (add_le_add (hsrc n r adversary hw)
      (hsrc n (mapRes n r) (tailTagForger adversary) (hwithin n r adversary hw)))

/-- **Conditional concrete `OneTimeEUFCMA` step helper for `M.redundantTag`** (`#5285`, `#11120`)
over arbitrary `Within` closed under `tailTagForger` along `mapRes`. -/
theorem succWithin_eufOneTimeGame_redundantTag_of_reduction_le {Resource : Type*} (M : MACScheme)
    (Within : ℕ → Resource → Forger → Prop) (ε : ℕ → Resource → ℝ≥0)
    (mapRes : ℕ → Resource → Resource)
    (hwithin : ∀ n r adversary, Within n r adversary →
      Within n (mapRes n r) (tailTagForger adversary))
    (hsrc : Game.SuccWithin (fun adversary n => ProbComp.eval (M.eufOneTimeGame adversary n))
      Within ε) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (M.redundantTag.eufOneTimeGame adversary n))
      Within (fun n r => ε n r + ε n (mapRes n r)) := by
  intro n r adversary hw
  exact (M.succProbability_eufOneTimeGame_redundantTag_le adversary n).trans
    (add_le_add (hsrc n r adversary hw)
      (hsrc n (mapRes n r) (tailTagForger adversary) (hwithin n r adversary hw)))

/-- Query-bounded (`WithinQueries`) concrete `EUFCMA` preservation for `M.redundantTag`. -/
theorem succWithin_eufCmaGame_redundantTag_withinQueries (M : MACScheme) (ε : ℕ → ℕ → ℝ≥0)
    (h : Game.SuccWithin (fun adversary n => ProbComp.eval (M.eufCmaGame adversary n))
      Game.WithinQueries ε) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (M.redundantTag.eufCmaGame adversary n))
      Game.WithinQueries (fun n q => 2 * ε n q) :=
  (succWithin_eufCmaGame_redundantTag_of_reduction_le M Game.WithinQueries ε (fun _ q => q)
    (fun n _ A hq => isQueryBounded_tailTagForger A n [] hq) h).mono
    fun n q => (two_mul (ε n q)).ge

/-- Query-bounded (`WithinQueries`) concrete `OneTimeEUFCMA` preservation for `M.redundantTag`. -/
theorem succWithin_eufOneTimeGame_redundantTag_withinQueries (M : MACScheme) (ε : ℕ → ℕ → ℝ≥0)
    (h : Game.SuccWithin (fun adversary n => ProbComp.eval (M.eufOneTimeGame adversary n))
      Game.WithinQueries ε) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (M.redundantTag.eufOneTimeGame adversary n))
      Game.WithinQueries (fun n q => 2 * ε n q) :=
  (succWithin_eufOneTimeGame_redundantTag_of_reduction_le M Game.WithinQueries ε (fun _ q => q)
    (fun n _ A hq => isQueryBounded_tailTagForger A n [] hq) h).mono
    fun n q => (two_mul (ε n q)).ge

/-- Concrete-to-asymptotic `EUFCMA` bridge for `M.redundantTag` from query-bounded security. -/
theorem eufCma_redundantTag_of_succWithin (M : MACScheme) (ε : ℕ → ℕ → ℝ≥0)
    (h : Game.SuccWithin (fun adversary n => ProbComp.eval (M.eufCmaGame adversary n))
      Game.WithinQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => ε n (Q n))) :
    M.redundantTag.EUFCMA := by
  refine EUFCMA.of_negligible fun adversary hadv => ?_
  have hM := succWithin_eufCmaGame_redundantTag_withinQueries M ε h
  exact (Game.Indistinguishable.of_succProbability_queryBounded
    (fun n q => 2 * ε n q) hM
    (fun Q hQ => (hneg Q hQ).const_mul 2) adversary hadv).congr
    fun n => by simp [Game.advantage_pure_false]

/-- `M.redundantTagForger tagBound` issues at most `1` signing-oracle query. -/
theorem isQueryBounded_redundantTagForger (M : MACScheme) (tagBound : ℕ → ℕ)
    (n : ℕ) (aux : List Bool) :
    (M.redundantTagForger tagBound n aux).IsQueryBounded 1 := by
  unfold redundantTagForger
  dsimp only [ProbOracleComp.IsQueryBounded]
  rw [show (1 : ℕ) = 1 + 0 from rfl]
  exact OracleComp.IsCostBounded.bind (isQueryBounded_take_query (tagBound n) _)
    fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Exact probability `1` win in `sufOneTimeGame` against `M.redundantTag`. -/
theorem succProbability_sufOneTimeGame_redundantTag_eq_one (M : MACScheme)
    (tagBound : ℕ → ℕ) (n : ℕ)
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n) :
    Game.succProbability (ProbComp.eval
      (M.redundantTag.sufOneTimeGame (M.redundantTagForger tagBound) n)) = 1 := by
  rw [M.eval_sufOneTimeGame_redundantTag_redundantTagForger tagBound n htagBound]
  simp [Game.succProbability]

/-- Exact probability `1` win in `sufCmaGame` against `M.redundantTag`. -/
theorem succProbability_sufCmaGame_redundantTag_eq_one (M : MACScheme)
    (tagBound : ℕ → ℕ) (n : ℕ)
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n) :
    Game.succProbability (ProbComp.eval
      (M.redundantTag.sufCmaGame (M.redundantTagForger tagBound) n)) = 1 := by
  rw [M.eval_sufCmaGame_redundantTag_redundantTagForger tagBound n htagBound]
  simp [Game.succProbability]

/-- **Concrete `1SUFCMA` refutation for `M.redundantTag`** over any resource predicate `Within`
admitting `M.redundantTagForger tagBound` below `ε = 1`. -/
theorem not_succWithin_sufOneTimeGame_redundantTag {Resource : Type*} (M : MACScheme)
    (tagBound : ℕ → ℕ) (Within : ℕ → Resource → Forger → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource}
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n)
    (hw : Within n r (M.redundantTagForger tagBound)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary m => ProbComp.eval (M.redundantTag.sufOneTimeGame adversary m))
      Within ε := by
  intro hsuc
  have h1 := succProbability_sufOneTimeGame_redundantTag_eq_one M tagBound n htagBound
  have hb := hsuc n r (M.redundantTagForger tagBound) hw
  rw [h1] at hb
  exact not_lt_of_ge hb hε

/-- **Concrete `SUFCMA` refutation for `M.redundantTag`** over any resource predicate `Within`
admitting `M.redundantTagForger tagBound` below `ε = 1`. -/
theorem not_succWithin_sufCmaGame_redundantTag {Resource : Type*} (M : MACScheme)
    (tagBound : ℕ → ℕ) (Within : ℕ → Resource → Forger → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource}
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n)
    (hw : Within n r (M.redundantTagForger tagBound)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary m => ProbComp.eval (M.redundantTag.sufCmaGame adversary m))
      Within ε := by
  intro hsuc
  have h1 := succProbability_sufCmaGame_redundantTag_eq_one M tagBound n htagBound
  have hb := hsuc n r (M.redundantTagForger tagBound) hw
  rw [h1] at hb
  exact not_lt_of_ge hb hε

end MACScheme

/-- `etmRedundantCIAdversary ctBound` issues at most `1` encryption-oracle query. -/
theorem isQueryBounded_etmRedundantCIAdversary (ctBound : ℕ → ℕ) (n : ℕ) (aux : List Bool) :
    (etmRedundantCIAdversary ctBound n aux).IsQueryBounded 1 := by
  unfold etmRedundantCIAdversary SymmetricCipher.maulCIAdversary
  dsimp only [ProbOracleComp.IsQueryBounded]
  rw [show (1 : ℕ) = 1 + 0 from rfl]
  exact OracleComp.IsCostBounded.bind (isQueryBounded_take_query (ctBound n) _)
    fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Exact probability `1` win in `ciOneTimeGame` against
`encryptThenMAC E M.redundantTag hctLen`. -/
theorem succProbability_ciOneTimeGame_encryptThenMAC_redundantTag_eq_one
    (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (ctBound : ℕ → ℕ) (n : ℕ)
    (hctBound : (encryptThenMAC E M.redundantTag hctLen).CiphertextLengthLE n (ctBound n)) :
    Game.succProbability (ProbComp.eval
      ((encryptThenMAC E M.redundantTag hctLen).ciOneTimeGame
        (etmRedundantCIAdversary ctBound) n)) = 1 := by
  rw [eval_ciOneTimeGame_encryptThenMAC_redundantTag_etmRedundantCIAdversary E M hctLen ctBound n
    hctBound]
  simp [Game.succProbability]

/-- Exact probability `1` win in `ciGame` against `encryptThenMAC E M.redundantTag hctLen`. -/
theorem succProbability_ciGame_encryptThenMAC_redundantTag_eq_one
    (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (ctBound : ℕ → ℕ) (n : ℕ)
    (hctBound : (encryptThenMAC E M.redundantTag hctLen).CiphertextLengthLE n (ctBound n)) :
    Game.succProbability (ProbComp.eval
      ((encryptThenMAC E M.redundantTag hctLen).ciGame
        (etmRedundantCIAdversary ctBound) n)) = 1 := by
  rw [eval_ciGame_encryptThenMAC_redundantTag_etmRedundantCIAdversary E M hctLen ctBound n
    hctBound]
  simp [Game.succProbability]

/-- **Concrete `1CI` refutation for `encryptThenMAC E M.redundantTag hctLen`** over any resource
predicate `Within` admitting `etmRedundantCIAdversary ctBound` below `ε = 1`. -/
theorem not_succWithin_ciOneTimeGame_encryptThenMAC_redundantTag {Resource : Type*}
    (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (ctBound : ℕ → ℕ) (Within : ℕ → Resource → CIAdversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource}
    (hctBound : (encryptThenMAC E M.redundantTag hctLen).CiphertextLengthLE n (ctBound n))
    (hw : Within n r (etmRedundantCIAdversary ctBound)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun adversary m => ProbComp.eval
        ((encryptThenMAC E M.redundantTag hctLen).ciOneTimeGame adversary m))
      Within ε := by
  intro hsuc
  have h1 := succProbability_ciOneTimeGame_encryptThenMAC_redundantTag_eq_one E M hctLen ctBound n
    hctBound
  have hb := hsuc n r (etmRedundantCIAdversary ctBound) hw
  rw [h1] at hb
  exact not_lt_of_ge hb hε

/-- **Concrete `CI` refutation for `encryptThenMAC E M.redundantTag hctLen`** over any resource
predicate `Within` admitting `etmRedundantCIAdversary ctBound` below `ε = 1`. -/
theorem not_succWithin_ciGame_encryptThenMAC_redundantTag {Resource : Type*}
    (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (ctBound : ℕ → ℕ) (Within : ℕ → Resource → CIAdversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource}
    (hctBound : (encryptThenMAC E M.redundantTag hctLen).CiphertextLengthLE n (ctBound n))
    (hw : Within n r (etmRedundantCIAdversary ctBound)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun adversary m => ProbComp.eval
        ((encryptThenMAC E M.redundantTag hctLen).ciGame adversary m))
      Within ε := by
  intro hsuc
  have h1 := succProbability_ciGame_encryptThenMAC_redundantTag_eq_one E M hctLen ctBound n
    hctBound
  have hb := hsuc n r (etmRedundantCIAdversary ctBound) hw
  rw [h1] at hb
  exact not_lt_of_ge hb hε

/-- `etmRedundantCCAAdversary ctBound` issues at most `2` CCA oracle queries. -/
theorem isQueryBounded_etmRedundantCCAAdversary (ctBound : ℕ → ℕ) (n : ℕ) (aux : List Bool) :
    (etmRedundantCCAAdversary ctBound n aux).IsQueryBounded 2 := by
  unfold etmRedundantCCAAdversary SymmetricCipher.maulCCAAdversary
  dsimp only [ProbOracleComp.IsQueryBounded]
  rw [show (2 : ℕ) = 1 + (1 + 0) from rfl]
  exact OracleComp.IsCostBounded.bind (isQueryBounded_take_query (ctBound n) _) fun _ =>
    OracleComp.IsCostBounded.bind (isQueryBounded_take_query (n + 1) _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- `etmRedundantCCAAdversary` achieves exact `1CCA` advantage `1` against
`encryptThenMAC E M.redundantTag hctLen` for every `1 ≤ n`. -/
theorem advantage_ccaOneTimeGame_encryptThenMAC_redundantTag_eq_one
    (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (ctBound : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hctBound : (encryptThenMAC E M.redundantTag hctLen).CiphertextLengthLE n (ctBound n)) :
    Game.advantage
      (ProbComp.eval
        ((encryptThenMAC E M.redundantTag hctLen).ccaOneTimeGame
          (etmRedundantCCAAdversary ctBound) false n))
      (ProbComp.eval
        ((encryptThenMAC E M.redundantTag hctLen).ccaOneTimeGame
          (etmRedundantCCAAdversary ctBound) true n)) = 1 := by
  have h0 := eval_ccaOneTimeGame_encryptThenMAC_redundantTag_etmRedundantCCAAdversary
    E M hctLen false ctBound n hctBound
  have h1 := eval_ccaOneTimeGame_encryptThenMAC_redundantTag_etmRedundantCCAAdversary
    E M hctLen true ctBound n hctBound
  have htake0 :
      (List.take (n + 1) (encSilentOption encBits (some (List.replicate n false))) ==
        encSilentOption encBits (some (List.replicate n true))) = false := by
    rw [List.take_of_length_le (by simp [encSilentOption_some, encBits_apply])]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [encSilentOption_some, encBits_apply]
  have htake1 :
      (List.take (n + 1) (encSilentOption encBits (some (List.replicate n true))) ==
        encSilentOption encBits (some (List.replicate n true))) = true := by
    rw [List.take_of_length_le (by simp [encSilentOption_some, encBits_apply]), beq_self_eq_true]
  rw [h0, h1, htake0, htake1]
  simp [Game.advantage, Game.succProbability]

/-- `etmRedundantCCAAdversary` achieves exact `CCA` advantage `1` against
`encryptThenMAC E M.redundantTag hctLen` for every `1 ≤ n`. -/
theorem advantage_ccaGame_encryptThenMAC_redundantTag_eq_one
    (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (ctBound : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hctBound : (encryptThenMAC E M.redundantTag hctLen).CiphertextLengthLE n (ctBound n)) :
    Game.advantage
      (ProbComp.eval
        ((encryptThenMAC E M.redundantTag hctLen).ccaGame
          (etmRedundantCCAAdversary ctBound) false n))
      (ProbComp.eval
        ((encryptThenMAC E M.redundantTag hctLen).ccaGame
          (etmRedundantCCAAdversary ctBound) true n)) = 1 := by
  have heq (b : Bool) :
      ProbComp.eval ((encryptThenMAC E M.redundantTag hctLen).ccaGame
          (etmRedundantCCAAdversary ctBound) b n) =
        ProbComp.eval ((encryptThenMAC E M.redundantTag hctLen).ccaOneTimeGame
          (etmRedundantCCAAdversary ctBound) b n) := by
    simp only [SymmetricCipher.ccaGame, SymmetricCipher.ccaOneTimeGame, etmRedundantCCAAdversary,
      SymmetricCipher.maulCCAAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
    refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
    simp [SymmetricCipher.ccaOracle, SymmetricCipher.oneTimeCCAOracle, pmf_norm]
  rw [heq false, heq true]
  exact advantage_ccaOneTimeGame_encryptThenMAC_redundantTag_eq_one E M hctLen ctBound hn hctBound

/-- **Concrete `1CCA` refutation for `encryptThenMAC E M.redundantTag hctLen`** over any
resource predicate `Within` admitting `etmRedundantCCAAdversary ctBound` below `ε = 1`. -/
theorem not_indistinguishableWithin_ccaOneTimeGame_encryptThenMAC_redundantTag {Resource : Type*}
    (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (ctBound : ℕ → ℕ) (Within : ℕ → Resource → CCAAdversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource} (hn : 1 ≤ n)
    (hctBound : (encryptThenMAC E M.redundantTag hctLen).CiphertextLengthLE n (ctBound n))
    (hw : Within n r (etmRedundantCCAAdversary ctBound)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval
        ((encryptThenMAC E M.redundantTag hctLen).ccaOneTimeGame adversary false m))
      (fun adversary m => ProbComp.eval
        ((encryptThenMAC E M.redundantTag hctLen).ccaOneTimeGame adversary true m))
      Within ε := by
  intro hind
  have hadv := hind n r (etmRedundantCCAAdversary ctBound) hw
  rw [advantage_ccaOneTimeGame_encryptThenMAC_redundantTag_eq_one E M hctLen ctBound hn hctBound]
    at hadv
  exact not_lt_of_ge hadv hε

/-- **Concrete `CCA` refutation for `encryptThenMAC E M.redundantTag hctLen`** over any resource
predicate `Within` admitting `etmRedundantCCAAdversary ctBound` below `ε = 1`. -/
theorem not_indistinguishableWithin_ccaGame_encryptThenMAC_redundantTag {Resource : Type*}
    (E : SymmetricCipher) (M : MACScheme) (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (ctBound : ℕ → ℕ) (Within : ℕ → Resource → CCAAdversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource} (hn : 1 ≤ n)
    (hctBound : (encryptThenMAC E M.redundantTag hctLen).CiphertextLengthLE n (ctBound n))
    (hw : Within n r (etmRedundantCCAAdversary ctBound)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval
        ((encryptThenMAC E M.redundantTag hctLen).ccaGame adversary false m))
      (fun adversary m => ProbComp.eval
        ((encryptThenMAC E M.redundantTag hctLen).ccaGame adversary true m))
      Within ε := by
  intro hind
  have hadv := hind n r (etmRedundantCCAAdversary ctBound) hw
  rw [advantage_ccaGame_encryptThenMAC_redundantTag_eq_one E M hctLen ctBound hn hctBound] at hadv
  exact not_lt_of_ge hadv hε

end Cslib.Crypto
