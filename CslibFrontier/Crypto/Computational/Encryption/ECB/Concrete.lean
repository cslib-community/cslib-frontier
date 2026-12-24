/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.ECB
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.LinarithCast

/-!
# Query-bounded concrete security and key-enumeration boundary for ECB

Query-only concrete counterparts and sharp query-count boundaries complementing Theorem 4.1 in
`CslibFrontier.Crypto.Computational.Encryption.ECB` and
`CslibFrontier.Crypto.Primitives.BlockCipher.ECB`.

Because `Game.WithinQueries` bounds neither running time nor adversary description size (`#5285`),
a word-level `BlockCipher E` with `E.keyLen n ≤ E.blockLen n` cannot satisfy any non-trivial
(`2 * εPRP n q < 1`) query-only PRP bound at multi-block query budgets `2 ≤ q` whenever
`2 ≤ E.blockLen n`: the explicit `2`-query key-enumeration distinguisher
`BlockCipher.prpKeyEnumDistinguisher E` forces
`1 - 2 / 2 ^ E.blockLen n ≤ εPRP n q` (`BlockCipher.prpAdvantage_prpKeyEnumDistinguisher_ge`,
`BlockCipher.not_prp_indistinguishableWithin_queries_of_keyLen_le_blockLen`).

Consequently, query-only concrete ECB security splits cleanly into two non-vacuous regimes:

* `BlockCipher.ecb_indistinguishableWithin_oneQuery`: for any word-level `BlockCipher E` and
  single-block cap `∀ n, ℓ n ≤ 1`, a `≤ 1`-query PRP bound `εPRP` implies one-time semantic
  security on `E.ecbAdmissible ℓ` with advantage at most `2 * εPRP n (ℓ n)`. This is sharp for
  short-key block ciphers (`E.keyLen = E.blockLen = id`): key-XOR achieves `εPRP = 0`, whereas
  `2 ≤ ℓ n` collapses under `Game.WithinQueries`.
* `ECB.indistinguishableWithin_queries`: for a general finite keyed permutation family
  `E : ∀ n, Key n → Equiv.Perm (D n)` (arbitrary key space `Key n`, including an ideal random
  permutation `Key n = Equiv.Perm (D n)` with `εPRP = 0`), any `q`-query PRP bound `εPRP n q`
  transfers to multi-block one-time ECB security on `ECB.distinctAdmissible (ℓ n)` with advantage
  at most `2 * εPRP n (ℓ n)`.

For multi-block computational security of word-level `BlockCipher`s, use the uniform strict
oracle-PPT Theorem 4.1 (`BlockCipher.PRP.ecb_demOneTimeKeyINDCPAOn`) and the exact pointwise word
reduction identity `BlockCipher.advantage_demKeyGameOn_ecbEncrypt` in
`CslibFrontier.Crypto.Computational.Encryption.ECB` (finite-control oracle predicates are tracked
in `#5285`).

When repeated blocks are allowed (`2 ≤ ℓ n`), the two-block attack refutes every bound below `1`:
compose `Game.IndistinguishableWithin.not_of_lt` with
`BlockCipher.advantage_demKeyGameOn_ecbTwoBlockAdversary` (or `ECB.advantage_twoBlockAdversary`).

## Main definitions

* `Cslib.Crypto.BlockCipher.prpKeyEnumDistinguisher`: unbounded `2`-query key-enumeration PRP
  distinguisher witnessing the multi-block `Game.WithinQueries` collapse for short-key block
  ciphers.

## Main results

* `Cslib.Crypto.BlockCipher.ecb_indistinguishableWithin_oneQuery`: sharp single-block (`ℓ n ≤ 1`)
  query-only concrete ECB bound for word-level `BlockCipher`s.
* `Cslib.Crypto.ECB.indistinguishableWithin_queries`: multi-block query-only concrete ECB bound
  for general finite keyed permutation families.
* `Cslib.Crypto.BlockCipher.isQueryBounded_prpKeyEnumDistinguisher`,
  `Cslib.Crypto.BlockCipher.eval_prpRealGame_prpKeyEnumDistinguisher`,
  `Cslib.Crypto.BlockCipher.succProbability_prfIdealGame_prpKeyEnumDistinguisher_le`,
  `Cslib.Crypto.BlockCipher.prpAdvantage_prpKeyEnumDistinguisher_ge`,
  `Cslib.Crypto.BlockCipher.not_prp_indistinguishableWithin_queries_of_keyLen_le_blockLen`:
  `2`-query key-enumeration PRP lower bound and `Game.WithinQueries` refutation for short-key
  block ciphers.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], version 0.6,
  §4.1.4 and Theorem 4.1 (pp. 102–106).
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal ENNReal

namespace BlockCipher

/-- Single-block (`ℓ n ≤ 1`) query-only concrete security for word-level ECB (no running-time
bound; counterpart of single-block semantic security in [BonehShoup2023], §4.1.4, pp. 102, 104):
against a block cipher whose `≤ 1`-query PRP advantage is at most `εPRP n q`, every one-time
adversary against ECB on `E.ecbAdmissible ℓ` has advantage at most `2 * εPRP n (ℓ n)`.

The query cap `q ≤ 1` is sharp for short-key `BlockCipher`s (`E.keyLen n ≤ E.blockLen n`): at
`q ≤ 1`, key-XOR satisfies `εPRP = 0`, whereas at every `2 ≤ q` with `2 ≤ E.blockLen n`,
`prpKeyEnumDistinguisher` forces `1 ≤ 2 * εPRP n q` under time-unbounded `Game.WithinQueries`. -/
theorem ecb_indistinguishableWithin_oneQuery
    (E : BlockCipher) (ℓ : ℕ → ℕ) (hℓ : ∀ n, ℓ n ≤ 1) {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      (fun n q adversary => q ≤ 1 ∧ Game.WithinQueries n q adversary) εPRP) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbAdmissible ℓ) E.keyLen E.ecbEncrypt A false n))
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbAdmissible ℓ) E.keyLen E.ecbEncrypt A true n))
      (fun _ (_ : Unit) _ => True) (fun n _ => 2 * εPRP n (ℓ n)) := by
  intro n _ A _
  have hvalid : E.ecbValid ℓ = E.ecbAdmissible ℓ := by
    funext k pk m₀ m₁
    exact E.ecbValid_eq_ecbAdmissible_of_le_one (hℓ k) pk m₀ m₁
  rw [← hvalid, E.advantage_demKeyGameOn_ecbEncrypt ℓ A n]
  exact mul_le_mul_of_nonneg_left
    (hPRP n (ℓ n) (E.ecbToPrpDistinguisher ℓ A)
      ⟨hℓ n, E.isQueryBounded_ecbToPrpDistinguisher ℓ A n []⟩)
    zero_le

/-- Non-executable (time-unbounded) `2`-query key-enumeration PRP distinguisher: queries
`0^(blockLen n)` and `1^(blockLen n)` and decides whether some `keyLen n`-bit key maps both blocks
to the observed replies. -/
@[expose]
noncomputable def prpKeyEnumDistinguisher (E : BlockCipher) : OracleDistinguisher :=
  fun n _ => do
    let y₀ ← ProbOracleComp.query ((), List.replicate (E.blockLen n) false)
    let y₁ ← ProbOracleComp.query ((), List.replicate (E.blockLen n) true)
    return decide (∃ k : BitString (E.keyLen n),
      E.encrypt n (List.ofFn k) (List.replicate (E.blockLen n) false) = y₀ ∧
      E.encrypt n (List.ofFn k) (List.replicate (E.blockLen n) true) = y₁)

/-- `prpKeyEnumDistinguisher E` makes at most `2` external queries on every input `(n, aux)`. -/
theorem isQueryBounded_prpKeyEnumDistinguisher (E : BlockCipher) (n : ℕ) (aux : List Bool) :
    (E.prpKeyEnumDistinguisher n aux).IsQueryBounded 2 := by
  unfold prpKeyEnumDistinguisher
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- `prpKeyEnumDistinguisher E` accepts with probability `1` in the real PRP game `E.prpRealGame`,
because the sampled key always explains both observed encryptions. -/
theorem eval_prpRealGame_prpKeyEnumDistinguisher (E : BlockCipher) (n : ℕ) :
    ProbComp.eval (E.prpRealGame E.prpKeyEnumDistinguisher n) = PMF.pure true := by
  simp only [prpRealGame, prpKeyEnumDistinguisher, ProbOracleComp.eval_run, interp_norm, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun key hkey => ?_).trans
    (PMF.bind_const _ _)
  rw [BitString.eval_sampleList] at hkey
  have hkeyLen : key.length = E.keyLen n := BitString.length_of_mem_support_uniformList hkey
  have hex : ∃ k : BitString (E.keyLen n),
      E.encrypt n (List.ofFn k) (List.replicate (E.blockLen n) false) =
        E.prpOracle n key (List.replicate (E.blockLen n) false) ∧
      E.encrypt n (List.ofFn k) (List.replicate (E.blockLen n) true) =
        E.prpOracle n key (List.replicate (E.blockLen n) true) := by
    refine ⟨BitString.ofList (E.keyLen n) key, ?_, ?_⟩ <;>
      simp [prpOracle, BitString.ofFn_ofList hkeyLen]
  rw [decide_eq_true hex]

/-- In the ideal PRF game, `prpKeyEnumDistinguisher E` accepts with probability at most
`2 ^ E.keyLen n / (2 ^ E.blockLen n * 2 ^ E.blockLen n)` whenever `1 ≤ E.blockLen n`. -/
theorem succProbability_prfIdealGame_prpKeyEnumDistinguisher_le (E : BlockCipher) {n : ℕ}
    (hb : 1 ≤ E.blockLen n) :
    Game.succProbability
        (ProbComp.eval (prfIdealGame E.blockLen E.blockLen E.prpKeyEnumDistinguisher n)) ≤
      (2 : ℝ≥0) ^ E.keyLen n / ((2 : ℝ≥0) ^ E.blockLen n * (2 : ℝ≥0) ^ E.blockLen n) := by
  classical
  set b := E.blockLen n
  rw [Game.succProbability_le_iff_apply_true_le, prfIdealGame_eq_lazy,
    ENNReal.coe_div (by positivity), ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  let q₀ : BitString b := BitString.ofList b (List.replicate b false)
  let q₁ : BitString b := BitString.ofList b (List.replicate b true)
  have hq_ne : q₁ ≠ q₀ := fun h => by
    have h0 := congrArg (fun x => (List.ofFn x)[0]?) h
    rw [BitString.ofFn_ofList List.length_replicate,
      BitString.ofFn_ofList List.length_replicate] at h0
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    simp [hm] at h0
  let P : BitString b × BitString b → Bool := fun p =>
    decide (∃ k : BitString (E.keyLen n),
      E.encrypt n (List.ofFn k) (List.replicate b false) = List.ofFn p.1 ∧
      E.encrypt n (List.ofFn k) (List.replicate b true) = List.ofFn p.2)
  have hrw :
      (ProbOracleComp.runWith (fun request => lazyRandomFunctionOracle b b request.2)
        (E.prpKeyEnumDistinguisher n []) (fun _ => none)).map Prod.fst =
        (PMF.uniformOfFintype (BitString b × BitString b)).map P := by
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [prpKeyEnumDistinguisher, b, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, lazyRandomFunctionOracle,
      randomFunctionQuery, List.length_replicate, ↓reduceIte, PMF.bind_map, PMF.map_bind,
      PMF.pure_map, Function.comp_def, Prod.map]
    rw [RandomOracle.answer_of_none _ _ _ rfl, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun a₀ _ => ?_
    have hnone := Function.update_of_ne hq_ne (some a₀) (fun _ : BitString b => none)
    dsimp only [q₀, q₁, b, Function.comp_apply, id_eq] at hnone ⊢
    rw [RandomOracle.answer_of_none _ _ _ hnone, PMF.bind_map, PMF.map_comp]
    rfl
  let S : Finset (BitString b × BitString b) := Finset.univ.image fun k : BitString (E.keyLen n) =>
    (BitString.ofList b (E.encrypt n (List.ofFn k) (List.replicate b false)),
     BitString.ofList b (E.encrypt n (List.ofFn k) (List.replicate b true)))
  have hsub : {p : BitString b × BitString b | P p = true} ⊆ (S : Set _) := fun p hp => by
    obtain ⟨k, hk₀, hk₁⟩ := of_decide_eq_true hp
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by
      rw [hk₀, hk₁, BitString.ofList_ofFn, BitString.ofList_ofFn]⟩
  have hcard : (S.card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ E.keyLen n := by
    exact_mod_cast (Finset.card_image_le.trans_eq (by simp) : S.card ≤ 2 ^ E.keyLen n)
  calc
    ((ProbOracleComp.runWith (fun request => lazyRandomFunctionOracle b b request.2)
        (E.prpKeyEnumDistinguisher n []) (fun _ => none)).map Prod.fst) true
      = (PMF.uniformOfFintype (BitString b × BitString b)).toOuterMeasure {p | P p = true} := by
        rw [hrw, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
    _ ≤ (PMF.uniformOfFintype (BitString b × BitString b)).toOuterMeasure (S : Set _) :=
        MeasureTheory.measure_mono hsub
    _ = (S.card : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ b * (2 : ℝ≥0∞) ^ b) := by
        rw [PMF.toOuterMeasure_apply_finset, ENNReal.div_eq_inv_mul, mul_comm]
        simp [PMF.uniformOfFintype_apply]
    _ ≤ ((2 : ℝ≥0∞) ^ E.keyLen n) / ((2 : ℝ≥0∞) ^ b * (2 : ℝ≥0∞) ^ b) := by gcongr

/-- **Universal `2`-query key-enumeration PRP lower bound:** for every `BlockCipher E` and security
parameter `n`, the `2`-query key-enumeration distinguisher `E.prpKeyEnumDistinguisher` achieves PRP
advantage at least `1 - (2 ^ E.keyLen n / (2 ^ E.blockLen n * 2 ^ E.blockLen n) +
1 / 2 ^ E.blockLen n)`. -/
theorem prpAdvantage_prpKeyEnumDistinguisher_ge (E : BlockCipher) (n : ℕ) :
    1 - ((2 : ℝ≥0) ^ E.keyLen n / ((2 : ℝ≥0) ^ E.blockLen n * (2 : ℝ≥0) ^ E.blockLen n) +
        1 / (2 : ℝ≥0) ^ E.blockLen n) ≤
      Game.advantage
        (ProbComp.eval (E.prpRealGame E.prpKeyEnumDistinguisher n))
        (ProbComp.eval (prpIdealGame E.blockLen E.prpKeyEnumDistinguisher n)) := by
  by_cases hb : 1 ≤ E.blockLen n
  · set b := E.blockLen n
    let c : ℝ≥0 := (2 : ℝ≥0) ^ E.keyLen n / ((2 : ℝ≥0) ^ b * (2 : ℝ≥0) ^ b)
    have hprf_adv :
        1 - c ≤
          Game.advantage
            (ProbComp.eval (E.prpRealGame E.prpKeyEnumDistinguisher n))
            (ProbComp.eval (prfIdealGame E.blockLen E.blockLen E.prpKeyEnumDistinguisher n)) :=
      Game.tsub_le_advantage_of_le
        (by simp [eval_prpRealGame_prpKeyEnumDistinguisher, Game.succProbability])
        (succProbability_prfIdealGame_prpKeyEnumDistinguisher_le E hb)
    have hswitch :
        (Game.advantage
          (ProbComp.eval (prpIdealGame E.blockLen E.prpKeyEnumDistinguisher n))
          (ProbComp.eval (prfIdealGame E.blockLen E.blockLen E.prpKeyEnumDistinguisher n)) : ℝ) ≤
          1 / (2 : ℝ) ^ b := by
      simpa only [Nat.choose_self, Nat.cast_one, one_mul, one_div] using
        advantage_prpIdealGame_prfIdealGame_le E.blockLen E.prpKeyEnumDistinguisher n 2
          (E.isQueryBounded_prpKeyEnumDistinguisher n [])
    have htri := Game.advantage_triangle
      (ProbComp.eval (E.prpRealGame E.prpKeyEnumDistinguisher n))
      (ProbComp.eval (prpIdealGame E.blockLen E.prpKeyEnumDistinguisher n))
      (ProbComp.eval (prfIdealGame E.blockLen E.blockLen E.prpKeyEnumDistinguisher n))
    by_cases hle : c + 1 / (2 : ℝ≥0) ^ b ≤ 1
    · have hcle : c ≤ 1 := le_trans le_self_add hle
      refine NNReal.coe_le_coe.mp ?_
      rw [NNReal.coe_sub hle]
      have hprf' := NNReal.coe_le_coe.mpr hprf_adv
      rw [NNReal.coe_sub hcle] at hprf'
      cast_linarith [hprf', hswitch, NNReal.coe_le_coe.mpr htri]
    · rw [tsub_eq_zero_of_le (le_of_not_ge hle)]
      exact zero_le
  · have hb0 : E.blockLen n = 0 := by omega
    rw [hb0, pow_zero, one_div_one, tsub_eq_zero_of_le (le_add_self)]
    exact zero_le

/-- **Query-only PRP collapse for short-key block ciphers:** for every `BlockCipher E` with
`E.keyLen n ≤ E.blockLen n`, no `Game.WithinQueries` PRP bound `εPRP` can satisfy
`εPRP n q < 1 - 2 / 2 ^ E.blockLen n` at any multi-block query budget `2 ≤ q`. In particular,
whenever `2 ≤ E.blockLen n`, every `Game.WithinQueries` PRP bound forces `1 ≤ 2 * εPRP n q` (and
`1 < 3 / 2 ≤ 2 * εPRP n q` when `3 ≤ E.blockLen n`). -/
theorem not_prp_indistinguishableWithin_queries_of_keyLen_le_blockLen
    (E : BlockCipher) {εPRP : ℕ → ℕ → ℝ≥0} {n q : ℕ}
    (hkey : E.keyLen n ≤ E.blockLen n) (hq : 2 ≤ q)
    (hε : εPRP n q < 1 - 2 / (2 : ℝ≥0) ^ E.blockLen n) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval (E.prpRealGame adversary m))
      (fun adversary m => ProbComp.eval (prpIdealGame E.blockLen adversary m))
      Game.WithinQueries εPRP := by
  have hdiv :
      (2 : ℝ≥0) ^ E.keyLen n / ((2 : ℝ≥0) ^ E.blockLen n * (2 : ℝ≥0) ^ E.blockLen n) +
        1 / (2 : ℝ≥0) ^ E.blockLen n ≤ 2 / (2 : ℝ≥0) ^ E.blockLen n := by
    have hpow : (2 : ℝ≥0) ^ E.keyLen n ≤ (2 : ℝ≥0) ^ E.blockLen n :=
      pow_le_pow_right₀ (by norm_num) hkey
    have h1 : (2 : ℝ≥0) ^ E.keyLen n / ((2 : ℝ≥0) ^ E.blockLen n * (2 : ℝ≥0) ^ E.blockLen n) ≤
        1 / (2 : ℝ≥0) ^ E.blockLen n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      gcongr
    calc _ ≤ 1 / (2 : ℝ≥0) ^ E.blockLen n + 1 / (2 : ℝ≥0) ^ E.blockLen n :=
          add_le_add_left h1 _
      _ = 2 / (2 : ℝ≥0) ^ E.blockLen n := by rw [← add_div, one_add_one_eq_two]
  exact Game.IndistinguishableWithin.not_of_lt n q E.prpKeyEnumDistinguisher
    ((E.isQueryBounded_prpKeyEnumDistinguisher n []).mono hq)
    (lt_of_lt_of_le hε ((tsub_le_tsub_left hdiv 1).trans
      (E.prpAdvantage_prpKeyEnumDistinguisher_ge n)))

end BlockCipher

/-- Multi-block query-only concrete security for typed ECB (`Cipher.ecb E`) over a general finite
keyed permutation family `E : ∀ n, Key n → Equiv.Perm (D n)` (arbitrary key space `Key n`,
including an ideal random permutation `Key n = Equiv.Perm (D n)`): if every `q`-query
`PRF.Adversary` has PRP advantage at most `εPRP n q`, then every one-time adversary against
`Cipher.ecb (E n)` on `ECB.distinctAdmissible (ℓ n)` has advantage at most `2 * εPRP n (ℓ n)`. -/
theorem ECB.indistinguishableWithin_queries {Key D σ : ℕ → Type}
    [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (E : ∀ n, Key n → Equiv.Perm (D n)) (ℓ : ℕ → ℕ) {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : ∀ n q (B : PRF.Adversary (D n) (D n)),
      B.IsQueryBounded q → PRP.advantage (E n) B ≤ εPRP n q) :
    Game.IndistinguishableWithin
      (fun (A : ∀ m, TwoStage Unit (MessagePair (List (D m))) (List (D m)) Bool (σ m)) n =>
        ProbComp.eval ((Cipher.ecb (E n)).oneTimeExperiment (ProbComp.uniform (Key n))
          (ECB.distinctAdmissible (ℓ n)) (A n) false))
      (fun (A : ∀ m, TwoStage Unit (MessagePair (List (D m))) (List (D m)) Bool (σ m)) n =>
        ProbComp.eval ((Cipher.ecb (E n)).oneTimeExperiment (ProbComp.uniform (Key n))
          (ECB.distinctAdmissible (ℓ n)) (A n) true))
      (fun _ (_ : Unit) _ => True) (fun n _ => 2 * εPRP n (ℓ n)) := by
  intro n _ A _
  have hadv := ECB.advantage_eq_two_mul_prpAdvantage (E n) (ℓ n) (A n)
  dsimp only [Experiment.advantage] at hadv
  rw [hadv]
  exact mul_le_mul_of_nonneg_left
    (hPRP n (ℓ n) (ECB.reduction (ℓ n) (A n)) (ECB.isQueryBounded_reduction (ℓ n) (A n)))
    zero_le

/-! ### Private positive and boundary witnesses -/

/-- Positive multi-block non-vacuity witness: for the ideal permutation family
`Key n = Equiv.Perm (BitString n)` and multi-block cap `ℓ n = n + 2`,
`ECB.indistinguishableWithin_queries` achieves exact `0 < 1` concrete one-time ECB security. -/
private example (σ : ℕ → Type) :
    Game.IndistinguishableWithin
      (fun (A : ∀ m, TwoStage Unit (MessagePair (List (BitString m)))
          (List (BitString m)) Bool (σ m)) n =>
        ProbComp.eval ((Cipher.ecb (fun π : Equiv.Perm (BitString n) => π)).oneTimeExperiment
          (ProbComp.uniform _) (ECB.distinctAdmissible (n + 2)) (A n) false))
      (fun (A : ∀ m, TwoStage Unit (MessagePair (List (BitString m)))
          (List (BitString m)) Bool (σ m)) n =>
        ProbComp.eval ((Cipher.ecb (fun π : Equiv.Perm (BitString n) => π)).oneTimeExperiment
          (ProbComp.uniform _) (ECB.distinctAdmissible (n + 2)) (A n) true))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧ (0 : ℝ≥0) < 1 := by
  refine ⟨?_, zero_lt_one⟩
  simpa only [mul_zero] using
    ECB.indistinguishableWithin_queries (σ := σ)
      (fun n (π : Equiv.Perm (BitString n)) => π) (fun n => n + 2) (εPRP := fun _ _ => 0)
      fun _ _ _ _ => by
        simp [PRP.advantage, PRP.realExperiment, PRF.realExperiment, PRP.idealExperiment]

/-- Negative boundary witness: dropping the distinct-block restriction in
`ECB.indistinguishableWithin_queries` refutes every concrete bound `< 1` at `ℓ = 2`, even for an
ideal permutation on `Fin 2`. -/
private example {ε : ℕ → Unit → ℝ≥0} (hε : ε 0 () < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ _ : ℕ, TwoStage Unit (MessagePair (List (Fin 2))) (List (Fin 2)) Bool Unit) _ =>
        ProbComp.eval ((Cipher.ecb (fun π : Equiv.Perm (Fin 2) => π)).oneTimeExperiment
          (ProbComp.uniform _) (ECB.admissible 2) (A 0) false))
      (fun (A : ∀ _ : ℕ, TwoStage Unit (MessagePair (List (Fin 2))) (List (Fin 2)) Bool Unit) _ =>
        ProbComp.eval ((Cipher.ecb (fun π : Equiv.Perm (Fin 2) => π)).oneTimeExperiment
          (ProbComp.uniform _) (ECB.admissible 2) (A 0) true))
      (fun _ (_ : Unit) _ => True) ε :=
  Game.IndistinguishableWithin.not_of_lt 0 () (fun _ => ECB.twoBlockAdversary 0 1) trivial <| by
    simpa only [Experiment.advantage] using hε.trans_eq
      (ECB.advantage_twoBlockAdversary (fun π : Equiv.Perm (Fin 2) => π)
        (ProbComp.uniform _) le_rfl (by decide)).symm

end Cslib.Crypto
