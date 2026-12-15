/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.MerklePuzzles
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.TwoTurnAttack
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BMState
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete Security and Optimality Bounds for Merkle Puzzles

This file lifts the real-or-random eavesdropper security, honest agreement probability, and
Barak–Mahmoody two-turn eavesdropper attack bounds for `merklePuzzles` into concrete
`Game.IndistinguishableWithin` statements, asymptotic recovery corollaries, exact sharpness
witnesses, and `O(q^2)` quadratic break refutations.

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.WithinMerkleQueries`: input-uniform query-bound
  predicate for transcript-aware Merkle-Puzzles eavesdroppers.
* `Cslib.Crypto.KeyExchange.RandomOracle.merkleKeyPrefixEve`: explicit `min t N`-query key-prefix
  eavesdropper used for exact sharpness and quadratic break refutations.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_eav_ror_within`: concrete
  `Game.IndistinguishableWithin` ROR bound `(t : ℝ≥0) / (N n : ℝ≥0)` under `WithinMerkleQueries`.
* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_concrete_regime`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_error_lt_one`, and
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_combined_error_lt_one`: non-trivial `< 1`
  concrete parameter regimes combining agreement and ROR security.
* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_eav_indistinguishable_of_negligible` and
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_eav_indistinguishable_dyadic`: asymptotic
  `Game.Indistinguishable` recovery via `Game.IndistinguishableWithin.indistinguishable` and
  `PolynomiallyBounded.negligible_div_two_pow`.
* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_advantage_merkleKeyPrefixEve`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_eav_ror_sharp`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_quad_break_advantage_ge`,
  `Cslib.Crypto.KeyExchange.RandomOracle.not_merklePuzzles_eav_ror_within_of_lt`, and
  `Cslib.Crypto.KeyExchange.RandomOracle.not_merklePuzzles_eav_ror_quad_break`: exact advantage
  identity, `t / (2 * N)` rate sharpness, `15 / 16` quadratic `q^2`-query break, and
  `Game.IndistinguishableWithin.not_of_lt` refutations.
* `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_heavyQuery_truncated_attack`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_heavyQuery_half_regime`,
  `Cslib.Crypto.KeyExchange.RandomOracle.merklePuzzles_bmHeavyQueryEve_expected_queries_le`, and
  `Cslib.Crypto.KeyExchange.RandomOracle.twoTurn_polyQuery_attack`: concrete two-turn
  Barak–Mahmoody `O(q^2 / ε^2)` query-tradeoff and polynomial-query attack instantiations.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [R. C. Merkle, *Secure communications over insecure channels*][Merkle1978], Communications of
  the ACM, 21(4):294–299, 1978, doi:10.1145/359460.359473.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Concrete Query-Bounded Security and `< 1` Regimes -/

/-- Input-uniform query admissibility for Merkle-Puzzles eavesdroppers: at parameter `n`, `eve n`
makes at most `t` queries on every `(transcript, key)` input. -/
@[expose] def WithinMerkleQueries (N q : ℕ → ℕ) (Digest : ℕ → Type) (n t : ℕ)
    (eve : (n : ℕ) → List (MerkleMsg (q n) (Digest n)) → Digest n →
      ProbOracleComp (ROSpec (Fin (N n) × Bool) (Digest n)) Bool) : Prop :=
  ∀ T k, (eve n T k).IsQueryBounded t

/-- `ℝ≥0`-valued concrete real-or-random eavesdropper security bound `(t : ℝ≥0) / (N : ℝ≥0)`
for `merklePuzzles`. -/
theorem merklePuzzles_eav_ror_le_nnreal {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool)
    (t : ℕ) (ht : ∀ T k, (eve T k).IsQueryBounded t) :
    Game.advantage (merkleRealGame N q hle Digest eve)
        (merkleIdealGame N q hle Digest eve) ≤
      (t : ℝ≥0) / (N : ℝ≥0) := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_natCast]
  exact merklePuzzles_eav_ror_le hle eve t ht

/-- Concrete `Game.IndistinguishableWithin` real-or-random security for a family of Merkle Puzzles
instances against `WithinMerkleQueries` eavesdroppers. -/
theorem merklePuzzles_eav_ror_within (N q : ℕ → ℕ) [∀ n, NeZero (q n)] (hle : ∀ n, q n ≤ N n)
    (Digest : ℕ → Type) [∀ n, Fintype (Digest n)] [∀ n, DecidableEq (Digest n)]
    [∀ n, Nonempty (Digest n)] :
    Game.IndistinguishableWithin
      (fun eve n => merkleRealGame (N n) (q n) (hle n) (Digest n) (eve n))
      (fun eve n => merkleIdealGame (N n) (q n) (hle n) (Digest n) (eve n))
      (WithinMerkleQueries N q Digest) (fun n t => (t : ℝ≥0) / (N n : ℝ≥0)) :=
  fun n t _eve ht => merklePuzzles_eav_ror_le_nnreal (hle n) _ t ht

/-- Concrete `≤ 1 / 2` correctness-and-security regime for `merklePuzzles`: when `N ≤ q ^ 2`,
`16 * q ^ 2 ≤ |Digest|`, and `2 * t ≤ N`, honest agreement is at least `1 / 2` and every
`t`-query eavesdropper has ROR distinguishing advantage at most `t / N ≤ 1 / 2`. -/
theorem merklePuzzles_concrete_regime {N q t : ℕ} [NeZero q] (hle : q ≤ N) (hsq : N ≤ q ^ 2)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (hdig : 16 * q ^ 2 ≤ Fintype.card Digest) (ht_half : 2 * t ≤ N)
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool)
    (ht : ∀ T k, (eve T k).IsQueryBounded t) :
    1 / 2 ≤ (merklePuzzles N q hle Digest).agreementProb ∧
      Game.advantage (merkleRealGame N q hle Digest eve)
          (merkleIdealGame N q hle Digest eve) ≤ (t : ℝ≥0) / (N : ℝ≥0) ∧
      (t : ℝ≥0) / (N : ℝ≥0) ≤ 1 / 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (NeZero.pos q) hle)
  have hhalf : (t : ℝ≥0) / (N : ℝ≥0) ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, div_le_div_iff₀ hNpos (by norm_num)]
    exact_mod_cast (by linarith : t * 2 ≤ 1 * N)
  exact ⟨merklePuzzles_agreement_ge_half hle hsq hdig,
    merklePuzzles_eav_ror_le_nnreal hle eve t ht, hhalf⟩

/-- Concrete `< 1` regime for `merklePuzzles`: for any `t < N` under the `1 / 2`-agreement
thresholds `N ≤ q ^ 2` and `16 * q ^ 2 ≤ |Digest|`, honest agreement is at least `1 / 2` and
every `t`-query eavesdropper has ROR advantage strictly below `1`. -/
theorem merklePuzzles_error_lt_one {N q t : ℕ} [NeZero q] (hle : q ≤ N) (hsq : N ≤ q ^ 2)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (hdig : 16 * q ^ 2 ≤ Fintype.card Digest) (htN : t < N)
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool)
    (ht : ∀ T k, (eve T k).IsQueryBounded t) :
    1 / 2 ≤ (merklePuzzles N q hle Digest).agreementProb ∧
      Game.advantage (merkleRealGame N q hle Digest eve)
          (merkleIdealGame N q hle Digest eve) < 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (NeZero.pos q) hle)
  have hlt1 : (t : ℝ≥0) / (N : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      NNReal.coe_one, div_lt_one hNpos]
    exact_mod_cast htN
  exact ⟨merklePuzzles_agreement_ge_half hle hsq hdig,
    lt_of_le_of_lt (merklePuzzles_eav_ror_le_nnreal hle eve t ht) hlt1⟩

/-- Combined correctness-and-security `< 1` criterion for general `merklePuzzles` parameters:
whenever the explicit error sum is below `1`, agreement failure plus ROR distinguishing error
is strictly below `1`. -/
theorem merklePuzzles_combined_error_lt_one {N q t : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (herr : (1 - (q : ℝ) / N) ^ q + 2 * (q : ℝ) ^ 2 / Fintype.card Digest + (t : ℝ) / N < 1)
    (eve : List (MerkleMsg q Digest) → Digest →
      ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool)
    (ht : ∀ T k, (eve T k).IsQueryBounded t) :
    (1 - (merklePuzzles N q hle Digest).agreementProb) +
        (Game.advantage (merkleRealGame N q hle Digest eve)
          (merkleIdealGame N q hle Digest eve) : ℝ) < 1 := by
  have hag := merklePuzzles_agreement_ge hle (Digest := Digest)
  have hadv : (Game.advantage (merkleRealGame N q hle Digest eve)
      (merkleIdealGame N q hle Digest eve) : ℝ) ≤ (t : ℝ) / N := by
    exact_mod_cast merklePuzzles_eav_ror_le_nnreal hle eve t ht
  linarith

/-- **Asymptotic recovery:** concrete `WithinMerkleQueries` security yields asymptotic
`Game.Indistinguishable` security for any admissible family whose query schedules make
`(T n : ℝ≥0) / (N n : ℝ≥0)` negligible. -/
theorem merklePuzzles_eav_indistinguishable_of_negligible (N q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (hle : ∀ n, q n ≤ N n) (Digest : ℕ → Type) [∀ n, Fintype (Digest n)]
    [∀ n, DecidableEq (Digest n)] [∀ n, Nonempty (Digest n)]
    {Admissible : ((n : ℕ) → List (MerkleMsg (q n) (Digest n)) → Digest n →
      ProbOracleComp (ROSpec (Fin (N n) × Bool) (Digest n)) Bool) → Prop}
    (hsched : ∀ eve, Admissible eve →
      ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
        ∀ᶠ n in Filter.atTop, WithinMerkleQueries N q Digest n (T n) eve)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T →
      Negligible (fun n => (T n : ℝ≥0) / (N n : ℝ≥0))) :
    Game.Indistinguishable
      (fun eve n => merkleRealGame (N n) (q n) (hle n) (Digest n) (eve n))
      (fun eve n => merkleIdealGame (N n) (q n) (hle n) (Digest n) (eve n))
      Admissible :=
  (merklePuzzles_eav_ror_within N q hle Digest).indistinguishable
    PolynomiallyBounded hsched hneg

/-- **Dyadic asymptotic specialization:** when `2 ^ n ≤ N n`, every polynomially query-bounded
eavesdropper family has negligible distinguishing advantage between `merkleRealGame` and
`merkleIdealGame`. -/
theorem merklePuzzles_eav_indistinguishable_dyadic (N q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (hle : ∀ n, q n ≤ N n) (hdyad : ∀ n, 2 ^ n ≤ N n) (Digest : ℕ → Type)
    [∀ n, Fintype (Digest n)] [∀ n, DecidableEq (Digest n)] [∀ n, Nonempty (Digest n)]
    {Admissible : ((n : ℕ) → List (MerkleMsg (q n) (Digest n)) → Digest n →
      ProbOracleComp (ROSpec (Fin (N n) × Bool) (Digest n)) Bool) → Prop}
    (hsched : ∀ eve, Admissible eve →
      ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
        ∀ᶠ n in Filter.atTop, WithinMerkleQueries N q Digest n (T n) eve) :
    Game.Indistinguishable
      (fun eve n => merkleRealGame (N n) (q n) (hle n) (Digest n) (eve n))
      (fun eve n => merkleIdealGame (N n) (q n) (hle n) (Digest n) (eve n))
      Admissible := by
  refine merklePuzzles_eav_indistinguishable_of_negligible N q hle Digest hsched fun T hT => ?_
  refine negligible_of_le (Cslib.PolynomiallyBounded.negligible_div_two_pow hT) fun n => ?_
  have h2pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos (by positivity) n
  have hleN : ((2 : ℝ≥0) ^ n) ≤ (N n : ℝ≥0) := by exact_mod_cast hdyad n
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2pos hleN

/-! ### Sharpness and Quadratic `O(q^2)` Break (`merkleKeyPrefixEve`) -/

/-- Concrete `min t N`-query eavesdropper that ignores the transcript, queries `H (i, true)` for
every `i < min t N`, and returns `true` iff the candidate key `k` appears among those values. -/
@[expose] noncomputable def merkleKeyPrefixEve (N q t : ℕ) (Digest : Type) [DecidableEq Digest]
    (_T : List (MerkleMsg q Digest)) (k : Digest) :
    ProbOracleComp (ROSpec (Fin N × Bool) Digest) Bool := do
  let vals ← OracleComp.pi fun i : Fin (min t N) =>
    ProbOracleComp.query
      ((⟨i.val, lt_of_lt_of_le i.isLt (min_le_right t N)⟩, true) : Fin N × Bool)
  return decide (∃ i : Fin (min t N), vals i = k)

/-- `merkleKeyPrefixEve` makes at most `min t N ≤ t` oracle queries on every input `(T, k)`. -/
theorem isQueryBounded_merkleKeyPrefixEve (N q t : ℕ) (Digest : Type) [DecidableEq Digest]
    (T : List (MerkleMsg q Digest)) (k : Digest) :
    (merkleKeyPrefixEve N q t Digest T k).IsQueryBounded t := by
  unfold merkleKeyPrefixEve
  refine OracleComp.IsCostBounded.mono ?_ (Nat.le_trans (Nat.add_zero _).le (min_le_left t N))
  exact (ProbOracleComp.isQueryBounded_pi_query _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-- Family-level `WithinMerkleQueries` admissibility certificate for `merkleKeyPrefixEve`. -/
theorem withinMerkleQueries_merkleKeyPrefixEve (N q t : ℕ → ℕ) (Digest : ℕ → Type)
    [∀ n, DecidableEq (Digest n)] (n : ℕ) :
    WithinMerkleQueries N q Digest n (t n)
      (fun n => merkleKeyPrefixEve (N n) (q n) (t n) (Digest n)) :=
  fun T k => isQueryBounded_merkleKeyPrefixEve (N n) (q n) (t n) (Digest n) T k

private theorem eval_run_merkleKeyPrefixEve {N q t : ℕ} {Digest : Type} [DecidableEq Digest]
    (H : Fin N × Bool → Digest) (T : List (MerkleMsg q Digest)) (k : Digest) :
    ProbComp.eval ((merkleKeyPrefixEve N q t Digest T k).run fun q' => pure (H q')) =
      PMF.pure (decide (∃ i : Fin (min t N),
        H (⟨i.val, lt_of_lt_of_le i.isLt (min_le_right t N)⟩, true) = k)) := by
  simp only [merkleKeyPrefixEve, ProbOracleComp.run_bind, ProbOracleComp.run_pi_query,
    ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]

private theorem card_filter_lt_fin {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun j : Fin N => j.val < m).card = m := by
  rw [show Finset.univ.filter (fun j : Fin N => j.val < m) =
      Finset.univ.map (Fin.castLEEmb hm) from by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.coe_castLEEmb, Fin.ext_iff]
        exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem card_prefix_avoid_eq {N m : ℕ} (hm : m ≤ N) {Digest : Type} [Fintype Digest]
    [DecidableEq Digest] (k : Digest) :
    (Finset.univ.filter fun hKey : Fin N → Digest =>
        ∀ i : Fin m, hKey ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ≠ k).card =
      (Fintype.card Digest - 1) ^ m * Fintype.card Digest ^ (N - m) := by
  have hs : Finset.univ.filter (fun hKey : Fin N → Digest =>
        ∀ i : Fin m, hKey ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ≠ k) =
      Fintype.piFinset fun j : Fin N =>
        if j.val < m then Finset.univ.erase k else Finset.univ := by
    ext hKey
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun hh j => ?_, fun hh i => ?_⟩
    · split_ifs with hj
      · exact Finset.mem_erase.mpr ⟨hh ⟨j.val, hj⟩, Finset.mem_univ _⟩
      · exact Finset.mem_univ _
    · have hi := hh ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
      simp only [i.isLt, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] at hi
      exact hi
  rw [hs, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Finset.prod_ite, Finset.prod_const, card_filter_lt_fin hm]
  congr 2
  have hlt := card_filter_lt_fin hm
  finset_card [hlt]

private theorem prob_prefix_hit_const_eq {N m : ℕ} (hm : m ≤ N) {Digest : Type}
    [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] (k : Digest) :
    ((PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
        PMF.pure (decide (∃ i : Fin m, hKey ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = k))) true =
      1 - (1 - (Fintype.card Digest : ℝ≥0∞)⁻¹) ^ m := by
  classical
  let s := Finset.univ.filter fun hKey : Fin N → Digest =>
    ∀ i : Fin m, hKey ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ≠ k
  have hsum : ((PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
        PMF.pure (decide (∃ i : Fin m, hKey ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = k))) true +
      ((s.card : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) ^ N) = 1 := by
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, PMF.pure_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, s]
    have hcard0 : (Fintype.card Digest : ℝ≥0∞) ^ N ≠ 0 := by positivity
    have htop : (Fintype.card Digest : ℝ≥0∞) ^ N ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N → Digest)))
      (p := fun hKey => true = decide (∃ i : Fin m, hKey ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = k))
    have hnot : (Finset.univ.filter fun x : Fin N → Digest =>
        ¬(true = decide (∃ i : Fin m, x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = k))) =
        Finset.univ.filter fun hKey : Fin N → Digest =>
          ∀ i : Fin m, hKey ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ≠ k := by
      ext hKey; simp
    rw [hnot, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at htot
    rw [Nat.cast_pow, ENNReal.div_eq_inv_mul, mul_comm _ (_⁻¹), ← mul_add, ← Nat.cast_add, htot,
      Nat.cast_pow, ENNReal.inv_mul_cancel hcard0 htop]
  have hmiss : (s.card : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) ^ N =
      (1 - (Fintype.card Digest : ℝ≥0∞)⁻¹) ^ m := by
    rw [card_prefix_avoid_eq hm k, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      show N = m + (N - m) from (Nat.add_sub_of_le hm).symm, pow_add, Nat.add_sub_cancel_left]
    have hD0 : (Fintype.card Digest : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hDtop : (Fintype.card Digest : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hpowm0 : (Fintype.card Digest : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero _ hD0
    have hpowm_top : (Fintype.card Digest : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top hDtop
    have hpow0 : (Fintype.card Digest : ℝ≥0∞) ^ (N - m) ≠ 0 := pow_ne_zero _ hD0
    have hpowtop : (Fintype.card Digest : ℝ≥0∞) ^ (N - m) ≠ ⊤ := ENNReal.pow_ne_top hDtop
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hpowm0) (Or.inl hpowm_top),
      mul_assoc, mul_comm ((↑(Fintype.card Digest - 1) : ℝ≥0∞) ^ m),
      ← mul_assoc _ ((Fintype.card Digest : ℝ≥0∞) ^ (N - m)),
      ENNReal.inv_mul_cancel hpow0 hpowtop, one_mul, mul_comm, ENNReal.inv_pow, ← mul_pow,
      ← div_eq_mul_inv]
    congr 1
    have hsub : ((Fintype.card Digest - 1 : ℕ) : ℝ≥0∞) = (Fintype.card Digest : ℝ≥0∞) - 1 :=
      ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top <| by
        conv_rhs => rw [← Nat.sub_add_cancel (Fintype.card_pos (α := Digest))]
        push_cast; rfl
    rw [hsub, ENNReal.sub_div (fun _ _ => hD0), ENNReal.div_self hD0 hDtop, one_div]
  rw [hmiss] at hsum
  exact ENNReal.eq_sub_of_add_eq (ENNReal.pow_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)) hsum

private theorem real_inner_merkleKeyPrefixEve {N q t : ℕ} [NeZero q]
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (a : Fin q ↪ Fin N) (b : Fin q → Fin N) (hTag : Fin N → Digest) :
    ((PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
        PMF.pure (decide (∃ i : Fin (min t N),
          hKey ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right t N)⟩ =
            hKey (targetIdx hTag a b)))) true =
      if (targetIdx hTag a b).val < min t N then 1
      else 1 - (1 - (Fintype.card Digest : ℝ≥0∞)⁻¹) ^ min t N := by
  split_ifs with hlt
  · refine Cslib.Probability.PMF.bind_apply_of_forall _ fun hKey => ?_
    simp only [PMF.pure_apply]
    split_ifs with h
    · rfl
    · exact False.elim (h (decide_eq_true ⟨⟨(targetIdx hTag a b).val, hlt⟩, rfl⟩).symm)
  · rw [Cslib.Probability.PMF.bind_uniformOfFintype_update (targetIdx hTag a b)]
    refine Cslib.Probability.PMF.bind_apply_of_forall _ fun kRand => ?_
    have heq : (PMF.uniformOfFintype (Fin N → Digest)).bind (fun hKey =>
        PMF.pure (decide (∃ i : Fin (min t N),
          Function.update hKey (targetIdx hTag a b) kRand
            ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right t N)⟩ =
            Function.update hKey (targetIdx hTag a b) kRand (targetIdx hTag a b)))) =
        (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
          PMF.pure (decide (∃ i : Fin (min t N),
            hKey ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right t N)⟩ = kRand)) := by
      refine congrArg _ (funext fun hKey => ?_)
      have hne : ∀ i : Fin (min t N),
          (⟨i.val, lt_of_lt_of_le i.isLt (min_le_right t N)⟩ : Fin N) ≠
            targetIdx hTag a b := fun i h => hlt (h ▸ i.isLt)
      simp only [Function.update_self]
      refine congrArg PMF.pure (decide_eq_decide.mpr (exists_congr fun i => ?_))
      rw [Function.update_of_ne (hne i)]
    rw [heq]
    exact prob_prefix_hit_const_eq (min_le_right t N) kRand

private theorem toOuterMeasure_targetIdx_lt_tri {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] (m : ℕ) :
    let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
    let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
    (PMF.uniformOfFintype ((Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest))).toOuterMeasure
        {x | (targetIdx x.2.2 x.1 x.2.1).val < m} =
      ((min m N : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
  let μ3 := PMF.uniformOfFintype ((Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest))
  let μ4 := PMF.uniformOfFintype
    ((Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest) × (Fin N → Digest))
  rw [← targetIdx_lt_prob_eq hle (Digest := Digest) m]
  have hprod : μ4 = μ3.bind fun x =>
      (PMF.uniformOfFintype (Fin N → Digest)).map fun hKey => (x.1, x.2.1, x.2.2, hKey) := by
    simp only [μ4, μ3, ← Cslib.Probability.PMF.uniformOfFintype_prod, pmf_norm, PMF.map_bind,
      PMF.map_comp, Function.comp_def]
  change μ3.toOuterMeasure _ = μ4.toOuterMeasure _
  rw [hprod, PMF.toOuterMeasure_bind_apply]
  simp_rw [PMF.toOuterMeasure_map_apply]
  rw [tsum_fintype, PMF.toOuterMeasure_apply_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : (targetIdx x.2.2 x.1 x.2.1).val < m
  · rw [Set.indicator_of_mem (by exact hx),
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun _ _ => hx, mul_one]
  · rw [Set.indicator_of_notMem (by exact hx),
      (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr (Set.disjoint_left.mpr fun _ _ h => hx h),
      mul_zero]

/-- Exact `true`-output probability of `merkleKeyPrefixEve` in the real Merkle-Puzzles ROR game. -/
theorem merkleRealGame_merkleKeyPrefixEve_prob {N q t : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] :
    (merkleRealGame N q hle Digest (merkleKeyPrefixEve N q t Digest) true).toReal =
      (1 - (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N) +
        (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N * (((min t N : ℕ) : ℝ) / (N : ℝ)) := by
  classical
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
  let m := min t N
  let qMiss : ℝ≥0∞ := (1 - (Fintype.card Digest : ℝ≥0∞)⁻¹) ^ m
  let pHit : ℝ≥0∞ := 1 - qMiss
  have hqMiss_le : qMiss ≤ 1 := pow_le_one' tsub_le_self m
  let μ3 := PMF.uniformOfFintype ((Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest))
  have hμ3 : ∑ x, μ3 x = 1 := by simpa only [tsum_fintype] using μ3.tsum_coe
  have hreal_sum :
      merkleRealGame N q hle Digest (merkleKeyPrefixEve N q t Digest) true =
        pHit + qMiss * μ3.toOuterMeasure {x | (targetIdx x.2.2 x.1 x.2.1).val < m} := by
    rw [merkleRealGame_eq_raw]
    simp only [eval_run_merkleKeyPrefixEve, splitOracleEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte]
    have hsplit : ((PMF.uniformOfFintype (Fin q ↪ Fin N)).bind fun a =>
        (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
          (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag =>
            (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
              PMF.pure (decide (∃ i : Fin m,
                hKey ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right t N)⟩ =
                  hKey (targetIdx hTag a b)))) true =
        ∑ x : (Fin q ↪ Fin N) × (Fin q → Fin N) × (Fin N → Digest),
          μ3 x * (pHit + if (targetIdx x.2.2 x.1 x.2.1).val < m then qMiss else 0) := by
      rw [show (PMF.uniformOfFintype (Fin q ↪ Fin N)).bind (fun a =>
          (PMF.uniformOfFintype (Fin q → Fin N)).bind fun b =>
            (PMF.uniformOfFintype (Fin N → Digest)).bind fun hTag => _) =
          μ3.bind (fun x => (PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
            PMF.pure (decide (∃ i : Fin m,
              hKey ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right t N)⟩ =
                hKey (targetIdx x.2.2 x.1 x.2.1)))) by
          simp only [μ3, ← Cslib.Probability.PMF.uniformOfFintype_prod, pmf_norm],
        PMF.bind_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [real_inner_merkleKeyPrefixEve x.1 x.2.1 x.2.2]
      congr 1; split_ifs
      · exact (tsub_add_cancel_of_le hqMiss_le).symm
      · exact (add_zero pHit).symm
    rw [hsplit]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ3, one_mul]
    congr 1
    rw [PMF.toOuterMeasure_apply_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> ring
  rw [hreal_sum, toOuterMeasure_targetIdx_lt_tri hle m, min_eq_left (min_le_right t N)]
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hD1 : (Fintype.card Digest : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos)
  dsimp only [m, pHit, qMiss]
  ennreal_to_real

/-- Exact `true`-output probability of `merkleKeyPrefixEve` in the ideal Merkle-Puzzles ROR game.
-/
theorem merkleIdealGame_merkleKeyPrefixEve_prob {N q t : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] :
    (merkleIdealGame N q hle Digest (merkleKeyPrefixEve N q t Digest) true).toReal =
      1 - (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N := by
  let _ : Nonempty (Fin q ↪ Fin N) := ⟨Fin.castLEEmb hle⟩
  let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos q) hle)⟩
  have hval : ((PMF.uniformOfFintype (Fin N → Digest)).bind fun hKey =>
      (PMF.uniformOfFintype Digest).bind fun kRand =>
        PMF.pure (decide (∃ i : Fin (min t N),
          hKey ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right t N)⟩ = kRand))) true =
      1 - (1 - (Fintype.card Digest : ℝ≥0∞)⁻¹) ^ min t N := by
    rw [PMF.bind_comm]
    exact Cslib.Probability.PMF.bind_apply_of_forall _ fun kRand =>
      prob_prefix_hit_const_eq (min_le_right t N) kRand
  have hfull : merkleIdealGame N q hle Digest (merkleKeyPrefixEve N q t Digest) true =
      1 - (1 - (Fintype.card Digest : ℝ≥0∞)⁻¹) ^ min t N := by
    rw [merkleIdealGame_eq_raw]
    simp only [eval_run_merkleKeyPrefixEve, splitOracleEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte]
    exact Cslib.Probability.PMF.bind_apply_of_forall _ fun _ =>
      Cslib.Probability.PMF.bind_apply_of_forall _ fun _ =>
        Cslib.Probability.PMF.bind_apply_of_forall _ fun _ => hval
  rw [hfull]
  have hD1 : (Fintype.card Digest : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos)
  ennreal_to_real

/-- **Exact advantage identity for `merkleKeyPrefixEve`:** querying the first `min t N` key-oracle
entries achieves exact ROR distinguishing advantage `(min t N / N) * (1 - |Digest|⁻¹) ^ (min t N)`
against `merklePuzzles`. -/
theorem merklePuzzles_advantage_merkleKeyPrefixEve {N q t : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest] :
    Game.advantage (merkleRealGame N q hle Digest (merkleKeyPrefixEve N q t Digest))
        (merkleIdealGame N q hle Digest (merkleKeyPrefixEve N q t Digest)) =
      (((min t N : ℕ) : ℝ≥0) / (N : ℝ≥0)) *
        (1 - (Fintype.card Digest : ℝ≥0)⁻¹) ^ min t N := by
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability, merkleRealGame_merkleKeyPrefixEve_prob hle,
    merkleIdealGame_merkleKeyPrefixEve_prob hle]
  have hdiff : (1 - (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N) +
      (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N * (((min t N : ℕ) : ℝ) / (N : ℝ)) -
      (1 - (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N) =
      (((min t N : ℕ) : ℝ) / (N : ℝ)) * (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N := by ring
  have hD1 : (Fintype.card Digest : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have hD1_nn : (Fintype.card Digest : ℝ≥0)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have hnn : 0 ≤ (((min t N : ℕ) : ℝ) / (N : ℝ)) *
      (1 - (Fintype.card Digest : ℝ)⁻¹) ^ min t N :=
    mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hD1) _)
  rw [hdiff, abs_of_nonneg hnn]
  simp [NNReal.coe_sub hD1_nn]

private theorem bernoulli_inv_card_le (Digest : Type) [Fintype Digest] [Nonempty Digest] (k : ℕ) :
    1 - (k : ℝ) / Fintype.card Digest ≤ (1 - (Fintype.card Digest : ℝ)⁻¹) ^ k := by
  have hD1 : (Fintype.card Digest : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have hb := one_add_mul_le_pow (a := -(Fintype.card Digest : ℝ)⁻¹) (by linarith [hD1]) k
  linarith [show (1 + -(Fintype.card Digest : ℝ)⁻¹) ^ k =
      (1 - (Fintype.card Digest : ℝ)⁻¹) ^ k by ring_nf,
    show 1 + (k : ℝ) * -(Fintype.card Digest : ℝ)⁻¹ =
      1 - (k : ℝ) / Fintype.card Digest by ring]

/-- **Sharpness of `merklePuzzles_eav_ror_le`:** for every `t ≤ N` with `2 * t ≤ |Digest|`,
`merkleKeyPrefixEve` achieves distinguishing advantage at least `t / (2 * N)`, matching the
`t / N` upper bound up to a constant factor of `2`. -/
theorem merklePuzzles_eav_ror_sharp {N q t : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (htN : t ≤ N) (htD : 2 * t ≤ Fintype.card Digest) :
    (t : ℝ≥0) / (2 * (N : ℝ≥0)) ≤
      Game.advantage (merkleRealGame N q hle Digest (merkleKeyPrefixEve N q t Digest))
        (merkleIdealGame N q hle Digest (merkleKeyPrefixEve N q t Digest)) := by
  simp only [merklePuzzles_advantage_merkleKeyPrefixEve hle, min_eq_left htN]
  rw [← NNReal.coe_le_coe]
  have hDpos : (0 : ℝ) < Fintype.card Digest := Nat.cast_pos.mpr Fintype.card_pos
  have hD1_nn : (Fintype.card Digest : ℝ≥0)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have hhalf : (1 / 2 : ℝ) ≤ (1 - (Fintype.card Digest : ℝ)⁻¹) ^ t := by
    have htd : (t : ℝ) / Fintype.card Digest ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hDpos (by norm_num)]
      exact_mod_cast (by linarith : t * 2 ≤ 1 * Fintype.card Digest)
    linarith [bernoulli_inv_card_le Digest t]
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat,
    NNReal.coe_pow, NNReal.coe_sub hD1_nn, NNReal.coe_one, NNReal.coe_inv]
  calc (t : ℝ) / (2 * (N : ℝ)) = ((t : ℝ) / (N : ℝ)) * (1 / 2) := by ring
    _ ≤ ((t : ℝ) / (N : ℝ)) * (1 - (Fintype.card Digest : ℝ)⁻¹) ^ t :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)

/-- **Quadratic `O(q^2)` break:** with `t = N ≤ q ^ 2` and `16 * q ^ 2 ≤ |Digest|` (the same
digest regime giving agreement `≥ 1 / 2`), `merkleKeyPrefixEve N q N Digest` makes at most `q ^ 2`
queries and distinguishes `merkleRealGame` from `merkleIdealGame` with advantage at least
`15 / 16`. -/
theorem merklePuzzles_quad_break_advantage_ge {N q : ℕ} [NeZero q] (hle : q ≤ N) (hsq : N ≤ q ^ 2)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (hdig : 16 * q ^ 2 ≤ Fintype.card Digest) :
    (15 : ℝ≥0) / 16 ≤
      Game.advantage (merkleRealGame N q hle Digest (merkleKeyPrefixEve N q N Digest))
        (merkleIdealGame N q hle Digest (merkleKeyPrefixEve N q N Digest)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (NeZero.pos q) hle)
  have hDpos : (0 : ℝ) < Fintype.card Digest := Nat.cast_pos.mpr Fintype.card_pos
  have hD1_nn : (Fintype.card Digest : ℝ≥0)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  simp only [merklePuzzles_advantage_merkleKeyPrefixEve hle, min_self]
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat,
    NNReal.coe_pow, NNReal.coe_sub hD1_nn, NNReal.coe_one, NNReal.coe_inv, div_self hNpos.ne',
    one_mul]
  have h16 : (N : ℝ) / Fintype.card Digest ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hDpos (by norm_num)]
    exact_mod_cast (by linarith : N * 16 ≤ 1 * Fintype.card Digest)
  linarith [bernoulli_inv_card_le Digest N]

/-- Concrete `Game.IndistinguishableWithin.not_of_lt` refutation: any claimed concrete error
bound strictly smaller than `merkleKeyPrefixEve`'s exact advantage fails `WithinMerkleQueries`
indistinguishability. -/
theorem not_merklePuzzles_eav_ror_within_of_lt (N q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (hle : ∀ n, q n ≤ N n) (Digest : ℕ → Type) [∀ n, Fintype (Digest n)]
    [∀ n, DecidableEq (Digest n)] [∀ n, Nonempty (Digest n)]
    {ε : ℕ → ℕ → ℝ≥0} (n t : ℕ)
    (hlt : ε n t < (((min t (N n) : ℕ) : ℝ≥0) / (N n : ℝ≥0)) *
      (1 - (Fintype.card (Digest n) : ℝ≥0)⁻¹) ^ min t (N n)) :
    ¬ Game.IndistinguishableWithin
        (fun eve k => merkleRealGame (N k) (q k) (hle k) (Digest k) (eve k))
        (fun eve k => merkleIdealGame (N k) (q k) (hle k) (Digest k) (eve k))
        (WithinMerkleQueries N q Digest) ε :=
  Game.IndistinguishableWithin.not_of_lt n t
    (fun k => merkleKeyPrefixEve (N k) (q k) t (Digest k))
    (fun T k => isQueryBounded_merkleKeyPrefixEve (N n) (q n) t (Digest n) T k)
    (hlt.trans_eq (merklePuzzles_advantage_merkleKeyPrefixEve (hle n)).symm)

/-- Concrete refutation of sub-constant ROR security at `q n ^ 2` queries: whenever
`N n ≤ q n ^ 2` and `16 * q n ^ 2 ≤ |Digest n|` at some `n`, no bound `ε` with
`ε n (q n ^ 2) < 15 / 16` can hold under `WithinMerkleQueries`. -/
theorem not_merklePuzzles_eav_ror_quad_break (N q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (hle : ∀ n, q n ≤ N n) (Digest : ℕ → Type) [∀ n, Fintype (Digest n)]
    [∀ n, DecidableEq (Digest n)] [∀ n, Nonempty (Digest n)]
    {ε : ℕ → ℕ → ℝ≥0} (n : ℕ) (hsq : N n ≤ q n ^ 2)
    (hdig : 16 * q n ^ 2 ≤ Fintype.card (Digest n)) (hlt : ε n (q n ^ 2) < 15 / 16) :
    ¬ Game.IndistinguishableWithin
        (fun eve k => merkleRealGame (N k) (q k) (hle k) (Digest k) (eve k))
        (fun eve k => merkleIdealGame (N k) (q k) (hle k) (Digest k) (eve k))
        (WithinMerkleQueries N q Digest) ε :=
  Game.IndistinguishableWithin.not_of_lt n (q n ^ 2)
    (fun k => merkleKeyPrefixEve (N k) (q k) (N n) (Digest k))
    (fun T k =>
      (isQueryBounded_merkleKeyPrefixEve (N n) (q n) (N n) (Digest n) T k).mono hsq)
    (lt_of_lt_of_le hlt (merklePuzzles_quad_break_advantage_ge (hle n) hsq hdig))

/-! ### Concrete Barak–Mahmoody Two-Turn Query-Tradeoff Instantiations -/

/-- Total query budget of `merklePuzzles N q hle Digest` equals `3 * q + 1`. -/
@[simp]
theorem merklePuzzles_totalBudget {N q : ℕ} [NeZero q] (hle : q ≤ N)
    (Digest : Type) [DecidableEq Digest] [Nonempty Digest] :
    (merklePuzzles N q hle Digest).totalBudget = 3 * q + 1 := by
  have hsum := ROMKeyAgreement.partyBudget_add (merklePuzzles N q hle Digest)
  rw [merklePuzzles_partyBudget_false, merklePuzzles_partyBudget_true] at hsum
  omega

/-- Concrete `O(q^2 / ε^2)` Barak–Mahmoody truncated heavy-query attack instantiated on
`merklePuzzles`: at additive slack `ε > 0`, Eve's truncated `Nat.ceil (4 * (3 * q + 1)^2 / ε^2)`-
query simulator recovers Bob's key from Alice's posterior with probability at least
`agreementProb - ε`. -/
theorem merklePuzzles_heavyQuery_truncated_attack {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (ε : ℝ) (hε : 0 < ε) :
    let P := merklePuzzles N q hle Digest
    let δ := ε / (2 * ((3 * q + 1 : ℕ) : ℝ))
    let Q_max := Nat.ceil (4 * ((3 * q + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2)
    let μ := ROMKeyAgreement.fullPrefixLaw P P.rounds le_rfl
    let prTruncEve := ∑ x : (Fin N × Bool → Digest) × (Fin P.rounds → MerkleMsg q Digest) ×
        ROMKeyAgreement.PartyRun P false P.rounds le_rfl ×
        ROMKeyAgreement.PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        ∑ E' : ROCache (Fin N × Bool) Digest,
          (((ProbComp.eval ((ROMKeyAgreement.eveTruncatedOracleComp P
              (ROMKeyAgreement.heavyQueryPick P δ) T Q_max).runLog
            fun q' => pure (H q'))).map Prod.fst) E').toReal *
            ROMKeyAgreement.alicePosteriorKeyProb P E' T (P.bobKey vB.lastState (List.ofFn T))
    (∀ T, (ROMKeyAgreement.eveTruncatedOracleComp P (ROMKeyAgreement.heavyQueryPick P δ) T
        Q_max).IsQueryBounded Q_max) ∧
      prTruncEve ≥ P.agreementProb - ε := by
  have hbud : (merklePuzzles N q hle Digest).totalBudget = 3 * q + 1 :=
    merklePuzzles_totalBudget hle Digest
  simpa only [hbud] using ROMKeyAgreement.heavyQueryEve_twoTurn_truncated_attack
    (merklePuzzles N q hle Digest) (merklePuzzles_rounds N q hle Digest)
    (merklePuzzles_speaker_zero N q hle Digest) (merklePuzzles_speaker_one N q hle Digest)
    ε hε (by rw [hbud]; omega)

/-- Concrete `1 / 4` posterior-recovery regime for `merklePuzzles`: when `N ≤ q ^ 2` and
`16 * q ^ 2 ≤ |Digest|`, `64 * (3 * q + 1) ^ 2` queries suffice for truncated heavy-query Eve to
recover Bob's key with probability at least `1 / 4`. -/
theorem merklePuzzles_heavyQuery_half_regime {N q : ℕ} [NeZero q] (hle : q ≤ N) (hsq : N ≤ q ^ 2)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (hdig : 16 * q ^ 2 ≤ Fintype.card Digest) :
    let P := merklePuzzles N q hle Digest
    let δ := (1 / 4 : ℝ) / (2 * ((3 * q + 1 : ℕ) : ℝ))
    let Q_max := 64 * (3 * q + 1) ^ 2
    let μ := ROMKeyAgreement.fullPrefixLaw P P.rounds le_rfl
    let prTruncEve := ∑ x : (Fin N × Bool → Digest) × (Fin P.rounds → MerkleMsg q Digest) ×
        ROMKeyAgreement.PartyRun P false P.rounds le_rfl ×
        ROMKeyAgreement.PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        ∑ E' : ROCache (Fin N × Bool) Digest,
          (((ProbComp.eval ((ROMKeyAgreement.eveTruncatedOracleComp P
              (ROMKeyAgreement.heavyQueryPick P δ) T Q_max).runLog
            fun q' => pure (H q'))).map Prod.fst) E').toReal *
            ROMKeyAgreement.alicePosteriorKeyProb P E' T (P.bobKey vB.lastState (List.ofFn T))
    (∀ T, (ROMKeyAgreement.eveTruncatedOracleComp P (ROMKeyAgreement.heavyQueryPick P δ) T
        Q_max).IsQueryBounded Q_max) ∧
      (1 / 4 : ℝ) ≤ prTruncEve := by
  have hceil : Nat.ceil (4 * ((3 * q + 1 : ℕ) : ℝ) ^ 2 / (1 / 4 : ℝ) ^ 2) =
      64 * (3 * q + 1) ^ 2 := by
    rw [show 4 * ((3 * q + 1 : ℕ) : ℝ) ^ 2 / (1 / 4 : ℝ) ^ 2 = ((64 * (3 * q + 1) ^ 2 : ℕ) : ℝ) by
      push_cast; ring, Nat.ceil_natCast]
  obtain ⟨hb, hpr⟩ := merklePuzzles_heavyQuery_truncated_attack hle (Digest := Digest) (1 / 4)
    (by norm_num)
  rw [hceil] at hb hpr
  exact ⟨hb, by linarith [merklePuzzles_agreement_ge_half hle hsq hdig]⟩

/-- Expected-query bound for Barak–Mahmoody's stateful heavy-query learner `bmHeavyQueryEve`
instantiated on `merklePuzzles`: expected query cache size is at most `2 * (3 * q + 1) / δ`. -/
theorem merklePuzzles_bmHeavyQueryEve_expected_queries_le {N q : ℕ} [NeZero q] (hle : q ≤ N)
    {Digest : Type} [Fintype Digest] [DecidableEq Digest] [Nonempty Digest]
    (δ : ℝ) (hδ : 0 < δ) :
    let P := merklePuzzles N q hle Digest
    let μ := ROMKeyAgreement.fullPrefixLaw P P.rounds le_rfl
    (∑ x, let (H, T, _, _) := x
      (μ x).toReal * ((roCacheDom
        (ROMKeyAgreement.bmHeavyQueryEve P δ H T).1).card : ℝ)) ≤
      2 * ((3 * q + 1 : ℕ) : ℝ) / δ := by
  simpa only [merklePuzzles_totalBudget hle Digest] using
    ROMKeyAgreement.bmHeavyQueryEve_expected_queries_le (merklePuzzles N q hle Digest) δ hδ

/-- **Asymptotic Barak–Mahmoody two-turn query impossibility:** any two-turn `ROMKeyAgreement`
family with polynomially bounded `totalBudget` admits a polynomially query-bounded (`4 * B^2 * d^2`)
truncated heavy-query adversary recovering the key with probability at least
`agreementProb - 1 / d`. -/
theorem twoTurn_polyQuery_attack
    {Query Digest Msg Key : ℕ → Type}
    [∀ n, Fintype (Query n)] [∀ n, DecidableEq (Query n)]
    [∀ n, Fintype (Digest n)] [∀ n, Nonempty (Digest n)] [∀ n, DecidableEq (Digest n)]
    [∀ n, Fintype (Msg n)] [∀ n, DecidableEq (Msg n)] [∀ n, DecidableEq (Key n)]
    (P : (n : ℕ) → ROMKeyAgreement (Query n) (Digest n) (Msg n) (Key n))
    [∀ n, Fintype (P n).StateA] [∀ n, DecidableEq (P n).StateA] [∀ n, Fintype (P n).StateB]
    (hR : ∀ n, (P n).rounds = 2)
    (hsp0 : ∀ n, (P n).speaker ⟨0, by rw [hR n]; decide⟩ = false)
    (hsp1 : ∀ n, (P n).speaker ⟨1, by rw [hR n]; decide⟩ = true)
    (hq : ∀ n, 0 < (P n).totalBudget)
    (hpolyB : PolynomiallyBounded (fun n => (P n).totalBudget))
    (d : ℕ → ℕ) (hd_pos : ∀ n, 0 < d n) (hpolyd : PolynomiallyBounded d) :
    let Q : ℕ → ℕ := fun n => 4 * (P n).totalBudget ^ 2 * d n ^ 2
    PolynomiallyBounded Q ∧
      ∀ n,
        let δ := (d n : ℝ)⁻¹ / (2 * ((P n).totalBudget : ℝ))
        let μ := ROMKeyAgreement.fullPrefixLaw (P n) (P n).rounds le_rfl
        let prTruncEve := ∑ x : (Query n → Digest n) × (Fin (P n).rounds → Msg n) ×
            ROMKeyAgreement.PartyRun (P n) false (P n).rounds le_rfl ×
            ROMKeyAgreement.PartyRun (P n) true (P n).rounds le_rfl,
          let (H, T, _, vB) := x
          (μ x).toReal *
            ∑ E' : ROCache (Query n) (Digest n),
              (((ProbComp.eval ((ROMKeyAgreement.eveTruncatedOracleComp (P n)
                  (ROMKeyAgreement.heavyQueryPick (P n) δ) T (Q n)).runLog
                fun q' => pure (H q'))).map Prod.fst) E').toReal *
                ROMKeyAgreement.alicePosteriorKeyProb (P n) E' T
                  ((P n).bobKey vB.lastState (List.ofFn T))
        (∀ T, (ROMKeyAgreement.eveTruncatedOracleComp (P n)
            (ROMKeyAgreement.heavyQueryPick (P n) δ) T (Q n)).IsQueryBounded (Q n)) ∧
          prTruncEve ≥ (P n).agreementProb - (d n : ℝ)⁻¹ := by
  refine ⟨(((PolynomiallyBounded.const 4).mul (hpolyB.pow 2)).mul (hpolyd.pow 2)), fun n => ?_⟩
  have hε : (0 : ℝ) < (d n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hd_pos n))
  have hceil : Nat.ceil (4 * ((P n).totalBudget : ℝ) ^ 2 / ((d n : ℝ)⁻¹) ^ 2) =
      4 * (P n).totalBudget ^ 2 * d n ^ 2 := by
    rw [show 4 * ((P n).totalBudget : ℝ) ^ 2 / ((d n : ℝ)⁻¹) ^ 2 =
      ((4 * (P n).totalBudget ^ 2 * d n ^ 2 : ℕ) : ℝ) by
        push_cast; simp only [inv_pow, div_inv_eq_mul],
      Nat.ceil_natCast]
  simpa only [hceil] using ROMKeyAgreement.heavyQueryEve_twoTurn_truncated_attack (P n)
    (hR n) (hsp0 n) (hsp1 n) (d n : ℝ)⁻¹ hε (hq n)

end Cslib.Crypto.KeyExchange.RandomOracle
